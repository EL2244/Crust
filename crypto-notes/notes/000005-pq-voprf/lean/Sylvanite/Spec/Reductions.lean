import Sylvanite.Spec.Games
/-!
The reductions named in the one-more unforgeability theorem. Each runs the adversary once,
samples the random oracles lazily, and calls the extractor once per accepted request.
An oracle answer that stands for a long stream is drawn here at once; an efficient run draws each
block when it is first read, which gives the same law.
-/
open Matrix ENNReal
namespace Sylvanite.Suite
open Params
open Privacy (piPMF)
variable (S : Suite)

/-- Queries `(h, a)` to the tweaked symbol `χ(k₀ + h k₁ + a)`. -/
abbrev SymQ := (Fin S.P.e → S.P.F) × S.P.F
abbrev Sym := Comp S.SymQ fun _ => S.P.F
abbrev Ext := S.cl.L → ClSt S.H → S.P.FullKey → S.cl.Proof → S.P.ClWit

/-- The public part of a server key. -/
structure Pub where
  pk : PubKey S.H
  π : S.pk.Proof
  kid : S.H.Kid
  A : S.P.MatA

variable {S} in
def Pub.full (k : S.Pub) : S.P.FullKey := ⟨k.pk.mat, k.A⟩
variable {S} in
def ServerKey.pub (sk : S.ServerKey) : S.Pub := ⟨sk.pk, sk.π, sk.kid, sk.A⟩

/-- Runs a hashing program on simulated tables. -/
noncomputable def onLogs {α} (c : S.M α) (L : S.Logs) : S.Sym (α × S.Logs) :=
  Comp.coin (c.run S.rom L)

/-- `χ(μ k_h + γ)` from one symbol query. -/
noncomputable def symbol (h : Fin S.P.e → S.P.F) (μ γ : S.P.F) : S.Sym S.P.F :=
  if μ = 0 then pure (S.P.chi γ) else (S.P.chi μ * ·) <$> Comp.ask (h, γ / μ)

/-- The reply, from the symbols `χ(z_j)` of the slots. -/
noncomputable def respondSym (kid : S.H.Kid) (tag : S.H.Tag) (ct : S.P.Ct)
    (c : S.P.Slot → S.P.F) : S.M S.Response :=
  let y := fun i => c (S.P.main i)
  if S.P.nChk = 0 then pure ⟨y, none⟩ else do
  let hc ← hash (.hc kid tag ct y (S.P.fold fun j => c (S.P.chk j)))
  pure ⟨y, some hc⟩

/-- Counters, the `(μ, γ)` extracted for each ciphertext seen, and the tables. -/
structure ExtState where
  cnt : S.H.Tag → ℕ
  seen : S.H.Tag → S.P.Ct → Option ((S.P.Slot → S.P.F) × (S.P.Slot → S.P.F))
  logs : S.Logs

/-- Is `out` the output for `input`? -/
noncomputable def checkSym (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input) (out : S.H.Out)
    (L : S.Logs) : S.Sym (Bool × S.Logs) := do
  let (oh, L) ← S.onLogs (S.H.toH <$> hash (.ht kid tag)) L
  let some h := oh | pure (false, L)
  let (x, L) ← S.onLogs (S.H.toX <$> hash (.h1 kid tag input)) L
  let F ← Comp.ask (h, x)
  if x = 0 ∨ F = 0 then pure (false, L) else
  S.onLogs ((fun o => decide (o = out)) <$> hash (.h2 kid tag input F)) L

/-- The server for the public key `k` without its secret: it answers from extracted witnesses and the symbol oracle. -/
noncomputable def extOracle (ext : S.Ext) (k : S.Pub) :
    ∀ q : S.OQ, S.ExtState → S.Sym (S.OR q × S.ExtState)
  | .hash q, s => (fun o => (o.1, { s with logs := o.2 })) <$> Comp.coin (S.rom q s.logs)
  | .eval tag req, s => do
    let (oh, L) ← S.onLogs (S.H.toH <$> hash (.ht k.kid tag)) s.logs
    let some h := oh | pure (none, { s with logs := L })
    let st : ClSt S.H := ⟨k.kid, tag, h, req.ct⟩
    let (b, L) ← S.onLogs (liftCl (S.cl.verify st k.full req.π)) L
    if !b then pure (none, { s with logs := L }) else
    let w := ext L.2.1 st k.full req.π
    let μγ := (s.seen tag req.ct).getD (w.mu, w.gamma k.full req.ct)
    let c ← forFin fun j => S.symbol h (μγ.1 j) (μγ.2 j)
    let (r, L) ← S.onLogs (S.respondSym k.kid tag req.ct c) L
    pure (some r, ⟨Function.update s.cnt tag (s.cnt tag + 1),
      fun t c => if t = tag ∧ c = req.ct then some μγ else s.seen t c, L⟩)
  | .check tag input out, s =>
    (fun o => (o.1, { s with logs := o.2 })) <$> S.checkSym k.kid tag input out s.logs

/-- Are all the claimed outputs right? -/
noncomputable def checkAll (kid : S.H.Kid) (tag : S.H.Tag) :
    List (S.H.Input × S.H.Out) → S.Logs → S.Sym Bool
  | [], _ => pure true
  | io :: l, L => do
    let (b, L) ← S.checkSym kid tag io.1 io.2 L
    (b && ·) <$> checkAll kid tag l L

open Classical in
/-- The one-more game against that server. -/
noncomputable def extPlay (A : S.OmuAdv) (ext : S.Ext) (k : S.Pub) (L : S.Logs) : S.Sym Bool := do
  let (fg, s) ← (A k.pk k.π).sim (S.extOracle ext k) ⟨fun _ => 0, fun _ _ => none, L⟩
  if S.OneMore s.cnt fg then S.checkAll k.kid fg.1 fg.2 s.logs else pure false

/-- The tables just before the first successful attempt of a KeyGen run of at most `n` attempts. -/
noncomputable def startLogs : ℕ → S.Logs → PMF S.Logs
  | 0, L => PMF.pure L
  | n + 1, L => (S.keyAttempt.run S.rom L).bind fun o =>
    if o.1.isSome then PMF.pure L else startLogs n o.2

/-- Everything a reduction needs besides its challenge. `DL` samples what failed KeyGen attempts
left in the tables: the reduction runs such attempts itself. -/
structure Setup where
  A : S.OmuAdv
  ext : S.Ext
  X : S.pk.Sim
  Z : PMF X.Z
  resample : S.P.MatA → PMF S.H.RA
  DL : PMF S.Logs

variable {S}

/-- Publishes `(A, mat)` with a simulated `π_pk`, then plays. -/
noncomputable def Setup.play (C : S.Setup) (A : S.P.MatA) (mat : S.P.PubMat) : S.Sym Bool := do
  let L₀ ← Comp.coin C.DL
  let seed ← Comp.coin (PMF.uniformOfFintype S.H.Seed)
  let raw ← Comp.coin (C.resample A)
  let pk : PubKey S.H := ⟨seed, mat⟩
  let ρ ← Comp.coin C.X.Dchal
  let z ← Comp.coin C.Z
  let (oπ, Lpk) ← Comp.coin (C.X.sim pk A ρ z L₀.2.2)
  let some π := oπ | pure false
  let (kid, L) ← S.onLogs (hash (.kid pk π)) (⟨.expA seed, raw⟩ :: L₀.1, L₀.2.1, Lpk)
  S.extPlay C.A C.ext ⟨pk, π, kid, A⟩ L

/-- The same with the symbols of key `k`. -/
noncomputable def Setup.playKey (C : S.Setup) (k : S.P.Blk → S.P.F) (A : S.P.MatA)
    (mat : S.P.PubMat) : PMF Bool :=
  (C.play A mat).eval fun q => S.P.chi (S.P.tagKey k q.1 + q.2)

/-- From many secrets to one: column `i` is the challenge, earlier columns (in the order of
`Fintype.equivFin`) are uniform, later ones are fresh samples; `i` is uniform. -/
noncomputable def oneColumn (P : Params) (η : PMF P.Rz) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
    (B : Matrix ι (Fin P.n) P.Rq → Matrix ι κ P.Rq → PMF Bool)
    (A : Matrix ι (Fin P.n) P.Rq) (b : ι → P.Rq) : PMF Bool :=
  (PMF.uniformOfFintype κ).bind fun i =>
  (piPMF fun c : κ =>
    if c = i then PMF.pure b
    else if Fintype.equivFin κ c < Fintype.equivFin κ i then PMF.uniformOfFintype (ι → P.Rq)
    else (piPMF fun _ => η).bind fun s => (piPMF fun _ => η).map fun e =>
      A *ᵥ (P.red ∘ s) + P.red ∘ e).bind fun cols =>
  B A (Matrix.of fun r c => cols c r)

/-- The challenge is `(A, B)`. -/
noncomputable def Setup.redB (C : S.Setup) (A : S.P.MatA)
    (B : Matrix (Fin S.P.n) (Fin S.P.m) S.P.Rq) : PMF Bool :=
  S.keyCoins.bind fun c => C.playKey c.k A
    { B := B
      U := Aᵀ * c.Pr.map S.P.red + c.Pu.map S.P.red
      V := Bᵀ * c.Pr.map S.P.red + c.Pv.map S.P.red + S.P.tinv • c.wit.diag.map S.P.red }

/-- The challenge is `[Aᵀ; Bᵀ]` with `[U; V - t⁻¹ k~]`. -/
noncomputable def Setup.redUV (C : S.Setup)
    (M : Matrix (Fin S.P.n ⊕ Fin S.P.m) (Fin S.P.n) S.P.Rq)
    (Y : Matrix (Fin S.P.n ⊕ Fin S.P.m) S.P.Col S.P.Rq) : PMF Bool :=
  S.keyCoins.bind fun c => C.playKey c.k M.toRows₁ᵀ
    { B := M.toRows₂ᵀ
      U := Y.toRows₁
      V := Y.toRows₂ + S.P.tinv • c.wit.diag.map S.P.red }

/-- A uniform public key. -/
noncomputable def Setup.playUniform (C : S.Setup) : S.Sym Bool := do
  let A ← Comp.coin (PMF.uniformOfFintype _)
  let B ← Comp.coin (PMF.uniformOfFintype _)
  let U ← Comp.coin (PMF.uniformOfFintype _)
  let V ← Comp.coin (PMF.uniformOfFintype _)
  C.play A ⟨B, U, V⟩

/-- The PRF distinguisher: it picks `k₁` and asks its oracle at `a + h k₁`. -/
noncomputable def Setup.redPrf (C : S.Setup) : Comp S.P.F (fun _ => S.P.F) Bool := do
  let k₁ ← Comp.coin (PMF.uniformOfFintype (Fin S.P.e → S.P.F))
  C.playUniform.subst fun q => Comp.ask (q.2 + q.1 ⬝ᵥ k₁)

/-- Tables that failed KeyGen attempts can leave: seed expansions and key-proof queries. -/
def Leftover (S : Suite) (T : ℕ) (L : S.Logs) : Prop :=
  (∀ x ∈ L.1, ∃ s, x.1 = .expA s) ∧ L.1.length ≤ T ∧ L.2.1 = [] ∧ L.2.2.length ≤ T

end Sylvanite.Suite
