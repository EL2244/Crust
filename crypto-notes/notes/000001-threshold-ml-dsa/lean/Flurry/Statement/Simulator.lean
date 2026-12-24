import Flurry.Statement.Game
import Flurry.Statement.Leak
/-! # The simulator and the reductions

Every reduction runs the adversary once against one simulator, which is a second `Code` for the steps of the game. It
answers `G` from oracles of its own. Offers and tokens are uniform strings, and an opening is drawn when it is shown. For each
key the simulator draws the pieces of all honest makers but the last one to open, whose piece stays hidden. In each
session all honest signers but the last one to bind show a vector that the *core* gives, and the last one shows the
vector that makes the sum fit a hint `c s + r` on the hidden piece, with `H` set at the point `μ ‖ w₁`. The responses are
uniform, but for the last one, which completes their sum. The reductions differ in the core alone. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
variable {G : Setting} {Q Z σ α φ : Type} {R : Q → Type} {V : Z → Type}

/-! ## Guards -/
/-- Tests on the history, which change a reply only after a collision, a repeated draw or a forged tag. A key id has one
opening, and a party opens it once. Enter needs an earlier Finish on the same fields, and its invitation is new. A party
binds a request once. A tag of an honest party passes only if that party made it. -/
def guard (c : Code G σ R) : Code G σ R := { c with
  «open» := fun m o k => do test (∀ e ∈ m.opened, e.2.1 = k.kid → e.2.2 = k.toOpening ∧ e.1 ≠ k.i); c.open m o k
  enter := fun m κ k r g sum v => do
    test ((k.i, k.grp, r, k.ds) ∈ m.finished); let nu ← c.enter m κ k r g sum v; test (nu ∉ m.invited); pure nu
  reveal := fun m τ k a ct => do test (¬ m.Bound ct k.i); c.reveal m τ k a ct
  take := fun m k j x tag => do pure ((← c.take m k j x tag) ∧ (j ∉ G.C → (k.kid, j, k.i, x) ∈ m.given)) }

/-! ## The simulator -/
/-- A reduction's own oracles: `G`, a table of pads by context and digest, and a function for each pair of honest parties. -/
inductive Own (G : Setting) | g (x : GIn G) | pad (st : Label G) (d : Dig) | hidden (i j : Party G) (x : Paired G)
abbrev Own.Ans : Own G → Type | g x => x.Ans | pad .. => Cover | hidden _ _ x => x.Ans
def Own.law : (x : Own G) → PMF x.Ans | g x => x.law | pad .. => unif _ | hidden _ _ x => x.law
abbrev Over (G : Setting) (V : Z → Type) := Two V (Own.Ans (G := G))
def own (x : Own G) : Prog (Z ⊕ Own G) (Over G V) x.Ans := call (Sum.inr x)
/-- A session with the number of makers of its key. -/
abbrev Slot (G : Setting) := Request G × ℕ
/-- What the simulator keeps.
- `cells`, `set`: the written cells of `G` and the set points of `H`. `log`: the inputs of parties and verifier at `H` and at the labels of `G` that give a digest, with the first
  64 bytes of their answers. `fresh`: the digests of offers and tokens. `dead`: a cell was written at a logged input, or a
  hint was refused.
- `points`: an offer's streams less `L s₁`. `base`: the part of `F_i` that no honest dealer gives. `kept`: the inputs of tags for
  restarts, with `base` in place of `F_i`. `pieces`: for a key and a party, the points and the piece, which is 0 for the last
  opener. `opens`: the pads written at Open.
- `plant`: the number of a key's hidden piece, and its turned image. `chal`: a complete request's challenge. `pads`, `early`: the
  pads of a request's earlier binders, and the sum of their turned images. `z`: the part of the last response that holds
  the hidden piece. `debt`: the sum of known part less response over a request's earlier responses.
- `count`, `secret`, `off`: the hidden pieces by number, and the nonces put off. -/
structure Kept (G : Setting) where
  (cells : Label G × Seed → Option (Dig × Cover)) (set : Bytes → Option Out) (log : List ((GIn G ⊕ Bytes) × Dig))
  (fresh : List Dig) (dead : Prop) (points : ℕ → Party G → Share) (base : ℕ → Share)
  (kept : List (Party G × Bytes × Vouch G × (Party G → Dig) × Share)) (pieces : Dig → Party G → (Party G → Share) × Pair)
  (opens : Dig → Party G → Cover) (chal : Request G → Option (Fin 256 → ℤ))
  (plant : Dig → Option (ℕ × Vec 6 Fq)) (pads : Request G → Party G → Cover) (early : Request G → Vec 6 Fq)
  (z debt : Request G → Share) (count : ℕ) (secret : ℕ → Pair) (off : Slot G → ℕ)
def Kept.empty : Kept G :=
  ⟨fun _ => none, fun _ => none, [], [], False, 0, 0, [], 0, 0, fun _ => none, fun _ => none, 0, 0, 0, 0, 0, 0, 0⟩
/-- No two logged inputs share 64 bytes, no two offers or tokens share a digest, and the run is not dead. -/
def Kept.Good (K : Kept G) : Prop :=
  (∀ a ∈ K.log, ∀ b ∈ K.log, a.2 = b.2 → a.1 = b.1) ∧ K.fresh.Nodup ∧ ¬ K.dead
/-- The opening `sd` is shown, and `G` holds `v` there from now on. The entry in the log is the party's call that drew it. -/
def Kept.write (K : Kept G) (st : Label G) (sd : Seed) (v : Dig × Cover) : Kept G := { K with
  cells := update K.cells (st, sd) v, log := (.inl (.commit st sd), v.1) :: K.log
  dead := K.dead ∨ ∃ d, (.inl (.commit st sd), d) ∈ K.log }
/-- A written cell, or else the digest and the pad of that digest in the context. -/
def readG : (x : GIn G) → Kept G → Prog (Z ⊕ Own G) (Over G V) x.Ans
  | .commit st sd, K => (K.cells (st, sd)).elim (do let d := (← own (.g (.commit st sd))).1; pure (d, ← own (.pad st d))) pure
  | x, _ => own (.g x)
/-- Where the simulator takes `H`, the turned image of a last opener's piece (given the rest of the key's vector), the turned
image of an earlier binder's nonce, and a last binder's hint (given the piece's number and the challenge). -/
structure Core (G : Setting) (V : Z → Type) where
  (h : Bytes → Prog (Z ⊕ Own G) (Over G V) Out)
  (key : Vec 6 Fq → Kept G → Prog (Z ⊕ Own G) (Over G V) (Vec 6 Fq × Kept G))
  (early : Slot G → Kept G → Prog (Z ⊕ Own G) (Over G V) (Vec 6 Fq × Kept G))
  (last : ℕ → Slot G → (Fin 256 → ℤ) → Kept G → Prog (Z ⊕ Own G) (Over G V) (Option Pair × Kept G))
def readH (f : Bytes → Prog Q R Out) (y : Bytes) (K : Kept G) : Prog Q R Out := (K.set y).elim (f y) pure
def act (p : σ → Prog Q R (α × σ)) : Act σ R α := OptionT.mk fun s => (fun r => (some r.1, r.2)) <$> p s
/-- `G` on the key that `i` holds for a corrupt `j`, or the function of an honest pair. -/
def byPair (m : Mem G) (i j : Party G) (x : Paired G) : Act σ (Over G V) x.Ans :=
  up (if j ∈ G.C then own (.g (.pair (m.named i j) x)) else own (.hidden (min i j) (max i j) x))
def baseOf (m : Mem G) (k : Key G) (g : Party G → ZMod 512) (sum : Share) : Act σ (Over G V) Share := do
  let u ← each G.N fun j => if j ∈ k.D ∩ G.C then byPair m k.i j (.deal k.grp j k.i (k.ds j)) else pure 0
  pure (sum + ∑ j ∈ k.D ∩ G.C, rot (g j) (u j))
def turnsOf (k : Key G) : Act σ (Over G V) (Party G → ZMod 512) := byPlace k.D <$> up (own (.g (.turn k.kid)))
def spinsOf (ct : Request G) : Act σ (Over G V) (Party G → ZMod 512) :=
  byPlace ct.S <$> up (own (.g (.spin ct.kid ct.mu ct.salt ct.S ct.L)))
/-- The pads of a request: from the table at corrupt parties, and those kept at honest ones. -/
def padsOf (k : Key G) (ct : Request G) : Act (Kept G) (Over G V) (Party G → Cover) :=
  each G.N fun j => if j ∈ ct.S ∩ G.C then up (own (.pad (k.token j) (ct.L j))) else do pure ((← get).pads ct j)
/-- All other honest parties of `S` have taken the step. -/
def Final (S : Finset (Party G)) (i : Party G) (done : Party G → Prop) : Prop := ∀ j ∈ S \ G.C, j ≠ i → done j
variable (A : Mat) (core : Core G V)
/-- The simulator. Enter compares `base` in place of `F_i`. A last binder is refused if its key has no hidden piece or
its request was answered before, and an Answer if its challenge is not the one fixed at the last binding. Each needs a
collision, a point of `H` that is set twice, an opening found before it was shown, or a forged tag. -/
def sim : Code G (Kept G) (Over G V) where
  g := readG
  h := readH core.h
  note x d K := { K with log := (x, d) :: K.log }
  offer m grp i := do
    let sent ← up (sample (unif (Dig × Cover)))
    let u ← each G.N fun j => if j ∈ G.C then byPair m i j (.deal grp i j sent.1) else up (sample (unif Share))
    modify fun K => { K with points := update K.points m.next u, fresh := sent.1 :: K.fresh }
    pure (sent, padded G.T i 0 u)
  «open» m o k := do
    let sp ← up (sample (unif Seed))
    let keep (K : Kept G) (t : Vec 6 Fq) (s : Pair) : Kept G :=
      { K.write (.piece k.grp k.i) sp (k.ds k.i, k.body - ofPlain t) with
        pieces := update K.pieces k.kid (update (K.pieces k.kid) k.i (K.points o, s))
        opens := update K.opens k.kid (update (K.opens k.kid) k.i (k.body - ofPlain t)) }
    if Final k.D k.i (m.Opened k.kid) then
      let r ← turnsOf k; let K ← get
      let pad ← each G.N fun j => if j ∈ k.D ∩ G.C then up (own (.pad (.piece k.grp j) (k.ds j))) else pure (K.opens k.kid j)
      let t ← act (core.key (plain (k.sum - rot (r k.i) k.body - ∑ j ∈ k.D.erase k.i, rot (r j) (pad j))))
      modify fun K => { keep K (rot (-r k.i) t) 0 with plant := update K.plant k.kid (K.count, t), count := K.count + 1 }
    else
      let s ← up (sample (gauss₂ G.π1 G.π2)); modify fun K => keep K (image A s) s
    pure sp
  keep m κ k r g sum := do
    let b ← baseOf m k g sum
    modify fun K => { K with base := update K.base κ b, kept := (k.i, k.grp, r, k.ds, b) :: K.kept }
    byPair m k.i k.i (.keep k.i k.grp r k.ds b)
  enter m κ k r g sum v := do
    let b ← baseOf m k g sum
    test ((k.i, k.grp, r, k.ds, b) ∈ (← get).kept ∧ (← byPair m k.i k.i (.keep k.i k.grp r k.ds b)) = v)
    modify fun K => { K with base := update K.base κ b }; up (sample (unif Dig))
  commit _ _ := do
    let out ← up (sample (unif (Dig × Cover))); modify fun K => { K with fresh := out.1 :: K.fresh }; pure out
  reveal m _ k a ct := do
    let sd ← up (sample (unif Seed)); let g ← spinsOf ct
    let pad (w : Vec 6 Fq) := a.sw - full (enc k.row.b (rot (-g k.i) w))
    if Final ct.S k.i (m.Bound ct) then
      test (∀ j, (j, ct) ∉ m.answered)
      let p ← need ((← get).plant k.kid); let pads ← padsOf k ct; let out ← up (sample (unif Out))
      let c := G.clip (sampleInBall (← up (readH core.h (take 48 out) (← get))))
      let h ← act (core.last p.1 (ct, #k.D) c)
      modify fun K => { K with dead := K.dead ∨ h = none }
      let x ← need h
      modify fun K => let w := pad (image A x - scale c p.2 - K.early ct)
        { K.write (k.token k.i) sd (a.cm, w) with
          set := update K.set (point A k.row ct g (update pads k.i w)) out, z := update K.z ct (modq x.1)
          chal := update K.chal ct c }
    else
      let w ← act (core.early (ct, #k.D))
      modify fun K => { K.write (k.token k.i) sd (a.cm, pad w) with
        pads := update K.pads ct (update (K.pads ct) k.i (pad w)), early := update K.early ct (K.early ct + w) }
    pure sd
  answer m _ k a ct _ c β := do
    test (∀ c' ∈ (← get).chal ct, c' = c)
    let v ← each G.N fun j => if j ∈ ct.S ∩ G.C then byPair m k.i j (.mask k.kid β (min k.i j) (max k.i j)) else pure 0
    let r ← turnsOf k; let K ← get
    let F := K.base a.key + ∑ j ∈ k.D \ G.C,
      rot (r j) ((K.pieces k.kid j).1 k.i + line G.C k.i • modq (K.pieces k.kid j).2.1)
    let pay := scale c (weight ct.S k.i • F) + signed (ct.S ∩ G.C) k.i v
    if Final ct.S k.i fun j => (j, ct) ∈ m.answered then pure (pay + K.debt ct + K.z ct) else
      let z ← up (sample (unif Share)); set { K with debt := update K.debt ct (K.debt ct + pay - z) }; pure z
  give m k j x := byPair m k.i j (.tag k.kid k.i j x)
  take m k j x tag := do pure ((← byPair m k.i j (.tag k.kid j k.i x)) = tag)
/-- Runs the adversary against the guarded simulator, then the verifier. -/
def simulate (𝒜 : Player G (Forgery G))
    (E : Forgery G → Prop → Bytes × Vec 6 (ZMod 16) × (Fin 256 → ℤ) → Mem G → Kept G → α) : Prog Z V α :=
  aside Own.law (play (guard (sim A core)) A .empty 𝒜 (reading (sim A core) A E))
abbrev Event (G : Setting) := Forgery G → Prop → Mem G → Prop
abbrev Read := Bytes × Vec 6 (ZMod 16) × (Fin 256 → ℤ)
/-- The run is good and the event holds. -/
def won (E : Event G) (f : Forgery G) (ok : Prop) (_ : Read) (m : Mem G) (K : Kept G) : Prop := K.Good ∧ E f ok m
/-- The same, and the forged key holds the hidden piece with the number `τ`. -/
def wonAt (E : Event G) (τ : ℕ) (f : Forgery G) (ok : Prop) (x : Read) (m : Mem G) (K : Kept G) : Prop :=
  won E f ok x m K ∧ (K.plant f.r.kid).map Prod.fst = some τ

/-! ## The cores -/
/-- An earlier binder shows a uniform vector, and its nonce is put off. -/
def putOff (i : Slot G) (K : Kept G) : Prog Q R (Vec 6 Fq × Kept G) :=
  (·, { K with off := update K.off i (K.off i + 1) }) <$> sample (unif _)
/-- Nonces come from the pool, and keys are real. -/
def pooled : Core G (Two (fun _ : Bytes => Out) (Pool.Call.Reply (I := Slot G))) where
  h y := call (Sum.inl (Sum.inl y))
  key _ K := (fun s => (image A s, { K with secret := update K.secret K.count s })) <$> sample (gauss₂ G.π1 G.π2)
  early i K := (·, K) <$> call (Sum.inl (Sum.inr (Pool.Call.early i)))
  last τ i c K := do
    let r : Pair ← call (Sum.inl (Sum.inr (Pool.Call.last i)))
    pure (some (scale₂ c (K.secret τ) + r), K)
/-- Given the piece's number, the rest of the key's vector and the piece, it gives the turned form of the vector that the last opener shows. -/
abbrev Maker := ℕ → Vec 6 Fq → Pair → PMF (Vec 6 Fq)
def ownKey (make : Maker) (rest : Vec 6 Fq) (K : Kept G) : Prog Q R (Vec 6 Fq × Kept G) := do
  let s ← sample (gauss₂ G.π1 G.π2); let t ← sample (make K.count rest s)
  pure (t, { K with secret := update K.secret K.count s })
def ownHint (τ : ℕ) (i : Slot G) (c : Fin 256 → ℤ) (K : Kept G) : Prog Q R (Option Pair × Kept G) :=
  (fun r => (some (scale₂ c (K.secret τ) + r), { K with off := update K.off i 0 })) <$> sample ((G.row i.2).wide (K.off i + 1))
/-- The simulator draws pieces and hints itself. -/
def solo (make : Maker) : Core G fun _ : Bytes => Out where
  h y := call (Sum.inl y)
  key := ownKey make
  early := putOff
  last := ownHint
def trueKey : Maker := fun _ _ s => pure (image A s)
/-- The piece with the number `τ` has the image `t`, and its hints come from the leak machine. All other keys are real. -/
def leaking (τ : ℕ) (t : Vec 6 Fq) : Core G (Two (fun _ : Bytes => Out) fun _ : Ask => Option Pair) where
  h y := call (Sum.inl (Sum.inl y))
  key rest K := if K.count = τ then pure (t, K) else ownKey (trueKey A) rest K
  early := putOff
  last n i c K := if n = τ then
      (·, { K with off := update K.off i 0 }) <$> call (Sum.inl (Sum.inr (⟨i.2, K.off i + 1, c⟩ : Ask)))
    else ownHint n i c K
/-- The key with the number `τ` is the target `t`. All other keys are real. -/
def target (t : Vec 6 Fq) (τ : ℕ) : Maker := fun i rest s => pure (if i = τ then t - rest else image A s)

/-! ## The reductions -/
def Setting.machine (G : Setting) (a1 a2 : ℝ) : Machine := ⟨G.row, G.π1, G.π2, a1, a2⟩
def toPool (E : Event G) (𝒜 : Player G (Forgery G)) : Pool.Player (Slot G) := fun A => simulate A (pooled A) 𝒜 (won E)
def toLeak (E : Event G) (𝒜 : Player G (Forgery G)) (τ : ℕ) : Hinted Prop :=
  fun A t => simulate A (leaking A τ t) 𝒜 (wonAt E τ)
/-- **To MLWE, for the nonce of the early Reveal with the number `ν`.** -/
def toNonce (E : Event G) (𝒜 : Player G (Forgery G)) (ν : ℕ) : World.rom.Distinguisher (Vec 6 Fq) :=
  Pool.toMlwe (fun i => G.row i.2) (toPool E 𝒜) ν
/-- **To MLWE, for the key with the number `τ`.** -/
def toKey (a1 a2 : ℝ) (E : Event G) (𝒜 : Player G (Forgery G)) (τ : ℕ) : World.rom.Distinguisher (Vec 6 Fq) :=
  (G.machine a1 a2).toMlwe (toLeak E 𝒜 τ)
/-- **To SelfTargetMSIS, for the key with the number `τ`.** The output is read off the forgery. -/
def toSis (𝒜 : Player G (Forgery G)) (τ : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) : World.rom.Prog World.Target :=
  simulate a.2 (solo (target a.2 t τ)) 𝒜 fun f _ x _ _ => (x.1, x.2.1, f.sig.z)
end Flurry
