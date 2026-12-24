import Sylvanite.Spec.Reductions
import Sylvanite.Proof.Math.Oracle.HiddenDefs
/-!
The two games of the last step of one-more unforgeability. In both, the symbols and the hashes
`h1`, `ht`, `h2` are entries of one uniform table `ω`. `realO` reads it freely; `idealO` reads
only what it reveals and bets that the rest would not have mattered.
-/
open ENNReal
namespace Sylvanite.Suite
open Params Hidden
variable (S : Suite)

/-- Entries of the table. -/
inductive J
  | sym (q : S.SymQ)
  | h1 (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input)
  | ht (kid : S.H.Kid) (tag : S.H.Tag)
  | h2 (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input) (F : S.P.F)
  deriving DecidableEq, Fintype

abbrev JM : S.J → Type
  | .sym _ => S.P.Mu
  | .h1 .. => S.H.R1
  | .ht .. => S.H.RT
  | .h2 .. => S.H.Out

instance (j : S.J) : Fintype (S.JM j) := by cases j <;> infer_instance
instance (j : S.J) : Nonempty (S.JM j) := by cases j <;> infer_instance

abbrev Ω := ∀ j, S.JM j
abbrev MG := (S.P.Slot → S.P.F) × (S.P.Slot → S.P.F)
/-- The last two arguments of the check hash. -/
abbrev Key := (Fin S.P.nMain → S.P.F) × (Fin S.P.nGrp → S.P.F)

variable {S}
/-- `χ(μ_j k_h + γ_j)` with the symbols of `ω`. -/
def symb (ω : S.Ω) (h : Fin S.P.e → S.P.F) (m : S.MG) (j : S.P.Slot) : S.P.F :=
  if m.1 j = 0 then S.P.chi (m.2 j) else S.P.chi (m.1 j) * (ω (.sym (h, m.2 j / m.1 j)) : S.P.Mu)

def keyAt (h : Fin S.P.e → S.P.F) (m : S.MG) (ω : S.Ω) : S.Key :=
  (fun i => symb ω h m (S.P.main i), S.P.fold fun j => symb ω h m (S.P.chk j))

noncomputable abbrev roH := ro (unif S.HR)

open Classical in
def checkR (ω : S.Ω) (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input) (out : S.H.Out) : Bool :=
  match S.H.toH (ω (.ht kid tag)) with
  | none => false
  | some h =>
    let x := S.H.toX (ω (.h1 kid tag input))
    decide (x ≠ 0 ∧ ω (.h2 kid tag input (ω (.sym (h, x)) : S.P.Mu)) = out)

/-- Queries that go to a lazily sampled table in both games. -/
noncomputable def lazyQ (q : S.Q) (s : S.ExtState) : PMF (S.R q × S.ExtState) :=
  (S.rom q s.logs).map fun o => (o.1, { s with logs := o.2 })

/-- The state after an accepted request. -/
def ExtState.next (s : S.ExtState) (tag : S.H.Tag) (ct : S.P.Ct) (m : S.MG) (L : S.Logs) :
    S.ExtState :=
  ⟨Function.update s.cnt tag (s.cnt tag + 1),
    fun t c => if t = tag ∧ c = ct then some m else s.seen t c, L⟩

/-- Verifies the proof; on success, the multipliers and offsets to answer from. -/
noncomputable def verifyExt (ext : S.Ext) (k : S.Pub) (tag : S.H.Tag) (h : Fin S.P.e → S.P.F)
    (req : S.Request) (s : S.ExtState) : PMF (Option S.MG × S.cl.L) :=
  ((S.cl.verify ⟨k.kid, tag, h, req.ct⟩ k.full req.π).run S.cl.ro s.logs.2.1).map fun o =>
    (if o.1 then
      let w := ext o.2 ⟨k.kid, tag, h, req.ct⟩ k.full req.π
      some ((s.seen tag req.ct).getD (w.mu, w.gamma k.full req.ct))
    else none, o.2)

noncomputable def realO (ω : S.Ω) (ext : S.Ext) (k : S.Pub) :
    ∀ q : S.OQ, S.ExtState → PMF (S.OR q × S.ExtState)
  | .hash (.inl (.h1 kid tag input)), s => PMF.pure (ω (.h1 kid tag input), s)
  | .hash (.inl (.ht kid tag)), s => PMF.pure (ω (.ht kid tag), s)
  | .hash (.inl (.h2 kid tag input F)), s => PMF.pure (ω (.h2 kid tag input F), s)
  | .hash q, s => lazyQ q s
  | .eval tag req, s =>
    match S.H.toH (ω (.ht k.kid tag)) with
    | none => PMF.pure (none, s)
    | some h => (verifyExt ext k tag h req s).bind fun
      | (none, Lc) => PMF.pure (none, { s with logs := (s.logs.1, Lc, s.logs.2.2) })
      | (some m, Lc) =>
        let κ := keyAt h m ω
        if S.P.nChk = 0 then
          PMF.pure (some ⟨κ.1, none⟩, s.next tag req.ct m (s.logs.1, Lc, s.logs.2.2))
        else (roH (.hc k.kid tag req.ct κ.1 κ.2) s.logs.1).map fun o =>
          (some ⟨κ.1, some o.1⟩, s.next tag req.ct m (o.2, Lc, s.logs.2.2))
  | .check tag input out, s => PMF.pure (checkR ω k.kid tag input out, s)

abbrev ExtState.init (L : S.Logs) : S.ExtState := ⟨fun _ => 0, fun _ _ => none, L⟩

/-- The probability of a forgery when the table is `ω`. -/
noncomputable def realWin (ω : S.Ω) (A : S.OmuAdv) (ext : S.Ext) (k : S.Pub) (L : S.Logs) : ℝ≥0∞ :=
  Pr ((A k.pk k.π).run (realO ω ext k) (.init L)) fun o =>
    S.OneMore o.2.cnt o.1 ∧ ∀ io ∈ o.1.2, checkR ω k.kid o.1.1 io.1 io.2 = true

/-- The protocol table holds only seed expansions and key ids. -/
def Fresh (L : S.Logs) : Prop := ∀ x ∈ L.1, (∃ s, x.1 = .expA s) ∨ ∃ pk π, x.1 = .kid pk π

/-- Sampling `h1`, `ht`, `h2` in advance does not change the game. -/
def EagerEq (S : Suite) : Prop :=
  ∀ (A : S.OmuAdv) (ext : S.Ext) (k : S.Pub) (L : S.Logs), Fresh L →
    Pr ((PMF.uniformOfFintype (S.SymQ → S.P.Mu)).bind fun G =>
        (S.extPlay A ext k L).eval fun q => (G q : S.P.F)) (· = true)
      = Ex (PMF.uniformOfFintype S.Ω) fun ω => realWin ω A ext k L

/-- `κ` is determined by what is revealed. -/
def Fixed (ρ : Part S.JM) (κ : S.Ω → S.Key) : Prop := ∀ ω ω', κ (fill ρ ω) = κ (fill ρ ω')

/-- A key that is not determined takes each value with probability at most `1 / l`. -/
def Dichotomy (S : Suite) : Prop :=
  ∀ (ρ : Part S.JM) h m v, ¬ Fixed ρ (keyAt h m) →
    Valid ρ (fun ω => keyAt h m ω = v) (S.P.l : ℝ≥0∞)⁻¹

/-! ### The ideal game -/

variable (S) in
structure IState where
  s : S.ExtState
  /-- The server's own check-hash entry for each ciphertext. -/
  hon : S.H.Tag → S.P.Ct → Option ((S.Ω → S.Key) × S.H.Dig)
  /-- The points revealed under each tag. -/
  rev : S.H.Tag → Finset S.P.F
  /-- Hash queries, verification queries, all queries. -/
  (a b n : ℕ)

abbrev MB (S : Suite) := Comp (BQ S.JM) BR
def reveal (A : Set S.J) : S.MB (Part S.JM) := Comp.ask (Q := BQ S.JM) (R := BR) (.reveal A)
def bet (φ : S.Ω → Prop) (w : ℝ≥0∞) : S.MB Unit := Comp.ask (Q := BQ S.JM) (R := BR) (.bet φ w)
noncomputable def read (ρ : Part S.JM) : S.Ω := fill ρ (Classical.arbitrary _)

variable (ε₁ εT : ℝ≥0∞)

/-- Reveals a tag hash, betting on a collision with one revealed before. -/
noncomputable def revT (n : ℕ) (kid : S.H.Kid) (tag : S.H.Tag) : S.MB S.H.RT := do
  let ρ ← reveal ∅
  bet (fun ω => ρ (.ht kid tag) = none ∧ ∃ t h, ρ (.ht kid t) ≠ none ∧
    S.H.toH (ω (.ht kid tag)) = some h ∧ S.H.toH (ω (.ht kid t)) = some h) (n * εT)
  let ρ ← reveal {.ht kid tag}
  pure (read ρ (.ht kid tag))

/-- Reveals an input hash, betting on a collision with one revealed before. -/
noncomputable def revX (n : ℕ) (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input) :
    S.MB S.H.R1 := do
  let ρ ← reveal ∅
  bet (fun ω => ρ (.h1 kid tag input) = none ∧ ∃ i, ρ (.h1 kid tag i) ≠ none ∧
    S.H.toX (ω (.h1 kid tag input)) = S.H.toX (ω (.h1 kid tag i))) (n * ε₁)
  let ρ ← reveal {.h1 kid tag input}
  pure (read ρ (.h1 kid tag input))

noncomputable def h2I (n : ℕ) (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input) (F : S.P.F) :
    S.MB S.H.Out := do
  let r ← revT εT n kid tag
  let x := S.H.toX (← revX ε₁ n kid tag input)
  let ρ ← reveal ∅
  bet (fun ω => ∃ h, S.H.toH r = some h ∧ ρ (.sym (h, x)) = none ∧
    ((ω (.sym (h, x)) : S.P.Mu) : S.P.F) = F) (S.P.l : ℝ≥0∞)⁻¹
  let ρ ← reveal {.h2 kid tag input F}
  pure (read ρ (.h2 kid tag input F))

open Classical in
noncomputable def checkI (n : ℕ) (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input)
    (out : S.H.Out) : S.MB Bool := do
  let some h := S.H.toH (← revT εT n kid tag) | pure false
  let x := S.H.toX (← revX ε₁ n kid tag input)
  let ρ ← reveal ∅
  match ρ (.sym (h, x)) with
  | some F => do
    let ρ ← reveal {.h2 kid tag input (F : S.P.Mu)}
    pure (decide (x ≠ 0 ∧ read ρ (.h2 kid tag input (F : S.P.Mu)) = out))
  | none => do
    bet (fun ω => ρ (.h2 kid tag input (ω (.sym (h, x)) : S.P.Mu)) = none ∧
      ω (.h2 kid tag input (ω (.sym (h, x)) : S.P.Mu)) = out) (Fintype.card S.H.Out : ℝ≥0∞)⁻¹
    pure false

open Classical in
/-- Table entries of the check hash for one ciphertext. -/
noncomputable def pend (L : Log S.HQ S.HR) (kid : S.H.Kid) (tag : S.H.Tag) (ct : S.P.Ct) : ℕ :=
  L.countP fun x => ∃ y c, x.1 = .hc kid tag ct y c

noncomputable def lazyI (q : S.Q) (t : S.IState) : S.MB (S.R q × S.IState) :=
  (fun o => (o.1, { t with s := o.2, a := t.a + 1, n := t.n + 1 })) <$> Comp.coin (lazyQ q t.s)

open Classical in
/-- The server's check hash for key `κ`, with the new table. -/
noncomputable def honHash (kid : S.H.Kid) (tag : S.H.Tag) (ct : S.P.Ct) (κ : S.Ω → S.Key)
    (ρ : Part S.JM) (L : Log S.HQ S.HR) :
    Option ((S.Ω → S.Key) × S.H.Dig) → S.MB (S.H.Dig × Log S.HQ S.HR)
  | some e => pure (e.2, L)
  | none =>
    if Fixed ρ κ then Comp.coin (roH (.hc kid tag ct (κ (read ρ)).1 (κ (read ρ)).2) L) else do
    bet (fun ω => L.get (.hc kid tag ct (κ ω).1 (κ ω).2) ≠ none)
      (pend L kid tag ct * (S.P.l : ℝ≥0∞)⁻¹)
    (·, L) <$> Comp.coin (PMF.uniformOfFintype S.H.Dig)

open Classical in
noncomputable def idealO (ext : S.Ext) (k : S.Pub) :
    ∀ q : S.OQ, S.IState → S.MB (S.OR q × S.IState)
  | .hash (.inl (.h1 kid tag input)), t =>
    (·, { t with a := t.a + 1, n := t.n + 1 }) <$> revX ε₁ t.n kid tag input
  | .hash (.inl (.ht kid tag)), t =>
    (·, { t with a := t.a + 1, n := t.n + 1 }) <$> revT εT t.n kid tag
  | .hash (.inl (.h2 kid tag input F)), t =>
    (·, { t with a := t.a + 1, n := t.n + 1 }) <$> h2I ε₁ εT t.n kid tag input F
  | .hash (.inl (.hc kid tag ct y c)), t =>
    match (if kid = k.kid then t.hon tag ct else none) with
    | none => lazyI (.inl (.hc kid tag ct y c)) t
    | some e => do
      let ρ ← reveal ∅
      if Fixed ρ e.1 ∧ e.1 (read ρ) = (y, c) then
        pure (e.2, { t with a := t.a + 1, n := t.n + 1 })
      else do
        bet (fun ω => ¬ Fixed ρ e.1 ∧ e.1 ω = (y, c)) (S.P.l : ℝ≥0∞)⁻¹
        lazyI (.inl (.hc kid tag ct y c)) t
  | .hash q, t => lazyI q t
  | .eval tag req, t => do
    let some h := S.H.toH (← revT εT t.n k.kid tag) | pure (none, { t with n := t.n + 1 })
    let (om, Lc) ← Comp.coin (verifyExt ext k tag h req t.s)
    let some m := om | pure (none,
      { t with s := { t.s with logs := (t.s.logs.1, Lc, t.s.logs.2.2) }, n := t.n + 1 })
    let pts := Finset.univ.image fun i => m.2 (S.P.main i) / m.1 (S.P.main i)
    let ρ ← reveal {j | ∃ a ∈ pts, j = .sym (h, a)}
    let y := (keyAt h m (read ρ)).1
    let rev := Function.update t.rev tag (t.rev tag ∪ pts)
    if S.P.nChk = 0 then
      pure (some ⟨y, none⟩, { t with
        s := t.s.next tag req.ct m (t.s.logs.1, Lc, t.s.logs.2.2), rev := rev, n := t.n + 1 })
    else do
      let o ← honHash k.kid tag req.ct (keyAt h m) ρ t.s.logs.1 (t.hon tag req.ct)
      pure (some ⟨y, some o.1⟩, { t with
        s := t.s.next tag req.ct m (o.2, Lc, t.s.logs.2.2), rev := rev, n := t.n + 1
        hon := fun t' c => if t' = tag ∧ c = req.ct then some (keyAt h m, o.1) else t.hon t' c })
  | .check tag input out, t =>
    (·, { t with b := t.b + 1, n := t.n + 1 }) <$> checkI ε₁ εT t.n k.kid tag input out

abbrev IState.init (L : S.Logs) : S.IState := ⟨.init L, fun _ _ => none, fun _ => ∅, 0, 0, 0⟩

open Classical in
/-- The adversary's run, then one verification query per claimed output if the claim meets `OneMore`. -/
noncomputable def idealPlay (A : S.OmuAdv) (ext : S.Ext) (k : S.Pub) (L : S.Logs) :
    S.MB (Bool × S.IState) := do
  let (fg, t) ← (A k.pk k.π).sim (idealO ε₁ εT ext k) (.init L)
  if S.OneMore t.s.cnt fg then
    (allC (fg.2.map fun io => Comp.ask (Q := S.OQ) (R := S.OR) (.check fg.1 io.1 io.2))).sim
      (idealO ε₁ εT ext k) t
  else pure (false, t)

/-- The bound of the last step. -/
noncomputable def idealBound (S : Suite) (ε₁ εT : ℝ≥0∞) (qH qE qV : ℕ) : ℝ≥0∞ :=
  qH * (S.P.l : ℝ≥0∞)⁻¹ + (qV + (qE * S.P.nMain + 1) : ℕ) * (Fintype.card S.H.Out : ℝ≥0∞)⁻¹
    + ((qH + qE + qV + (qE * S.P.nMain + 1) : ℕ) : ℝ≥0∞) ^ 2 * (ε₁ + εT)

/-- The bets of the ideal game weigh at most `idealBound`. -/
def WeightLe (S : Suite) (ε₁ εT : ℝ≥0∞) : Prop :=
  ∀ (A : S.OmuAdv) ext k L qH qE qV, A.Bounded qH qE qV → Fresh L → ∀ ω,
    ∀ o ∈ ((idealPlay ε₁ εT A ext k L).run (hb ω) ⟨fun _ => none, False, 0⟩).support,
      o.2.wt ≤ idealBound S ε₁ εT qH qE qV

end Sylvanite.Suite
