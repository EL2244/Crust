import Moulin.Proof.Lines.Rows.Games
/-! # The chain of games on lines, with a row for each block and a pick that may refuse

The types and the steps on keys are those of the chain for one row. The calls for a coin and for an opening are new. The number in an
opening pairs the number of the block with the code of a file. -/
open Common Moulin.Proof.Lines Moulin.Proof.Lines.Chain Moulin.Proof.Lines.Box
set_option linter.unusedSectionVars false
noncomputable section
namespace BlockSigner.Chain
open Classical Finset Function Shared.Games MeasureTheory
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (RealPair gaussAt onCoset coin chance)

/-- The place of each block among those of the rejection game, the row at each place, and the pick for each file: the ranked offsets,
their high bits and the refusal. -/
class Steer where
  place : ℕ → ℕ
  rowAt : ℕ → Row
  offset : ℕ → Mat → Digits → Fin 16 → Fin 8192
  high : ℕ → Mat → Digits → Fin 16 → Vec 6 (ZMod 16)
  Refuses : ℕ → Mat → Digits → Prop
variable [Kit] [Steer] (C : Caps)
def number : Use → ℕ | .draw no | .block no _ | .test no .. | .release no _ => no | .commit n .. => n.unpair.1
def rowOf (no : ℕ) : Row := Steer.rowAt (Steer.place no)
def points (f : ℕ) (A : Mat) (mu : Bytes) (wt : Digits) (j : Fin 16) : Bytes := mu ++ w1Encode (Steer.high f A wt j)
def chosen (f : ℕ) (A : Mat) (wt : Digits) (ct : Fin 16 → Bytes) (c : Fin 16 → Chal) : Option Pick :=
  if Steer.Refuses f A wt then none else (first c).map fun j => ⟨Steer.offset f A wt j, ct j, c j⟩
def steer {M : Type → Type 1} [Monad M] (f : ℕ) (hash : Bytes → M Out) (A : Mat) (mu : Bytes) (wt : Digits) : M (Option Pick) :=
  if Steer.Refuses f A wt then pure none else do
    let ct ← each 16 fun j => take 48 <$> hash (points f A mu wt j); let c ← each 16 fun j => sampleInBall <$> hash (ct j)
    pure ((first c).map fun j => ⟨Steer.offset f A wt j, ct j, c j⟩)
def written (set : Cover) (f : ℕ) (A : Mat) (mu : Bytes) (wt : Digits) (o : Fin 16 → Out) : Cover :=
  if Steer.Refuses f A wt then set else set.put (points f A mu wt) o
def Draws (t : Attempts) (no : ℕ) : Prop := t.drawn.lookup no = none ∧ Steer.place no < C.blocks

def use {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (r : Row) (s : Pair) (pk : PK) :
    (u : Use) → Attempts → Prog Q R (Option (u.Value × Attempts))
  | .draw no, t => if Draws C t no then
      (fun p => some (p, { t with drawn := t.drawn ++ [(no, p)] })) <$> sample (unif Kit.Pub)
    else pure none
  | .commit n i m aw sh, t => match t.get n.unpair.1 i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then do
        let w := Common.image pk.A τ.y; let mu ← digest hash pk m; let p ← steer n.unpair.2 hash pk.A mu (digits w aw sh)
        pure (some (w, { t.put n.unpair.1 i { τ with stage := .opened mu w p } with mus := mu :: t.mus }))
      else pure none
    | _ => pure none
  | u, t => Box.use C hash r s pk u t
def simulate (r : Row) (pk : PK) (T : Vec 6 Fq) : (u : Use) → Attempts × Cover → Common.P (Option (u.Value × Attempts × Cover))
  | .draw no, (t, set) => if Draws C t no then
      (fun p => some (p, { t with drawn := t.drawn ++ [(no, p)] }, set)) <$> sample (unif Kit.Pub)
    else pure none
  | .commit n i m aw sh, (t, set) => match t.get n.unpair.1 i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then do
        let mu ← digest (read set) pk m; let o ← sample (unif (Fin 16 → Out))
        let c ← each 16 fun j => sampleInBall <$> read set (take 48 (o j))
        let Z ← sample (gaussAt (width r.d1) (width r.d2) (centre r τ))
        let w ← (first c).elim (sample (unif _)) fun j => pure (Common.image pk.A Z - scale (c j) T)
        let wt := digits w aw sh; let p := chosen n.unpair.2 pk.A wt (fun j => take 48 (o j)) c
        pure (some (w, { t.put n.unpair.1 i { τ with y := Z, stage := .opened mu w p } with mus := mu :: t.mus },
          written set n.unpair.2 pk.A mu wt o))
      else pure none
    | _ => pure none
  | u, x => Moulin.Proof.Lines.Chain.simulate C r pk T u x
def late (m : Mode) (s : Pair) (r : Row) (pk : PK) (T : Vec 6 Fq) :
    (u : Use) → Attempts × Cover → Common.P (Option (u.Value × Attempts × Cover))
  | .draw no, x => simulate C r pk T (.draw no) x
  | .commit n i msg aw sh, (t, set) => match t.get n.unpair.1 i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then do
        let mu ← digest (read set) pk msg; let w ← sample (unif (Vec 6 Fq)); let wt := digits w aw sh
        let o ← sample (unif (Fin 16 → Out)); let set := if m = .set then written set n.unpair.2 pk.A mu wt o else set
        let p ← steer n.unpair.2 (read set) pk.A mu wt
        pure (some (w, { t.put n.unpair.1 i { τ with stage := .opened mu w p } with mus := mu :: t.mus }, set))
      else pure none
    | _ => pure none
  | u, x => Moulin.Proof.Lines.Chain.late C m s r pk T u x
def code (m : Mode) (s : Pair) (r : Row) (pk : PK) (T : Vec 6 Fq) (u : Use) (x : Attempts × Cover) :
    Common.P (Option (u.Value × Attempts × Cover)) := match m with
  | .real => Option.map (fun y => (y.1, y.2, x.2)) <$> use C (read x.2) r s pk u x.1
  | .first => simulate C r pk T u x
  | m => late C m s r pk T u x

def step : (x : Step) → KeyState → X (Option (x.Value × KeyState))
  | .use u, k => match k.live with
    | some (pk, _) => Option.map (fun r => (r.1, { k with tries := r.2 })) <$>
        use C (fun y => call (Ora.h y)) (rowOf (number u)) k.s pk u k.tries
    | none => pure none
  | x, k => Box.step C x k
def signs : Game Unit Call.Reply Output := .on Ora.law (pure ((), [])) (answer C (step C)) verdict
def ideal (m : Form) : (x : Step) → KeyState → X (Option (x.Value × KeyState))
  | .use u, k => step C (.use u) k
  | x, k => Moulin.Proof.Lines.Chain.ideal C m x k
def single (m : Form) : Game Unit Call.Reply Output :=
  .on Ora.law (pure ((), [])) (answer (one C) (ideal C m)) fun o l => verdict o (passing l)
def reply (code : Row → PK → Vec 6 Fq → (u : Use) → Attempts × Cover → Common.P (Option (u.Value × Attempts × Cover))) :
    (x : Ask) → State → Common.P (x.Reply × State)
  | .f y, s => (·, s) <$> Chain.read s.set y
  | .opens cls rho, s => pure (if s.named = none then (some s.T, { s with named := some (cls, rho) }) else (none, s))
  | .use u, s => match s.named with
    | some (_, rho) => (fun | some x => (some x.1, { s with tries := x.2.1, set := x.2.2 }) | none => (none, s)) <$>
        code (rowOf (number u)) (s.pk rho) s.T u (s.tries, s.set)
    | none => pure (none, s)

/-! ## Premises -/
/-- The lattice of the matrix is smooth from the floors on, and points that are not refused differ. -/
def Good (A : Mat) : Prop := Smoothing.Good ((floors .c32).1 ^ 2) ((floors .c32).2 ^ 2) A ∧
  ∀ f wt, ¬ Steer.Refuses f A wt → Injective (Steer.high f A wt)
def Matrices : Prop := chance (unif Mat) (fun A => ¬ Good A) ≤ ENNReal.ofReal eMatrix
def ePoint : ℝ := 1 / 2 ^ 4465
def Cells : Prop := ∀ f A mu aw sh y,
  chance (unif (Vec 6 Fq)) (fun w => ∃ j, points f A mu (digits w aw sh) j = y) ≤ .ofReal ePoint
def Placed : Prop := ∀ a b, Steer.place a < C.blocks → Steer.place a = Steer.place b → a = b
/-- The lifts are exact and the dithers leave the floors. -/
def Fitted (r : Row) : Prop := (q * r.lift1 * (2 * r.sc1) + 1 = Moulin.P ∧ q * r.lift2 * (2 * r.sc2) + 1 = Moulin.P) ∧
  (0 < (floors .c32).1 ∧ (floors .c32).1 ^ 2 + gain r.lift1 ^ 2 ≤ width r.d1 ^ 2 ∧
    1 ≤ r.d1.1 ∧ r.d1.2 ≤ Moulin.Sampler.w (r.d1.1 + 1) ∧ (Moulin.Sampler.weights r.d1.1 r.d1.2).length ≤ 21) ∧
  (0 < (floors .c32).2 ∧ (floors .c32).2 ^ 2 + gain r.lift2 ^ 2 ≤ width r.d2 ^ 2 ∧
    1 ≤ r.d2.1 ∧ r.d2.2 ≤ Moulin.Sampler.w (r.d2.1 + 1) ∧ (Moulin.Sampler.weights r.d2.1 r.d2.2).length ≤ 21)
def Fits : Prop := ∀ b, Fitted (Steer.rowAt b)
def Tested (L : Constants) : Prop := ∀ b < C.blocks, ∀ s, InRange s → Passes Class.c32.row s → ∃ B, 0 < B ∧ B ≤ L.B0 ∧
  MoulinTracked.Rejection.Fair Kit.src (test (Steer.rowAt b) s) B ∧ MoulinTracked.Rejection.Flat (test (Steer.rowAt b) s) L.D

/-! ## The steps -/
def core (m : Mode) (good : Bool) : Game Mat Ask.Reply Claim := .on (fun _ : Bytes => unif Out)
  (do let A ← sample (unif Mat); let s ← sample keyLaw; pure (A, s, State.start A (Common.image A s)))
  (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> reply (code C m σ.1) x σ.2)
  fun o σ => (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (good → Good σ.2.A))) <$> ending o σ.2
def plain (k : Mat → PMF (Vec 6 Fq)) : Game Mat Ask.Reply Claim := .on (fun _ : Bytes => unif Out)
  (do let A ← sample (unif Mat); let t ← sample (k A); pure (A, State.start A t)) (reply (simulate C)) ending
def Tests : Prop := ∀ C B, (signs (one C)).chance B ≤ (single C .tested).chance B
def Moves : Prop := ∀ C B (a : ℝ), 1 < a → a ≤ 2 ^ 16 → (single C .tested).chance B ≤
  eTable + psibar a ^ ((1 + C.resharings) / a) * (single C .moved).chance B ^ (1 - 1 / a)
def Plants : Prop := ∀ C B, (single C .moved).chance B ≤ (core C .real false).chance ((toCore C).run B)
def Guards : Prop := Matrices → ∀ C B, (core C .real false).chance B ≤ (core C .real true).chance B + eMatrix
def Dithers : Prop := Fits → ∀ C B, (core C .real true).chance B ≤ dithered ^ (Kit.m * C.blocks) * (core C .split true).chance B
def Tilts : Prop := Fits → ∀ C (L : Constants) (B : Chain.Inner), Rejects L → Placed C → Tested C L →
  let N : ℕ := L.charged C.blocks C.opens
  (core C .split true).chance B ≤
    (L.s0 ^ N * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) * (core C .sim true).chance B ^ (((L.a : ℝ) - 1) / L.a) + N * L.eps
def Sets : Prop := Cells → ∀ C B (v : Gains), v.Bounds Ask.isOra B → let n := 34 * C.opens + 6
  Near ((core C .sim true).chance B) ((core C .set true).chance B) (v.freshX 1 n C.opens ePoint) (v.freshE 1 n C.opens ePoint)
def Swaps : Prop := Fits → ∀ C B, (core C .set true).chance B ≤ swapped ^ C.opens * (core C .first true).chance B
/-- The gains on fresh points are small. -/
def Small (v : Gains) (n m : ℕ) : Prop :=
  0 ≤ v.freshE 1 n m ePoint ∧ v.freshE 1 n m ePoint ≤ 1 / 2 ^ 4100 ∧ 0 ≤ v.freshX 1 n m ePoint ∧ v.freshX 1 n m ePoint ≤ √(1 / 2 ^ 4100)
/-- The whole chain, in figures. -/
def Whole : Prop := ∀ (C : Caps) (L : Constants), Rejects L → Placed C → Tested C L → Fits → Matrices → Cells → ∀ a : ℝ, 1 < a → a ≤ 2 ^ 16 →
  Kit.m * C.blocks ≤ 2 ^ 69 → C.opens ≤ 2 ^ 60 → ∀ (B : Box.Caller) (v : Gains) (M : ℕ), v.Bounds Call.isOra B → Sends Call.isOra B M →
  Small v (34 * C.opens + 6) C.opens → ∀ Y t e : ℝ, (plain C fun A => keyLaw.map (Common.image A)).chance ((toCore C).run B) ≤ Y →
  (L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) ≤ t → L.charged C.blocks C.opens * L.eps ≤ e →
  (signs (one C)).chance B ≤ 1 / 2 ^ 1000 + Real.exp ((1 + C.resharings) * a * (98 / 10 ^ 14)) *
    (1 / 2 ^ 198 + 1.00001 * (t * (1.00001 * (Y + 1 / 2 ^ 4050)) ^ (((L.a : ℝ) - 1) / L.a) + e)) ^ (1 - 1 / a)
end BlockSigner.Chain
