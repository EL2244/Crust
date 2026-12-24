import RimeCapped.Proof.Plan
import RimeCapped.Proof.Books
import Flurry.Proof.HintValue
/-! # The chance of a player beside a host, step by step -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory Common Row
open scoped ENNReal
variable {ρ : Row} {σ Q : Type} {R : Q → Type}

/-- The chance that the player p wins beside the host h, from the table T of H and the state s. -/
def worth (h : (x : Q) → σ → PMF (R x × σ)) (p : Beside R Prop) (T : Bytes → Option Out) (s : σ) : ℝ≥0∞ :=
  law (beside h p s) T True
section
variable (h : (x : Q) → σ → PMF (R x × σ)) (T : Bytes → Option Out) (s : σ)
theorem worth_ret (a : Prop) : worth h (.ret a) T s = ind a := by
  show (PMF.pure a) True = _
  by_cases ha : a <;> simp [PMF.pure_apply, ind, ha]
theorem worth_draw {β : Type} (l : PMF β) (k : β → Beside R Prop) : worth h (.draw l k) T s = mean l fun b => worth h (k b) T s :=
  PMF.bind_apply ..
theorem worth_hash (y : Bytes) (k : Out → Beside R Prop) : worth h (.ask (.inl y) k) T s =
    mean ((T y).elim (unif Out) pure) fun o => worth h (k o) (update T y (some o)) s := by
  show law (.ask y fun o => beside h (k o) s) T True = _
  rw [law]
  cases hT : T y with
  | some o => rw [Option.elim_some, mean_pure', update_eq_self_iff.2 hT.symm]; rfl
  | none => exact PMF.bind_apply ..
theorem worth_call (x : Q) (k : R x → Beside R Prop) :
    worth h (.ask (.inr x) k) T s = mean (h x s) fun r => worth h (k r.1) T r.2 := PMF.bind_apply ..
end

abbrev Entries (ρ : Row) := ℕ → Option (Box.Entry ρ)
/-- The pool and the vectors of the slots. -/
abbrev Vectors := Centre × (ℕ → Centre)
/-- The chance on a box with a copy, from any state. -/
def onTape (early : Bool) (A : Mat) (φ V : Centre) (ω : Tape ρ) (p : Box.Player ρ Prop) (T : Bytes → Option Out) (b : Books ρ)
    (e : Entries ρ) (s : Vectors) : ℝ≥0∞ := worth (Box.answer early (copy ρ V φ ω) A) p T ⟨b, e, s⟩
theorem run_copy (early : Bool) (A : Mat) (φ V : Centre) (ω : Tape ρ) (p : Box.Player ρ Prop) (T : Bytes → Option Out) :
    law (Box.run early (copy ρ V φ ω) A p) T True = onTape early A φ V ω p T .empty (fun _ => none) (V, 0) := rfl

/-- The vector of a new slot, the centre of an armed attempt and what a response uses, in both parts. -/
def splitOf (b : Books ρ) (V ω : Centre) : Centre := ((part1 ρ).split b V.1 ω.1, (part2 ρ).split b V.2 ω.2)
def centreOf (ρ : Row) (c : Challenge) (φ W ω : Centre) : Centre :=
  ((part1 ρ).centre c φ.1 W.1 ω.1, (part2 ρ).centre c φ.2 W.2 ω.2)
def usedOf (I : Places ρ.m) (c : Challenge) (φ : Centre) (z : Pair) : Centre :=
  ((part1 ρ).used I c φ.1 z.1, (part2 ρ).used I c φ.2 z.2)
section
variable (V φ : Centre) (ω : Tape ρ) (s : Vectors)
theorem copy_centre (ℓ j : ℕ) (c : Challenge) : (copy ρ V φ ω).centre s ℓ j c = centreOf ρ c φ (s.2 ℓ) (ω.at true j) := rfl
theorem copy_opened (b : Books ρ) : (copy ρ V φ ω).opened b s =
    ((s.1 - splitOf b s.1 (ω.at false b.next), update s.2 b.next (splitOf b s.1 (ω.at false b.next))) : Vectors) := rfl
theorem copy_answered (ℓ : ℕ) (I : Places ρ.m) (c : Challenge) (z : Pair) :
    (copy ρ V φ ω).answered ℓ I c z s = ((s.1 + s.2 ℓ - usedOf I c φ z, s.2) : Vectors) := rfl
theorem copy_closed (ℓ : ℕ) : (copy ρ V φ ω).closed ℓ s = ((s.1 + s.2 ℓ, s.2) : Vectors) := rfl
end

theorem measurable_mulVec {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) : Measurable M.mulVec :=
  (Continuous.matrix_mulVec continuous_const continuous_id).measurable
theorem measurable_at (b : Bool) (i : ℕ) : Measurable fun ω : Tape ρ => ω.at b i := by
  unfold Tape.at; split_ifs; exacts [measurable_pi_apply _, measurable_const]
section
variable {Y : Type} [MeasurableSpace Y] {n : ℕ}
theorem Part.measurable_split (X : Part ρ n) (b : Books ρ) {f g : Y → Vec n ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun y => X.split b (f y) (g y) :=
  (((measurable_mulVec _).comp hf).const_smul X.p).add ((measurable_mulVec _).comp hg)
theorem Part.measurable_centre (X : Part ρ n) (c : Challenge) (φ : Vec n ℝ) {f g : Y → Vec n ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun y => X.centre c φ (f y) (g y) := by
  simp only [Part.centre, ← times_mulVec]
  exact ((((measurable_mulVec _).comp hf).const_smul (X.υ / X.p)).sub_const _).add ((measurable_mulVec _).comp hg)
variable {f g : Y → Centre}
theorem measurable_splitOf (b : Books ρ) (hf : Measurable f) (hg : Measurable g) : Measurable fun y => splitOf b (f y) (g y) :=
  ((part1 ρ).measurable_split b hf.fst hg.fst).prodMk ((part2 ρ).measurable_split b hf.snd hg.snd)
theorem measurable_centreOf (c : Challenge) (φ : Centre) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun y => centreOf ρ c φ (f y) (g y) :=
  ((part1 ρ).measurable_centre c φ.1 hf.fst hg.fst).prodMk ((part2 ρ).measurable_centre c φ.2 hf.snd hg.snd)
end
end RimeCapped
