import RimeCapped.Levers.Proof.Copy.Worth
import RimeCapped.Proof.Copy.Measures
/-! # The chance on a box with a copy is measurable -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory Common Levers.Row
open scoped ENNReal
variable {ρ : Row}

section
variable {X : Type} [MeasurableSpace X] {h : X → Centre} (hh : Measurable h)
include hh
theorem varies_coarse (e : ℝ) (N : Place → ℝ) (A : Mat) (t : Vec 6 Fq) : Varies fun x => ρ.coarse e N A t (h x) :=
  (Varies.each fun i => .gauss _ ((measurable_pi_apply i).comp hh.fst)).bind fun _ =>
    (Varies.each fun p => .roundTo _ _ _ _ ((measurable_pi_apply p).comp hh.snd)).bind fun _ => .const _
theorem varies_finer (e : ℝ) (A : Mat) (t : Vec 6 Fq) (y : Pair) (I : ρ.Places) : Varies fun x => finer e A t (h x) y I := by
  refine (Varies.each fun p => .ite (.map (.roundTo _ _ _ _ ?_) _) (.const _) _).map _
  have := (measurable_pi_apply p).comp hh.snd
  exact this.add (((measurable_const.sub this).mul_const _).div_const _)
theorem varies_onCoset (e : ℝ) (A : Mat) (I : ρ.Places) (w : Vec 6 Fq) : Varies fun x => onCoset e A (h x) I w := by
  unfold Row.onCoset
  exact .given (.indep₂ (fun i => .gauss _ ((measurable_pi_apply i).comp hh.fst))
    fun p => .gauss _ ((measurable_pi_apply p).comp hh.snd)) _
end
section
variable {X : Type} [MeasurableSpace X] {h : X → Challenge → Centre} (hh : ∀ c, Measurable fun x => h x c)
  (o : Option (Challenge × Vec 6 Fq)) (e : ℝ) (N : Place → ℝ) (A : Mat)
include hh
theorem varies_draw (m : ℕ) (p : PMF (Option (ρ.Index × Pair))) : Varies fun x => o.elim p fun y =>
    Option.map (fun z : Pair => (index (image A z - y.2), z)) <$> tries (ρ.coarse e N A y.2 (h x y.1)) m :=
  varies_elim o p fun y => ((varies_coarse (hh y.1) e N A y.2).tries m).map _
theorem varies_refine (z : Pair) (I : ρ.Places) (p : PMF (Option (Vec 6 ℤ))) :
    Varies fun x => o.elim p fun y => finer e A y.2 (h x y.1) z I :=
  varies_elim o p fun y => varies_finer (hh y.1) e A y.2 z I
end

/-- The copy, the tape and the vectors. -/
abbrev Reals (ρ : Row) := (Centre × Tape ρ) × Vectors
theorem copy_e (V φ : Centre) (ω : Tape ρ) : (copy ρ V φ ω).e = ρ.η := rfl
theorem copy_N (V φ : Centre) (ω : Tape ρ) : (copy ρ V φ ω).N = ρ.Ns' := rfl
theorem measurable_pool : Measurable fun v : Reals ρ => v.2.1 := measurable_snd.fst
theorem measurable_slots : Measurable fun v : Reals ρ => v.2.2 := measurable_snd.snd
theorem measurable_slot (ℓ : ℕ) : Measurable fun v : Reals ρ => v.2.2 ℓ := (measurable_pi_apply ℓ).comp measurable_slots
theorem measurable_cell (b : Bool) (i : ℕ) : Measurable fun v : Reals ρ => v.1.2.at b i := (measurable_at b i).comp measurable_fst.snd
theorem measurable_opened (b : Books ρ) : Measurable fun v : Reals ρ => ((v.2.1 - splitOf b v.2.1 (v.1.2.at false b.next),
    update v.2.2 b.next (splitOf b v.2.1 (v.1.2.at false b.next))) : Vectors) :=
  have w := measurable_splitOf b measurable_pool (measurable_cell false b.next)
  (measurable_pool.sub w).prodMk (measurable_update'.comp (measurable_slots.prodMk w))
theorem measurable_closed (ℓ : ℕ) : Measurable fun v : Reals ρ => ((v.2.1 + v.2.2 ℓ, v.2.2) : Vectors) :=
  (measurable_pool.add (measurable_slot ℓ)).prodMk measurable_slots
theorem measurable_answered (ℓ : ℕ) (u : Centre) : Measurable fun v : Reals ρ => ((v.2.1 + v.2.2 ℓ - u, v.2.2) : Vectors) :=
  ((measurable_pool.add (measurable_slot ℓ)).sub_const u).prodMk measurable_slots

theorem measurable_onTape (early : Bool) (A : Mat) (φ : Centre) (p : Box.Player ρ Prop) (T : Bytes → Option Out) (b : Books ρ)
    (e : Entries ρ) : Measurable fun v : (Centre × Tape ρ) × Vectors => onTape early A φ v.1.1 v.1.2 p T b e v.2 := by
  have cen (ℓ j : ℕ) (c : Challenge) : Measurable fun v : Reals ρ => centreOf ρ c φ (v.2.2 ℓ) (v.1.2.at true j) :=
    measurable_centreOf c φ (measurable_slot ℓ) (measurable_cell true j)
  induction p generalizing T b e with
  | ret a => simp only [onTape, worth_ret]; exact measurable_const
  | draw l k ih => simp only [onTape, worth_draw]; exact Flurry.Bridged.measurable_mean _ fun a => ih a T b e
  | ask x k ih =>
    rcases x with y | c
    · simp only [onTape, worth_hash]; exact Flurry.Bridged.measurable_mean _ fun a => ih a _ b e
    have step (r : c.Reply) (b' : Books ρ) (e' : Entries ρ) {u : Reals ρ → Vectors} (hu : Measurable u) :
        Measurable fun v : Reals ρ => worth (Box.answer early (copy ρ v.1.1 φ v.1.2) A) (k r) T ⟨b', e', u v⟩ :=
      (ih r T b' e').comp (measurable_fst.prodMk hu)
    simp only [onTape, worth_call]
    cases c with
    | books => simp only [Box.answer, mean_pure']; exact ih _ T b e
    | slot =>
      simp only [Box.answer, mean_pure']
      split_ifs
      exacts [step _ _ _ (measurable_opened b), ih _ T b e]
    | close ℓ =>
      simp only [Box.answer, mean_pure']
      split_ifs
      exacts [step _ _ _ (measurable_closed ℓ), ih _ T b e]
    | draw ℓ arm =>
      simp only [Box.answer, copy_e, copy_N, copy_centre]
      split_ifs
      · simp only [mean_map']
        exact (varies_draw (cen ℓ b.att) _ ρ.η ρ.Ns' A 4096 _).mean fun r => ih _ T _ _
      · simp only [mean_pure']; exact ih _ T b e
    | refine j I =>
      simp only [Box.answer, copy_e, copy_centre]
      split
      · simp only [mean_map']
        exact (varies_refine (cen _ j) _ ρ.η A _ I _).mean fun r => ih _ T _ _
      · simp only [mean_pure']; exact ih _ T b e
    | release j =>
      simp only [Box.answer, copy_e, copy_centre]
      split
      · split_ifs
        · simp only [mean_map', mean_pure']
          exact step _ _ _ (measurable_answered _ _)
        · simp only [mean_map']
          exact (varies_onCoset (cen _ j _) ρ.η A _ _).mean fun z => step _ _ _ (measurable_answered _ _)
        · simp only [mean_pure']; exact ih _ T b e
      · simp only [mean_pure']; exact ih _ T b e
theorem measures : Measures := fun ρ _ _ early A φ p T =>
  (measurable_onTape early A φ p T .empty fun _ => none).comp
    (f := fun v : Centre × Tape ρ => (v, ((v.1, 0) : Vectors))) (measurable_id.prodMk (measurable_fst.prodMk measurable_const))
end RimeCapped.Levers
