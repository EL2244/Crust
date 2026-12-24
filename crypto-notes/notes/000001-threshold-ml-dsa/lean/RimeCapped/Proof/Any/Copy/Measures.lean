import RimeCapped.Proof.Any.Copy.Worth
import RimeCapped.Proof.Copy.Measures
/-! # Any T of N: the chance on a box with a copy is measurable -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory Common Row
open Flurry.Bridged (measurable_mean)
open scoped ENNReal

namespace Varies
variable {X : Type} [MeasurableSpace X] {ρ : Row}
theorem chain (h : ℕ) (e : ℝ) : ∀ (n : ℕ) (g : Fin n → Fq) {u : X → ℝ}, Measurable u → Varies fun x => ρ.chain h e n g (u x)
  | 0, _, _, _ => const _
  | n + 1, g, u, hu => by
    simp only [Row.chain]
    exact (roundTo _ _ _ _ ((hu.neg.mul_const _).div_const _)).bind fun
      | none => const _
      | some r => (chain h e n _ (hu.add_const _)).map _
theorem joint (h : ℕ) (e : ℝ) {u : X → Centre} (hu : Measurable u) (k : Fin h → ρ.Index) (z : Pair) (I : Places ρ.m) :
    Varies fun x => Row.joint h e (u x) k z I :=
  (each fun p => ite (chain h e h _ (((measurable_pi_apply p).comp hu.snd).const_sub _)) (const _) _).bind fun _ => const _
end Varies

theorem measurable_elim {X γ : Type} [MeasurableSpace X] {β : X → Type} (o : Option γ) {p : ∀ x, PMF (β x)} {f : ∀ x, γ → PMF (β x)}
    {F : ∀ x, β x → ℝ≥0∞} (hp : Measurable fun x => mean (p x) (F x)) (hf : ∀ c, Measurable fun x => mean (f x c) (F x)) :
    Measurable fun x => mean (o.elim (p x) (f x)) (F x) := by
  cases o; exacts [hp, hf _]

namespace Any
variable {G : Sharing}
/-- The copy, the tape and the vectors. -/
abbrev Reals (G : Sharing) := (Centre × Tape G) × Vectors G
theorem measurable_slot (m : Name G) : Measurable fun v : Reals G => v.2.2 m := (measurable_pi_apply m).comp measurable_snd.snd
theorem measurable_read (b : Bool) (n : Name G) : Measurable fun v : Reals G => v.1.2.cell b n :=
  (measurable_cell b n).comp measurable_fst.snd
theorem measurable_opened (g : Ledger G) (m : Name G) : Measurable fun v : Reals G => ((v.2.1 - cutOf g v.2.1 (v.1.2.cell false m),
    update v.2.2 m (cutOf g v.2.1 (v.1.2.cell false m))) : Vectors G) :=
  have w := measurable_cutOf g measurable_snd.fst (measurable_read false m)
  (measurable_snd.fst.sub w).prodMk (measurable_update'.comp (measurable_snd.snd.prodMk w))
theorem measurable_closed (m : Name G) : Measurable fun v : Reals G => ((v.2.1 + v.2.2 m, v.2.2) : Vectors G) :=
  (measurable_snd.fst.add (measurable_slot m)).prodMk measurable_snd.snd
theorem measurable_answered (m : Name G) (u : Centre) : Measurable fun v : Reals G => ((v.2.1 + v.2.2 m - u, v.2.2) : Vectors G) :=
  ((measurable_snd.fst.add (measurable_slot m)).sub_const u).prodMk measurable_snd.snd

theorem measurable_onTape (early : Bool) (A : Mat) (φ : Centre) (p : Box.Player G Prop) (T : Bytes → Option Out) (d : Desk G)
    (g : Ledger G) : Measurable fun v : Reals G => onTape early A φ v.1.1 v.1.2 p T d g v.2 := by
  have cen (m n : Name G) (c : Challenge) (u : Centre) : Measurable fun v : Reals G => centreOf G.ρ c φ (v.2.2 m) (v.1.2.cell true n) + u :=
    (measurable_centreOf c φ (measurable_slot m) (measurable_read true n)).add_const u
  induction p generalizing T d g with
  | ret a => simp only [onTape, worth_ret]; exact measurable_const
  | draw l k ih => simp only [onTape, worth_draw]; exact measurable_mean _ fun a => ih a T d g
  | ask x k ih =>
    rcases x with y | c
    · simp only [onTape, worth_hash]; exact measurable_mean _ fun a => ih a _ d g
    have step (r : c.Reply) (b' e' a') (g' : Ledger G) {u : Reals G → Vectors G} (hu : Measurable u) : Measurable fun v : Reals G =>
        worth (Box.answer early (copy G v.1.1 φ v.1.2) A) (k r) T ⟨b', e', a', pack v.1.1 φ v.1.2 (u v) g'⟩ :=
      (ih r T ⟨b', e', a'⟩ g').comp (measurable_fst.prodMk hu)
    have same (r : c.Reply) (b' e' a') : Measurable fun v : Reals G =>
        worth (Box.answer early (copy G v.1.1 φ v.1.2) A) (k r) T ⟨b', e', a', pack v.1.1 φ v.1.2 v.2 g⟩ := ih r T ⟨b', e', a'⟩ g
    simp only [onTape, worth_call]
    cases c with
    | books i => simp only [Box.answer, mean_pure']; exact same _ _ _ _
    | slot i =>
      simp only [Box.answer, mean_pure', copy_opened]
      split_ifs
      exacts [step _ _ _ _ _ (measurable_opened g _), same _ _ _ _]
    | close i ℓ =>
      simp only [Box.answer, mean_pure', copy_closed]
      split_ifs
      exacts [step _ _ _ _ _ (measurable_closed _), same _ _ _ _]
    | draw i ℓ arm =>
      simp only [Box.answer, copy_e, copy_N, Box.State.index, Box.State.centre, copy_centre]
      split_ifs
      · simp only [mean_map']
        refine Varies.mean (varies_elim _ _ fun x => ?_) fun r => same _ _ _ _
        exact ((Varies.coarse (cen _ _ _ _) _ _ A _).tries _).map _
      · simp only [mean_pure']; exact same _ _ _ _
    | refine n I =>
      simp only [Box.answer, copy_e, Box.State.index, Box.State.centre, copy_centre]
      refine measurable_elim _ (by simp only [mean_pure']; exact same _ _ _ _) fun u => ?_
      simp only [mean_bind', mean_pure']
      refine measurable_elim _ ?_ fun x => ?_
      · simp only [mean_pure']
        exact measurable_mean _ fun r => same _ _ _ _
      · simp only [mean_map']
        exact (Varies.joint _ _ (cen _ _ _ _) _ _ _).mean fun o => measurable_mean _ fun r => same _ _ _ _
    | respond n c =>
      simp only [answer_respond, copy_e, copy_centre, copy_closed, copy_answered]
      refine measurable_elim _ (by simp only [mean_pure']; exact same _ _ _ _) fun u => ?_
      refine measurable_elim _ (by simp only [mean_pure']; exact same _ _ _ _) fun x => ?_
      simp only [mean_bind', mean_pure']
      refine measurable_elim _ ?_ fun y => ?_
      · simp only [mean_pure', Option.elim_none]
        exact step _ _ _ _ _ (measurable_closed _)
      · simp only [mean_map', Option.elim_some]
        exact (Varies.ite (.const _) (.onCoset (cen _ _ _ _) _ A _ _) _).mean fun z => step _ _ _ _ _ (measurable_answered _ _)
theorem measures : Measures := fun G _ _ _ early A φ p T =>
  (measurable_onTape early A φ p T .empty (0, [])).comp
    (f := fun v : Centre × Tape G => (v, ((v.1, 0) : Vectors G))) (measurable_id.prodMk (measurable_fst.prodMk measurable_const))
end Any
end RimeCapped
