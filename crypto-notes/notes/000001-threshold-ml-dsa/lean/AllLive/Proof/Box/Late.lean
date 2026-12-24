import AllLive.Proof.Box.LateSteps
/-! # A nonce is read in three steps: its image, its accept bit, and its part of a released sum -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function Late
open scoped ENNReal
open Rime.Core.Late (prodL from_at length_of val_two lazy_mono)
variable {r : Row} {C S : Finset r.Party}

/-- The end of both games, for a test on `μ`. -/
def Late.close (G : Bytes → Out) (m : Held.State r) (o : Bytes × Sig) (E : Bytes → Prop) : ℝ≥0∞ :=
  fixed G (do
    let ok ← accepts (Inner.look (base (some (tab m))) m.set) 55 m.k.pk o.1 o.2
    let mu ← digest (Inner.look (base (some (tab m))) m.set) m.k.pk o.1
    pure (decide (¬ m.k.lost ∧ ok ∧ E mu)) : P Bool) true
theorem Late.last_le (G : Bytes → Out) (o : Bytes × Sig) (m : Held.State r) (hm : Inv C m) :
    mean (lefts C m) (fun s => fixed G (Held.ending o s) true) ≤
    mean (rights C S m) fun t => fixed G (Inner.ending (base (some t.1.1)) o t.2) true := by
  let E (mu : Bytes) : Prop := ∀ c ∈ m.contents, c.picks.isSome → List.ofFn c.mu ≠ mu
  have both {κ : Type} {K : Held.Content r → PMF κ} {v} (hv : v ∈ (prodL (m.contents.map K)).support) (P : κ → Prop)
      (Q : Held.Content r → Prop) (h : ∀ c, ∀ b ∈ (K c).support, P b ↔ Q c) : (∀ b ∈ v, P b) ↔ ∀ c ∈ m.contents, Q c := by
    have := Rime.Core.Late.prodL_support hv
    clear hv
    generalize m.contents = l at this
    induction l generalizing v with
    | nil => cases this; simp
    | cons a l ih => cases this with | cons h1 h2 => simp only [List.forall_mem_cons, ih h2, h a _ h1]
  simp only [lefts, rights, mean_map]
  refine (mean_congr _ fun v hv => ?_).trans_le (((mean_const _ (close G m o E)).trans (mean_const _ _).symm).trans
    (mean_congr _ fun v hv => ?_)).le
  · have (mu : Bytes) := both hv (fun b => b.picks.isSome → List.ofFn b.mu ≠ mu) (fun c => c.picks.isSome → List.ofFn c.mu ≠ mu)
      fun c b hb => by obtain ⟨Y, -, rfl⟩ := mem_left hb; rfl
    simp only [Held.ending, close, fill, g_some hm, this, E]; convert rfl
  · have (mu : Bytes) := both hv (fun b => b.plan.isSome → List.ofFn b.mu ≠ mu) (fun c => c.picks.isSome → List.ofFn c.mu ≠ mu)
      fun c b hb => by obtain ⟨pl, rfl, e, -⟩ := mem_right hb; simp only [e]; rfl
    simp only [Inner.ending, close, rightOf, this, E, Inner.State.pk, Start.pk]; convert rfl
theorem stages : Stages := by
  intro r C S qs B ok _ _ _ σ
  have hV : 0 < r.V := (Nat.zero_le _).trans_lt ok.width.1
  refine (chance_on ..).trans_le (le_of_le_of_eq (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) (chance_on ..).symm)
  refine lazy_mono fun G => ?_
  rw [play, play, fixed_bind, bind_true, fixed_bind G (_ : P (_ × Both r)), bind_true]
  simp only [fixed_run]
  simp only [if_true, fixed_bind, fixed_map, Rime.Core.Late.fixed_sample, fixed_pure, avg_eq_mean, mean_bind, mean_map, mean_pure]
  refine mean_mono _ fun k _ => mean_mono _ fun g _ => ?_
  have := val_two (l := lstep (C := C) qs G) (r := rstep (C := C) qs G) (lefts C) (rights C S) (Inv C)
    (f := fun a s => fixed G (Held.ending a s) true) (f' := fun a t => fixed G (Inner.ending (base (some t.1.1)) a t.2) true)
    (last_le G) (fun x m F F' hm H => ?_) (B (k.shown C)) ⟨k, some g, [], fun _ => none⟩ ⟨by simp, rfl⟩
  · simp only [lefts, rights, List.map_nil, prodL, mean_map, mean_pure] at this
    exact this.trans_eq ((fixed_run G (staging C qs .real) (fun a t => Inner.ending (base (some t.1.1)) a t.2) _ _).symm.trans
      (by rw [fixed_bind]; rfl))
  rcases x with y | mu | ⟨n, i, off⟩ | ⟨n, i, streams⟩ | ⟨n, i, want⟩
  exacts [step_f qs G y m F F' hm H, step_start qs G mu m F F' hm H, step_bind off m F F' hm H, step_flag hV streams m F F' hm H,
    step_respond hV want m F F' hm H]
end AllLive.Proof
