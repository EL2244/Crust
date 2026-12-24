import Refine.Freshet.Proof.Game.Model
import Refine.Freshet.Proof.Game.Marks
/-! # Two votes meet under one mark only if hashes collide or one is all zeros or all ones -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}

/-- The calls of the oracles in a step of the model's game. -/
theorem step_calls (a : Rho × Mat) (y : Views.Move Y.St) (m : Views.State Y.St) :
    (Views.step Y.St a y m).Calls (fun _ => true) (weigh 1 1 1 (2 * Y.s.n + 8) y) := by
  have G (z : Views.GIn Y.St) : (Views.hashG z).Calls (fun _ => true) 1 := .call_one _
  have H (b : Bytes) : (Views.hashH (St := Y.St) b).Calls (fun _ => true) 1 := .call_one _
  cases y <;> unfold Views.step <;> dsimp only
  · exact (H _).map
  · exact (G _).map
  · exact .ite (.sample_bind fun _ => .sample_bind fun _ => trivial) trivial
  · exact .ite (.sample_bind fun _ => .sample_bind fun _ => trivial) trivial
  · exact .ite (.bind (b := 0) (G _) fun _ => trivial) trivial
  · exact .ite (.sample_bind fun _ => trivial) trivial
  · split
    · refine .ite (.mono (a := 1 + (1 + (Y.s.n * 1 + (1 + 0)))) ?_ (by simp only [weigh]; omega)) trivial
      exact .bind (G _) fun _ => .bind (G _) fun _ => .bind (.each fun _ => G _) fun _ => .bind (G _) fun _ => trivial
    · trivial
  · split
    · split
      · split
        · refine .ite (.mono (a := 1 + (Y.s.n * (1 + 0) + 0 + (1 + (2 * 1 + (2 * 1 + (Y.s.n * 1 + (1 + (1 + 0)))))))) ?_
            (by simp only [weigh]; omega)) trivial
          exact .bind (G _) fun _ => .bind (.bind (.each fun _ => .bind (G _) fun _ => trivial) fun _ => trivial) fun _ =>
            .ite (.bind (G _) fun _ => .bind (.digest H _ _) fun _ => .bind (.challengeOf H _ _) fun _ =>
              .bind (.each fun _ => G _) fun _ => .bind (G _) fun _ => .bind (G _) fun _ => trivial) trivial
        · trivial
      · trivial
    · trivial
theorem count_le (ok : Y.Ok) : Y.count ≤ 16 := by
  have hk := ok.2.2.2.2
  unfold keyCount at hk
  split_ifs at hk with c
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
theorem played_calls (ok : Y.Ok) (base : Oracles) {A : Adversary Y} {k qH qG qA : ℕ} (hk : Y.K.Calls k) (h : Counted A qH qG qA) :
    (played base A).Calls (fun _ => true) (callsAll Y k qH qG qA) := by
  have hash {α : Type} {p : P α} (hp : p.Calls (fun _ => true) k) : (onH (Y := Y) p).Calls (fun _ => true) k := by
    simpa [onH] using Prog.Calls.via (k := 1) (g := Views.hashH (St := Y.St)) (o' := fun _ => true) (fun b => .call_one _) hp
  have n1 : k ≤ Y.s.n * k := Nat.le_mul_of_pos_left _ (by have := ok.1.1; omega)
  have := count_le ok
  refine .sample_bind fun a => .mono (a := Y.s.n * k + (1 * qH + (1 * qG + (Y.s.n * k + 4 + (Y.s.n + 2) + (2 * Y.s.n + 16)) * qA) +
    Y.s.n * (1 * k) + 0)) (.bind (.each fun _ => hash hk.1) fun ks => .bind ?_ fun _ => trivial) ?_
  · exact Weighs.run (wE := 1) (wV := 2 * Y.s.n + 8) (wS := k) ⟨step_calls a, fun x _ => (hash (hk.2.1 ..)).map, hk,
      by omega, by omega, by omega⟩ base a _ h _
  · unfold callsAll callsH callsG; ring_nf; omega

/-- A new answer gives a named mark with chance 2^-512 at most. -/
theorem mark_mass (z : Views.Point Y.St) (b : Bytes) :
    mean (Views.Point.law z) (fun v => ind (markOf z v = .inl b)) ≤ 1 / 2 ^ 512 := by
  rcases z with x | z
  · have := mean_take_set 64 (by norm_num) {b} 1 (by simp)
    rw [Nat.cast_one] at this
    exact (mean_ind_mono _ fun _ _ e => Sum.inl.inj e).trans this
  · cases z
    case digest M =>
      have := mean_unif_set {d : Dig | List.ofFn d = b} 1 (Set.encard_le_one_iff.2 fun d d' e e' =>
        List.ofFn_injective (e.trans e'.symm))
      rw [card_Dig, Nat.cast_one] at this
      exact (mean_ind_mono _ fun _ _ e => Sum.inl.inj e).trans this
    all_goals simp [markOf]
theorem mark_inr {z z' : Views.Point Y.St} {v} (h : markOf z v = .inr z') : z = z' := by
  rcases z with x | z
  · cases h
  · cases z <;> cases h <;> rfl
theorem met_le (ok : Y.Ok) (base : Oracles) {A : Adversary Y} {k qH qG qA : ℕ} (hk : Y.K.Calls k) (h : Counted A qH qG qA) :
    whole ((fun e => e.t.met) <$> played base A) ≤ ((callsAll Y k qH qG qA : ℝ≥0∞) + 1) ^ 2 / 2 ^ 512 := by
  have hp := (played_calls ok base hk h).law
  generalize callsAll Y k qH qG qA = n at hp ⊢
  have meet := ro_birthday Views.Point.law markOf (γ := 1 / 2 ^ 512) (fun x z w ne => by
    rcases e : markOf z w with b | z'
    · exact mark_mass x b
    · exact mean_le _ fun v _ => (ind_neg fun q => ne ((mark_inr q).trans (mark_inr e).symm)).trans_le zero_le)
    (played base A) (s₀ := 0) hp (fun _ => none) (by simp [Tab.size, Tab.dom])
  have named (b : Bytes) := ro_rare Views.Point.law (W := fun z v => markOf z v = .inl b) (fun z => mark_mass z _) (played base A) hp
    fun _ => none
  rw [whole_eq_mean, mean_lawWith_map]
  refine (mean_ind_mono _ (E' := fun r => Collide r.2 ∨ Named r.2 (zeros 64) ∨ Named r.2 plain) fun r hr => ?_).trans
    ((mean_ind_or_le ..).trans ((add_le_add meet ((mean_ind_or_le ..).trans (add_le_add (named _) (named _)))).trans ?_))
  · simp only [played, mem_lawWith_seq, mem_lawWith_pure] at hr
    obtain ⟨a, -, ks, -, x, hx, rfl⟩ := hr
    exact (kept_run base _ A _ _ x hx).1
  · rw [ind_neg (by simp), ind_neg (by simp), ind_neg (by simp), div_eq_mul_inv (_ ^ 2), one_div]
    calc _ = ((n : ℝ≥0∞) ^ 2 + 2 * n * 1) * (2 ^ 512)⁻¹ := by push_cast; ring
      _ ≤ _ := by gcongr; rw [add_sq]; exact le_self_add

end Refine.Freshet.Code
