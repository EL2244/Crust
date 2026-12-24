import Glaze.Game.Proof.Keys.Plan
import Moulin.Proof.Engine.KerTop
import Moulin.Proof.Engine.RunLaw
/-! # At most one list of responses passes -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common Classical Finset
open Moulin.Engine (Setup Crs O cen Cong Q0 co In_iff In_sum cong_cen cong_iff co_sub co_zero cen_eq_zero_iff natAbs_le_size)
open scoped ENNReal

/-- Two short solutions of one equation give a short difference that opens to zero. -/
theorem gap {x y y' : O} : Cong Q0 (y - y' + (cen Q0 (x - y) - cen Q0 (x - y'))) 0 := by
  have h := (Cong.refl Q0 (y - y')).add ((cong_cen Q0 (x - y)).sub (cong_cen Q0 (x - y')))
  rwa [show y - y' + (x - y - (x - y')) = 0 by ring] at h
/-- A short element that is congruent to one of the subring lies in the subring. -/
theorem in_of_cong {y f : O} (hy : Moulin.Engine.In 16 y) (h : Cong Q0 (y + f) 0) (hf : Moulin.Engine.size f ≤ 256 * 4600) : Moulin.Engine.In 16 f :=
  (In_iff (by norm_num)).2 fun i hi => by
    have a := (cong_iff _ _ _).1 h i
    rw [Moulin.Engine.co_add, (In_iff (by norm_num)).1 hy i hi, zero_add, co_zero] at a
    have b := (natAbs_le_size f i).trans hf
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_zero_iff_dvd.1 a) (b.trans_lt (by norm_num))
theorem unique : Unique := fun G => by
  refine ⟨fun s => s.Binding ∧ ∀ i e, Moulin.Engine.In 16 (s.Ae i e), ?_, ?_⟩
  · rw [MoulinUnaided.EngineWire.strings, mean_bind]
    refine le_trans ?_ (Moulin.Engine.kernels G)
    rw [Moulin.Engine.lawM_string]
    refine mean_mono _ fun s hs => ?_
    rw [mean_map]
    refine mean_le _ fun c _ => ?_
    split_ifs with b
    · exact (ind_neg (not_not.2 ⟨b, (Moulin.Engine.rings_string hs).1⟩)).le
    · exact ind_le_one _
  rintro s ⟨b, ring⟩ t l γ rk ck rk' ck' hT ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
  have d16 : (16 : ℕ) ∣ 16384 := by norm_num
  refine ⟨fun j hj => ?_, ?_⟩
  · have hd (e) : Moulin.Engine.In 16 (rk j e - rk' j e) := Moulin.Engine.In.sub d16 (h1 j hj e).1 (h1' j hj e).1
    let x (i : Fin 6) : O := fields l (.tau (.ua j i)) + γ * fields l (.line (.ua j i))
    let f (i : Fin 6) : O := cen Q0 (x i - ∑ e, s.Ae i e * rk j e) - cen Q0 (x i - ∑ e, s.Ae i e * rk' j e)
    have c (i) : Cong Q0 (∑ e, s.Ae i e * (rk j e - rk' j e) + f i) 0 := by
      simp only [mul_sub, sum_sub_distrib]; exact gap
    have sf (i) : Moulin.Engine.size (f i) ≤ 256 * 4600 :=
      (Moulin.Engine.size_sub_le _ _).trans ((add_le_add (h1 j hj i).2.2 (h1' j hj i).2.2).trans (by norm_num))
    have := (b.1 (fun e => rk j e - rk' j e) f (fun i => ⟨hd i, in_of_cong (In_sum d16 _ _ fun e _ => Moulin.Engine.In.mul d16 (ring i e) (hd e)) (c i) (sf i),
      (Moulin.Engine.size_sub_le _ _).trans ((add_le_add (h1 j hj i).2.1 (h1' j hj i).2.1).trans (by norm_num)), sf i⟩) fun i => cen_eq_zero_iff.2 (c i)).1
    exact funext fun e => sub_eq_zero.1 (congrFun this e)
  · let x : O := fields l (.tau .ca) + γ * fields l (.line .ca)
    have two {a a' : O} (h : Moulin.Engine.size a ≤ 4600 * #t.old) (h' : Moulin.Engine.size a' ≤ 4600 * #t.old) :
        Moulin.Engine.size (a - a') ≤ 128 * 256 * 4600 := (Moulin.Engine.size_sub_le _ _).trans (by omega)
    refine sub_eq_zero.1 (b.2 (ck - ck') (cen Q0 (x - s.ca * ck) - cen Q0 (x - s.ca * ck')) (two h2 h2') (two h3 h3') (cen_eq_zero_iff.2 ?_)).1
    rw [mul_sub]; exact gap

end Glaze.Game.OnKeys
