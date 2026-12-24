import LowerBounds.Rounds.Statement.Sums
import LowerBounds.Leak.Proof.Standard
/-! Sums of open sessions: parity by the sum of coefficients modulo 2, and the verifier's point by linearity. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Finset Common Common.Negacyclic LowerBounds.Leak
attribute [local irreducible] Leak.Ball

/-- The sum of the coefficients modulo 2. -/
def par (c : Poly) : ZMod 2 := ∑ k, (c k : ZMod 2)

theorem par_sum {ι : Type} (s : Finset ι) (c : ι → Poly) : par (∑ i ∈ s, c i) = ∑ i ∈ s, par (c i) := by
  simp only [par, Finset.sum_apply, Int.cast_sum]; exact sum_comm

theorem par_times (a c : Poly) : par (times a c) = par a * par c := by
  have e : ∀ k e : Fin 256, (((if e ≤ k then a (k - e) else -a (k - e)) * c e : ℤ) : ZMod 2) = (a (k - e) : ZMod 2) * c e := by
    intro k e; split_ifs <;> simp [ZMod.neg_eq_self_mod_two]
  simp only [par, times, Int.cast_sum, e]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have h := Equiv.sum_comp (Equiv.subRight e) fun k => (a k : ZMod 2)
  simp only [Equiv.subRight_apply] at h
  rw [← sum_mul, h]

theorem abs_mono (g : ZMod 512) (k : Fin 256) : |mono g k| = if k = Fin.ofNat 256 g.val then 1 else 0 := by
  have hg := ZMod.val_lt g
  have hk := k.2
  simp only [mono, Fin.ext_iff, Fin.val_ofNat]
  split_ifs <;> first | rfl | omega

theorem sum_abs_mono (g : ZMod 512) : ∑ k, |mono g k| = 1 := by simp [abs_mono]

theorem cast_abs_two (x : ℤ) : ((|x| : ℤ) : ZMod 2) = x := by
  rcases abs_choice x with h | h <;> simp [h, ZMod.neg_eq_self_mod_two]

theorem par_mono (g : ZMod 512) : par (mono g) = 1 := by
  have := congrArg (Int.cast : ℤ → ZMod 2) (sum_abs_mono g)
  simpa only [par, Int.cast_sum, cast_abs_two, Int.cast_one] using this

theorem par_ball {τ : ℕ} {c : Poly} (h : c ∈ Leak.Ball τ) : par c = τ := by
  obtain ⟨h1, h2⟩ := mem_ball.1 h
  rw [← h2, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rcases h1 k with e | e | e <;> simp [e, ZMod.neg_eq_self_mod_two]

theorem sum_parity_proof : SumParity := by
  intro τ k g c c' hc hc' h
  have e := congrArg par h
  simp only [par_sum, par_times, par_mono, par_ball hc', par_ball (hc _), one_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at e
  rw [← ZMod.natCast_eq_zero_iff_even]
  push_cast
  rw [add_mul, e, one_mul, CharTwo.add_self_eq_zero]

theorem times_scale {n : ℕ} {S : Type} [CommRing S] (a c : Poly) (v : Vec n S) :
    scale (times a c) v = scale a (scale c v) := ext_ev fun j => by
  have e := ev_ringMul (S := S) (n := 1) (fun k => (a k : S)) (fun i => (c i.modNat : S)) 0
  have e1 : (fun k => ringMul (fun k => (a k : S)) (fun i : Fin (1 * 256) => (c i.modNat : S)) 0 k) =
      fun k => (times a c k : S) := by
    funext k
    simp only [ringMul, times, modNat_pair, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → S), Int.cast_neg]
  have e2 : elt (fun i : Fin (1 * 256) => (c i.modNat : S)) 0 = fun k => (c k : S) := by
    funext k; simp only [elt, modNat_pair]
  rw [e1, e2] at e
  rw [ev_scale, ev_scale, ev_scale, e, mul_assoc]

theorem sum_scale {n : ℕ} {S ι : Type} [CommRing S] (s : Finset ι) (c : ι → Poly) (v : Vec n S) :
    scale (∑ i ∈ s, c i) v = ∑ i ∈ s, scale (c i) v := by
  induction s using Finset.induction_on with
  | empty => simp [zero_scale]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_scale, ih]

theorem sum_point_proof : SumPoint := by
  intro k S c'
  rw [verifier_point]
  simp only [Sessions.response, Sessions.shown, Sessions.target, Sessions.gap, Sessions.miss, Sessions.t, Common.image, modq_add,
    modq_sub, modq_sum, Common.modq_scale, app_add, app_sum, Common.app_scale, Common.scale_add, Common.scale_sub, sub_scale, sum_scale, times_scale,
    sum_add_distrib]
  abel

theorem valid_of_gap (A : Mat) (t1 : Vec 6 (Fin 1024)) (c : Poly) (z : Vec 5 Fq) (r g : Vec 6 Fq)
    (hz : size (centred z) < 524288 - 196) (hg : size (centred g) < 261888) (hp : A.app z - scale c (scaleUp t1) = r - g) :
    Valid A t1 (highBits r) c (z, makeHint g (r - g)) := by
  refine ⟨hz, fun i => ?_⟩
  have := congrFun (useHint_makeHint_vec (r := r - g) hg) i
  rw [sub_add_cancel] at this
  change useHint _ ((A.app z - scale c (scaleUp t1)) i) = _
  rw [hp]; exact this

theorem sum_verifies_proof : SumVerifies := by
  intro H ω k S m ρ msg pk w1 ct c' z h hm hz hg hw
  have hp : S.A.app z - scale c' (scaleUp (high S.t)) =
      S.target - scale m (scaleUp (high S.t)) - modq (S.gap (c' - m)) := by
    have := sum_point_proof k S (c' - m)
    rw [hm, zero_scale, sub_zero, sub_scale] at this
    rw [sub_right_comm, ← this]; abel
  have hg' : size (centred (modq (S.gap (c' - m)))) < 261888 := (size_centred_modq _).trans_lt hg
  have hv := valid_of_gap S.A (high S.t) c' z _ _ ((size_centred_modq _).trans_lt hz) hg' hp
  exact publicHint H ω pk msg w1 z ⟨_, hv, by rw [hint_eq_mark hv]; exact hw⟩

theorem sum_sizes_proof : SumSizes := by
  intro k S g o B B' η ha hB hB' hC h2
  have one {n : ℕ} (i : Fin k) (v : Vec n ℤ) : size (scale (S.a i) v) ≤ size v := by
    rw [ha]; simpa using size_scale_le (w := 1) (by simp [sum_abs_mono]) v
  have all {n : ℕ} (v : Fin k → Vec n ℤ) {b : ℕ} (h : ∀ i, size (v i) ≤ b) : size (∑ i, scale (S.a i) (v i)) ≤ k * b :=
    (size_sum_le _ _).trans ((sum_le_card_nsmul _ _ b fun i _ => (one i _).trans (h i)).trans (by simp))
  refine ⟨(size_add_le _ _).trans (add_le_add (all _ hB) (size_scale_challenge_int o hC)),
    (size_add_le _ _).trans (add_le_add (all _ hB') ?_)⟩
  exact size_scale_challenge_int o (η := 4100) ((size_sub_le _ _).trans (add_le_add h2 (size_low_le _)))

end LowerBounds.Rounds
