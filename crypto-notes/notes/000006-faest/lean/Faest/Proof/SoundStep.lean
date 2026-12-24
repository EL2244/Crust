import Faest.Proof.SoundTree
import Faest.Proof.SoundClaim1
import Faest.Proof.SoundClaim2
/-! Probability that one fresh answer is bad. -/
namespace Faest

theorem step_two_pow_pos (n : Nat) : (0 : Rat) < 2 ^ n := Rat.pow_pos (by decide)

theorem step_div_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  rat_div_nonneg ha (Rat.le_of_lt hb)
theorem step_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

theorem count_eq_length_filter {m : Nat} (t : Tag) (c : Cache m) :
    count t c = (c.filter fun e => e.1.tag = t).length := by
  simp [count, List.countP_eq_length_filter]

theorem hitAns_bound {m n : Nat} (h : n ≤ m) (t : Tag) (c : Cache m) :
    avg (fun a : BitVec m => ind (HitAns t n a c)) ≤ count t c / 2 ^ n := by
  have := avg_ind_setWidth_mem h ((c.filter fun e => e.1.tag = t).map fun e => e.2.setWidth n)
  rw [List.length_map, ← count_eq_length_filter] at this
  refine Rat.le_trans (avg_mono fun a => ind_mono ?_) this
  rintro ⟨e, he, ht, hq⟩
  exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [ht]⟩, hq⟩

theorem hitPre_bound {m n : Nat} (h : n ≤ m) (t : Tag) (c : Cache m) :
    avg (fun a : BitVec m => ind (HitPre t n a c)) ≤ count t c / 2 ^ n := by
  have := avg_ind_setWidth_mem h ((c.filter fun e => e.1.tag = t).map fun e => ofBits n e.1.inp)
  rw [List.length_map, ← count_eq_length_filter] at this
  refine Rat.le_trans (avg_mono fun a => ind_mono ?_) this
  rintro ⟨e, he, ht, hq⟩
  exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [ht]⟩, ((toBits_isPrefixOf_iff _ _).1 hq).2⟩

theorem avg_ind_le_of_exists {α : Type} [Enum α] {p : α → Prop} {ε : Rat} (h0 : 0 ≤ ε)
    (h : (∃ a, p a) → avg (fun a => ind (p a)) ≤ ε) : avg (fun a => ind (p a)) ≤ ε := by
  by_cases he : ∃ a, p a
  · exact h he
  · have : avg (fun a => ind (p a)) = avg (fun _ : α => 0) :=
      avg_congr fun a => ind_false fun ha => he ⟨a, ha⟩
    rw [this, avg_zero]; exact h0

namespace Ctx
variable {C : Ctx}

theorem Z1.bits_inj {z z' : Z1 C} (h : z.bits = z'.bits) : z = z' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := z1_inj h
  cases z; cases z'; simp_all
theorem Msg2.bits_inj {z z' : Msg2 C} (h : z.bits = z'.bits) : z = z' := by
  obtain ⟨h1, h2, h3, h4⟩ := z2_inj h
  cases z; cases z'; simp_all
theorem Msg3.bits_inj {z z' : Msg3 C} (h : z.bits = z'.bits) : z = z' := by
  obtain ⟨h1, h2, h3, h4⟩ := z3_vec_inj h
  cases z; cases z'; simp_all

theorem Link1.unique (hP : ParamsOK C.P) {c : Cache C.P.M} (hg : C.Guard c) {ch z z' T T'}
    (h : C.Link1 c ch z T) (h' : C.Link1 c ch z' T') : z = z' ∧ T = T' := by
  obtain ⟨⟨a, ha, e⟩, ht⟩ := h
  obtain ⟨⟨a', ha', e'⟩, ht'⟩ := h'
  have := hg.2.1 _ ha _ ha' rfl rfl (e.trans e'.symm)
  have hz : z = z' := Z1.bits_inj (congrArg Query.inp this)
  subst hz
  exact ⟨rfl, ht.unique hP hg.1 ht'⟩

theorem Link2.unique {c : Cache C.P.M} (hg : C.Guard c) {ch y y'}
    (h : C.Link2 c ch y) (h' : C.Link2 c ch y') : y = y' := by
  obtain ⟨a, ha, e⟩ := h
  obtain ⟨a', ha', e'⟩ := h'
  exact Msg2.bits_inj (congrArg Query.inp (hg.2.2 _ ha _ ha' rfl rfl (e.trans e'.symm)))

theorem epsV_nn : 0 ≤ C.epsV := by
  unfold epsV
  have h1 := step_two_pow_pos 64; have h2 := step_two_pow_pos (4 * C.P.lam)
  have h3 : (0 : Rat) ≤ ((C.P.ell + 6 : Nat) : Rat) ^ 5 := Rat.pow_nonneg Rat.natCast_nonneg
  have h4 := step_div_nn h3 h1
  exact step_div_nn (by grind) h2
theorem epsZK_nn : 0 ≤ C.epsZK := by
  unfold epsZK
  have h1 := step_two_pow_pos 38; have h2 := step_two_pow_pos C.P.lam
  have h4 : (0 : Rat) ≤ 1 / 2 ^ 38 := step_div_nn (by decide) h1
  exact step_div_nn (by grind) h2

theorem bad1_bound (hC : C.OK) (G H inp) (c : Cache C.P.M) :
    avg (fun a => ind (C.Bad1 G H inp a c)) ≤ C.epsV * 2 ^ (3 * C.P.nD) := by
  refine avg_ind_le_of_exists (Rat.mul_nonneg epsV_nn (Rat.le_of_lt (step_two_pow_pos _))) ?_
  rintro ⟨_, hn, z, T, hz, ht, _⟩
  refine Rat.le_trans (avg_mono fun a => ind_mono ?_) (round1 hC ((C.famOf G z T).resp H))
  rintro ⟨_, z', T', hz', ht', hb⟩
  have e : z = z' := Z1.bits_inj (hz.symm.trans hz')
  subst e
  rwa [ht.unique hC.params hn ht']

theorem bad2_bound (hC : C.OK) {top} (hcs : C.CSOK top) (pk G H inp) (c : Cache C.P.M) :
    avg (fun a => ind (C.Bad2 top pk G H inp a c)) ≤ C.epsZK := by
  refine avg_ind_le_of_exists epsZK_nn ?_
  rintro ⟨_, hg, y, z, T, hy, hl, _⟩
  refine Rat.le_trans (avg_mono fun a => ind_mono ?_) (round2 hC hcs pk ((C.famOf G z T).resp H) y)
  rintro ⟨_, y', z', T', hy', hl', hb⟩
  have e : y = y' := Msg2.bits_inj (hy.symm.trans hy')
  subst e
  obtain ⟨rfl, rfl⟩ := hl.unique hC.params hg hl'
  exact hb

theorem famOf_length (G z T) : (C.famOf G z T).R.length = C.P.tau := by simp [famOf]

/-- For fixed data, the answer is bad with probability (number of bad challenges) / 2^λ. -/
theorem chal_count (hP : ParamsOK C.P) (p : C.Chal → Prop) :
    avg (fun a : C.Ans => ind (C.grindOk (a.setWidth _) = true ∧ p ((a.setWidth C.P.lam).setWidth _)))
      ≤ lsum (Enum.elems : List C.Chal) (fun δ => ind (p δ)) / 2 ^ C.P.lam := by
  have hM : C.P.lam ≤ C.P.M := by unfold Params.M; omega
  have h1 := avg_ind_exists_le (α := C.Ans) (Enum.elems : List C.Chal)
    fun δ a => p δ ∧ a.setWidth C.P.lam = δ.setWidth C.P.lam
  refine Rat.le_trans (Rat.le_trans (avg_mono fun a => ind_mono ?_) h1) ?_
  · rintro ⟨hg, hp⟩
    exact ⟨_, Enum.complete _, hp, eq_setWidth_of_grindOk hP hg⟩
  · rw [← lsum_div]
    refine lsum_mono fun δ _ => ?_
    simp only [ind_and]
    rw [avg_mul_left, avg_ind_setWidth_eq hM]
    exact step_le_of_eq (by grind)

theorem bad3_bound (hC : C.OK) {top} (hcs : C.CSOK top) (pk G inp) (c : Cache C.P.M) :
    avgFun C.enc5 c (fun H => avg fun a => ind (C.Bad3 top pk G H inp a c))
      ≤ (7 + C.P.tau / 2 ^ (4 * C.P.w)) / 2 ^ C.P.lam := by
  have hl := step_two_pow_pos C.P.lam
  have hw := step_two_pow_pos (4 * C.P.w)
  have h0 : (0 : Rat) ≤ C.P.tau / 2 ^ (4 * C.P.w) := step_div_nn Rat.natCast_nonneg hw
  by_cases he : ∃ x y z T, C.Guard c ∧ inp = Msg3.bits x ∧ C.Link2 c x.ch2 y ∧ C.Link1 c y.ch1 z T
  · obtain ⟨x, y, z, T, hg, hx, h2, h1⟩ := he
    let F := C.famOf G z T
    have hF : F.R.length = C.P.tau := famOf_length G z T
    let Z : C.F5 → Rat := fun H => lsum (List.range C.P.tau) fun i => lsum (Enum.elems : List C.Chal)
      fun δ => ind (C.InZ pk c F y.d (F.o i) δ ∧ C.Acc pk (F.resp H) y x δ)
    have hZ : ∀ H, 0 ≤ Z H := fun H =>
      lsum_nonneg fun _ _ => lsum_nonneg fun _ _ => ind_nonneg _
    have key : ∀ H, avg (fun a => ind (C.Bad3 top pk G H inp a c)) ≤ 1 / 2 ^ C.P.lam * (7 + Z H) := by
      intro H
      have hz := hZ H
      refine avg_ind_le_of_exists (Rat.mul_nonneg (step_div_nn (by decide) hl) (by grind)) ?_
      rintro ⟨_, _, x', y', z', T', hx', h2', h1', g1, g2, _⟩
      have ex : x = x' := Msg3.bits_inj (hx.symm.trans hx')
      subst ex
      have ey : y = y' := h2.unique hg h2'
      subst ey
      obtain ⟨rfl, rfl⟩ := h1.unique hC.params hg h1'
      have c1 := claim1 hC hcs pk c hF H g1 g2
      have c2 := chal_count hC.params fun δ => C.InU pk c F y.d δ ∧ C.Acc pk (F.resp H) y x δ
      refine Rat.le_trans (Rat.le_trans (avg_mono fun a => ind_mono ?_) c2) ?_
      · rintro ⟨_, x', y', z', T', hx', h2', h1', _, _, h⟩
        have ex : x = x' := Msg3.bits_inj (hx.symm.trans hx')
        subst ex
        have ey : y = y' := h2.unique hg h2'
        subst ey
        obtain ⟨rfl, rfl⟩ := h1.unique hC.params hg h1'
        exact h
      · have := div_le_div_right' (Rat.le_of_lt hl) c1
        refine Rat.le_trans this (step_le_of_eq ?_)
        show (7 + Z H) / _ = _
        grind
    refine Rat.le_trans (avgFun_mono fun H _ => key H) ?_
    rw [avgFun_mul_left, avgFun_add, avgFun_const]
    have hZ2 : avgFun C.enc5 c Z ≤ C.P.tau / 2 ^ (4 * C.P.w) := by
      show avgFun C.enc5 c (fun H => lsum _ (fun i => _)) ≤ _
      rw [avgFun_lsum]
      have := lsum_le_length_mul (l := List.range C.P.tau) (c := 1 / 2 ^ (4 * C.P.w))
        (f := fun i => avgFun C.enc5 c fun H => lsum (Enum.elems : List C.Chal)
          fun δ => ind (C.InZ pk c F y.d (F.o i) δ ∧ C.Acc pk (F.resp H) y x δ)) fun i _ => by
        rw [avgFun_lsum]; exact claim2 hC pk c hF y x (F.o i)
      rw [List.length_range] at this
      exact Rat.le_trans this (step_le_of_eq (by grind))
    have := div_le_div_right' (Rat.le_of_lt hl) (show 7 + avgFun C.enc5 c Z ≤ 7 + C.P.tau / 2 ^ (4 * C.P.w) by grind)
    exact Rat.le_trans (step_le_of_eq (by grind)) this
  · refine avgFun_le fun H _ => avg_ind_le_of_exists (step_div_nn (by grind) hl) ?_
    rintro ⟨_, hg, x, y, z, T, hx, h2, h1, _⟩
    exact (he ⟨x, y, z, T, hg, hx, h2, h1⟩).elim

end Ctx
end Faest
