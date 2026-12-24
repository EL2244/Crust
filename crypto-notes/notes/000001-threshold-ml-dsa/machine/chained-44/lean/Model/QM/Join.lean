import Model.QM.Up
namespace E2E.QM
open MM Fields Classical Skel Skel.Q Skel.Dist Skel.Prog E2E.PF2
attribute [local irreducible] unifT
variable {R : HReg}

noncomputable def koAllQ (H : AnaL) (n Q : Nat) (T : Nat → Env → QF R) : QForger R := fun sb M =>
  .coin (Dist.unif (List.range Q)) fun j => koQ H n (T j) sb M
theorem succKLq_nonneg (B : QForger R) : 0 ≤ succKLq B := PG.succKL_nonneg _
theorem shifted_coin {β : Type} (d : Dist β) (k : β → QP R (Bytes ⊕ List Fq) (Y ⊕ List Fq) Sol) (sb : Sb) (A : Mat) (t : List Fq)
    (B : Forger) (B' : β → Forger) (h : B sb A = (QP.coin d k).den liftB) (h' : ∀ b, B' b sb A = (k b).den liftB) :
    ((shifted B sb A t).out sysH).Pr id = d.E fun b => ((shifted (B' b) sb A t).out sysH).Pr id := by
  simp only [shifted, h, h', Dist.Pr, Prog.out, E_map, E_bind, E_run_bind]
  rw [E_comm d]
  refine E_congr _ fun τ => ?_
  have e := fun T : Prog (Bytes ⊕ List Fq) (Y ⊕ List Fq) Sol => E_run_via (feed fun _ => t) sysH.step T none τ
    fun r => ((solCheck sb A (addL t (r.2.1.getD [])) r.1).run sysH.step r.2.2).E fun u => ind (id u.1)
  rw [e]
  simp only [e]
  exact run_den_coin ..
attribute [local irreducible] koQ shifted QP.den in
theorem succKLq_all (H : AnaL) (n Q : Nat) (T : Nat → Env → QF R) :
    succKLq (koAllQ H n Q T) = (Dist.unif (List.range Q)).E fun j => succKLq (koQ H n (T j)) := by
  unfold succKLq succKL
  rw [E_comm (Dist.unif (List.range Q))]
  refine E_congr _ fun sb => ?_
  rw [E_comm (Dist.unif (List.range Q))]
  refine E_congr _ fun M => ?_
  rw [E_comm (Dist.unif (List.range Q))]
  exact E_congr _ fun s => shifted_coin _ (fun j => koQ H n (T j) sb M) sb M _ _ (fun j sb A => (koQ H n (T j) sb A).den liftB) rfl fun _ => rfl

theorem sum_bound (hF : StmtFQ) {H : AnaL} (hH : H.Holds) (n q m Q : Nat) (T : Nat → Env → QF R) (hb : ∀ j E, Bud (T j E) q m) {x η : Rat}
    (hx : x ≤ Skel.lsum (List.range Q) fun j => envLaw.E fun E => win2 E n (T j E)) (h0 : 0 ≤ η) (hη : η ≤ x - Q * δQ H n q m) :
    η ^ (H.b + 1) ≤ (Q : Rat) ^ (H.b + 1) * H.C n * succKLq (koAllQ H n Q T) ^ H.b := by
  have hC := PG.C_nonneg hH n
  have one := fun j => hF R H hH n q m (T j) (hb j)
  obtain ⟨b, e⟩ : ∃ b, H.b = b + 1 := ⟨H.b - 1, by have : 1 ≤ H.b := hH.pos.1; omega⟩
  rw [e] at one ⊢
  generalize δQ H n q m = δ at one hη
  generalize H.C n = C at one hC
  let ε : Nat → Rat := fun j => envLaw.E fun E => win2 E n (T j E)
  let y : Nat → Rat := fun j => if δ ≤ ε j then ε j - δ else 0
  have hy0 : ∀ j, 0 ≤ y j := fun j => by simp only [y]; split <;> grind
  have h1 := multi_key (List.range Q) y (fun j => succKLq (koQ H n (T j))) (b := b) (C := C)
    (fun j _ => hy0 j) (fun j _ => succKLq_nonneg _) (fun j _ => by
      simp only [y]; split
      · exact one j ‹_›
      · rw [zero_pow']; exact Rat.mul_nonneg hC (Rat.pow_nonneg (succKLq_nonneg _))) hC
  have h2 : η ≤ Skel.lsum (List.range Q) y := by
    have a : Skel.lsum (List.range Q) ε ≤ Skel.lsum (List.range Q) fun j => y j + δ :=
      lsum_le fun j _ => by simp only [y]; split <;> grind
    rw [Skel.lsum_add, Skel.lsum_const, List.length_range] at a
    have hx' : x ≤ Skel.lsum (List.range Q) ε := hx
    grind
  refine Rat.le_trans (pow_le_pow_left h0 h2 _) (Rat.le_trans h1 (le_of_eq' ?_))
  rw [succKLq_all, lsum_eq_length_mul_unif (List.range Q) fun j => succKLq (koQ H n (T j)), List.length_range,
    mul_pow', Rat.pow_succ (Q : Rat) (b + 1)]
  grind

theorem ar_pos {eps q δ δ' x φ a r : Rat} (d : q * (δ' + φ) ≤ q * a) (d' : q * δ ≤ q * (δ' + r)) (h : eps - q * δ ≤ q * (x + φ)) :
    eps ≤ q * (x + a + r) := by grind
theorem ar_neg {eps q δ δ' x φ a r : Rat} (d : q * (δ' + φ) ≤ q * a) (d' : q * δ ≤ q * (δ' + r)) (p : 0 ≤ q * (x + φ))
    (c : ¬ 0 ≤ eps - q * δ) : eps ≤ q * (x + a + r) := by grind
theorem figure {H : AnaL} {N : Nat} {κ a : Rat} (T : Fig.Tier H N κ a) {n q m Q : Nat} (hn : n ≤ N) (hm : 96 * m ≤ 2 ^ 129) {eps e : Rat}
    (e0 : 0 ≤ e) (h : ∀ η, 0 ≤ η → η ≤ eps - Q * δQ H n q m → η ^ (H.b + 1) ≤ (Q : Rat) ^ (H.b + 1) * H.C n * e ^ H.b) :
    eps ≤ Q * (κ * e + a + restQ q m) := by
  obtain ⟨φ, φ0, hC, hδ⟩ := T.2 n (96 * m) hn hm
  have q0 : (0 : Rat) ≤ (Q : Rat) := Rat.natCast_nonneg
  have d := Rat.mul_le_mul_of_nonneg_left hδ q0
  have p := Rat.mul_nonneg q0 (Rat.add_nonneg (Rat.mul_nonneg T.1 e0) φ0)
  by_cases c : 0 ≤ eps - Q * δQ H n q m
  · exact ar_pos d Rat.le_refl (Fig.add_form (h _ c Rat.le_refl) e0 T.1 φ0 hC)
  · exact ar_neg d Rat.le_refl p c
theorem ar_mono {x q κ e e' a r : Rat} (h : x ≤ q * (κ * e + a + r)) (he : e ≤ e') (q0 : 0 ≤ q) (κ0 : 0 ≤ κ) : x ≤ q * (κ * e' + a + r) := by
  have a1 := Rat.mul_le_mul_of_nonneg_left he κ0
  have := Rat.mul_le_mul_of_nonneg_left (show κ * e + a + r ≤ κ * e' + a + r by grind) q0
  grind
theorem win2_nonneg (E : Env) (n : Nat) (T : QF R) : 0 ≤ win2 E n T := E_nonneg _ fun k => by
  split
  · exact val_nonneg ..
  · exact Rat.le_refl
theorem ar_fac {s F w d d' m m' : Rat} (h : s ≤ F * (w + d) + m) (hF : F ≤ 128 / 127) (w0 : 0 ≤ w) (d0 : 0 ≤ d) (hd : d ≤ d') (hm : m ≤ m') :
    s ≤ 128 / 127 * w + (128 / 127 * d' + m') := by
  have := Rat.mul_le_mul_of_nonneg_right hF (show 0 ≤ w + d by grind)
  grind
theorem hid_avg (hQ : StmtHidQ) {n q m Q : Nat} (h1 : q + 1 ≤ Q) (h2 : q + 98 * m + 3 ≤ Q) (T : Env → QF R) (hb : ∀ E, Bud (T E) q m) :
    envLaw.E (fun E => succF2 E n ((T E).den liftH2)) ≤ 128 / 127 * envLaw.E (fun E => win2 E n (T E)) +
      (128 / 127 * ((Q : Rat) ^ 2 * (n + 1) / 2 ^ 313) + ((n : Rat) + 1) ^ 2 / 2 ^ 307) := by
  have n1 : (0 : Rat) ≤ n + 1 := Rat.add_nonneg (natNN n) (by decide)
  have d : ∀ (x : Rat) (k : Nat), 0 ≤ x → 0 ≤ x / 2 ^ k := fun x k h => div_nonneg' h (Rat.pow_nonneg (by decide))
  have d0 : 0 ≤ ((1 + ((128 * ((q : Rat) + 1))⁻¹)⁻¹) * (4 * q) + (q + 98 * m + 3 : Nat)) * (((n : Rat) + 1) / 2 ^ 323) + m * (1 / 2 ^ 339) :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (inv_add_nn (eps_pos q)) (Rat.mul_nonneg (by decide) (natNN _))) (natNN _))
      (d _ _ n1)) (Rat.mul_nonneg (natNN _) (d _ _ (by decide)))
  refine Rat.le_trans (E_mono _ fun E => ar_fac (hQ R E n q m (T E) (hb E) _ (eps_pos q)) (fac_le q) (win2_nonneg ..) d0
    (hid_le n h1 h2) Rat.le_refl) ?_
  rw [E_add, E_mul_left]
  exact Rat.add_le_add_left.2 (E_le_const _ (Rat.add_nonneg (Rat.mul_nonneg (by decide +kernel)
    (d _ _ (Rat.mul_nonneg (Rat.pow_nonneg (natNN _)) n1))) (d _ _ (Rat.pow_nonneg n1))) fun _ _ => Rat.le_refl)
theorem ar_sum {eps s x z g d m : Rat} (h : eps ≤ s + z) (h' : s ≤ 128 / 127 * x + g * (128 / 127 * d + m)) :
    eps ≤ 128 / 127 * (x + g * d) + g * m + z := by grind
theorem restQ_nonneg (q m : Nat) : 0 ≤ restQ q m := by
  have z := natNN
  refine Rat.add_nonneg (by decide +kernel) (Rat.add_nonneg ?_ (Rat.mul_nonneg (cb4_nonneg _) (by decide +kernel)))
  exact Rat.mul_nonneg (z _) (Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg (z _) (by decide +kernel))
    (Rat.mul_nonneg (by decide +kernel) (Rat.mul_nonneg (by decide) (z _)))) (Rat.mul_nonneg (z _) (by decide +kernel)))

theorem tier_bound (hQ : StmtHidQ) (hF : StmtFQ) {H : AnaL} (hH : H.Holds) {N : Nat} {κ₀ a₀ κ a : Rat} (Tr : Fig.Tier H N κ₀ a₀)
    (k1 : 1 ≤ κ₀) (k2 : 128 / 127 * κ₀ ≤ κ) (k3 : 128 / 127 * a₀ ≤ a) {n q qH qM Q : Nat} (hn : n ≤ N) (hq : q ≤ qH + 512 * qM + 6)
    (hM : qM ≤ 2 ^ 100) (T : Nat → Env → QF R) (hb : ∀ j E, Bud (T j E) q (8 * qM)) {eps z e : Rat}
    (hx : eps ≤ (Skel.lsum (List.range Q) fun j => envLaw.E fun E => succF2 E n ((T j E).den liftH2)) + z)
    (he : succKLq (koAllQ H n Q T) ≤ e) : eps ≤ Q * (κ * (e + coll n qH qM) + a) + z := by
  have n1 : (0 : Rat) ≤ n + 1 := Rat.add_nonneg (natNN n) (by decide)
  have d : ∀ (x : Rat) (k : Nat), 0 ≤ x → 0 ≤ x / 2 ^ k := fun x k h => div_nonneg' h (Rat.pow_nonneg (by decide))
  have s1 := ar_mono (figure Tr hn (q := q) (m := 8 * qM) (by omega) (succKLq_nonneg _)
      fun η h0 h1 => sum_bound hF hH n q (8 * qM) Q T hb Rat.le_refl h0 h1) he (natNN Q) Tr.1
  have s2 := lsum_le (u := List.range Q) fun j _ => hid_avg hQ (n := n) (Q := qH + 1792 * qM + 12) (by omega) (by omega) (T j) (hb j)
  rw [Skel.lsum_add, Skel.lsum_mul_left, Skel.lsum_const, List.length_range] at s2
  have r := re_le (N := q + 98 * (8 * qM) + 3) (m := qM) (Q := qH + 1792 * qM + 12) (by omega) (by omega)
  rw [show 24 * qM = 3 * (8 * qM) by omega] at r
  exact absorb (ar_sum hx s2) s1 (natNN Q) k1 k2 k3 (Rat.le_trans (succKLq_nonneg _) he) (restQ_nonneg ..)
    (d _ _ (Rat.mul_nonneg (Rat.pow_nonneg (natNN _)) n1)) (d _ _ (Rat.pow_nonneg n1))
    (ar_w r (cb4_le (Q := qH + 1792 * qM + 12) (by omega)) (meet_le n))

end E2E.QM
