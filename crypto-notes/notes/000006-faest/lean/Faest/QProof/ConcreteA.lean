import Faest.QProof.Assemble
import Faest.Spec.QStatement
/-! The chain from G1 with upper bounds on the advantages. -/
namespace Faest
open Prog Ctx
variable {C : Ctx} {q : Tag → Nat} {qs d : Nat} {α : Type} {rt : Rat → Rat} {F : C.QFam d α} {fin : C.Final α}

def ccStep (C : Ctx) (qs : Nat) (mode : TreeMode) (η a₂ w : Rat) : Rat :=
  match mode with
  | .tree => a₂ + (1 + η) * w
  | .mu => (1 + η) ^ C.nh * (w + C.nh * a₂)
  | .prp => (1 / (1 - (C.P.tau * qs : Nat) * η) * C.renyi qs) ^ C.nh * (w + C.nh * ((C.P.tau * qs : Nat) * a₂))

def ccOmega (C : Ctx) (rt : Rat → Rat) (q : Tag → Nat) (qs : Nat) (mode : TreeMode) (η g a₂ a ε : Rat) : Rat :=
  rt (ccStep C qs mode η a₂ (C.qIdeal rt q qs η a ε)) + C.qR2 rt q qs g

theorem cc_sumTo {f : Nat → Rat} {a : Rat} {n : Nat} (h : ∀ i < n, f i ≤ a) : sumTo n f ≤ n * a := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ]; have := h n (Nat.lt_succ_self n); have := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    push_cast; grind

theorem cc_bern {η : Rat} (h0 : 0 ≤ η) (n : Nat) : (1 + η) ^ n * (1 - n * η) ≤ 1 := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have p : 0 ≤ (1 + η) ^ n := Rat.pow_nonneg (by grind)
    have h1 := Rat.mul_nonneg p (Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat) ≤ n + 1 by have := Rat.natCast_nonneg (a := n); grind) h0) h0)
    rw [Rat.pow_succ]; push_cast; grind

theorem cc_pow_le {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact mul_le_mul' ih h hx (Rat.pow_nonneg (Rat.le_trans hx h))

theorem cc_renyi (hq : C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128) : 0 ≤ C.renyi qs := by
  have h1 : ((C.P.tau * qs * C.muBlocks ^ 2 : Nat) : Rat) < ((2 ^ 128 : Nat) : Rat) := Rat.natCast_lt_natCast.2 hq
  have h2 : ((2 ^ 128 : Nat) : Rat) = 2 ^ 128 := by decide +kernel
  rw [h2] at h1
  have p : (0 : Rat) < 2 ^ 128 := Rat.pow_pos (by decide)
  have h3 : ((C.P.tau * qs * C.muBlocks ^ 2 : Nat) : Rat) / 2 ^ 128 < 1 := by
    rw [Rat.div_lt_iff p, Rat.one_mul]; exact h1
  exact Rat.le_of_lt (one_div_pos (by grind))

theorem cc_step {mode} {η a₂ a w : Rat} (h0 : 0 ≤ η) (hw : 0 ≤ w)
    (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128 ∧ (C.P.tau * qs : Nat) * η < 1)
    (h : C.AdvLe qs mode η a₂ a F fin) :
    C.treeStep qs mode η (C.qTreeAdv F fin) w ≤ ccStep C qs mode η a₂ w := by
  have e : 0 ≤ 1 + η := by grind
  cases mode with
  | tree => exact Rat.add_le_add_right.2 h.1
  | mu => exact Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 (cc_sumTo h.1)) (Rat.pow_nonneg e)
  | prp =>
    obtain ⟨hq, hη⟩ := hm rfl
    have r := cc_renyi hq
    have b := cc_bern h0 (C.P.tau * qs)
    have p : 0 < 1 - ((C.P.tau * qs : Nat) : Rat) * η := by grind
    have b' : (1 + η) ^ (C.P.tau * qs) ≤ 1 / (1 - ((C.P.tau * qs : Nat) : Rat) * η) := by
      have i := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (Rat.inv_pos.2 p))
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt p), Rat.mul_one] at i
      rwa [Rat.div_def]
    have x0 := Rat.mul_nonneg (Rat.pow_nonneg e (n := C.P.tau * qs)) r
    have xy := Rat.mul_le_mul_of_nonneg_right b' r
    refine mul_le_mul' (cc_pow_le x0 xy _)
      (Rat.add_le_add_left.2 (cc_sumTo fun i hi => cc_sumTo (h.1 i hi))) ?_ (Rat.pow_nonneg (Rat.le_trans x0 xy))
    exact Rat.add_nonneg hw (sumTo_nonneg (fun _ => sumTo_nonneg (fun _ => by unfold advQPRP; grind) _) _)

theorem cc_omega (hC : C.OK) (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) (hrt : IsRoot rt) {mode}
    {η g a₂ a ε : Rat} (h0 : 0 ≤ η) (hρ : (1 + η) * C.qRho < 1) (hg : C.Unguessable g)
    (hm : mode = .prp → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128 ∧ (C.P.tau * qs : Nat) * η < 1)
    (h : C.AdvLe qs mode η a₂ a F fin)
    (hε : avg (fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) *
      probQROM (C.G6 ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) (fin ⟨x, y⟩))) ≤ ε) :
    0 < ccOmega C rt q qs mode η g a₂ a ε ∧
    (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin pk))) ≤ ccOmega C rt q qs mode η g a₂ a ε ^ 2 := by
  have s := sim_bound hC hF h0 hρ hε
  have t5 : (EK C fun k pk => probQROM (C.qSimGame (C.override (· == k)) pk (F (· == k) pk) (fin pk))) ≤
      C.epsMult qs + 16 * (C.P.lam + 1) / 3 * ((1 + η) * ε + a) / (1 - (1 + η) * C.qRho) := by
    refine Rat.le_trans s (Rat.add_le_add_left.2 (div_le_div_right' (by grind)
      (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2 h.2) ?_)))
    have := Rat.natCast_nonneg (a := C.P.lam); grind
  generalize hw5 : C.epsMult qs + 16 * (C.P.lam + 1) / 3 * ((1 + η) * ε + a) / (1 - (1 + η) * C.qRho) = w5 at t5
  have eI : C.qIdeal rt q qs η a ε = C.qEpsK + qs / 2 ^ C.P.lam + (rt w5 + C.qR5 rt q qs) ^ 2 := by
    rw [← hw5]; rfl
  have t3 : Tri ((EK C fun k pk => probQROM (C.G3 k pk (F (· == k) pk) (fin pk))) - (C.qEpsK + qs / 2 ^ C.P.lam))
      (EK C fun k pk => probQROM (C.qSimGame (C.override (· == k)) pk (F (· == k) pk) (fin pk)))
      (C.qR5 rt q qs) 1 := by
    intro t ht
    have := expect_mono_on (p := C.keyGen (S := Sig.empty)) keyGen_valid
      (f := fun kp => probQROM (C.G3 kp.1 kp.2 (F (· == kp.1) kp.2) (fin kp.2)))
      (g := fun kp => (1 + t) * probQROM (C.qSimGame (C.override (· == kp.1)) kp.2 (F (· == kp.1) kp.2) (fin kp.2))
        + ((C.qEpsK + qs / 2 ^ C.P.lam) + (1 + 1 / t) * (C.qR5 rt q qs * C.qR5 rt q qs * 1))) fun kp hk => by
        obtain ⟨x, h1, h2⟩ := hop_gate (fin := fin kp.2) hC (hF (· == kp.1) kp.2) hrt hk
        have := h2 t ht
        rw [hop_sim hC hk] at this
        grind
    rw [expect_add, expect_mul_left, expect_const] at this
    unfold EK; grind
  have b3 := t3.root hrt (EK_nn _) t5 (qR5_nn hrt)
  have b3' : (EK C fun k pk => probQROM (C.G3 k pk (F (· == k) pk) (fin pk))) ≤ C.qIdeal rt q qs η a ε := by
    rw [eI]; grind
  have t1 : Tri (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin pk)))
      (EK C fun k pk => probQROM (C.G2 k pk (F (· == k) pk) (fin pk))) (C.qR2 rt q qs g) 1 := by
    have := Tri.expect (C.keyGen (S := Sig.empty)) (h := fun _ => 1) fun kp =>
      hop_chal (fin := fin kp.2) hC (hF (· == kp.1) kp.2) hrt hg kp.1 kp.2
    rwa [expect_const] at this
  have u := treeStep_le hC.params (fun e => (hm e).1) h0 (qTreeAdv_trees (fin := fin) hF)
    (w := C.qIdeal rt q qs η a ε) (by rw [tree_lift]; exact b3')
  rw [tree_lift] at u
  have u2 := Rat.le_trans u (cc_step h0 (Rat.le_trans (EK_nn _) b3') hm h)
  have p := (hrt _ (Rat.le_trans (EK_nn _) u2)).1
  have p2 := qR2_nn (q := q) (qs := qs) hrt hg
  exact ⟨by unfold ccOmega; grind, t1.root hrt (EK_nn _) u2 p2⟩

end Faest
