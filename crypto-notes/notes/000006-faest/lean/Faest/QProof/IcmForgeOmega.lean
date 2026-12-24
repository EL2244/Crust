import Faest.QProof.IcmForgeBase
import Faest.QProof.ConcreteA
/-! The chain from G1, averaged over the cipher. -/
namespace Faest.QI.Forge
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {d : Nat} {α : Type}

/-- `x ≤ ρ · y + a₂` at each level of the hybrid; a fraction `β` of the ciphers fails A5. -/
def omega (C : Ctx) (rt : Rat → Rat) (q : Tag → Nat) (qs : Nat) (η g ρ a₂ a ε β : Rat) : Rat :=
  rt (ρ ^ C.nh * (C.qIdeal rt q qs η a ε + C.nh * a₂)) + C.qR2 rt q qs g + rt β

section
variable {q : Tag → Nat} {qs : Nat} {rt : Rat → Rat} {F : C.QFam d α} {fin : C.Final α}

theorem tri3 (hC : C.OK) (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) (hrt : IsRoot rt) :
    Tri (probQROM ((C.qTreeAdv F fin).lift C.treeIdeal) - (C.qEpsK + qs / 2 ^ C.P.lam))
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
  rw [tree_lift]
  unfold G3 at this
  unfold EK; grind

theorem tri1 (hC : C.OK) (hF : ∀ sel pk, C.QBnd (F sel pk) q qs) (hrt : IsRoot rt) {g} (hg : C.Unguessable g) :
    Tri (EK C fun k pk => probQROM (C.G1 k pk (F (· == k) pk) (fin pk)))
      (probQROM ((C.qTreeAdv F fin).lift C.treeReal)) (C.qR2 rt q qs g) 1 := by
  have := Tri.expect (C.keyGen (S := Sig.empty)) (h := fun _ => 1) fun kp =>
    hop_chal (fin := fin kp.2) hC (hF (· == kp.1) kp.2) hrt hg kp.1 kp.2
  rw [expect_const] at this
  rw [tree_lift]
  exact this
end

theorem icm_tri {κ n} {f g : Cipher κ n → Rat} {e c : Rat} (h : ∀ E, Tri (f E - e) (g E) c 1) :
    Tri (icm f - e) (icm g) c 1 := by
  intro t ht
  have := expect_mono (idealCipher κ n) (f := f) (g := fun E => (1 + t) * g E + ((1 + 1 / t) * (c * c * 1) + e))
    fun E => by have := h E t ht; grind
  rw [expect_add, expect_mul_left, expect_const] at this
  unfold icm; grind

theorem icm_lin {κ n} {s f g : Cipher κ n → Rat} {u v w z ε a : Rat} (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 < z)
    (h : ∀ E, s E ≤ u + v * (w * f E + g E) / z) (hf : icm f ≤ ε) (hg : icm g ≤ a) :
    icm s ≤ u + v * (w * ε + a) / z := by
  have := expect_mono (idealCipher κ n) (f := s) (g := fun E => u + (v * z⁻¹ * w * f E + v * z⁻¹ * g E))
    fun E => by have := h E; rw [Rat.div_def] at this; grind
  rw [expect_add, expect_add, expect_mul_left, expect_mul_left, expect_const] at this
  have p : 0 ≤ v * z⁻¹ := Rat.mul_nonneg hv (Rat.le_of_lt (Rat.inv_pos.2 hz))
  have a1 := Rat.mul_le_mul_of_nonneg_left hf (Rat.mul_nonneg p hw)
  have a2 := Rat.mul_le_mul_of_nonneg_left hg p
  rw [Rat.div_def]; unfold icm at *; grind

theorem omega_abs {κ n} {s f g G : Cipher κ n → Rat} {P : Nat → Cipher κ n → Rat} {rt} (hrt : IsRoot rt)
    {u v w z ε a e r5 r2 ρ a₂ β : Rat} {j : Nat} {bad : Cipher κ n → Bool}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 < z) (h5 : 0 ≤ r5) (p2 : 0 ≤ r2) (h1 : 1 ≤ ρ) (h2 : 0 ≤ a₂)
    (s0 : ∀ E, 0 ≤ s E) (P0 : ∀ E, 0 ≤ P 0 E) (G1 : ∀ E, G E ≤ 1)
    (hs : ∀ E, s E ≤ u + v * (w * f E + g E) / z) (hf : icm f ≤ ε) (hg : icm g ≤ a)
    (h3 : ∀ E, Tri (P j E - e) (s E) r5 1) (hc : ∀ l < j, icm (P l) ≤ ρ * icm (P (l + 1)) + a₂)
    (hb : icm (fun E => if bad E then 1 else 0) ≤ β) (ht : ∀ E, bad E = false → Tri (G E) (P 0 E) r2 1) :
    let ω := rt (ρ ^ j * (e + (rt (u + v * (w * ε + a) / z) + r5) ^ 2 + j * a₂)) + r2 + rt β
    0 < ω ∧ icm G ≤ ω ^ 2 := by
  have b3 := (icm_tri h3).root hrt (expect_nonneg _ s0) (icm_lin hv hw hz hs hf hg) h5
  have ch := chain_le (P := fun l => icm (P l)) (a := fun _ => a₂) h1 (fun _ => h2) j fun l hl => by
    have := hc l hl
    have := Rat.mul_le_mul_of_nonneg_right h1 h2
    grind
  have u2 := Rat.le_trans ch (Rat.mul_le_mul_of_nonneg_left
    (show _ ≤ e + (rt (u + v * (w * ε + a) / z) + r5) ^ 2 + j * a₂ by
      have := cc_sumTo (f := fun _ => a₂) (n := j) fun _ _ => Rat.le_refl
      grind) (Rat.pow_nonneg (by grind)))
  have r0 : 0 ≤ icm (P 0) := expect_nonneg _ P0
  have t1 := icm_tri (e := 0) (c := r2) (f := fun E => G E + -1 * if bad E then 1 else 0) (g := P 0) fun E => by
    cases e : bad E
    · exact (ht E e).left (by simp only [Bool.false_eq_true, ite_false]; grind)
    · refine Tri.of_le' ?_ (P0 E) (by decide)
      have := G1 E
      have := P0 E
      simp only [ite_true]; grind
  have k := t1.root hrt r0 u2 p2
  unfold icm at k hb ⊢
  rw [expect_add, expect_mul_left] at k
  have β0 : 0 ≤ β := Rat.le_trans (expect_nonneg _ fun E => by split <;> decide) hb
  have ⟨y1, y2⟩ := hrt β β0
  have x1 := (hrt _ (Rat.le_trans r0 u2)).1
  generalize rt (ρ ^ j * (e + (rt (u + v * (w * ε + a) / z) + r5) ^ 2 + j * a₂)) = x at *
  have m := Rat.mul_nonneg (show 0 ≤ x + r2 by grind) (Rat.le_of_lt y1)
  exact ⟨by grind, by grind⟩

theorem avg_omega (hC : C.OK) {F : (E : C.Ciph) → (C.withE E).QFam d α} {fin : (D : Ctx) → D.Final α} {q qs}
    (hF : ∀ E sel pk, (C.withE E).QBnd (F E sel pk) q qs) {rt} (hrt : IsRoot rt) {η g ρ a₂ a ε β : Rat}
    (h0 : 0 ≤ η) (hρ : (1 + η) * C.qRho < 1) (h1 : 1 ≤ ρ) (h2 : 0 ≤ a₂) (hg0 : 0 ≤ g)
    {bad : C.Ciph → Bool} (hb : icm (fun E => if bad E then 1 else 0) ≤ β)
    (hg : ∀ E, bad E = false → (C.withE E).Unguessable g)
    (hmu : ∀ l < C.nh,
      icm (fun E => probQROM (((C.withE E).qMuAdv ((C.withE E).qTreeAdv (F E) (fin _)) l).lift ((C.withE E).muOracle true))) ≤
      ρ * icm (fun E => probQROM (((C.withE E).qMuAdv ((C.withE E).qTreeAdv (F E) (fin _)) l).lift
        ((C.withE E).muOracle false))) + a₂)
    (hprg : icm (fun E => (C.withE E).advQPrg η ((C.withE E).qPrgAdv (F E) (fin _))) ≤ a)
    (hε : icm (fun E => avg fun x => avg fun y => ind (∀ k, (C.withE E).validKey ⟨x, y⟩ k = false) *
      probQROM ((C.withE E).G6 ⟨x, y⟩ (F E (fun _ => false) ⟨x, y⟩) (fin _ ⟨x, y⟩))) ≤ ε) :
    0 < omega C rt q qs η g ρ a₂ a ε β ∧
    icm (fun E => EK (C.withE E) fun k pk => probQROM ((C.withE E).G1 k pk (F E (· == k) pk) (fin _ pk))) ≤
      omega C rt q qs η g ρ a₂ a ε β ^ 2 := by
  have ok := fun E => Ideal.Forge.ok_withE hC E
  have n : ∀ k : Nat, (0 : Rat) ≤ k := fun _ => Rat.natCast_nonneg
  refine omega_abs hrt (u := C.epsMult qs) (v := 16 * (C.P.lam + 1) / 3) (w := 1 + η) (z := 1 - (1 + η) * C.qRho)
    (e := C.qEpsK + qs / 2 ^ C.P.lam) (r5 := C.qR5 rt q qs) (r2 := C.qR2 rt q qs g) (j := C.nh)
    (P := fun l E => probQROM (((C.withE E).qTreeAdv (F E) (fin _)).lift ((C.withE E).hybHandler l)))
    (by have := n C.P.lam; grind) (by grind) (by grind) (qR5_nn hrt)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (n _))
      (Rat.add_nonneg (Rat.add_nonneg (rt_pos hrt (qdiv_nn (Rat.mul_nonneg (n _) hg0) _))
        (rt_pos hrt (qdiv_nn (n _) _))) (rt_pos hrt (qdiv_nn (n _) _)))) h1 h2
    (fun E => EK_nn _) (fun E => probQROM_nonneg _) (fun E => expect_le _ fun _ => probQROM_le_one _)
    (fun E => sim_bound (C := C.withE E) (fin := fin _) (ok E) (hF E) h0 hρ Rat.le_refl) hε hprg
    (fun E => ?_) (fun l hl => ?_) hb fun E e => ?_
  · have := tri3 (C := C.withE E) (fin := fin _) (ok E) (hF E) hrt
    rw [← qhyb_last] at this
    exact this
  · have := hmu l hl
    rw [funext fun E => qMuAdv_real (C := C.withE E) (ok E).params ((C.withE E).qTreeAdv (F E) (fin _)) (h := l) hl,
      funext fun E => qMuAdv_ideal (C := C.withE E) (ok E).params ((C.withE E).qTreeAdv (F E) (fin _)) l] at this
    exact this
  · have := tri1 (C := C.withE E) (fin := fin _) (ok E) (hF E) hrt (hg E e)
    rw [← qhyb_zero (ok E).params] at this
    exact this

end Faest.QI.Forge
