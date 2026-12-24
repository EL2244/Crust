import OnProgram.FastArith
import OnProgram.FastTw
import OnProgram.FastBackA
/-! The inverse transform, two layers at a time. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

/-- r is p / 2^32 modulo q. -/
def Back.Quot (r p : Nat) : Prop := r * 4294967296 % 8380417 = p % 8380417
theorem mont_quot (p : Nat) (h : p < 4294967296 * 8380417) : mont.Does O [p] [] fun r _ => r < 16760834 ∧ Back.Quot r p :=
  mont.spec O p h
attribute [local irreducible] Pm.invTo in
open Back in
theorem backward_layers (a : Vec) (w : Nat → Nat) (sa : a.size = 256) (ba : Bnd a 16760834) (hw : ∀ i, i < 256 → Sc (rd a i) (w i)) :
    backward.Does O [] [a] fun _ out => Is (out 0) 256 (Pm.intt w) := by
  vc_start
  vc_for ∀ i, i < 256 → Sc (rd a i) (Pm.invTo w (2 * l) i) ∧ rd a i < 16760834 * 2 ^ (2 * l)
  · exact fun i hi => ⟨by rw [Nat.mul_zero, Pm.invTo]; exact hw i hi, by have := ba i; omega⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := all hi_l
    vc_step 2
    rw [a5]
    rw [← hh] at a1 a3 a4 inv ⊢
    vc_for Quad a (fun i x => Sc x (Pm.invTo w (2 * (l + 1)) i) ∧ x < 16760834 * (4 * h))
      (fun i x => Sc x (Pm.invTo w (2 * l) i) ∧ x < 16760834 * h) (4 * h * b) h (4 * h * b)
    · exact Quad.start inv (Nat.mul_zero _)
    · obtain ⟨s0, -, -, -, s1, s2⟩ := shape (l := l) (by omega) hi_b hh htop
      have p0 : 4 * h * b = 4 * (h * b) := Nat.mul_assoc ..
      vc_step 4
      have ez := hz.trans (twiddles.eq _ (by omega))
      have ey := hy.trans (twiddles.eq _ (by omega))
      have ex := hx.trans (twiddles.eq _ (by omega))
      rw [← hs] at inv
      vc_for Quad a (fun i x => Sc x (Pm.invTo w (2 * (l + 1)) i) ∧ x < 16760834 * (4 * h))
        (fun i x => Sc x (Pm.invTo w (2 * l) i) ∧ x < 16760834 * h) s h j
      · exact inv
      · obtain ⟨o0, o1, o2, o3⟩ := inv.old lo_j hi_j (by omega)
        have bb : Bnd a 1072693377 := inv.bnd sz_a (by decide) (fun _ _ c => by have := c.2; omega) fun _ _ c => by have := c.2; omega
        vc_step 4
        rw [← hr] at o0; rw [← ht] at o1; rw [← hu] at o2; rw [← hv] at o3
        have l0 := o0.2; have l1 := o1.2; have l2 := o2.2; have l3 := o3.2
        have ⟨n0, n1, n2, k⟩ : r < 1072693376 ∧ t < 1072693376 ∧ u < 1072693376 ∧ r + t + u + v < 16760834 * (4 * h) ∧
          33521668 ≤ 16760834 * (4 * h) ∧ s + 4 * h ≤ 256 := by omega
        vc_step 1
        vc_call mont_quot O _ (prod_lt (by omega) (by omega))
        have m0 := h_mont
        rw [he] at m0
        vc_step 1
        vc_call mont_quot O _ (prod_lt (by omega) (by omega))
        have m1 := h_mont
        rw [hf] at m1
        vc_step 3
        vc_call mont_quot O _ (prod_lt (by omega) (by omega))
        have m2 := h_mont
        rw [hu] at m2
        vc_step 2
        vc_call mont_quot O _ (prod_lt (by omega) (by omega))
        have m3 := h_mont
        rw [hf] at m3
        vc
        obtain ⟨f0, f1, f2, f3⟩ := two_at (l := l) (j := j) (by omega) hi_b hh htop w (by omega) (by omega) _ _ rfl rfl
        obtain ⟨g0, g1, g2, g3⟩ := fly o0.1 o1.1 o2.1 o3.1 n0 n1 n2 m0.1 ey ex ez m0.2 m1.2 m2.2 m3.2
        exact inv.step sz_a lo_j hi_j k.2.2 ⟨f0 ▸ g0, k.1⟩ ⟨f1 ▸ g1, Nat.lt_of_lt_of_le (Nat.add_lt_add m0.1 m1.1) k.2.1⟩
          ⟨f2 ▸ g2, Nat.lt_of_lt_of_le (Nat.lt_trans m2.1 (by decide)) k.2.1⟩ ⟨f3 ▸ g3, Nat.lt_of_lt_of_le (Nat.lt_trans m3.1 (by decide)) k.2.1⟩
      · vc
        exact inv.next (by rw [hs, Nat.mul_succ])
    · vc
      exact inv.done (by rw [hh] at a1 ⊢; exact a1)
    all_goals first | exact Nat.zero_le _ | omega
  · vc_for Quad a (fun i x => x % 8380417 = Pm.intt w i ∧ x < 33521668)
      (fun i x => Sc x (Pm.invTo w (2 * 3) i) ∧ x < 1072693376) 0 64 j
    · exact Quad.start (fun i hi => inv i hi) rfl
    · obtain ⟨o0, o1, o2, o3⟩ := inv.old lo_j (by omega) (by omega)
      have bb : Bnd a 1072693376 := inv.bnd sz_a (by decide) (fun _ _ c => by have := c.2; omega) fun _ _ c => c.2
      vc_step 4
      rw [← hr_2] at o0; rw [← ht_2] at o1
      rw [show j + 2 * 64 = j + 128 from rfl, ← hu_2] at o2
      rw [show j + 3 * 64 = j + 192 from rfl, ← hv_2] at o3
      have l0 := o0.2; have l1 := o1.2; have l2 := o2.2; have l3 := o3.2
      vc_step 1
      vc_call mont_quot O _ (prod_lt (by decide) (by omega))
      have m0 := h_mont
      rw [he_2] at m0
      vc_step 1
      vc_call mont_quot O _ (prod_lt (by decide) (by omega))
      have m1 := h_mont
      rw [hf_2] at m1
      vc_step 1
      vc_call mont_quot O _ (prod_lt (by decide) (by omega))
      have m4 := h_mont
      rw [hg] at m4
      vc_step 3
      vc_call mont_quot O _ (prod_lt (by decide) (by omega))
      have m2 := h_mont
      rw [hu_2] at m2
      vc_step 2
      vc_call mont_quot O _ (prod_lt (by decide) (by omega))
      have m3 := h_mont
      rw [hf_2] at m3
      vc
      obtain ⟨f0, f1, f2, f3⟩ := two_at (l := 3) (b := 0) (j := j) (h := 64) (top := 1) (by omega) (by decide) rfl rfl w (by omega)
        (by omega) _ _ rfl rfl
      rw [show Pm.zeta (2 * (1 - 0) + 1) = 3761513 from (zetas.eq 3 (by decide)).symm.trans (by decide +kernel),
        show Pm.zeta (2 * (1 - 0)) = 3765607 from (zetas.eq 2 (by decide)).symm.trans (by decide +kernel)] at f1 f3
      rw [show Pm.zeta (1 - 0) = 4808194 from (zetas.eq 1 (by decide)).symm.trans (by decide +kernel)] at f2 f3
      rw [show j + 2 * 64 = j + 128 from rfl, show j + 3 * 64 = j + 192 from rfl] at f0 f1 f2 f3
      obtain ⟨g0, g1, g2, g3⟩ := last o0.1 o1.1 o2.1 o3.1 l0 l1 l2 m0.1 m0.2 m1.2 m4.2 m2.2 m3.2
      exact inv.step sz_a lo_j (Nat.lt_of_lt_of_le hi_j (by decide)) (by decide)
        ⟨g0.trans (congrArg (8347681 * · % 8380417) f0.symm), Nat.lt_trans m4.1 (by decide)⟩
        ⟨g1.trans (congrArg (8347681 * · % 8380417) f1.symm), Nat.add_lt_add m0.1 m1.1⟩
        ⟨g2.trans (congrArg (8347681 * · % 8380417) f2.symm), Nat.lt_trans m2.1 (by decide)⟩
        ⟨g3.trans (congrArg (8347681 * · % 8380417) f3.symm), Nat.lt_trans m3.1 (by decide)⟩
    · have d := (inv.next rfl).done rfl
      vc_call fold.spec O _ (Bnd.of_lt (by decide) fun i hi => by have := (d i (by omega)).2; omega)
      vc_call lower.spec O _ h_fold.1
      vc
      exact ⟨by omega, fun i hi => ((h_lower.2 i (by omega)).trans (h_fold.2 i (by omega))).trans (d i hi).1⟩
theorem backward.spec (a : Vec) (p : Rq) (sa : a.size = 256) (ba : Bnd a 16760834)
    (h : ∀ k, k < 256 → rd a k * 4294967296 % 8380417 = Pm.hat p k) :
    backward.Does O [] [a] fun _ out => Coefs (out 0) 1 fun _ => p :=
  Proc.Does.mono (backward_layers O a (Pm.hat p) sa ba h) fun _ _ e => ⟨e.1, fun k hk => by
    have hk' : k < 256 := hk
    have t := Pm.intt_eq (Pm.hat p) (fun i _ => Nat.le_of_lt (Pm.hat_lt ..)) hk'
    rw [Pm.unhat_hat] at t
    show _ = (coef p (k % 256)).toNat
    rw [e.2 k hk', Nat.mod_eq_of_lt hk', ← t, Int.toNat_natCast]⟩
end MlDsa.PCode
