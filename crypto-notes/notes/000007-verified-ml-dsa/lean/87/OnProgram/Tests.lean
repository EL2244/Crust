import OnProgram.Sample
import OnProgram.Sums
import OnProgram.FastMul
/-! Commitment, response, tests and hints. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

attribute [local irreducible] stream maskO sib toq matVec polysQ
theorem top.spec (a : Nat) (h : a < 8380417) : top.Does O [a] [] fun r _ => r = (a + 261887) / 523776 := by
  vc_start; vc
  all_goals omega
theorem high_eq {w : Vec} {p : Nat → Rq} (h : Coefs w 8 p) :
    high p = tab 1024 fun n => (rd w (2 * n) + 261887) / 523776 % 16 + 16 * ((rd w (2 * n + 1) + 261887) / 523776 % 16) := by
  rw [high, Pm.w1Encode_eq, Pm.pack_congr (g := fun n => (rd w n + 261887) / 523776 % 16) fun n hn => ?_,
    show 2048 = 2 * 1024 from rfl, pack_four _ _ fun _ => Nat.mod_lt _ (by decide)]
  obtain ⟨a, -⟩ := coef_at h (n := n) (by omega)
  rw [show coef (p (n / 256)) (n % 256) = flat p n from rfl, ← a, (high_low _ (h.bnd n)).1, Int.toNat_natCast]
theorem commit_to.spec (ct y w A mu rho : Vec) (k : Nat) (M : Mat) (hc : ct.size = 64) (hy : y.size = 1792) (hw : w.size = 2048)
    (hA : IsA A M) (hm : mu.size = 64) (hr : rho.size = 64) (hk : k ≤ 8192) :
    commit_to.Does O [k] [ct, y, w, A, mu, rho] fun _ out =>
      (out 0).toList = stream O .shake256 (mu.toList ++ high (matVec M (polysQ (maskO O rho.toList k)))) 64 ∧
      Coefs (out 1) 7 (polysQ (maskO O rho.toList k)) ∧ Coefs (out 2) 8 (matVec M (polysQ (maskO O rho.toList k))) := by
  have sA : A.size = 14336 := hA.size
  vc_start
  vc_step 1
  have h1 := (res_iff (k := 7)).1 h_mask
  vc_step 1
  have bw := h_famul.bnd
  have e := high_eq h_famul
  vc_for Fill b b₀ (fun n => (rd w (2 * n) + 261887) / 523776 % 16 + 16 * ((rd w (2 * n + 1) + 261887) / 523776 % 16)) n
  · exact Fill.start
  · vc
    exact inv.wr (by omega) (by omega)
  · vc
    refine ⟨?_, h1, h_famul⟩
    rw [xof_ct, e, (inv.is sz_b).toList]; rfl
theorem z_done {z : Vec} {g : Nat → Rq} {f : Nat} (sz : z.size = 1792)
    (h : ∀ n, n < 1792 → rd z n = (524288 + 8380417 - (flat g n).toNat) % 8380417)
    (k : f ≤ 5376 ∧ (f = 0 ↔ ∀ n, n < 1792 → 121 ≤ rd z n ∧ rd z n ≤ 1048455)) (r : Nat)
    (hr : r = (0 + 4294967296 - f) % 4294967296 / 2 ^ 31) : r = (failZ 0 (cent g)).or.toNat ∧
      (r = 0 → Bnd z (2 ^ 20) ∧ Is z 1792 fun n => (524288 - cent g n).toNat) := by
  have key := fun n (hn : n < 1792) => z_test (flat g n) (Sig.Polys.coef_range ..) _ (h n hn)
  have b : ∀ n, n < 1792 → rd z n < 8380417 := fun n hn => by rw [h n hn]; exact Nat.mod_lt _ (by decide)
  have e : f = 0 ↔ ∀ n, n < 1792 → ¬ 524168 - 0 ≤ (cent g n).natAbs := k.2.trans (forall_congr' fun n => forall_congr' fun hn => by
    have := b n hn
    rw [cent, ← (key n hn).1]; omega)
  refine ⟨hr.trans (neg_top (by omega) (e.trans ?_)), fun h0 => ?_⟩
  · rw [failZ, or_tab]; exact ⟨fun a ⟨n, x, y⟩ => a n x y, fun a n x y => a ⟨n, x, y⟩⟩
  · have no := e.1 (by omega)
    exact ⟨Bnd.of_lt (by decide) fun n hn => ((key n (by omega)).2 (no n (by omega))).1, sz, fun n hn => ((key n hn).2 (no n hn)).2⟩
theorem low_done {w : Vec} {g : Nat → Rq} {f : Nat} (h : Coefs w 8 g)
    (k : f ≤ 6144 ∧ (f = 0 ↔ ∀ n, n < 2048 → ¬ 261768 ≤ (lowBits 261888 (rd w n)).natAbs)) :
    (0 + 4294967296 - f) % 4294967296 / 2 ^ 31 = (failR g).or.toNat := by
  refine neg_top k.1 (k.2.trans ?_)
  rw [failR, or_tab]
  exact ⟨fun a ⟨n, x, y⟩ => a n x ((coef_at h x).1 ▸ y), fun a n x y => a ⟨n, x, (coef_at h x).1 ▸ y⟩⟩
theorem hinted.spec (h r t c : Vec) (p u : Nat → Rq) (C : Sig.NP Int) (hh : h.size = 2048) (hr : Coefs r 8 p) (ht : Hats t 8 u)
    (hc : IsC c C) : hinted.Does O [] [h, r, t, c] fun x out => x = bit (¬ hintOk (fun i => toq C * u i) p) ∧
      Is (out 0) 2048 fun n => (hint (fun i => toq C * u i) p (n / 256) (n % 256)).toNat := by
  have sr : r.size = 2048 := hr.size
  have st : t.size = 2048 := ht.size
  have sc : c.size = 256 := Hats.size hc
  have br := hr.bnd
  vc_start
  vc_step 1
  have bv := h_fcmul.bnd
  have sv := h_fcmul.size
  generalize hg : (fun i => toq C * u i) = g at *
  vc_step 2
  have b1 : Bnd v 8380417 := h_fadd.bnd (by decide) fun _ _ => Nat.mod_lt _ (by decide)
  vc_step 1
  have t1 := h_tops
  vc_step 2
  have hu : Is u 2048 fun n => (hint g p (n / 256) (n % 256)).toNat := h_differ.congr fun n hn => by
    obtain ⟨-, a2, a3⟩ := coef_at hr hn
    obtain ⟨-, c2, c3⟩ := coef_at h_fcmul hn
    have e1 := (t1.2 n hn).trans (congrArg (fun x => (x + 261887) / 523776) (h_fadd.2 n (by omega)))
    have e2 := h_tops.2 n hn
    rw [Nat.xor_comm]
    exact hint_val (flat p n) (flat g n) a3 c3 _ _ (e2.trans (by rw [← a2])) (e1.trans (by rw [← a2, ← c2, Nat.add_comm (rd r n)]))
  have bu : Bnd u 2 := hu.bnd (by decide) fun n _ => Nat.lt_succ_of_le (Bool.toNat_le _)
  have ef : f = 0 ↔ ∀ n, n < 2048 → (cent g n).natAbs < 261888 := h_far.2.trans (forall_congr' fun n => forall_congr' fun hn => by
    obtain ⟨c1, -, c3⟩ := coef_at h_fcmul hn
    rw [cent, ← c1]; have := bv n; unfold Sig.cmod; split <;> omega)
  have lf := h_far.1
  clear h_far h_differ h_tops t1 h_fadd
  vc_for Fill h h₀ (rd u) n
  · exact Fill.start
  · have := bu n
    vc
    exact inv.wr (by omega) rfl
  · vc
    refine ⟨?_, (inv.is (by omega)).congr hu.2⟩
    obtain ⟨i2, i3⟩ := h_total
    rw [sumN_same hu.2, ← weight_sum (hint g p) 8, ← Sig.Encode.weight_to] at i3
    have fin : ∀ m x, m ≤ 2048 → m = weight (hint g p) →
        x = (0 + 4294967296 - f) % 4294967296 ||| (75 + 4294967296 - m) % 4294967296 → x / 2 ^ 31 = bit (¬ hintOk g p) := by
      intro m x a b e
      have k : 2 ^ 31 ≤ x ↔ ¬ hintOk g p := by rw [e, or_top, hintOk, ← ef, ← b]; omega
      have l : x < 4294967296 := e ▸ or_lt (k := 32) rfl (by omega) (by omega)
      exact eq_bit (fun a => by have := k.2 a; omega) fun a => by have := mt k.1 a; omega
    exact fin _ _ i2 i3 rfl
end MlDsa.PCode
