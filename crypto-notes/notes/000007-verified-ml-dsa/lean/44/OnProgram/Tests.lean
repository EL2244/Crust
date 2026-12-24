import OnProgram.Sample
import OnProgram.Sums
import OnProgram.FastMul
/-! Commitment, response, tests and hints. -/
namespace MlDsa.PCode
open MlDsa.Pf hiding sib
open MlDsa.Lang MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

attribute [local irreducible] stream maskO sib toq matVec polysQ
theorem top.spec (a : Nat) (h : a < 8380417) : top.Does O [a] [] fun r _ => r = (a + 95231) / 190464 := by
  have k := top_44 a _ h rfl
  vc_start; vc
  all_goals omega
theorem high_eq {w : Vec} {p : Nat → Rq} (h : Coefs w 4 p) : high p = Spec.pack 6 1024 fun n => (rd w n + 95231) / 190464 % 44 := by
  rw [high, Pm.w1Encode_eq, Pm.pack_congr (g := fun n => (rd w n + 95231) / 190464 % 44) fun n hn => ?_]
  obtain ⟨a, -⟩ := coef_at h (n := n) (by omega)
  rw [show coef (p (n / 256)) (n % 256) = flat p n from rfl, ← a, (high_low _ (h.bnd n)).1, Int.toNat_natCast, Nat.mod_mod]
theorem commit_to.spec (ct y w A mu rho : Vec) (k : Nat) (M : Mat) (hc : ct.size = 32) (hy : y.size = 1024) (hw : w.size = 1024)
    (hA : IsA A M) (hm : mu.size = 64) (hr : rho.size = 64) (hk : k ≤ 8192) :
    commit_to.Does O [k] [ct, y, w, A, mu, rho] fun _ out =>
      (out 0).toList = stream O .shake256 (mu.toList ++ high (matVec M (polysQ (maskO O rho.toList k)))) 32 ∧
      Coefs (out 1) 4 (polysQ (maskO O rho.toList k)) ∧ Coefs (out 2) 4 (matVec M (polysQ (maskO O rho.toList k))) := by
  have sA : A.size = 4096 := hA.size
  vc_start
  vc_step 1
  have h1 := (res_iff (k := 4)).1 h_mask
  vc_step 1
  have bw := h_famul.bnd
  have e := high_eq h_famul
  vc_step 1
  have t1 := h_tops
  vc_call wrap44.spec O _ sz_v (t1.bnd (by decide) fun n _ => by have := bw n; omega)
  have t2 : Is v 1024 fun n => (rd w n + 95231) / 190464 % 44 := h_wrap44.congr fun n hn => congrArg (· % 44) (t1.2 n hn)
  vc_call pack.spec O _ _ 6 (by decide) (by omega) (by simp only [size_zeros]; omega) (t2.bnd (by decide) fun _ _ => by omega)
  vc
  refine ⟨?_, h1, h_famul⟩
  rw [xof_ct, e, h_pack, sz_v, Pm.pack_congr t2.2]
theorem z_done {z : Vec} {g : Nat → Rq} {f : Nat} (sz : z.size = 1024)
    (h : ∀ n, n < 1024 → rd z n = (131072 + 8380417 - (flat g n).toNat) % 8380417)
    (k : f ≤ 3072 ∧ (f = 0 ↔ ∀ n, n < 1024 → 79 ≤ rd z n ∧ rd z n ≤ 262065)) (r : Nat)
    (hr : r = (0 + 4294967296 - f) % 4294967296 / 2 ^ 31) : r = (failZ 0 (cent g)).or.toNat ∧
      (r = 0 → Bnd z (2 ^ 18) ∧ Is z 1024 fun n => (131072 - cent g n).toNat) := by
  have key := fun n (hn : n < 1024) => z_test (flat g n) (Sig.Polys.coef_range ..) _ (h n hn)
  have b : ∀ n, n < 1024 → rd z n < 8380417 := fun n hn => by rw [h n hn]; exact Nat.mod_lt _ (by decide)
  have e : f = 0 ↔ ∀ n, n < 1024 → ¬ 130994 - 0 ≤ (cent g n).natAbs := k.2.trans (forall_congr' fun n => forall_congr' fun hn => by
    have := b n hn
    rw [cent, ← (key n hn).1]; omega)
  refine ⟨hr.trans (neg_top (by omega) (e.trans ?_)), fun h0 => ?_⟩
  · rw [failZ, or_tab]; exact ⟨fun a ⟨n, x, y⟩ => a n x y, fun a n x y => a ⟨n, x, y⟩⟩
  · have no := e.1 (by omega)
    exact ⟨Bnd.of_lt (by decide) fun n hn => ((key n (by omega)).2 (no n (by omega))).1, sz, fun n hn => ((key n hn).2 (no n hn)).2⟩
theorem low_done {w : Vec} {g : Nat → Rq} {f : Nat} (h : Coefs w 4 g)
    (k : f ≤ 3072 ∧ (f = 0 ↔ ∀ n, n < 1024 → ¬ 95154 ≤ (lowBits 95232 (rd w n)).natAbs)) :
    (0 + 4294967296 - f) % 4294967296 / 2 ^ 31 = (failR g).or.toNat := by
  refine neg_top k.1 (k.2.trans ?_)
  rw [failR, or_tab]
  exact ⟨fun a ⟨n, x, y⟩ => a n x ((coef_at h x).1 ▸ y), fun a n x y => a ⟨n, x, (coef_at h x).1 ▸ y⟩⟩
theorem hinted.spec (h r t c : Vec) (p u : Nat → Rq) (C : Sig.NP Int) (hh : h.size = 1024) (hr : Coefs r 4 p) (ht : Hats t 4 u)
    (hc : IsC c C) : hinted.Does O [] [h, r, t, c] fun x out => x = bit (¬ hintOk (fun i => toq C * u i) p) ∧
      Is (out 0) 1024 fun n => (hint (fun i => toq C * u i) p (n / 256) (n % 256)).toNat := by
  have sr : r.size = 1024 := hr.size
  have st : t.size = 1024 := ht.size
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
  vc_step 1
  have t2 := h_tops
  vc_call wrap44.spec O _ sz_u (t1.bnd (by decide) fun n _ => by have := b1 n; omega)
  have w1 := h_wrap44
  vc_call wrap44.spec O _ sz_v (t2.bnd (by decide) fun n _ => by have := br n; omega)
  have w2 := h_wrap44
  vc_step 1
  have hu : Is u 1024 fun n => (hint g p (n / 256) (n % 256)).toNat := h_differ.congr fun n hn => by
    obtain ⟨-, a2, a3⟩ := coef_at hr hn
    obtain ⟨-, c2, c3⟩ := coef_at h_fcmul hn
    have e1 := (t1.2 n hn).trans (congrArg (fun x => (x + 95231) / 190464) (h_fadd.2 n (by omega)))
    have e2 := t2.2 n hn
    rw [Nat.xor_comm, w1.2 n hn, w2.2 n hn]
    exact hint_val (flat p n) (flat g n) a3 c3 _ _ (e2.trans (by rw [← a2])) (e1.trans (by rw [← a2, ← c2, Nat.add_comm (rd r n)]))
  have bu : Bnd u 2 := hu.bnd (by decide) fun n _ => Nat.lt_succ_of_le (Bool.toNat_le _)
  have ef : f = 0 ↔ ∀ n, n < 1024 → (cent g n).natAbs < 95232 := h_far.2.trans (forall_congr' fun n => forall_congr' fun hn => by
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
    rw [sumN_same hu.2, ← weight_sum (hint g p) 4, ← Sig.Encode.weight_to] at i3
    have fin : ∀ m x, m ≤ 1024 → m = weight (hint g p) →
        x = (0 + 4294967296 - f) % 4294967296 ||| (80 + 4294967296 - m) % 4294967296 → x / 2 ^ 31 = bit (¬ hintOk g p) := by
      intro m x a b e
      have k : 2 ^ 31 ≤ x ↔ ¬ hintOk g p := by rw [e, or_top, hintOk, ← ef, ← b]; omega
      have l : x < 4294967296 := e ▸ or_lt (k := 32) rfl (by omega) (by omega)
      exact eq_bit (fun a => by have := k.2 a; omega) fun a => by have := mt k.1 a; omega
    exact fin _ _ i2 i3 rfl
end MlDsa.PCode
