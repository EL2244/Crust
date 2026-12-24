import OnProgram.Joint
/-! The joint product and the joint key. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

attribute [local irreducible] stream sib toq polysQ jointOf unpacked
theorem lows_joint.spec (w v s c : Vec) (p : Nat → Rq) (sv : Nat → Int) (ct : Bytes) (hw : Coefs w 6 p) (hv : v.size = 1536)
    (hs : Hats s 6 (polysQ (jointOf sv))) (bs : ∀ n, -11 ≤ sv n ∧ sv n ≤ 11) (hc : IsC c (sib O ct)) :
    lows_joint.Does O [] [w, v, s, c] fun r out => r = (failR fun i => p i - toq (sib O ct) * polysQ sv (5 + i)).or.toNat ∧
      (Coefs (out 0) 6 fun i => p i - toq (sib O ct) * polysQ sv (5 + i)) ∧
      Low (slice (out 1) 0 1280) fun i => toq (sib O ct) * polysQ sv i := by
  have sw : w.size = 1536 := hw.size
  have ss : s.size = 1536 := hs.size
  have sc : c.size = 256 := Hats.size hc
  have bw := hw.bnd
  vc_start
  vc_step 1
  have bv := h_fcmul.bnd
  have b0 : Bnd (slice v 0 1280) 8380417 := bv.slice
  have b1 : Bnd (slice w 0 1280) 8380417 := bw.slice
  vc_step 1
  vc_call lower.spec O _ (h_lift11.bnd (by decide) fun i _ => by have := b0 i; omega)
  have k := is_mod h_lift11 h_lower
  have b2 := k.bnd (L := 8380417) (by decide) fun _ _ => Nat.mod_lt _ (by decide)
  have d := fun n (hn : n < 1280) => decode O ct bs hn ((k.2 n hn).trans (congrArg (fun x => (x + 2098176) % 8380417)
    ((rd_slice_lt hn).trans ((congrArg _ (Nat.zero_add n)).trans (coef_at h_fcmul (by omega)).2.1))))
  vc_step 1
  vc_call fold.spec O _ (h_high11.bnd (by decide) fun i _ => by have := b1 i; omega)
  generalize hg : (fun i => p i - toq (sib O ct) * polysQ sv (5 + i)) = g
  have fg : ∀ n, flat g n = (flat p n - flat (fun i => toq (sib O ct) * polysQ sv (5 + i)) n) % 8380417 := fun n => by
    rw [← hg]; exact Sig.Polys.coef_sub ..
  obtain ⟨X, hX⟩ : ∃ X, X = splice (splice w 0 w'_0) 0 w' := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = splice (splice v 0 v'_0) 0 v' := ⟨_, rfl⟩
  have sX : X.size = 1536 := by rw [hX, size_splice, size_splice, sw]
  have sY : Y.size = 1536 := by rw [hY, size_splice, size_splice, sz_v]
  have x1 : ∀ n, n < 1280 → rd X n < 16760834 ∧ rd X n % 8380417 = (flat g n).toNat := fun n hn => by
    have e : rd w'_0 n = rd (slice w 0 1280) n + 8381441 - rd v' n / 2048 := h_high11.2 n hn
    have f := h_fold.2 n (by omega)
    have a := coef_at hw (n := n) (by omega)
    have := d n hn
    rw [rd_slice_lt hn, Nat.zero_add] at e
    rw [hX, rd_splice_in (by omega) (by omega) (by rw [size_splice]; omega), Nat.sub_zero, fg]
    exact ⟨h_fold.1 n, by omega⟩
  have x2 : ∀ n, rd (slice X 1280 256) n = rd (slice w 1280 256) n := fun n => by
    rw [hX, slice_splice_out (by omega), slice_splice_out (by omega)]
  have y2 : ∀ n, rd (slice Y 1280 256) n = rd (slice v 1280 256) n := fun n => by
    rw [hY, slice_splice_out (by omega), slice_splice_out (by omega)]
  have y1 : slice Y 0 1280 = v' := by rw [hY]; exact slice_splice_same sz_v' (by rw [size_splice]; omega)
  rw [← hX, ← hY]
  clear hX hY h_fold h_high11 h_lower h_lift11
  vc_call minus.spec O _ _ (by rw [size_slice (by omega), size_slice (by omega)]) (fun n => by rw [x2]; exact bw.slice n)
    (fun n => by rw [y2]; exact bv.slice n)
  have all : ∀ n, n < 1536 → rd (splice X 1280 w') n < 16760834 ∧ rd (splice X 1280 w') n % 8380417 = (flat g n).toNat := fun n hn => by
    by_cases c : n < 1280
    · rw [rd_splice_out (.inl c)]; exact x1 n c
    · have e : rd w' (n - 1280) = rd (slice X 1280 256) (n - 1280) + 8380417 - rd (slice Y 1280 256) (n - 1280) :=
        h_minus.2 _ (by rw [size_slice (by omega)]; omega)
      have a := coef_at hw (n := n) (by omega)
      have b := coef_at h_fcmul (n := n) (by omega)
      have l : flat (fun i => toq (sib O ct) * polysQ (jointOf sv) i) n = flat (fun i => toq (sib O ct) * polysQ sv (5 + i)) n := by
        simp only [flat, show n / 256 = 5 by omega, joint_last]
      rw [x2, y2, rd_slice_lt (by omega), rd_slice_lt (by omega), show 1280 + (n - 1280) = n by omega] at e
      rw [rd_splice_in (by omega) (by omega) (by omega), fg, ← l]
      omega
  vc_call lower.spec O _ (Bnd.of_lt (by decide) fun n hn => (all n (by rw [size_splice] at hn; omega)).1)
  have h1 : Coefs w 6 g := ⟨sz_w, fun n hn => (h_lower.2 n (by rw [size_splice]; omega)).trans (all n hn).2⟩
  have b3 := h1.bnd
  vc
  exact ⟨low_done h1 h_lowfails, h1, y1 ▸ ⟨sz_v', fun n hn => (d n hn).2.1⟩⟩
theorem secrets.spec (s x sk : Vec) (hs : s.size = 1536) (hk : sk.size = 4032) (bk : Bnd sk 256) (hx : x = slice sk 128 1408) :
    secrets.Does O [] [s, x] fun _ out => Hats (out 0) 6 (polysQ (jointOf (unpacked 4 4 sk.toList 128))) := by
  have sx : x.size = 1408 := hx ▸ size_slice (by omega)
  have bx : Bnd x 256 := hx ▸ bk.slice
  have b1 : Bnd (slice x 0 640) 256 := bx.slice
  have b2 : Bnd (slice x 640 768) 256 := bx.slice
  vc_start
  vc_step 1
  obtain ⟨u1, c1⟩ := h_unpack4
  vc_step 1
  obtain ⟨u2, c2⟩ := h_unpack4
  have c3 : Bnd (slice s 0 1280) (2 ^ 4) := c2.slice
  vc_step 1
  have e1 : ∀ n, n < 1280 → (rd t n : Int) = 4 - unpacked 4 4 sk.toList 128 n := fun n hn => by
    rw [u1.2 n (by simpa using hn), hx, slice_slice (by omega), toList_slice, Pm.unpack_slice (by omega), unpacked_eq,
      Nat.add_zero]; omega
  have e2 : ∀ n, n < 1536 → (rd s n : Int) = 4 - unpacked 4 4 sk.toList 128 (1280 + n) := fun n hn => by
    rw [u2.2 n (by omega), hx, slice_slice (by omega), toList_slice, Pm.unpack_slice (by omega), unpacked_eq,
      unpack_shift (k := 1280) _ _ _ (by decide)]; omega
  have sm := unpacked_small sk.toList 128
  generalize unpacked 4 4 sk.toList 128 = g at *
  obtain ⟨X, hX⟩ : ∃ X, X = splice s 0 s' := ⟨_, rfl⟩
  have sX : X.size = 1536 := by rw [hX, size_splice, sz_s]
  have x1 : ∀ n, n < 1280 → rd X n < 16760834 ∧ rd X n % 8380417 = (jointOf g n % 8380417).toNat := fun n hn => by
    have e : rd s' n = 8388613 - rd t n - rd (slice s 0 1280) n * 2048 := h_joint.2 n hn
    have := e1 n hn; have := e2 n (by omega); have := sm n; have := sm (1280 + n)
    rw [rd_slice_lt hn, Nat.zero_add] at e
    rw [hX, rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, jointOf, if_pos hn]
    omega
  have x2 : ∀ n, rd (slice X 1280 256) n = rd (slice s 1280 256) n := fun n => by rw [hX, slice_splice_out (by omega)]
  rw [← hX]
  clear hX h_joint
  vc_call turn.spec O _ 4 (fun n => by rw [x2]; exact (c2.mono (by decide)).slice n) (by decide)
  have all : ∀ n, n < 1536 → rd (splice X 1280 s') n < 16760834 ∧
      rd (splice X 1280 s') n % 8380417 = (jointOf g n % 8380417).toNat := fun n hn => by
    by_cases c : n < 1280
    · rw [rd_splice_out (.inl c)]; exact x1 n c
    · have e : rd s' (n - 1280) = 4 + 8380417 - rd (slice X 1280 256) (n - 1280) := h_turn.2 _ (by rw [size_slice (by omega)]; omega)
      have := e2 n hn; have := sm (1280 + n)
      rw [x2, rd_slice_lt (by omega), show 1280 + (n - 1280) = n by omega] at e
      rw [rd_splice_in (by omega) (by omega) (by omega), jointOf, if_neg c]
      omega
  vc_call lower.spec O _ (Bnd.of_lt (by decide) fun n hn => (all n (by rw [size_splice] at hn; omega)).1)
  have h1 : Coefs s 6 (polysQ (jointOf g)) :=
    (res_iff (k := 6)).1 ⟨sz_s, fun n hn => (h_lower.2 n (by rw [size_splice]; omega)).trans (all n hn).2⟩
  vc
  exact h_fntts
end MlDsa.PCode
