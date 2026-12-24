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
theorem lows_joint.spec (w v s c : Vec) (p : Nat → Rq) (sv : Nat → Int) (ct : Bytes) (hw : Coefs w 8 p) (hv : v.size = 2048)
    (hs : Hats s 8 (polysQ (jointOf sv))) (bs : ∀ n, -11 ≤ sv n ∧ sv n ≤ 11) (hc : IsC c (sib O ct)) :
    lows_joint.Does O [] [w, v, s, c] fun r out => r = (failR fun i => p i - toq (sib O ct) * polysQ sv (7 + i)).or.toNat ∧
      (Coefs (out 0) 8 fun i => p i - toq (sib O ct) * polysQ sv (7 + i)) ∧
      Low (slice (out 1) 0 1792) fun i => toq (sib O ct) * polysQ sv i := by
  have sw : w.size = 2048 := hw.size
  have ss : s.size = 2048 := hs.size
  have sc : c.size = 256 := Hats.size hc
  have bw := hw.bnd
  vc_start
  vc_step 1
  have bv := h_fcmul.bnd
  have b0 : Bnd (slice v 0 1792) 8380417 := bv.slice
  have b1 : Bnd (slice w 0 1792) 8380417 := bw.slice
  vc_step 1
  vc_call lower.spec O _ (h_lift11.bnd (by decide) fun i _ => by have := b0 i; omega)
  have k := is_mod h_lift11 h_lower
  have b2 := k.bnd (L := 8380417) (by decide) fun _ _ => Nat.mod_lt _ (by decide)
  have d := fun n (hn : n < 1792) => decode O ct bs hn ((k.2 n hn).trans (congrArg (fun x => (x + 2098176) % 8380417)
    ((rd_slice_lt hn).trans ((congrArg _ (Nat.zero_add n)).trans (coef_at h_fcmul (by omega)).2.1))))
  vc_step 1
  vc_call fold.spec O _ (h_high11.bnd (by decide) fun i _ => by have := b1 i; omega)
  generalize hg : (fun i => p i - toq (sib O ct) * polysQ sv (7 + i)) = g
  have fg : ∀ n, flat g n = (flat p n - flat (fun i => toq (sib O ct) * polysQ sv (7 + i)) n) % 8380417 := fun n => by
    rw [← hg]; exact Sig.Polys.coef_sub ..
  obtain ⟨X, hX⟩ : ∃ X, X = splice (splice w 0 w'_0) 0 w' := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = splice (splice v 0 v'_0) 0 v' := ⟨_, rfl⟩
  have sX : X.size = 2048 := by rw [hX, size_splice, size_splice, sw]
  have sY : Y.size = 2048 := by rw [hY, size_splice, size_splice, sz_v]
  have x1 : ∀ n, n < 1792 → rd X n < 16760834 ∧ rd X n % 8380417 = (flat g n).toNat := fun n hn => by
    have e : rd w'_0 n = rd (slice w 0 1792) n + 8381441 - rd v' n / 2048 := h_high11.2 n hn
    have f := h_fold.2 n (by omega)
    have a := coef_at hw (n := n) (by omega)
    have := d n hn
    rw [rd_slice_lt hn, Nat.zero_add] at e
    rw [hX, rd_splice_in (by omega) (by omega) (by rw [size_splice]; omega), Nat.sub_zero, fg]
    exact ⟨h_fold.1 n, by omega⟩
  have x2 : ∀ n, rd (slice X 1792 256) n = rd (slice w 1792 256) n := fun n => by
    rw [hX, slice_splice_out (by omega), slice_splice_out (by omega)]
  have y2 : ∀ n, rd (slice Y 1792 256) n = rd (slice v 1792 256) n := fun n => by
    rw [hY, slice_splice_out (by omega), slice_splice_out (by omega)]
  have y1 : slice Y 0 1792 = v' := by rw [hY]; exact slice_splice_same sz_v' (by rw [size_splice]; omega)
  rw [← hX, ← hY]
  clear hX hY h_fold h_high11 h_lower h_lift11
  vc_call minus.spec O _ _ (by rw [size_slice (by omega), size_slice (by omega)]) (fun n => by rw [x2]; exact bw.slice n)
    (fun n => by rw [y2]; exact bv.slice n)
  have all : ∀ n, n < 2048 → rd (splice X 1792 w') n < 16760834 ∧ rd (splice X 1792 w') n % 8380417 = (flat g n).toNat := fun n hn => by
    by_cases c : n < 1792
    · rw [rd_splice_out (.inl c)]; exact x1 n c
    · have e : rd w' (n - 1792) = rd (slice X 1792 256) (n - 1792) + 8380417 - rd (slice Y 1792 256) (n - 1792) :=
        h_minus.2 _ (by rw [size_slice (by omega)]; omega)
      have a := coef_at hw (n := n) (by omega)
      have b := coef_at h_fcmul (n := n) (by omega)
      have l : flat (fun i => toq (sib O ct) * polysQ (jointOf sv) i) n = flat (fun i => toq (sib O ct) * polysQ sv (7 + i)) n := by
        simp only [flat, show n / 256 = 7 by omega, joint_last]
      rw [x2, y2, rd_slice_lt (by omega), rd_slice_lt (by omega), show 1792 + (n - 1792) = n by omega] at e
      rw [rd_splice_in (by omega) (by omega) (by omega), fg, ← l]
      omega
  vc_call lower.spec O _ (Bnd.of_lt (by decide) fun n hn => (all n (by rw [size_splice] at hn; omega)).1)
  have h1 : Coefs w 8 g := ⟨sz_w, fun n hn => (h_lower.2 n (by rw [size_splice]; omega)).trans (all n hn).2⟩
  have b3 := h1.bnd
  vc
  exact ⟨low_done h1 h_lowfails, h1, y1 ▸ ⟨sz_v', fun n hn => (d n hn).2.1⟩⟩
theorem secrets.spec (s x sk : Vec) (hs : s.size = 2048) (hk : sk.size = 4896) (bk : Bnd sk 256) (hx : x = slice sk 128 1440) :
    secrets.Does O [] [s, x] fun _ out => Hats (out 0) 8 (polysQ (jointOf (unpacked 3 2 sk.toList 128))) := by
  have sx : x.size = 1440 := hx ▸ size_slice (by omega)
  have bx : Bnd x 256 := hx ▸ bk.slice
  have b1 : Bnd (slice x 0 672) 256 := bx.slice
  have b2 : Bnd (slice x 672 768) 256 := bx.slice
  vc_start
  vc_step 1
  obtain ⟨u1, c1⟩ := h_unpack3
  vc_step 1
  obtain ⟨u2, c2⟩ := h_unpack3
  have c3 : Bnd (slice s 0 1792) (2 ^ 3) := c2.slice
  vc_step 1
  have e1 : ∀ n, n < 1792 → (rd t n : Int) = 2 - unpacked 3 2 sk.toList 128 n := fun n hn => by
    rw [u1.2 n (by simpa using hn), hx, slice_slice (by omega), toList_slice, Pm.unpack_slice (by omega), unpacked_eq,
      Nat.add_zero]; omega
  have e2 : ∀ n, n < 2048 → (rd s n : Int) = 2 - unpacked 3 2 sk.toList 128 (1792 + n) := fun n hn => by
    rw [u2.2 n (by omega), hx, slice_slice (by omega), toList_slice, Pm.unpack_slice (by omega), unpacked_eq,
      unpack_shift (k := 1792) _ _ _ (by decide)]; omega
  have sm := unpacked_small sk.toList 128
  generalize unpacked 3 2 sk.toList 128 = g at *
  obtain ⟨X, hX⟩ : ∃ X, X = splice s 0 s' := ⟨_, rfl⟩
  have sX : X.size = 2048 := by rw [hX, size_splice, sz_s]
  have x1 : ∀ n, n < 1792 → rd X n < 16760834 ∧ rd X n % 8380417 = (jointOf g n % 8380417).toNat := fun n hn => by
    have e : rd s' n = 8384515 - rd t n - rd (slice s 0 1792) n * 2048 := h_joint.2 n hn
    have := e1 n hn; have := e2 n (by omega); have := sm n; have := sm (1792 + n)
    rw [rd_slice_lt hn, Nat.zero_add] at e
    rw [hX, rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, jointOf, if_pos hn]
    omega
  have x2 : ∀ n, rd (slice X 1792 256) n = rd (slice s 1792 256) n := fun n => by rw [hX, slice_splice_out (by omega)]
  rw [← hX]
  clear hX h_joint
  vc_call turn.spec O _ 2 (fun n => by rw [x2]; exact (c2.mono (by decide)).slice n) (by decide)
  have all : ∀ n, n < 2048 → rd (splice X 1792 s') n < 16760834 ∧
      rd (splice X 1792 s') n % 8380417 = (jointOf g n % 8380417).toNat := fun n hn => by
    by_cases c : n < 1792
    · rw [rd_splice_out (.inl c)]; exact x1 n c
    · have e : rd s' (n - 1792) = 2 + 8380417 - rd (slice X 1792 256) (n - 1792) := h_turn.2 _ (by rw [size_slice (by omega)]; omega)
      have := e2 n hn; have := sm (1792 + n)
      rw [x2, rd_slice_lt (by omega), show 1792 + (n - 1792) = n by omega] at e
      rw [rd_splice_in (by omega) (by omega) (by omega), jointOf, if_neg c]
      omega
  vc_call lower.spec O _ (Bnd.of_lt (by decide) fun n hn => (all n (by rw [size_splice] at hn; omega)).1)
  have h1 : Coefs s 8 (polysQ (jointOf g)) :=
    (res_iff (k := 8)).1 ⟨sz_s, fun n hn => (h_lower.2 n (by rw [size_splice]; omega)).trans (all n hn).2⟩
  vc
  exact h_fntts
end MlDsa.PCode
