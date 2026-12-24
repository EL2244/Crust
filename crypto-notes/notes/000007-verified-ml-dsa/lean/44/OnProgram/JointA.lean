import OnProgram.Joint
/-! The joint product and the joint key. -/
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

attribute [local irreducible] stream sib toq polysQ jointOf unpacked
theorem lows_joint.spec (w v s c : Vec) (p : Nat → Rq) (sv : Nat → Int) (ct : Bytes) (hw : Coefs w 4 p) (hv : v.size = 1024)
    (hs : Hats s 4 (polysQ (jointOf sv))) (bs : ∀ n, -11 ≤ sv n ∧ sv n ≤ 11) (hc : IsC c (sib O ct)) :
    lows_joint.Does O [] [w, v, s, c] fun r out => r = (failR fun i => p i - toq (sib O ct) * polysQ sv (4 + i)).or.toNat ∧
      (Coefs (out 0) 4 fun i => p i - toq (sib O ct) * polysQ sv (4 + i)) ∧
      Low (out 1) fun i => toq (sib O ct) * polysQ sv i := by
  have sw : w.size = 1024 := hw.size
  have ss : s.size = 1024 := hs.size
  have sc : c.size = 256 := Hats.size hc
  have bw := hw.bnd
  vc_start
  vc_step 1
  have bv := h_fcmul.bnd
  vc_step 1
  vc_call lower.spec O _ (h_lift11.bnd (by decide) fun i _ => by have := bv i; omega)
  have k := is_mod h_lift11 h_lower
  have b2 := k.bnd (L := 8380417) (by decide) fun _ _ => Nat.mod_lt _ (by decide)
  have d := fun n (hn : n < 1024) => decode O ct bs hn ((k.2 n hn).trans (congrArg (fun x => (x + 2098176) % 8380417)
    (coef_at h_fcmul (by omega)).2.1))
  vc_step 1
  vc_call fold.spec O _ (h_high11.bnd (by decide) fun i _ => by have := bw i; omega)
  generalize hg : (fun i => p i - toq (sib O ct) * polysQ sv (4 + i)) = g
  have fg : ∀ n, flat g n = (flat p n - flat (fun i => toq (sib O ct) * polysQ sv (4 + i)) n) % 8380417 := fun n => by
    rw [← hg]; exact Sig.Polys.coef_sub ..
  have x1 : ∀ n, n < 1024 → rd w n < 16760834 ∧ rd w n % 8380417 = (flat g n).toNat := fun n hn => by
    have e := h_high11.2 n hn
    have f := h_fold.2 n (by omega)
    have a := coef_at hw (n := n) (by omega)
    have := d n hn
    dsimp only at e
    rw [fg]
    exact ⟨h_fold.1 n, by omega⟩
  clear h_fold h_high11 h_lower h_lift11
  vc_call lower.spec O _ (Bnd.of_lt (by decide) fun n hn => (x1 n (by omega)).1)
  have h1 : Coefs w 4 g := ⟨sz_w, fun n hn => (h_lower.2 n (by omega)).trans (x1 n hn).2⟩
  have b3 := h1.bnd
  vc
  exact ⟨low_done h1 h_lowfails, h1, sz_v, fun n hn => (d n hn).2.1⟩
theorem secrets.spec (s x sk : Vec) (hs : s.size = 1024) (hk : sk.size = 2560) (bk : Bnd sk 256) (hx : x = slice sk 128 768) :
    secrets.Does O [] [s, x] fun _ out => Hats (out 0) 4 (polysQ (jointOf (unpacked 3 2 sk.toList 128))) := by
  have sx : x.size = 768 := hx ▸ size_slice (by omega)
  have bx : Bnd x 256 := hx ▸ bk.slice
  have b1 : Bnd (slice x 0 384) 256 := bx.slice
  have b2 : Bnd (slice x 384 384) 256 := bx.slice
  vc_start
  vc_step 1
  obtain ⟨u1, c1⟩ := h_unpack3
  vc_step 1
  obtain ⟨u2, c2⟩ := h_unpack3
  have e1 : ∀ n, n < 1024 → (rd t n : Int) = 2 - unpacked 3 2 sk.toList 128 n := fun n hn => by
    rw [u1.2 n (by simpa using hn), hx, slice_slice (by omega), toList_slice, Pm.unpack_slice (by omega), unpacked_eq,
      Nat.add_zero]; omega
  have e2 : ∀ n, n < 1024 → (rd s n : Int) = 2 - unpacked 3 2 sk.toList 128 (1024 + n) := fun n hn => by
    rw [u2.2 n (by omega), hx, slice_slice (by omega), toList_slice, Pm.unpack_slice (by omega), unpacked_eq,
      unpack_shift (k := 1024) _ _ _ (by decide)]; omega
  have sm := unpacked_small sk.toList 128
  generalize unpacked 3 2 sk.toList 128 = g at *
  vc_step 1
  have x1 : ∀ n, n < 1024 → rd s n < 16760834 ∧ rd s n % 8380417 = (jointOf g n % 8380417).toNat := fun n hn => by
    have e := h_joint.2 n hn
    have := e1 n hn; have := e2 n hn; have := sm n; have := sm (1024 + n); have := c1 n; have := c2 n
    dsimp only at e
    rw [jointOf, if_pos hn]
    omega
  vc_call lower.spec O _ (Bnd.of_lt (by decide) fun n hn => (x1 n (by omega)).1)
  have h1 : Coefs s 4 (polysQ (jointOf g)) := (res_iff (k := 4)).1 ⟨sz_s, fun n hn => (h_lower.2 n (by omega)).trans (x1 n hn).2⟩
  vc
  exact h_fntts
end MlDsa.PCode
