import OnProgram.Pass
/-! The loop and the signing entries. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

def sigOf (l : List Pass) : Bytes := l.getLast?.elim [] (·.sig)
/-- Before round i: the attempts l have run. Either the loop goes on, or l is all, and sig holds the signature if v = 1. -/
def Round (quick : Bool) (f : Nat → Pass) (i v : Nat) (sig : Vec) (t₀ t : Events) : Prop := ∃ l : List Pass,
  t = t₀ ++ l.flatMap (·.shows quick) ∧ v ≤ 2 ∧ sigOf l = (if v = 1 then sig.toList else []) ∧
    upToO Pass.stops f 1024 0 = if v = 0 then l ++ upToO Pass.stops f (1024 - i) (7 * i) else l
theorem Round.step {quick : Bool} {f : Nat → Pass} {i r : Nat} {sig sig' : Vec} {t₀ t ns : Events} (h : Round quick f i 0 sig t₀ t)
    (hi : i < 1024) (d : Did quick (f (7 * i)) r sig' ns) : Round quick f (i + 1) r sig' t₀ (t ++ ns) := by
  obtain ⟨l, a, -, -, e⟩ := h
  obtain ⟨d1, d2, d3⟩ := d
  rw [if_pos rfl, show 1024 - i = 1024 - (i + 1) + 1 by omega] at e
  refine ⟨l ++ [f (7 * i)], by rw [a, d1, List.flatMap_append, List.flatMap_singleton, List.append_assoc], ?_, ?_, ?_⟩
  · rw [d2, code]; repeat' split
    all_goals omega
  · rw [sigOf, List.getLast?_concat, Option.elim_some]
    split
    · next c => exact (d3 c).symm
    · next c => rw [Pass.sig, if_neg fun x => c (by rw [d2, code, if_pos x])]
  · rw [e]
    conv => lhs; rw [upToO]
    have : Pass.stops (f (7 * i)) = true ↔ r ≠ 0 := by
      rw [d2, code, Pass.stops]
      cases (f (7 * i)).accepts <;> cases (f (7 * i)).full <;> simp
    by_cases c : r = 0
    · rw [if_neg fun x => this.1 x c, if_pos c, List.append_assoc, Nat.mul_succ]; rfl
    · rw [if_pos (this.2 c), if_neg c]
theorem Round.skip {quick : Bool} {f : Nat → Pass} {i v : Nat} {sig : Vec} {t₀ t : Events} (h : Round quick f i v sig t₀ t) (hv : v ≠ 0) :
    Round quick f (i + 1) v sig t₀ t := by
  obtain ⟨l, a, b, c, e⟩ := h
  exact ⟨l, a, b, c, by rw [if_neg hv] at e ⊢; exact e⟩
theorem Round.done {quick : Bool} {f : Nat → Pass} {v : Nat} {sig : Vec} {t₀ t : Events} (h : Round quick f 1024 v sig t₀ t)
    (hs : sig.size = 4627) : ∃ ms, t = t₀ ++ ms ∧ ms ++ [.reply (slice sig 0 (4627 * (v % 2))).toList []] =
      Signer.Spec.events quick (upToO Pass.stops f 1024 0) := by
  obtain ⟨l, a, b, c, e⟩ := h
  have e' : upToO Pass.stops f 1024 0 = l := by rw [e]; split; exact List.append_nil _; rfl
  refine ⟨_, a, ?_⟩
  rw [e', Signer.Spec.events, show l.getLast?.elim [] (·.sig) = sigOf l from rfl, c]
  split
  · next c => rw [c, show 4627 * (1 % 2) = 4627 from rfl, slice_all hs]
  · next c => rw [show v % 2 = 0 by omega, Nat.mul_zero, slice_zero]

attribute [local irreducible] stream upToO passO rowsA matA unpacked polysQ jointOf
theorem signing.spec (sig sk mu rnd : Vec) (quick : Nat) (b : Bool) (hs : sig.size = 4627) (hk : sk.size = 4896) (bk : Bnd sk 256)
    (hm : mu.size = 64) (hr : rnd.size = 32) (hq : quick = b.toNat) :
    signing.Shows O [quick] [sig, sk, mu, rnd] fun r out ms => r ≤ 1 ∧
      ms ++ [.reply (slice (out 0) 0 (4627 * r)).toList []] = signMuO O b sk.toList mu.toList rnd.toList := by
  have e0 : (slice sk 0 32).toList = sk.toList.take 32 := toList_slice_zero
  have b2 : Bnd (slice sk 1568 3328) 256 := bk.slice
  vc_start
  vc_step 3
  rw [e0] at h_expand
  unfold signMuO
  vc_split
  · have ok : ¬ Short (rowsA O (sk.toList.take 32)) := bit_eq_one.1 (h_expand.1 ▸ hc)
    have hA := h_expand.2 hc
    vc_step 1
    vc_call secrets.spec O _ _ sk size_zeros hk bk rfl
    have t1 := h_secrets
    vc_step 1
    have b3 : Bnd t 8380417 := h_unpack13.2.mono (by decide)
    vc_step 1
    have r2 : Coefs t 8 (polysQ (unpacked 13 4096 sk.toList 1568)) := (res_iff (k := 8)).1
      (res_unpacked (c := 13) (b := 4096) (m := 3328) (by decide) (by decide) (by omega) (by simpa using h_unpack13.1) h_ffrom)
    vc_step 2
    have t2 := h_fntts
    rw [if_neg ok, passesO, ← show (slice sk 32 32).toList = (sk.toList.drop 32).take 32 from toList_slice]
    rw [List.append_assoc, ← xof_seed]
    generalize hf : passO O _ _ _ mu.toList seed.toList = f
    vc_forE Round b f i v sig tr₀ tr
    · exact ⟨[], (List.append_nil _).symm, by omega, by rw [if_neg (by omega)]; rfl, by rw [if_pos (by omega)]; rfl⟩
    · vc_split
      · subst hc
        vc_split
        · obtain rfl : b = true := by cases b; exact absurd hc (by rw [hq]; decide); rfl
          vc_call quick_pass.spec O _ _ _ _ _ _ (7 * i) _ _ _ sz_sig hA t1 (unpacked_small _ _) t2 hm sz_seed (by omega)
          vc
          rw [hf] at h_quick_pass
          exact inv.step hi_i h_quick_pass
        · obtain rfl : b = false := by cases b; rfl; exact absurd hq hc
          vc_call quiet_pass.spec O _ _ _ _ _ _ (7 * i) _ _ _ sz_sig hA t1 (unpacked_small _ _) t2 hm sz_seed (by omega)
          vc
          rw [hf] at h_quiet_pass
          exact inv.step hi_i h_quiet_pass
      · vc
        exact inv.skip hc
    · obtain ⟨ms, i1, i2⟩ := inv.done sz_sig
      subst i1
      vc
      exact ⟨by omega, by rw [← i2, e0]; rfl⟩
  · vc
    rw [if_pos (Classical.byContradiction fun c => hc (h_expand.1.trans (bit_pos c))), e0]
    exact ⟨by omega, by rw [Nat.mul_zero, slice_zero]; rfl⟩
section
variable (inp msg priv coins : Vec) (hp : priv.size = 4896) (bp : Bnd priv 256) (hn : coins.size = 32)
include hp bp hn
theorem sign.gives : sign.Gives O [inp, msg, priv, coins] fun tr =>
    tr = signO O false false priv.toList msg.toList coins.toList := by
  vc_start
  unfold signO
  rw [if_neg Bool.false_ne_true]
  have z : msg.toList = [] ↔ msg.size = 0 := by rw [← List.length_eq_zero_iff, length_toList']
  vc_split
  · vc
    rw [if_pos (z.2 (by omega))]
  vc_step 2
  vc_call signing.spec O _ _ _ _ 0 false size_zeros hp bp sz_mu hn rfl
  have := h_signing.1
  vc
  rw [xof_mu, toList_slice (o := 64)] at h_signing
  rw [if_neg fun c => by have := z.1 c; omega]
  exact h_signing.2
theorem sign_mu.gives : sign_mu.Gives O [inp, msg, priv, coins] fun tr =>
    tr = signO O false true priv.toList msg.toList coins.toList := by
  vc_start
  unfold signO
  rw [if_pos rfl, length_toList']
  vc_split
  · vc
    rw [if_neg (by omega)]
  vc_step 2
  vc_call signing.spec O _ _ _ _ 0 false size_zeros hp bp sz_mu hn rfl
  have := h_signing.1
  vc
  rw [if_pos (by omega)]
  exact h_signing.2
theorem quick.gives : quick.Gives O [inp, msg, priv, coins] fun tr =>
    tr = signO O true false priv.toList msg.toList coins.toList := by
  vc_start
  unfold signO
  rw [if_neg Bool.false_ne_true]
  have z : msg.toList = [] ↔ msg.size = 0 := by rw [← List.length_eq_zero_iff, length_toList']
  vc_split
  · vc
    rw [if_pos (z.2 (by omega))]
  vc_step 2
  vc_call signing.spec O _ _ _ _ 1 true size_zeros hp bp sz_mu hn rfl
  have := h_signing.1
  vc
  rw [xof_mu, toList_slice (o := 64)] at h_signing
  rw [if_neg fun c => by have := z.1 c; omega]
  exact h_signing.2
theorem quick_mu.gives : quick_mu.Gives O [inp, msg, priv, coins] fun tr =>
    tr = signO O true true priv.toList msg.toList coins.toList := by
  vc_start
  unfold signO
  rw [if_pos rfl, length_toList']
  vc_split
  · vc
    rw [if_neg (by omega)]
  vc_step 2
  vc_call signing.spec O _ _ _ _ 1 true size_zeros hp bp sz_mu hn rfl
  have := h_signing.1
  vc
  rw [if_pos (by omega)]
  exact h_signing.2
end
end MlDsa.PCode
