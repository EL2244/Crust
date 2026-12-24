import Refine.FrazilLarge.Statement.Dealer
import Refine.FrazilLarge.Proof.Keys.Share
import Refine.FrazilLarge.Proof.Profile.Bodies
/-! A holder's tests on its string. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA)
open Refine.Mldsa (vq AllRed IsMatrix Gives used matrixOf read)
open Refine.SeedEngine.Proof Calls
open Refine.Frazil (publicKey)
open Refine.Frazil.Proof.Keys (publicKey_length publicKey_take matrix_eq reds t_length nats_flat pack_length pack_inj unpackQ_some
  unpackQ_pack flat_inj flat_length flattened flattened_mut nats_inj nats_lt full_slice split_length split_lt pack_split grown)
open Refine.LargeEngine.Calls
namespace Proof.Dealer

theorem ending_spec (b : Slice U8) : dealer.ending b ⦃ r => bytes r.val.val = digest "frazil-large/string" (bytes b.val) ⦄ := by
  unfold dealer.ending
  simp only [zeroize.Zeroizing.new, lift, bind_tc_ok]
  step with digest_spec "frazil-large/string" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
  rw [ha]
  simp [joined, parts, Array.make]
theorem holds_digest (l : Slice Digest) (a : Digest) :
    core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) l a ⦃ r =>
      (r = true ↔ bytes a.val ∈ l.val.map (bytes ·.val)) ⦄ := by
  rw [contains_eq (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) (fun x y => array_eq x y), spec_ok]
  simp only [decide_eq_true_eq, List.mem_map]
  exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨x, h, e⟩ => Std.Array.ext _ _ (bytes_injective e) ▸ h⟩
theorem passed {α β : Type} (e : Abort) (rel : α → β → Prop) : (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
    (core.convert.FromSame Abort) (.Err e)) ⦃ r => Matches rel r (.error e) ⦄ := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Matches]
theorem refused {α β : Type} {e : Abort} {rel : α → β → Prop} : (.ok (.Err e) : Result (core.result.Result α Abort)) ⦃ r =>
    Matches rel r (.error e) ⦄ := by simp [Matches]

section
variable {p : Profile} {holders : List Bytes} {k : Keys} {dealer : Bytes} {stored : List Bytes} {b x : Bytes}
theorem received_short (h : ¬ (4645 < b.length ∧ b = ended "frazil-large/string" (b.take (b.length - 64)))) :
    received p holders k dealer stored b = .error .Malformed := by
  simp only [received, test_bind]; exact if_neg h
variable (h : 4645 < b.length ∧ b = ended "frazil-large/string" x) (ex : b.take (b.length - 64) = x)
include h ex
theorem received_bad (no : ¬ ∃ g, FitGroup g ∧ groupBytes g = x.take 4581) : received p holders k dealer stored b =
    .error (if ∃ p, Listed p ∧ profileBytes p = x.take 5 then .Malformed else .Order) := by
  subst ex
  simp only [received, test_bind]
  rw [if_pos h, dif_neg no]; rfl
theorem received_group {g : Group} (hg : FitGroup g) (e : groupBytes g = x.take 4581) : received p holders k dealer stored b =
    let kid := digest "frazil-large/dealt" (dealer ++ x.take 4581)
    if g.profile = p ∧ Serves k p ∧ g.setup = k.«name» ∧ Recorded k holders ∧ byteAt x 4581 = k.me.val then
      if kid ∉ stored ∧ bytes g.tr.val ∉ stored then
        if h : ∃ v, FitVectors p v ∧ vectorBytes v = x.drop 4582 then .ok ({ g with kid := arr 64#usize (fix _ kid) }, h.choose)
        else .error .Malformed
      else .error .Used
    else .error .Order := by
  subst ex
  have yes : ∃ g, FitGroup g ∧ groupBytes g = (b.take (b.length - 64)).take 4581 := ⟨g, hg, e⟩
  obtain rfl := group_inj yes.choose_spec.1 hg (yes.choose_spec.2.trans e.symm)
  simp only [received, test_bind]
  rw [if_pos h, dif_pos yes]; rfl
end

variable [W : Fact Words64]
theorem take_spec (p : Profile) (holders : Slice (alloc.vec.Vec U8)) (k : Keys) (sender : Digest) (stored : Slice Digest) (b : Slice U8)
    (fresh : Array U8 32#usize) (hk : LargeEngine.Fit k) : dealer.take (p, holders, k, sender) stored b fresh ⦃ r =>
      Matches (fun sh x => IsNew x.1 k x.2 (bytes fresh.val) sh ∧ FitShare sh ∧ MadeOn sh k) r
        (received p (owned holders.val) k (bytes sender.val) (stored.val.map (bytes ·.val)) (bytes b.val)) ⦄ := by
  have := usize_big
  unfold dealer.take
  simp only [group_bytes_eq, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, full_slice,
    ct.open_slice, lift, Keys.impl.name, Keys.impl.holders, Keys.impl.me, profile_eq, array_eq, core.cmp.impls.PartialEqShared.ne, array_ne]
  step as ⟨i2, h2⟩
  split
  · rw [received_short fun c => by rw [bytes_length] at c; scalar_tac]; exact refused
  have l : 4645 < b.val.length := by scalar_tac
  step as ⟨i4, h4⟩
  step as ⟨x, y, _, _, hx, hy⟩
  have e4 : i4.val = b.val.length - 64 := by simpa using h4
  have ex : (bytes b.val).take ((bytes b.val).length - 64) = bytes x.val := by rw [hx, bytes_take, bytes_length, e4]
  have eb : bytes b.val = bytes x.val ++ bytes y.val := by rw [hx, hy, ← bytes_append, List.take_append_drop]
  have lx : x.val.length = b.val.length - 64 := by rw [hx, List.length_take]; omega
  step with ending_spec as ⟨z, hz⟩
  step as ⟨c, hc⟩
  have hc : c = true ↔ bytes b.val = ended "frazil-large/string" (bytes x.val) := by
    rw [hc, eb, ended, List.append_cancel_left_eq, ← hz, bytes_inj, to_slice_val, eq_comm]
  split
  swap
  · rw [received_short fun d => ‹¬ _› (hc.2 (ex ▸ d.2))]; exact refused
  have ok : 4645 < (bytes b.val).length ∧ bytes b.val = ended "frazil-large/string" (bytes x.val) := ⟨by simpa using l, hc.1 ‹_›⟩
  clear hc eb hz hx hy
  step as ⟨i6, h6⟩
  step as ⟨s1, _, _⟩
  step as ⟨s2, hs2, ls2⟩
  have es2 : bytes s2.val = (bytes x.val).take 4581 := by simp [hs2, bytes_take]
  step with group_decode_spec W.out s2 as ⟨r, hr⟩
  rw [es2] at hr
  cases r with
  | Err e =>
    rw [received_bad ok ex hr.1, hr.2, List.take_take]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have l2 : s2.val.length = 4581 := ls2
    simp only [l2, true_and, ite_not]
    exact passed _ _
  | Ok g =>
    obtain ⟨hg, eg⟩ := hr
    rw [received_group ok ex hg eg]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    apply spec_bind (Pₘ := fun n : Bool => n = true ↔ g.profile = p ∧ Serves k p ∧ g.setup = k.«name»)
    · split
      · step with fits_spec as ⟨f, hf⟩
        split <;> simp_all
      · simp_all
    intro named hn
    split
    swap
    · rw [if_neg fun d => ‹¬ _› (hn.2 ⟨d.1, d.2.1, d.2.2.1⟩)]; exact refused
    obtain ⟨rfl, n2, n3⟩ := hn.1 ‹_›
    step with listed_spec k holders hk as ⟨named, hl⟩
    split
    swap
    · rw [if_neg fun d => ‹¬ _› (hl.2 d.2.2.1)]; exact refused
    have n4 := hl.1 ‹_›
    step as ⟨i9, h9⟩
    have e9 : byteAt (bytes x.val) 4581 = i9.val := by rw [byteAt_bytes (by omega), h9]
    split
    · rw [if_neg fun d => by have := d.2.2.2; scalar_tac]; exact refused
    have n5 : byteAt (bytes x.val) 4581 = k.me.val := by scalar_tac
    rw [if_pos ⟨n2, n3, n4, n5⟩]
    step as ⟨s4, hs4, _⟩
    step with digest_spec "frazil-large/dealt" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨a, ha⟩
    have ea : digest "frazil-large/dealt" (bytes sender.val ++ (bytes x.val).take 4581) = bytes a.val := by
      rw [ha]; simp [joined, parts, Array.make, hs4, bytes_take]
    simp only [ea]
    step with holds_digest as ⟨b3, h3⟩
    split
    · rw [if_neg fun d => d.1 (h3.1 ‹_›)]; exact refused
    step with holds_digest as ⟨b4, h4'⟩
    split
    · rw [if_neg fun d => d.2 (h4'.1 ‹_›)]; exact refused
    rw [if_pos ⟨mt h3.2 ‹_›, mt h4'.2 ‹_›⟩]
    step as ⟨i14, h14⟩
    step as ⟨s6, hs6, _⟩
    have es6 : bytes s6.val = (bytes x.val).drop 4582 := by rw [hs6, bytes_drop, h14]
    step with Proof.take_spec as ⟨r1, hr1⟩
    rw [es6] at hr1
    cases r1 with
    | Err e =>
      rw [dif_neg hr1.2, hr1.1]
      simp only [bind_tc_ok]
      exact passed _ _
    | Ok v =>
      have yes : ∃ v, FitVectors g.profile v ∧ vectorBytes v = (bytes x.val).drop 4582 := ⟨v, hr1⟩
      have e1 : arr 64#usize (fix _ (bytes a.val)) = a := Std.Array.ext _ _ (bytes_injective (by rw [bytes_arr, ofFn_fix _ _ (by simp)]))
      rw [dif_pos yes, vectors_inj yes.choose_spec.1 hr1.1 (yes.choose_spec.2.trans hr1.2.symm), e1]
      simp only [bind_tc_ok]
      have fit : FitGroup { g with kid := a } := ⟨hg.row, hg.t, hg.pk, hg.tr, hg.matrix, hg.spare⟩
      step with share_new_spec _ k v fresh fit hk hr1.1 as ⟨sh, hs⟩
      obtain ⟨u1, u2, u3, u4, -⟩ := id hs
      exact ⟨hs, ⟨u1 ▸ fit, by rw [u1, u2]; exact n2.1 ▸ hk.me, by rw [u1, u3]; exact hr1.1⟩, by rw [u1]; exact n2, by rw [u1]; exact n3.symm,
        u2.symm, u4⟩

end Proof.Dealer
end Refine.FrazilLarge
