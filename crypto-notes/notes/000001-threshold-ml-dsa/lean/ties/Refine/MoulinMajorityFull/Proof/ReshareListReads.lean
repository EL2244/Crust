import Refine.MoulinMajorityFull.Proof.CheckPlan
import Refine.MoulinMajorityFull.Proof.ReshareListBridge
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem olds_length_le (hG : G.Ok) {ls : List (Party G)} (hls : ls.Nodup) (hx : Set.InjOn G.point {j | j ∈ ls}) :
    ls.length ≤ 128 := by
  have hn : (ls.map G.point).Nodup := hls.map_on fun a ha b hb e => hx ha hb e
  have hsub : (ls.map G.point).toFinset ⊆ Finset.Icc 1 128 := fun p hp => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    exact Finset.mem_Icc.2 (hG.1 j)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hn, List.length_map] at this
  simpa using this

omit X in
@[simp] theorem rd_fst (n : ℕ) (s : ℕ × ℕ) (v : Vals) {g : ℕ} (hg : g < n) :
    (cut (span (false, n)) (skip s v) g).1 = (v (s.1 + g)).1 := by
  simp [cut, skip, span, hg]

omit X in
@[simp] theorem rd_snd (n : ℕ) (s : ℕ × ℕ) (v : Vals) {g : ℕ} (hg : g < n) :
    (cut (span (true, n)) (skip s v) g).2 = (v (s.2 + g)).2 := by
  simp [cut, skip, span, hg]

theorem olds_reads (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (hnp : NewPoints t) {F : Type} {I : field.Scalar F} {m : ℕ}
    [Fact m.Prime] (L : Laws I m) (hzc : ∀ x, I.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = ok x)
    {b : U32} (hB : I.BITS = ok b) (hb : b.val ≤ 64) {ld : link.received.Received} {n : ℕ} {kept : Bool}
    {common private' : Bytes} {f : MoulinMajority.Field G} (hL : LandedIs ld t n kept [f] common private') (hc : CommonFits t [f] common)
    (hl : (∃ z, f = .list z) ∨ ∃ w a b z mo, f = .echo w a b z mo)
    (hfrom : ∀ h0, (ld.fields.val[0]'h0).from = .Old) (vector : Usize) {pre post : Form} {y : Bool × ℕ}
    (hent : ∀ j ∈ t.partyList, f.entry t j = pre ++ y :: post) (hv : vector.val = pre.length) (hw : b.val = width y.1)
    (hsz : 8 * Form.size (pre ++ y :: post) + 64 ≤ Usize.max) (hnb : y.2 ≤ 256) (rd : Vals → ℕ → ZMod m)
    (hrd : ∀ bs : Bytes, bs.length = Form.size [y] → ∀ g (hg : g < y.2),
      rd (MoulinMajority.unpack [y] bs) g = (((Bits.taken (width y.1) y.2 bs)[g]'(by simpa using hg)) : ZMod m))
    (hnd : (numL (t.partyList.map G.point) : List (ZMod m)).Nodup) {lst : Party G → Vals}
    (hlst : ∀ k (hk : k < (f.senders t).length), lst ((f.senders t)[k]) =
      MoulinMajority.unpack (f.entry t (f.senders t)[k]) (pieceAt (fieldForms (·.common t) [f] 0) k (bytesOf (·.common t) [f] 0 common))) :
    AtZero I (fun a v => L.good a ∧ L.val a = v) ld 0#usize .Old vector y.2
      (fun g => Check.zeroOf G.point t.partyList t.f fun j => rd (cut (span y) (skip pre.span (lst j))) g)
      (Check.Cols G.point t.partyList t.f y.2 fun j g => rd (cut (span y) (skip pre.span (lst j))) g) := by
  have hA := Check.apart_olds hG ht
  have hS : sideParties t .Old = t.partyList := rfl
  have h0 : (0#usize : Usize).val < ld.fields.val.length := by rw [hL.fields.length_eq]; simp
  have hsub : (placesOf t (ld.fields.val[(0#usize : Usize).val]'h0).from).1 ≤ (placesOf t .Old).1 ∧
      (placesOf t .Old).2 ≤ (placesOf t (ld.fields.val[(0#usize : Usize).val]'h0).from).2 := by
    have e : (ld.fields.val[(0#usize : Usize).val]'h0).from = .Old := hfrom h0
    rw [e]; exact ⟨le_rfl, le_rfl⟩
  have hl' : (∃ z, [f][(0#usize : Usize).val] = .list z) ∨ ∃ w a b z mo, [f][(0#usize : Usize).val] = .echo w a b z mo := hl
  exact at_zero_listed L hzc hB hb hG hnp hL hc 0#usize (by simp) hl' .Old hsub vector (fun j hj => hent j hj) hv hw hsz
    rd hrd lst hlst (by rw [hS]; exact hA.2.2.2) (by rw [hS]; exact olds_length_le hG hA.1 hA.2.1) hnb (by rw [hS]; exact hnd)

omit X in
theorem olds_cut {t : MoulinMajority.Task G} {f : MoulinMajority.Field G} {x : Form} (hsend : f.senders t = t.partyList) (hent : ∀ j ∈ t.partyList, f.entry t j = x)
    {pieces : ℕ → Bytes} {lst : Party G → Vals}
    (hlst : ∀ k (hk : k < (f.senders t).length), lst ((f.senders t)[k]) = MoulinMajority.unpack (f.entry t (f.senders t)[k]) (pieces k)) :
    ∀ j ∈ t.partyList, lst j = cut x.span (lst j) := by
  intro j hj
  have hj' : j ∈ f.senders t := hsend ▸ hj
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj'
  rw [hlst k hk, hent _ (hsend ▸ hj')]
  exact Check.unpack_cut _ _

omit X in
theorem olds_fit (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) {lst : Party G → Vals} (s : ℕ × ℕ)
    (hcut : ∀ j ∈ t.partyList, lst j = cut s (lst j)) :
    ((fit G.point t.parties t.f lst).isSome ↔ Check.Cols G.point t.partyList t.f s.1 (fun j k => (lst j k).1) ∧
      Check.Cols G.point t.partyList t.f s.2 (fun j k => (lst j k).2)) ∧
    ∀ c, fit G.point t.parties t.f lst = some c → ∀ k, (c 0 k).1 = Check.zeroOf G.point t.partyList t.f (fun j => (lst j k).1) ∧
      (c 0 k).2 = Check.zeroOf G.point t.partyList t.f (fun j => (lst j k).2) := by
  have hA := Check.apart_olds hG ht
  have e : t.partyList.toFinset = t.parties := Finset.sort_toFinset _ _
  refine ⟨?_, fun c hfit k => ?_⟩
  · have := Check.fit_cols G.point t.partyList t.f s hcut
    rwa [e] at this
  · rw [← e] at hfit
    exact ⟨(fitted_zero_fst hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hfit k).symm,
      (fitted_zero_snd hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hfit k).symm⟩

end Refine.MoulinMajorityFull
