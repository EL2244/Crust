import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateOpen
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.PackedSumsList
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.WireReaders
open Common Refine.MoulinMajorityFull.Coordinator _root_.Rust MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}
variable {F : Type} {m : ℕ} [Fact m.Prime] {OpI : open.Opens F} {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool}

def spreadReceived (t : MoulinMajority.Task G) (j : Party G) (fs : List (MoulinMajority.Field G)) (i k : ℕ) (private' : Bytes) : Bytes :=
  receivedOf t (fs.getD i (.deal false)) (pieceAt (fieldForms (privateForms t j) fs i) k (bytesOf (privateForms t j) fs i private'))

omit X [Fact m.Prime] in
theorem spreadReceived_length {t : MoulinMajority.Task G} {fs : List (MoulinMajority.Field G)} {private' : Bytes} {j : Party G} (hp : PrivateFits t j fs private')
    {i : ℕ} (hi : i < fs.length) {w : String} {xf : Bool × ℕ} (hsp : fs[i] = .batched w xf) {k : ℕ}
    (hk : k < (fs[i].sources t j).length) :
    (spreadReceived t j fs i k private').length = (fs[i].piece t).1.size := by
  have pe : fs[i].pieceAt t j = fs[i].piece t := by rw [hsp]; rfl
  have hff : fieldForms (privateForms t j) fs i = List.replicate (fs[i].sources t j).length (fs[i].piece t) := by
    rw [fieldForms_eq _ _ _ hi, privateForms, List.map_const', pe]
  have hbl := bytesOf_length (privateForms t j) fs i hi private' hp
  rw [privateForms, List.map_const', pe] at hbl
  simp only [formsSize, List.map_replicate, List.sum_replicate, smul_eq_mul] at hbl
  unfold spreadReceived
  rw [List.getD_eq_getElem _ _ hi, hff, pieceAt_replicate _ _ _ hk, hsp]
  simp only [receivedOf]
  rw [← hsp]
  have : (k + 1) * ((fs[i].piece t).1.size + (fs[i].piece t).2) ≤ (bytesOf (privateForms t j) fs i private').length := by
    rw [hbl]; exact Nat.mul_le_mul_right _ hk
  simp only [List.length_take, List.length_drop]
  rw [Nat.succ_mul] at this
  omega

theorem spread_rows_loop0_spec (S : Sided OpI L h q') (hw : System.Platform.numBits = 64)
    {ld : Received} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes} {j : Party G}
    (hL : LandedIs ld t n kept fs common private') (hj : (allParties t)[ld.place.val]? = some j) (hp : PrivateFits t j fs private')
    (i : Usize) (hi : i.val < fs.length) {w : String} {xf : Bool × ℕ} (hsp : fs[i.val] = .batched w xf) {count : ℕ}
    (hform : (fs[i.val].piece t).1 = [(q', count)]) (few : count < 2 ^ 22) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ (fs[i.val].sources t j).length) (rows : secret.Secret (alloc.vec.Vec F)) (g : Goods L rows.val)
    (room : rows.val.length + count * (b.val - a.val) ≤ Usize.max) :
    link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop0 OpI.fieldScalarInst ⟨a, b⟩ ld i rows ⦃ r => Goods L r.val ∧
      ∃ l, r.val = rows.val ++ l ∧ l.map L.val = (List.range' a.val (b.val - a.val)).flatMap fun k =>
        halfRow h (MoulinMajority.unpack [(q', count)] (spreadReceived t j fs i.val k private')) count ⦄ := by
  unfold link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop0
  refine Turns.span_loop _ (fun k r => a.val ≤ k ∧ Goods L r.val ∧ ∃ l, r.val = rows.val ++ l ∧ l.length = count * (k - a.val) ∧
    l.map L.val = (List.range' a.val (k - a.val)).flatMap fun k =>
      halfRow h (MoulinMajority.unpack [(q', count)] (spreadReceived t j fs i.val k private')) count) _ a b rows hab
    ⟨le_rfl, g, [], by simp, by simp, by simp⟩ ?_ ?_
  · rintro k it it' r hk nx ⟨hak, g1, l, e1, len1, m1⟩
    simp only [link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop0.body, nx, bind_tc_ok]
    have hks : k.val < (fs[i.val].sources t j).length := by omega
    refine spec_bind (landed_received_spec hL hj hp i hi (.inr (.inr ⟨w, xf, hsp⟩)) k hks) fun s hs => ?_
    have hsl : s.val.length = Form.size [(q', count)] := by
      rw [← bytes_length, hs, ← hform]
      have := spreadReceived_length hp hi hsp hks
      unfold spreadReceived at this
      rwa [List.getD_eq_getElem _ _ hi] at this
    have hm : count * (k.val - a.val) ≤ 2 ^ 22 * (b.val - a.val) := Nat.mul_le_mul few.le (by omega)
    refine spec_bind (append_spec S hw r s hsl few
      (by
        have h1 : count * (k.val + 1 - a.val) ≤ count * (b.val - a.val) := Nat.mul_le_mul_left count (by omega)
        rw [show k.val + 1 - a.val = (k.val - a.val) + 1 by omega, Nat.mul_succ] at h1
        rw [e1, List.length_append, len1]; omega)) fun r' ⟨l', e', g', m'⟩ => ?_
    have hl' : l'.length = count := by simpa [halfRow_length] using congrArg List.length m'
    have hsh : bytes s.val = spreadReceived t j fs i.val k.val private' := by
      rw [hs]; unfold spreadReceived; rw [List.getD_eq_getElem _ _ hi]
    refine (spec_ok _).2 ⟨r', rfl, by omega, fun z u => ?_, l ++ l', by rw [e', e1, List.append_assoc], ?_, ?_⟩
    · rw [e', e1, List.mem_append] at u
      rcases u with u | u
      · exact g1 z (by rw [e1]; exact u)
      · exact g' z u
    · rw [List.length_append, len1, hl', show k.val + 1 - a.val = (k.val - a.val) + 1 by omega, Nat.mul_succ]
    · rw [List.map_append, m1, m', hsh, show k.val + 1 - a.val = (k.val - a.val) + 1 by omega, List.range'_concat,
        List.flatMap_append]
      simp [show a.val + (k.val - a.val) = k.val by omega]
  · rintro it it' r nx ⟨-, g1, l, e1, len1, m1⟩
    simp only [link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop0.body, nx, bind_tc_ok]
    exact ⟨_, rfl, g1, l, e1, m1⟩

omit X [Fact m.Prime] in
theorem spread_rows_loop1_eq : @link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop1 F =
    @link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop0 F := by
  funext I it ld i rows
  unfold link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop1 link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows_loop0
  rfl

omit X [Fact m.Prime] in
theorem flatMap_split {α : Type} (A : ℕ → List α) (B : List α) {n p : ℕ} (hp : p < n) :
    ((List.range n).flatMap fun k => if k < p then A k else if k = p then B else A (k - 1)) =
      (List.range' 0 p).flatMap A ++ B ++ (List.range' p (n - 1 - p)).flatMap A := by
  have e : List.range n = List.range' 0 p ++ p :: List.range' (p + 1) (n - 1 - p) := by
    rw [List.range_eq_range', ← List.range'_succ]
    conv_lhs => rw [show n = p + (n - 1 - p + 1) by omega]
    rw [← List.range'_append]
    simp
  have e2 : List.range' (p + 1) (n - 1 - p) = (List.range' p (n - 1 - p)).map (· + 1) := by
    simp [List.range'_eq_map_range, List.map_map, Function.comp_def, Nat.add_right_comm]
  rw [e, List.flatMap_append, List.flatMap_cons, e2, List.flatMap_map, List.append_assoc]
  congr 1
  · refine List.flatMap_congr fun k hk => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.1 hk
    rw [if_pos (by omega)]
  · rw [if_neg (lt_irrefl p), if_pos rfl]
    congr 1
    refine List.flatMap_congr fun k hk => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.1 hk
    rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

theorem link_spread_rows_spec (S : Sided OpI L h q') (hw : System.Platform.numBits = 64) (ok : G.Ok) {x : link.Link}
    {ld : Received} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes} {j : Party G}
    (hL : LandedIs ld t n kept fs common private') (hx : QuorumIs x.quorum.val t) (hnp : NewPoints t) (hpl : ld.place = x.place)
    (hj : (allParties t)[x.place.val]? = some j) (hnew : t.receiverList = []) (hp : PrivateFits t j fs private') (i : Usize)
    (hi : i.val < fs.length) {w : String} {xf : Bool × ℕ} (hsp : fs[i.val] = .batched w xf)
    (hsrc : (fs[i.val].sources t j).length + 1 = t.partyList.length) {count : ℕ}
    (hform : (fs[i.val].piece t).1 = [(q', count)]) (few : count < 2 ^ 22) (hsz : t.partyList.length ≤ 128) (hf : t.f + 1 < 2 ^ 32)
    (own : Slice F) (gown : Goods L own.val) (hown : own.val.length ≤ 2 ^ 22) :
    link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows OpI.fieldScalarInst x ld i own ⦃ rows => Goods L rows.val ∧
      rows.val.map L.val = (List.range t.partyList.length).flatMap fun k =>
        if k < x.place.val then halfRow h (MoulinMajority.unpack [(q', count)] (spreadReceived t j fs i.val k private')) count
        else if k = x.place.val then symbolsL (own.val.map L.val) (numL [G.point j]) t.f
        else halfRow h (MoulinMajority.unpack [(q', count)] (spreadReceived t j fs i.val (k - 1) private')) count ⦄ := by
  have hjo : x.place.val < t.partyList.length := by
    have := (List.getElem?_eq_some_iff.1 hj).1; simpa [allParties, hnew] using this
  unfold link.Link.Insts.Moulin_majority_fullOpenOpener.spread_rows
  simp only [secret.Secret.new, bind_tc_ok]
  refine spec_bind (spread_rows_loop0_spec S hw hL (hpl ▸ hj) hp i hi hsp hform few 0#usize x.place (by simp)
    (by omega) (alloc.vec.Vec.new F) (by simp [Goods]) (by
    have big := Out.wide hw
    have : count * x.place.val ≤ 2 ^ 22 * 128 := Nat.mul_le_mul few.le (by omega)
    have h0 : (alloc.vec.Vec.new F).val.length = 0 := rfl
    rw [h0, show ((0#usize : Usize).val) = 0 from rfl, Nat.sub_zero]
    omega)) fun r1 ⟨g1, l1, e1, m1⟩ => ?_
  unfold link.Link.party
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (quorum_point_spec ok hnp hx x.place (by simpa [allParties, hnew] using hjo)) fun i1 hi1 => ?_
  simp only [Aeneas.Std.lift, bind_tc_ok]
  have hfx : x.quorum.val.f.val = t.f := hx.f
  refine spec_bind (points_symbols_spec L own (Array.make 1#usize [i1]).to_slice x.quorum.val.f gown (by rw [hfx]; exact hf)
    (by
      have big := Out.wide hw
      have hg : groupsN own.val.length x.quorum.val.f.val ≤ own.val.length + 1 := by
        unfold groupsN; have := Nat.div_le_self own.val.length (x.quorum.val.f.val + 1); split_ifs <;> omega
      have h1 : (Array.make 1#usize [i1] (by simp)).to_slice.val.length = 1 := rfl
      rw [h1]; omega)) fun s1 ⟨gs1, ms1⟩ => ?_
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have hl1 : l1.length = count * x.place.val := by
    have := congrArg List.length m1
    simp only [List.length_map, List.length_flatMap, halfRow_length, List.map_const', List.length_range',
      List.sum_replicate, smul_eq_mul] at this
    rw [this, show ((0#usize : Usize).val) = 0 from rfl, Nat.sub_zero, Nat.mul_comm]
  have hs1 : s1.val.length ≤ 2 ^ 22 + 1 := by
    have := congrArg List.length ms1
    rw [List.length_map, symbolsL_length] at this
    have hg : groupsN own.val.length x.quorum.val.f.val ≤ own.val.length + 1 := by
      unfold groupsN; have := Nat.div_le_self own.val.length (x.quorum.val.f.val + 1); split_ifs <;> omega
    simp [numL] at this; omega
  have big := Out.wide hw
  refine spec_bind (pts_secret_extend_spec _ S.copy r1 (alloc.vec.Vec.deref s1) (by
    have : count * x.place.val ≤ 2 ^ 22 * 128 := Nat.mul_le_mul few.le (by omega)
    have hd : (alloc.vec.Vec.deref s1).val = s1.val := by simp [alloc.vec.Vec.deref]
    rw [hd, e1]; simp only [List.length_append]
    have h0 : (alloc.vec.Vec.new F).val.length = 0 := rfl
    omega)) fun r2 e2 => ?_
  have hold : x.quorum.val.old.val.length = t.partyList.length := by simpa using congrArg List.length hx.old
  have hone : 1 ≤ t.partyList.length := by omega
  refine spec_bind (Pₘ := fun i3 => i3.val = t.partyList.length - 1) (by
    step*) fun i3 hi3 => ?_
  rw [spread_rows_loop1_eq]
  have hr2 : r2.val = l1 ++ s1.val := by
    rw [e2, e1]; have h0 : (alloc.vec.Vec.new F).val = [] := rfl; simp [h0, alloc.vec.Vec.deref]
  have hmid : count * (i3.val - x.place.val) ≤ 2 ^ 22 * 128 := Nat.mul_le_mul few.le (by omega)
  refine spec_mono (spread_rows_loop0_spec S hw hL (hpl ▸ hj) hp i hi hsp hform few x.place i3 (by omega) (by omega) r2
    (fun z u => by
      rw [hr2, List.mem_append] at u
      rcases u with u | u
      · exact g1 z (by rw [e1]; have h0 : (alloc.vec.Vec.new F).val = [] := rfl; simp [h0, u])
      · exact gs1 z u)
    (by rw [hr2, List.length_append, hl1]; have := Nat.mul_le_mul few.le hjo.le; omega)) ?_
  rintro r3 ⟨g3, l3, e3, m3⟩
  refine ⟨g3, ?_⟩
  have he1 : l1.map L.val = (List.range' 0 x.place.val).flatMap fun k =>
      halfRow h (MoulinMajority.unpack [(q', count)] (spreadReceived t j fs i.val k private')) count := by
    rw [m1, show ((0#usize : Usize).val) = 0 from rfl, Nat.sub_zero]
  have hpt : (numL ((Array.make 1#usize [i1] (by simp)).to_slice.val.map (·.val)) : List (ZMod m)) = numL [G.point j] := by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hj
    simp [hi1, heq]
  rw [e3, hr2, List.map_append, List.map_append, he1, ms1, hfx, hpt, m3, hi3,
    flatMap_split _ _ hjo]

end Refine.MoulinMajorityFull
