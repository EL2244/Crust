import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundGive
import Refine.MoulinMajorityFull.Proof.PackedGivenReplyRead
open Common Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
open moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {j : Party G} {fl : wire.Field} {M : Round G} {b : Board G} {k m : ℕ}
variable {P : Slice (alloc.vec.Vec U8)} {pv : Party G → Bytes} {x : Party G → ByteBlame.Parts G}

theorem heard_body (e : Bool) (i : Party G) : Packed.heard t (fun i => (x i).body t i) i e j = ((x i).body t i).deal e j := by
  funext g
  unfold Packed.heard
  dsimp only
  generalize hb : (x i).body t i = B
  unfold Parts.body at hb
  split at hb <;> subst hb
  · rename_i y _
    clear * -
    have h (a : Bool × ℕ) (z) := unpack_half a z
    have a0 (n z u) : (MoulinMajority.unpack [(false, n)] z u).2 = 0 := by simpa using h (false, n) z u
    have a1 (n z u) : (MoulinMajority.unpack [(true, n)] z u).1 = 0 := by simpa using h (true, n) z u
    have c0 : (Packed.count t false).2 = 0 := rfl
    rcases y with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, y⟩⟩⟩ <;> cases e <;> refine Prod.ext ?_ ?_ <;>
      simp [vectors, gives, apply_ite Prod.fst, apply_ite Prod.snd, a0, a1, c0] <;> intro u <;> simp_all [MoulinMajority.toldAt]
  all_goals simp
theorem given_le (ok : Packed.Ok t) (h11 : m ≤ 11) : (b.given t x j m).length ≤ 2 ^ 27 := by
  obtain ⟨-, c2, -, c4, c5, -, c7⟩ := (Packed.sizes G t ok).counts
  have g (d) : gives t d m ≤ 2 ^ 22 := by
    rcases h11.lt_or_eq with lt | rfl
    · refine le_trans ?_ (c7 d)
      exact Finset.single_le_sum (f := gives t d) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 lt)
    · cases d <;> simp [gives]
  have p (d q n v) (h : n ≤ 2 ^ 22) : (MoulinMajority.pack [(q, (gotAt t j m (d, q, n)).length)] v).length ≤ 6 * 2 ^ 22 :=
    (plen _ _).trans_le ((size_one_le _).trans (Nat.mul_le_mul_left _ (((List.length_filter_le _ _).trans (by simp)).trans h)))
  simp only [Board.given, vectors, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil]
  refine (Nat.add_le_add (p _ _ _ _ (g _)) (Nat.add_le_add (p _ _ _ _ (g _)) (Nat.add_le_add_right (p _ _ _ _ (by split_ifs <;> omega)) _))).trans (by norm_num)
theorem cover_le (ok : Packed.Ok t) : t.slots * coverCount t ≤ 2 ^ 23 := by
  have S := Packed.sizes G t ok
  obtain ⟨c1, c2, -⟩ := S.counts
  have e1 : (Packed.count t false).1 = Packed.width t * mixing t + start t 11 + 24 := rfl
  have e2 : Packed.width t * (t.slots * tied t) ≤ (Packed.count t true).1 := by
    show _ ≤ Packed.width t * (t.slots * tied t) + 2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2; omega
  have e3 : start t 12 = start t 11 + 2 * attemptGroups t := by rw [start, Finset.sum_Ico_succ_top (by omega)]; rfl
  have kT : t.slots * attemptGroups t ≤ 63 * 16 := Nat.mul_le_mul S.sizes.2.2.1 S.units.2.2.2.1
  rw [coverCount, e3]; rw [e1] at c1
  nlinarith
theorem sums_given (n : b.n = 1) : sumsFor t (fun i => (x i).body t i) j = b.given t x j 2 := by
  simp only [sumsFor, Byte.givenParts, heard_body, Board.given, Board.gives, if_pos n, List.flatMap_def]
theorem decoded_full {D} (full : M.Full t) (ok : Packed.Ok t) (h : Decodes D t fun j => (M.got j).map (·.body t j)) :
    DecodedIs D t fun j => some ((M.m j).body t j) := by
  have e (i) (hi : i ∈ t.partyList) : (M.got i).map (·.body t i) = some ((M.m i).body t i) := by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (full i (mem_olds.1 hi)); simp [Round.m, hp]
  refine decodes_iff.1 ⟨h.1.trans ?_, h.2.trans ?_, h.3.trans ?_, h.4.trans ?_, h.5⟩
  all_goals first | exact congrArg _ (List.flatMap_congr fun i hi => by rw [e i hi]) | exact List.flatMap_congr fun i hi => by rw [e i hi]
theorem owned_ext {l : List (alloc.vec.Vec U8)} {y : Party G → Bytes} (n : l.length = t.partyList.length)
    (h : ∀ p (h1 : p < l.length) (h2 : p < t.partyList.length), bytes l[p].val = y t.partyList[p]) : owned l = t.partyList.map y :=
  List.ext_getElem (by simp [owned, n]) fun p a d => by simpa [owned] using h p (by simpa [owned] using a) (by simpa using d)
theorem owned_at (hP : owned P.val = t.partyList.map pv) : P.val.length = t.partyList.length ∧ ∀ p (h1 : p < P.val.length) (h2 : p < t.partyList.length), bytes P.val[p].val = pv t.partyList[p] :=
  ⟨by simpa [owned] using congrArg List.length hP, fun p a d => by simpa [owned, a, d] using congrArg (·[p]?) hP⟩
def heldPacked (fl : wire.Field) (b : Board G) (t : MoulinMajority.Task G) (x : Party G → ByteBlame.Parts G) (m : ℕ) : List Bytes :=
  if m = 2 then [coverSums t x] else (chunks t.slots (slotOf b t x) 0 fl.packing.val.reveals.val).map vec
def clearPacked (b : Board G) (t : MoulinMajority.Task G) (x : Party G → ByteBlame.Parts G) (m : ℕ) : Bytes :=
  if m = 11 then MoulinMajority.pack [(false, t.slots * openedIn t m)] (ofP (slotOf b t x)) else []
variable [X : MoulinMajority.Rust.Ext]
theorem reply_packed (h : QuorumFits c t) (st : Stands t M.b.n M.b.summed fl (.packed m)) (tb : Tabled t M.b.covers fl (.packed m)) (full : M.Full t)
    (word : M.b.Worded t) (mem : .packed m ∈ M.b.fields) {g} (hg : GatheredIs t M k g (.packed m)) (cm : alloc.vec.Vec U8) (hc : cm.val.length < 2 ^ 49)
    (hP : owned P.val = t.partyList.map pv) (s : ∀ j, (pv j).length < 2 ^ 49) :
    Gathered.reply g fl c cm P ⦃ r cm' P' => if m = 3 → M.b.Squared t M.m then ∃ hd, r = .Ok hd ∧ owned hd.val = heldPacked fl M.b t M.m m ∧
      bytes cm'.val = bytes cm.val ++ clearPacked M.b t M.m m ∧ owned P'.val = t.partyList.map fun j => pv j ++ M.b.given t M.m j m else ∃ e, r = .Err e ⦄ := by
  obtain ⟨z, m2, m11⟩ := st.formal
  have ok := Out.packed_ok h z
  have n : m = M.b.n + 1 := st.is.2.2.2.1
  have big := usize_wide h.wide
  obtain ⟨pl, pa⟩ := owned_at hP
  have cl := cover_le ok
  unfold Gathered.reply
  rw [route_of st.is, bind_tc_ok]
  have tb := tb.2
  by_cases two : m = 2
  · subst two
    obtain ⟨y, ey, dy⟩ := tb
    obtain ⟨D, rfl, hD⟩ := hg
    have n1 : M.b.n = 1 := by omega
    have cs : (Packed.coverSums t (fun i => (M.m i).body t i) 0 1).length = t.slots * coverCount t := by simp [Packed.coverSums, coverCount, Packed.coverCount]
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, show fl.packing.val.deals = some y from ey]
    refine spec_bind (reply_decoded_spec h.wide ok dy (decoded_full full ok hD) P pl (fun p a d => ?_) (by omega)) ?_
    · have := given_le (b := M.b) (x := M.m) (j := t.partyList[p]) (m := 2) ok (by omega)
      have := s t.partyList[p]
      rw [sums_given n1, ← bytes_length, pa p d a]; omega
    rintro ⟨E, P'⟩ ⟨a1, a2, a3, a4⟩
    refine (spec_ok _).2 ?_
    simp only [uncurry']
    rw [if_pos nofun]
    refine ⟨E, rfl, ?_, by simp [clearPacked], owned_ext a1 fun p u w => by rw [a2 p w u (by omega), pa, sums_given n1]⟩
    obtain ⟨e, he⟩ := List.length_eq_one_iff.1 a3
    have := a4 (by omega)
    simp only [he, List.getElem_cons_zero] at this
    rw [he, heldPacked, if_pos rfl, owned, List.map_singleton, this, cs, coverSums]
    refine congrArg (· :: []) (pack_congr fun y hy => ?_)
    simp only [Bool.false_eq_true, if_false, ofP, Packed.coverSums]
    rw [List.getD_eq_getElem _ _ (by simpa [coverCount, Packed.coverCount] using hy)]
    simp [Nat.mod_one]
  rw [if_neg two] at tb
  obtain ⟨-, ⟨g', eg, sh, hs, en⟩, r, sw, cv⟩ := tb
  have gi := gives_is ok hs en
  have h3 : 3 ≤ m := by omega
  have sm := shown_small ok h3 m11
  simp only [GatheredIs, if_neg two] at hg
  obtain ⟨v, own, rfl, eo, fo, ev⟩ := hg
  obtain ⟨u, eu⟩ := word.2.2.2 m two mem
  have ls := lens_sum sw
  have ol : t.parties.card = t.partyList.length := (Finset.length_sort _).symm
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, show fl.packing.val.gives = some g' from eg]
  refine spec_mono (reply_read_spec h.wide ok gi fl _ rfl v fo own.deref
    ((List.range (t.slots * coverCount t)).map fun y => (MoulinMajority.unpack [(false, t.slots * coverCount t)] M.b.sums y).1) ?_ (by simpa using cl) (by omega) (by rw [ls]; omega)
    (fun s u w => ?_) (fun s u c w => ?_) (by simpa [ls] using (congrArg List.length ev).ge) cm (by omega) P (by omega)
    fun j a => by have := s t.partyList[j]; rw [← bytes_length, pa j a (by omega)]; omega) ?_
  · have := vec_map (List.range (t.slots * coverCount t)) (fun y => (MoulinMajority.unpack [(false, t.slots * coverCount t)] M.b.sums y).1)
      (v := MoulinMajority.unpack [(false, t.slots * coverCount t)] M.b.sums) fun y hy => by simp
    rw [Plan.deref_val, eo]
    refine Eq.trans ?_ this.symm
    rw [List.length_range, eu, Byte.unpack_pack, Byte.pack_cut]
  · obtain ⟨d, e⟩ := (sw.each s u).2 w
    rw [e, show t.slots * (polysPerUnit t * d) = polysPerUnit t * t.slots * d by ring]; exact Nat.mul_mod_right _ _
  · have := shows_cover ok h3 m11 sw s u c w
    rw [List.length_map, List.length_range]; nlinarith
  rintro ⟨r', cm', P'⟩ ⟨bad, good⟩
  rw [ev, held_slots ok h3 m11 sw cv] at bad good
  have sq := squared_iff (x := M.m) ok h3 m11 sw n.symm fun e => e ▸ mem
  simp only [uncurry']
  split_ifs with q
  · obtain ⟨hd, a1, a2, a3, a4, a5⟩ := good (sq.2 q)
    have sg (j) (hj : j ∈ t.parties) := sides_given (x := M.m) ok h3 m11 sw n.symm (fun e => ⟨e ▸ mem, q e⟩) hj
    obtain ⟨j₀, h₀⟩ := h.batch.1.2.1
    refine ⟨hd, a1, by rw [heldPacked, if_neg two]; exact a2, a3.trans (congrArg _ (sg j₀ h₀).2), owned_ext (a4.trans ol) fun p u w => ?_⟩
    have := (sg _ (mem_olds.1 (List.getElem_mem w))).1
    rw [olds_nodup.idxOf_getElem] at this
    rw [a5 p u (by omega), pa, this]
  · exact ⟨_, (bad (by have := mt sq.1 q; push Not at this; exact this)).1⟩
theorem again_packed (h : QuorumFits c t) (st : Stands t M.b.n M.b.summed fl (.packed 2)) (full : M.Full t) {y D} (dy : DealsIs y t)
    (hD : Decodes D t fun j => (M.got j).map (·.body t j)) (hP : owned P.val = t.partyList.map pv) (s : ∀ j, (pv j).length < 2 ^ 49) :
    packed.routes.sums_again_decoded y D P ⦃ P' => owned P'.val = t.partyList.map fun j => pv j ++ M.b.given t M.m j 2 ⦄ := by
  have ok := Out.packed_ok h st.formal.1
  have n1 : M.b.n = 1 := by have : 2 = M.b.n + 1 := st.is.2.2.2.1; omega
  have big := usize_wide h.wide
  obtain ⟨pl, pa⟩ := owned_at hP
  refine spec_mono (sums_again_decoded_spec h.wide ok dy (decoded_full full ok hD) P pl fun p a d => ?_) fun P' ⟨a1, a2⟩ =>
    owned_ext a1 fun p u w => by rw [a2 p w u (by omega), pa, sums_given n1]
  have := given_le (b := M.b) (x := M.m) (j := t.partyList[p]) (m := 2) ok (by omega)
  have := s t.partyList[p]
  rw [sums_given n1, ← bytes_length, pa p d a]; omega
end Refine.MoulinMajorityFull.Coordinator.Cf
