import Refine.MoulinMajorityFull.Proof.CoordinatorOutWire
import Refine.MoulinMajorityFull.Proof.LinkSmall
import Refine.MoulinMajorityFull.Proof.WireReaders
import Moulin.Proof.Chain.GateInst
open Common _root_.Rust MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {n : ℕ} {kept : Bool} {fl : wire.Field} {f : MoulinMajority.Field G} {i j : Party G}

namespace Out
theorem after_olds (h : QuorumFits c t) : t.afterCommit.partyList = holders t true := by
  obtain ⟨-, b⟩ := h.batch
  rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> first | rfl | cases b
def Committed (fs : List (MoulinMajority.Field G)) : Prop := ∃ a b x y, Field.echo "locked" a b x y ∈ fs
theorem readers_eq (b : Board G) : b.readers t = if Committed b.fields then t.afterCommit.partyList else t.partyList := by
  refine if_congr (List.any_eq_true.trans ⟨fun ⟨f, m, u⟩ => ?_, fun ⟨_, _, _, _, m⟩ => ⟨_, m, rfl⟩⟩) rfl rfl
  split at u; exacts [⟨_, _, _, _, m⟩, nomatch u]
theorem read_iff {l fs} (h : Read t l fs) (z : t.slots ≠ 0) : (∀ c ∈ l, c.to = .Signers) ↔ Committed fs := by
  refine (h z).trans (List.any_eq_true.trans ⟨fun ⟨f, m, u⟩ => ?_, fun ⟨_, _, _, _, m⟩ => ⟨_, m, rfl⟩⟩)
  split at u; exacts [⟨_, _, _, _, m⟩, nomatch u]
theorem readers (h : QuorumFits c t) (l : Slice wire.Field) {b : Board G} (e : List.Forall₂ (Stands t n kept) l.val b.fields)
    (rd : Read t l.val b.fields) : wire.readers l ⦃ s => sideParties t s = b.readers t ⦄ := by
  have nw : t.receivers = ∅ := by have := news h; rwa [Task.receiverList, ← List.length_eq_zero_iff, Finset.length_sort, Finset.card_eq_zero] at this
  refine spec_mono (wire_readers_spec l) ?_
  rintro _ rfl
  unfold readersOf
  rw [readers_eq, after_olds h]
  replace rd := read_iff rd
  generalize b.fields = fs at e rd ⊢
  cases e' : l.val with
  | nil => rw [e'] at e; cases e; simp [sideParties, news h, Committed]
  | cons x r =>
    obtain ⟨f, -, a⟩ := forall₂_left e x (by simp [e'])
    have := (a.is.2.1 nw).2
    rw [if_neg (by cases q : x.to <;> simp_all [isNewSide])]
    by_cases z : t.slots = 0
    · have : holders t true = t.partyList := by rw [holders, if_pos rfl, signers_zero z]; rfl
      rw [this, ite_self]; split_ifs <;> simp [sideParties, news h, this]
    have ik (y : wire.Field) : isSigners y.to = true ↔ y.to = .Signers := by cases y.to <;> simp [isSigners]
    have := rd z
    rw [e'] at this
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_eq_true, ik, ← this]
    split_ifs <;> simp [sideParties, news h]
variable [X : MoulinMajority.Rust.Ext]
theorem rows {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] (L : Laws I m) (h : QuorumFits c t) {form : wire.Vector} {b g} (e : VecIs form (b, g))
    (g0 : g ≠ 0) (hg : g < 2 ^ 22) (y : Slice U8) {vs : List (ZMod m)}
    (read : wire.read_into I y (alloc.vec.Vec.new F) ⦃ r => Goods L r.val ∧ r.val.map L.val = vs ⦄) (gs : groupsN vs.length t.f = g)
    {w : Party G → Vals} (hw : ∀ j (a : j < t.partyList.length), ∀ k < g, ((symbolsL vs (numL (t.partyList.map G.point)) t.f).getD (j * g + k) 0).val =
      if b then (w t.partyList[j] k).2.val else (w t.partyList[j] k).1.val) :
    wire.rows I c form y ⦃ r => bytes (show alloc.vec.Vec U8 from r).val = t.partyList.flatMap fun j => MoulinMajority.pack [(b, g)] (w j) ⦄ := by
  have big := wide h.wide
  have le := few h
  have f1 := olds_length_ge h.ok h.batch.1
  have ol := old_length h.is
  have hf := h.is.f
  have ng : t.partyList.length * g ≤ 128 * 2 ^ 22 := Nat.mul_le_mul le hg.le
  obtain ⟨s1, s3, s2⟩ := sane h.wide (.inl ⟨_, e⟩) (e.1 ▸ hg)
  have cb : form.count.val * form.bits.val ≤ 2 ^ 22 * 64 := Nat.mul_le_mul (e.1 ▸ hg.le) s1
  unfold wire.rows
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
    uncurry_apply_pair]
  step with read as ⟨v, gv, ev⟩
  have vl : v.val.length = vs.length := by rw [← ev, List.length_map]
  step with points_symbols_spec L v.deref c.old.deref c.f (by simpa using gv) (by omega) (by simp only [Plan.deref_val, ol, vl, hf, gs]; omega)
    as ⟨R, gR, eR⟩
  simp only [Plan.deref_val, ev, h.is.old, hf] at eR
  have Rl : (alloc.vec.Vec.val R).length = t.partyList.length * g := by
    have := congrArg List.length eR
    rwa [List.length_map, symbolsL_length, gs, numL, List.length_map, List.length_map] at this
  have c0 : (form.count != 0#usize) = true := by have := e.1; scalar_tac
  simp only [massert, c0, if_true, bind_tc_ok]
  step with Bits.len_spec form (by omega) as ⟨z, ez⟩
  have : c.old.len.val * z.val ≤ 128 * 2 ^ 30 := Nat.mul_le_mul (by simp; omega) (by omega)
  step as ⟨z2, _⟩
  unfold wire.rows_loop
  have cg : form.count.val = g := e.1
  refine loop.spec_decr_nat (fun x => t.partyList.length * g - x.2.val) (fun x => ∃ j ≤ t.partyList.length, x.2.val = j * g ∧
    bytes (alloc.vec.Vec.val x.1) = (t.partyList.take j).flatMap (fun j => MoulinMajority.pack [(b, g)] (w j)) ∧ (alloc.vec.Vec.val x.1).length ≤ j * 2 ^ 30)
    _ _ _ ?_ ⟨0, by simp, by simp, rfl, Nat.zero_le _⟩
  rintro ⟨out, a⟩ ⟨j, hj, a1, a2, a3⟩
  unfold wire.rows_loop.body
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair]
  dsimp only at a1 a2 a3
  split
  · rename_i lt
    have jl : j < t.partyList.length := by
      by_contra u
      have : t.partyList.length * g ≤ j * g := Nat.mul_le_mul_right _ (by omega)
      scalar_tac
    have : (j + 1) * g ≤ t.partyList.length * g := Nat.mul_le_mul_right _ jl
    rw [Nat.succ_mul] at this
    step as ⟨i5, e5⟩
    rw [if_neg (by scalar_tac)]
    step as ⟨z, ez⟩
    step as ⟨s, es, ls⟩
    have res : Bits.residues L s.val = Bits.wordsOf b g (w t.partyList[j]) := by
      refine List.ext_getElem (by simp; scalar_tac) fun k k1 k2 => ?_
      have kg : k < g := by simpa using k2
      have := hw j jl k kg
      rw [← eR, List.getD_eq_getElem _ _ (by simp; omega)] at this
      simp only [Bits.residues, Bits.wordsOf, List.getElem_map, List.getElem_range, ← this, es, List.slice, List.getElem_take,
        List.getElem_drop, a1]
    step with Bits.vector_write_values_spec L form out s (fun x m => gR x (List.mem_of_mem_drop (List.mem_of_mem_take (es ▸ m)))) s1
      (by scalar_tac) (fun x m => (Bits.wordsOf_lt x (res ▸ m)).trans_le (e.2.1 ▸ Bits.modulus_le _)) (by omega) (by omega) as ⟨o, eo⟩
    rw [res, e.2.1, ← Bits.pack_one] at eo
    refine ⟨⟨j + 1, jl, by rw [Nat.succ_mul]; omega, ?_, ?_⟩, by omega⟩
    · rw [eo, a2, List.take_add_one, List.getElem?_eq_getElem jl, List.flatMap_append]; simp
    · have := congrArg List.length eo
      rw [bytes_length, List.length_append, bytes_length, Byte.pack_length, Bits.size_one, ← cg, show MoulinMajority.width b = form.bits.val from e.2.1.symm] at this
      omega
  · have : j = t.partyList.length := by
      by_contra u
      have : (j + 1) * g ≤ t.partyList.length * g := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; scalar_tac
    exact (spec_ok _).2 (a2.trans (by rw [this, List.take_length]))
theorem spread (h : QuorumFits c t) {w x} (e : Stands t n kept fl (.batched w x)) (y : Slice U8) {v} (hy : bytes y.val = MoulinMajority.pack [x] v) :
    fl.spread c y ⦃ r => bytes (show alloc.vec.Vec U8 from r).val =
      t.partyList.flatMap fun j => MoulinMajority.pack [(x.1, t.groups x.2)] (codeword t.f (MoulinMajority.unpack [x] (bytes y.val)) (G.point j)) ⦄ := by
  have big := wide h.wide
  obtain ⟨b, m⟩ := x
  have m0 : m ≠ 0 := e.spread _ _ rfl
  have mlt : m < 2 ^ 22 := by
    have := e.is.2.2.2.2.1; unfold VecsAre at this
    have u := (e.entry nofun).2
    generalize fl.entry.val = l at this u
    cases this with | cons a _ => have := u _ List.mem_cons_self; rwa [a.1] at this
  have gl : t.groups m ≤ m ∧ t.groups m ≠ 0 := by
    unfold Task.groups Check.ceilDiv
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0
    exact ⟨Nat.div_le_of_le_mul (by simp; nlinarith), (Nat.div_pos (by omega) (by omega)).ne'⟩
  have yl : y.val.length = Form.size [(b, m)] := by rw [← bytes_length, hy, Byte.pack_length]
  have ys : y.val.length ≤ 2 ^ 30 := by rw [yl, Bits.size_one]; unfold MoulinMajority.width; split_ifs <;> omega
  have cu : cut (span (b, m)) (MoulinMajority.unpack [(b, m)] (bytes y.val)) = MoulinMajority.unpack [(b, m)] (bytes y.val) := by
    rw [hy, Byte.unpack_pack]; funext k; cases b <;> simp [cut, span, Form.span] <;> omega
  unfold wire.Field.spread
  step with symbols h e as ⟨form, ef⟩
  refine spec_bind fpLaws.modulus fun p ep => ?_
  have md := ef.2.2
  cases b
  · rw [if_pos (UScalar.eq_of_val_eq (md.trans ep.symm))]
    refine rows fpLaws h ef gl.2 (gl.1.trans_lt mlt) y (vs := (List.range m).map fun i => (MoulinMajority.unpack [(false, m)] (bytes y.val) i).1)
      (spec_mono (Bits.into_p y yl _ (by omega) (by simp; omega)) fun r ⟨l, el, hl⟩ => ?_) (by simp [groupsN_eq_per, Task.groups]) fun j a k hk => ?_
    · obtain ⟨u1, u2⟩ := Bits.holdsP_iff.1 hl
      rw [show r.val = l from el]
      exact ⟨u1, u2.trans (by simp [Bits.wordsOf, Function.comp_def])⟩
    · have := symbolsL_fst (MoulinMajority.unpack [(false, m)] (bytes y.val)) (span (false, m)) t.f (t.partyList.map G.point) (j := j) (g := k) (by simpa using a)
        (by rwa [groupsN_eq_per])
      rw [cu, groupsN_eq_per, List.getD_eq_getElem (t.partyList.map _) _ (by simpa using a), List.getElem_map] at this
      exact congrArg ZMod.val this
  · rw [if_neg fun u => absurd (md.symm.trans ((congrArg UScalar.val u).trans ep)) (show q ≠ Moulin.P by decide)]
    refine rows fqLaws h ef gl.2 (gl.1.trans_lt mlt) y (vs := (List.range m).map fun i => (MoulinMajority.unpack [(true, m)] (bytes y.val) i).2)
      (spec_mono (Bits.into_q y yl _ (by omega) (by simp; omega)) fun r ⟨l, el, hl⟩ => ?_) (by simp [groupsN_eq_per, Task.groups]) fun j a k hk => ?_
    · obtain ⟨u1, u2⟩ := Bits.holdsQ_iff.1 hl
      rw [show r.val = l from el]
      exact ⟨u1, u2.trans (by simp [Bits.wordsOf, Function.comp_def])⟩
    · have := symbolsL_snd (MoulinMajority.unpack [(true, m)] (bytes y.val)) (span (true, m)) t.f (t.partyList.map G.point) (j := j) (g := k) (by simpa using a)
        (by rwa [groupsN_eq_per])
      rw [cu, groupsN_eq_per, List.getD_eq_getElem (t.partyList.map _) _ (by simpa using a), List.getElem_map] at this
      exact congrArg ZMod.val this
theorem key_hashes (h : QuorumFits c t) {p} (hp : At t p i) (rid : Array U8 64#usize) (keys : Slice U8)
    (hk : keys.val.length = 64 * (t.partners i).length) : link.key_hashes rid c p keys ⦃ r => bytes r.val = (t.partners i).flatMap fun j =>
      (X.gOf "key" (((bytes keys.val).drop (64 * (t.partners i).idxOf j)).take 64 :: bytes rid.val ::
        ((bareLink t 0 i).ends j).map (MoulinMajority.le 2 ∘ t.number))).read 0 192 ⦄ := by
  have big := wide h.wide
  have le := few h
  have sub : t.partners i ⊆ t.partyList := fun x m => by
    have := List.mem_of_mem_erase m
    split_ifs at this
    · simpa [news h] using this
    · exact Linking.Keep.dealers_sub this
  have nd : (t.partners i).Nodup := by
    refine List.Nodup.erase _ ?_
    split_ifs
    · simpa [news h] using olds_nodup t
    · exact dealers_eq t ▸ (olds_nodup t).sublist (List.take_sublist _ _)
  have pl : (t.partners i).length ≤ 128 := (nd.subperm sub).length_le.trans le
  unfold link.key_hashes link.key_hashes_loop link.TOLD link.RUN_KEY
  step with partners h hp as ⟨ps, eps⟩
  have l : ps.val.length = (t.partners i).length := by simpa using congrArg List.length eps
  step as ⟨i1, _⟩
  step as ⟨i2, _⟩
  let out (j : Party G) := (X.gOf "key" (((bytes keys.val).drop (64 * (t.partners i).idxOf j)).take 64 :: bytes rid.val ::
    ((bareLink t 0 i).ends j).map (MoulinMajority.le 2 ∘ t.number))).read 0 192
  refine loop.spec_decr_nat (fun x => ps.val.length - x.2.val) (fun x => x.2.val ≤ ps.val.length ∧
    bytes x.1.val = ((t.partners i).take x.2.val).flatMap out ∧ x.1.val.length = 192 * x.2.val) _ _ _ ?_ ⟨by simp, rfl, rfl⟩
  rintro ⟨hs, k⟩ ⟨a1, a2, a3⟩
  unfold link.key_hashes_loop.body link.RUN_KEY
  dsimp only at *
  split
  swap
  · exact (spec_ok _).2 (a2.trans (by rw [List.take_of_length_le (by scalar_tac)]))
  have kl : k.val < (t.partners i).length := by scalar_tac
  step as ⟨z, ez⟩
  rw [if_pos (by scalar_tac)]
  step as ⟨o, eo⟩
  generalize hj : (t.partners i)[k.val] = j
  have jm : j ∈ t.partyList := sub (hj ▸ List.getElem_mem _)
  have oj : o.val = t.partyList.idxOf j := by
    have := congrArg (·[k.val]?) eps
    simpa [Rust.nats, kl, hj, eo, List.getElem?_eq_getElem (show k.val < ps.val.length by omega)] using this
  have ho : At t o j := by simp [At, oj, List.idxOf_lt_length_of_mem jm]
  obtain ⟨u, ui⟩ := party h hp
  obtain ⟨u', uj⟩ := party h ho
  have num (x) : t.number x = G.point x := if_neg fun m => by have := mem_news.2 m; rw [news h] at this; cases this
  have ord : t.number i < t.number j ↔ p.val < o.val := by
    obtain ⟨b1, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    obtain ⟨b2, e2⟩ := List.getElem?_eq_some_iff.1 ho
    rw [num, num, ← e2, (h.ok.2 t.committee).1.lt_iff_lt (h.batch.1.1 (mem_olds.1 (List.getElem_mem _))) (h.batch.1.1 (mem_olds.1 (List.getElem_mem _)))]
    exact (Finset.sortedLT_sort t.parties).getElem_lt_getElem_iff
  step with link.lower_first_spec p o as ⟨a, ea⟩
  step as ⟨low, el⟩
  step as ⟨high, eh⟩
  have lh : low.val = min p.val o.val ∧ high.val = max p.val o.val := by
    have b0 := congrArg (·[0]?) ea
    have b1 := congrArg (·[1]?) ea
    simp only [List.getElem?_map] at b0 b1
    constructor
    · simpa [el] using b0
    · simpa [eh] using b1
  step with link.block_spec keys k (by omega) as ⟨s, es⟩
  simp only [Std.lift, bind_tc_ok]
  have np : NewPoints t := fun k a => by simp [news h] at a
  step with quorum_wide_spec h.ok h.batch.1 np h.is low (by omega) as ⟨w1, e1⟩
  step with quorum_wide_spec h.ok h.batch.1 np h.is high (by omega) as ⟨w2, e2⟩
  refine spec_bind (g_under_spec s (spells_toStr "key" (by decide +kernel)) _) fun g eg => ?_
  obtain ⟨x, x1, x2⟩ := eg.at
  step with bytes_spec 192#usize x1 as ⟨told, _, et, _⟩
  step with Plan.extend8 hs told.to_slice (by simp; omega) as ⟨hs', ehs⟩
  step as ⟨k', ek⟩
  refine ⟨by omega, ?_, by simp [ehs]; omega, by omega⟩
  rw [ehs, bytes_append, a2, ek, List.take_add_one, List.getElem?_eq_getElem kl, hj, List.flatMap_append]
  refine congrArg _ ?_
  have ends : ((bareLink t 0 i).ends j).map (MoulinMajority.le 2 ∘ t.number) = [bytes w1.val, bytes w2.val] := by
    rw [e1, e2]
    simp only [Link.ends, bareLink, ord]
    split_ifs with d
    · simp [lh, Nat.min_eq_left d.le, Nat.max_eq_right d.le, ui, uj]
    · simp [lh, Nat.min_eq_right (Nat.not_lt.1 d), Nat.max_eq_left (Nat.not_lt.1 d), ui, uj]
  simp only [Option.toList_some, List.flatMap_singleton, out, ends, show (t.partners i).idxOf j = k.val from hj ▸ nd.idxOf_getElem _ kl]
  rw [Code.to_slice_val, et, x2.first (by decide), es, bytes_take, bytes_drop]
  simp [parts, Array.make]
end Out
end Refine.MoulinMajorityFull.Coordinator
