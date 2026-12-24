import Aggregate.Circuit.Proof.Fidelity.Gadget
import Aggregate.Circuit.Proof.Fidelity.InnerEnd
import Aggregate.Circuit.Proof.Fidelity.OuterPartPins
import Aggregate.Circuit.Proof.Fidelity.Run
open Aggregate.Iop.Entries Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown.End

open Aggregate.Iop.Oracle Aggregate.Iop.Placement Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Events Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

variable {Nw : ℕ} {β : Type}

theorem parts_of (F : Fixed Nw) {ys : List (System β)} {d : Doms} {D : Compressed.DB (Oracle.Cell sorts) sorts.Val}
    {l : Lst} {ps com} {z : KeyLists.Bundle (KeyLists.each F)} {c ce y R pl call rows leaf fold}
    (hn : listSize com = l.length) (hy : y ∈ ys) (hln : y.pinned.ln = y.kind.cls.pins.n)
    (H : Hosts F z.cls y R pl) (hp : Passes F (KeyLists.each F) com z)
    (hW : (sysOf F z.cls (stmtFor F (KeyLists.each F) com z.cls z.nm z.acc)).Witness z.W)
    (hc : c < (KeyLists.each F).k z.cls)
    (C : Called F ys d D l ps com ((KeyLists.each F).shape z.cls) y call rows)
    (hd : ∀ j < y.pinned.k, digOf (game ys d) D call.salt (base d).msgLab ((base d).code
      ((play F l ps com z c ce y pl call rows leaf fold).msgList j)) =
      some ((play F l ps com z c ce y pl call rows leaf fold).dg j))
    (hr : Recorded d D (play F l ps com z c ce y pl call rows leaf fold)) :
    let p := play F l ps com z c ce y pl call rows leaf fold
    let s := y.pinned
    (Ruled ys d F.eA D p ∧ Meets p ∧ Recorded d D p ∧
      ClaimFold.Holds (table s.MU s.M s.ln s.k s.key fun j => MessageClaim.word ((p.msgList j).map Subtype.val))
        (Fold.acc limbs embAlg p.σ (s.MU + s.M + 6))) ∧ p.digested.l.bm = (z.inner c).bm ∧
      (Decode.Ok F.eA p.reg p.digested.l ce ↔ Decode.Ok F.eA (z.reg F l ps c) (z.inner c) ce) := by
  obtain ⟨⟨hb, hs, -, hmax⟩, hnm, -, -, -, hacc⟩ := hp
  obtain ⟨s1, s2, s3, s4, s5⟩ := H.sizes
  have hold : ((KeyLists.each F).shape z.cls).Holds (listSize com) := hs ▸ (index_class.1 _ hmax).1
  have hN : y.kind.cls.pins.n = ((KeyLists.each F).shape z.cls).ln := hln.symm.trans s4
  have nm : ∀ j < y.pinned.k, (z.nm j).1.Step4 ((KeyLists.each F).shape z.cls) (listSize com) ∧
      (z.nm j).2.length = #(z.nm j).1.bm ∧ ∀ M ∈ (z.nm j).2, M.length ≤ 207 :=
    fun j hj => hnm j (s3 ▸ hj)
  have posns : ∀ j < y.pinned.k,
      y.kind.cls.indices (inK (bitWords (z.nm j).1.bm y.kind.bms)) = (z.nm j).1.bm := fun j hj =>
    indices_bitWords _ _ (hN ▸ hold.1) (hN ▸ (step4_facts hold (nm j hj).1).2)
  have msgList : ∀ j < y.pinned.k, (texts (z.nm j).2).map Subtype.val = (z.nm j).2 :=
    fun j hj => texts_val _ (nm j hj).2.2
  have hck : c < y.pinned.k := s3 ▸ hc
  have h1 : (sysOf F z.cls (stmtFor F (KeyLists.each F) com z.cls z.nm z.acc)).stmt.head? = some 1 := by
    simp [sysOf, Pin.sys, stmtFor, statement, word_one]
  have hpl : Placed (sysOf F z.cls (stmtFor F (KeyLists.each F) com z.cls z.nm z.acc)) R pl := H.placed
  have m : ∀ i < 2 ^ (pinOf z.cls).ly.sl, asg (sysOf F z.cls []) pl z.W (stmt i) =
      (inK (stmtFor F (KeyLists.each F) com z.cls z.nm z.acc)).getD i 0 :=
    (pull_back _ _ _ _ R pl z.W hpl hW).stmt
  have hg : Good limbs (asg (sysOf F z.cls []) pl z.W) y.whole.2 :=
    meets_limbs (sysOf F z.cls (stmtFor F (KeyLists.each F) com z.cls z.nm z.acc)) R pl z.W _ rfl h1 hpl
      H.within hW
  have hD : y.dims = dimsOf F z.cls y.kind.coms y.kind.pre := by
    simp only [System.dims, dimsOf, Kind.bms, hN, s1, s2, s3, s5, nv]
  obtain ⟨r1, r2, r3, r4⟩ := reads F com z.cls z.nm z.acc _ _ _ hb m y.dims hD
  obtain ⟨lf, hlf, -, -, ⟨hL, -⟩, -⟩ := id hr
  have bm : (play F l ps com z c ce y pl call rows leaf fold).digested.l.bm = (z.nm c).1.bm := posns c hck
  have clear : ∀ k < 16, ∀ x, y.kind.clearAt k x ≠ none →
      (play F l ps com z c ce y pl call rows leaf fold).digested.l.clear k x = (z.inner c).clear k x := by
    exact clear_of H _ rfl rfl rfl rfl hlf
  have hM : ∀ j, (play F l ps com z c ce y pl call rows leaf fold).digested.l.M j = (z.inner c).M j := by
    intro j
    show msgOf ((texts (z.nm c).2).map Subtype.val)
      (16 + #{i ∈ y.kind.cls.indices (inK (bitWords (z.nm c).1.bm y.kind.bms)) | i < j}) =
      gives (z.nm c).2 (z.nm c).1.bm j
    rw [msgList c hck, posns c hck, msgOf, if_neg (by omega), Nat.add_sub_cancel_left, gives]
  have c1 := fun k hk x hx => clear k hk x (H.read k hk x (.inl hx))
  have c2 := fun k (hk : k < 11) x hx => clear k (by omega) x (H.read k (by omega) x (.inr ⟨hx, hk⟩))
  refine ⟨⟨⟨⟨hy, s5.trans C.salt.2.symm, hck⟩, fun j hj => ?_, C.root,
      fun ha hcom => C.words _ _ ha (lists_salt hL) hcom,
      C.derived _ _ _ _ fun i _ => msgOf_short _ _⟩,
    ⟨hg, r1.trans H.name.symm, r2.trans ?_,
      r3.trans C.salt.1.symm, fun j hj => ⟨(r4 j hj).1, (r4 j hj).2.1, (r4 j hj).2.2.trans ?_⟩⟩,
    hr, ?_⟩, bm, ok_congr bm (fun j _ => hM j) c1 c2, ok_congr bm.symm (fun j _ => (hM j).symm)
      (fun k hk x hx => (c1 k hk x hx).symm) fun k hk x hx => (c2 k hk x hx).symm⟩
  · obtain ⟨q, q2, -⟩ := nm j hj
    have e : #(y.kind.cls.indices (inK (bitWords (z.nm j).1.bm y.kind.bms))) = #(z.nm j).1.bm := by
      rw [posns j hj]
    refine ⟨C.salt.2 ▸ (step4_facts hold q).1, C.indices _ ?_, e ▸ card_pos.2 q.2.2.1,
      e ▸ s4 ▸ q.2.2.2, ?_, hd j hj⟩
    · have := q.1; rw [hn] at this; exact this
    · refine Eq.trans ?_ e.symm
      rw [← q2]
      exact (List.length_map _).symm.trans (congrArg List.length (msgList j hj))
  · simp [inK, play, List.ofFn_succ, List.range_succ]
  · simp [inK, play, digestFor]
  · have hroom := room F z.cls hb
    have := acc_true F z.cls y _ (asg (sysOf F z.cls []) pl z.W) limbs.U _ s1 s2 H.key
      (fun i hi => (m i (by omega)).trans (getD_word _ i)) hacc
    have e : (KeyLists.each F).mt ((KeyLists.each F).shape z.cls) ((KeyLists.each F).k z.cls) z.nm =
        mtEntries y.pinned.ln y.pinned.k fun j =>
          MessageClaim.word ((texts (z.nm j).2).map Subtype.val) := by
      rw [mt_congr _ _ fun j hj => congrArg MessageClaim.word (msgList j hj), s3, s4]; rfl
    rw [e] at this
    exact this

end Aggregate.Iop.Fidelity.Shown.End
