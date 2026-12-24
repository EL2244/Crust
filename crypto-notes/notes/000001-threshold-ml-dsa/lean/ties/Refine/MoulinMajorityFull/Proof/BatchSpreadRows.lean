import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRowsGame
import Refine.MoulinMajorityFull.Proof.ReshareListBridge
import Refine.MoulinMajorityFull.Proof.ReshareLoops
open Refine.MoulinMajorityFull.Coordinator MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Spread
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {F : Type} {m : ℕ} [Fact m.Prime]

omit X in
theorem symbolsL_halfRow {OpI : open.Opens F} {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool}
    (hS : Sided OpI L h q') (x : Vals) (c : ℕ) (hx : ∀ k, h.other (x k)) (hz : ∀ k, c ≤ k → x k = 0) (e f : ℕ) :
    symbolsL (halfRow h x c) (numL [e]) f = halfRow h (codeword f x e) (groupsN c f) := by
  have hl : (halfRow h x c).length = c := by simp [halfRow]
  refine List.ext_getElem (by rw [symbolsL_length, hl]; simp [halfRow, numL]) fun g h1 h2 => ?_
  have hg : g < groupsN c f := by simpa [halfRow] using h2
  have key := symbolsL_getD (halfRow h x c) (numL [e]) f (j := 0) (g := g) (by simp [numL]) (by rw [hl]; exact hg)
  rw [hl, zero_mul, zero_add] at key
  rw [← List.getD_eq_getElem _ 0, key]
  simp only [halfRow, List.getElem_map, List.getElem_range]
  rw [(hS.sym f x e g hx).2]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [numL, List.map_cons, List.map_nil, List.getD_cons_zero]
  congr 1
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : (f + 1) * g + k < c
  · simp [hk]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none, hz _ (by omega), h.zero]

theorem listRows_party {OpI : open.Opens F} {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool}
    (hS : Sided OpI L h q') (hw : System.Platform.numBits = 64) (hok : G.Ok) {H H' : Here G} {y : Landing G}
    {fs : alloc.vec.Vec wire.Field} {ld : link.received.Received} {w : String} {g : ℕ}
    (hO : SendOut fs ld H' y) (hfr : HeadFrame H H' false y) (hbare : H'.bare = false)
    (hf : ({ H'.l with n := y.n } : Link G).fields = [.echo w H'.l.task.partyList H'.l.task.partyList [(q', g)]])
    {cr : quorum.Quorum} (hcr : QuorumIs cr H'.l.task) (hnp : NewPoints H'.l.task) (ht : H'.l.task.Ok) (hsm : Small H'.l.task)
    (hnew : H'.l.task.receiverList = []) (hg : g < 2 ^ 22) :
    (∀ j k, h.other (y.lst j k)) ∧ (∀ j k, g ≤ k → y.lst j k = 0) ∧
    ∀ q : Usize, q.val < H'.l.task.partyList.length → ∀ out : alloc.vec.Vec F, Goods L out.val → out.val.length + g ≤ Usize.max →
      open.append_entry OpI.fieldScalarInst out ld cr 0#usize 0#usize q ⦃ r => ∃ l, r.val = out.val ++ l ∧ Goods L l ∧
        l.map L.val = rowAt h H'.l.task y q.val g ⦄ := by
  obtain ⟨kept, common, private', hL, hfs, -, hcut⟩ := hO
  set f : MoulinMajority.Field G := .echo w H'.l.task.partyList H'.l.task.partyList [(q', g)] with hfdef
  have hent : ∀ j, f.entry H'.l.task j = [(q', g)] := fun j => by simp [hfdef, Field.entry]
  obtain ⟨w', a', c', hr⟩ := hfr.common
  have hlst : ∀ j, y.lst j = (y.x.listed j).elim 0 fun z => MoulinMajority.unpack (z.1.entry H'.l.task j) z.2 := by
    intro j; rw [hfr.list rfl, hr]; rfl
  have hcs := (Check.cut_one hf hcut).1
  have hone : ∀ j, y.lst j = 0 ∨ ∃ bs, y.lst j = MoulinMajority.unpack [(q', g)] bs := by
    intro j
    rw [hlst j]
    rcases e : y.x.listed j with _ | ⟨f', bs⟩
    · exact .inl rfl
    · refine .inr ⟨bs, ?_⟩
      have hf' : f' = f := by
        obtain ⟨z, hz, ez⟩ := Option.map_eq_some_iff.1 e
        have hz' := List.mem_of_find?_eq_some hz
        rw [hcs] at hz'
        obtain ⟨u, -, eu⟩ := List.mem_map.1 (List.of_mem_zip hz').1
        have e1 : z.1.1 = f := by rw [← eu]
        have e2 : z.1.1 = f' := (Prod.mk.inj ez).1
        rw [← e2, e1]
      simp only [Option.elim, hf', hent]
  have hhalf0 : h.other 0 := by rw [hS.half]; split <;> rfl
  refine ⟨fun j k => ?_, fun j k hk => ?_, ?_⟩
  · rcases hone j with e | ⟨bs, e⟩ <;> rw [e]
    · exact hhalf0
    · exact hS.other g bs k
  · rcases hone j with e | ⟨bs, e⟩ <;> rw [e]
    · rfl
    · exact unpack_one_zero (q', g) bs hk
  · intro q hq out _ hroom
    obtain ⟨b, hB, hbw⟩ := hS.bits
    have hb64 : b.val ≤ 64 := by rw [hbw]; unfold width; split <;> omega
    have big := Out.wide hw
    have e1 := (Check.cut_one hf hcut).2
    rw [hf] at hL
    have hc : CommonFits H'.l.task [f] common := by unfold CommonFits formsOf; simpa using e1
    have hsend : f.senders H'.l.task = H'.l.task.partyList := by simp [hfdef, Field.senders]
    have hk : q.val < (f.senders H'.l.task).length := by rw [hsend]; exact hq
    have h0 : 0 < ld.fields.val.length := by rw [hL.fields.length_eq]; simp
    have hfrom : (placesOf H'.l.task (ld.fields.val[0]'h0).from).1 = 0 := by
      have hF := hL.fields.get h0 (by simp)
      have hs : sideParties H'.l.task (ld.fields.val[0]'h0).from = H'.l.task.partyList := by have := hF.1; simpa [hsend] using this
      revert hs
      cases (ld.fields.val[0]'h0).from <;> simp [placesOf, sideParties, hnew] <;> intro e <;> simp [← e] at hq
    have hlist : (∃ z, f = .list z) ∨ ∃ w a b z m, f = .echo w a b z m := .inr ⟨_, _, _, _, _, rfl⟩
    have hc' : f.common H'.l.task = (f.senders H'.l.task).map fun j => (f.entry H'.l.task j, 0) := common_listed hlist
    have hsum : ∀ s φ, f ≠ .sum s φ := by intro s φ e; rw [hfdef] at e; cases e
    have hlo : y.lst (H'.l.task.partyList[q.val]'hq) = MoulinMajority.unpack [(q', g)] (pieceAt (f.common H'.l.task) q.val common) := by
      rw [hfr.list rfl, hr]
      have := Check.list_one (l' := H'.l) hf hcut (by rw [hsend]; exact olds_nodup H'.l.task) hc' hsum rfl w' a' c' q.val hk
      simpa [hsend, hent] using this
    refine spec_mono (append_entry_listed L hS.copy hB hb64 hL hc cr hcr 0#usize (by simp) (by simpa using hlist) q.val
      (by simpa using hk) q (by simp [hfrom]) 0#usize (pre := []) (post := []) (y := (q', g)) (by simp [hent]) rfl hbw
      (by rw [big]; simp [Form.size, width]; split <;> omega) (fun v n => h.get (v n)) (fun bs hbs g' hg' => ?_) out hroom) ?_
    · have e := congrArg (·[g']?) (hS.taken g bs hbs)
      simp only [halfRow, List.getElem?_map, List.getElem?_range hg'] at e
      simp only at hg'
      rw [List.getElem?_eq_getElem (by simpa [Bits.taken] using hg')] at e
      exact (Option.some.inj e).symm
    · rintro r ⟨l, hr', hgl, hl⟩
      refine ⟨l, hr', hgl, ?_⟩
      rw [hl, rowAt, List.getElem?_eq_getElem hq]
      simp only [halfRow]
      refine List.map_congr_left fun n hn => ?_
      have hn := List.mem_range.1 hn
      have hp : pieceAt (fieldForms (·.common H'.l.task) [f] 0) q.val (bytesOf (·.common H'.l.task) [f] 0 common) =
          pieceAt (f.common H'.l.task) q.val common := by
        rw [pieceAt_bytesOf _ _ _ (by simp) _ (by simp [fieldForms, hc', hk])]; simp [formsOf]
      simp only [List.getElem_cons_zero, hp, hlo]
      apply ZMod.val_injective
      rw [hS.val, hS.val]
      cases q' <;> simp [cut, skip, span, Form.span, hn, hp]
end Spread
end Refine.MoulinMajorityFull
