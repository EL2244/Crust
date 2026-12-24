import Refine.GraupelReshare.Main
/-! # Round 4 opens on the due tags alone, and each of its cases is reached -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Witness (ok_of slice bytes_slice fits)
namespace Witness
/-- If round 4 returns a state, the reply begins with the tag of each old signer on the dealing, under the key of the run. -/
def Gated : Prop := ∀ (C : Setting) c g r st (x : Slice U8) z, c.table = C.table → C.NewJoined c g r st →
  @graupel_reshare.NewJoined.add C.X st C.loaded.ring x = .ok (.Ok z) → ∃ o rid, c.runs r = .joined o rid ∧
    (bytes x.val).take (32 * #o.q.signers) = row (entries fun k =>
      if o.q.Old k then some (C.F.prf (g.made r k) (.tag (o.tagIn rid .dealt rid k k))) else none)
/-- A new party that gets points passes round 4 on some reply. Two other replies of one length, equal after the tags of
the two old signers, give the abort for a false tag and that for malformed input. -/
def Reached : Prop := ∃ (C : Setting) (st : graupel_reshare.NewJoined), (∃ c g r o, C.NewJoined c g r st ∧ o ∈ C.role c r ∧
    #o.q.signers = 2 ∧ o.me.party ∉ Reshare.low (C.L.t o.q.new)) ∧
  (∃ (x : Slice U8), ∃ z, @graupel_reshare.NewJoined.add C.X st C.loaded.ring x = .ok (.Ok z)) ∧
  ∃ (x x' : Slice U8), x.length = x'.length ∧ (bytes x.val).drop 64 = (bytes x'.val).drop 64 ∧
    @graupel_reshare.NewJoined.add C.X st C.loaded.ring x = .ok (.Err .BadTag) ∧
    @graupel_reshare.NewJoined.add C.X st C.loaded.ring x' = .ok (.Err .Malformed)
namespace Dealing
theorem due_eq {C : Setting} (g : Reshare.Ring C.M.kem) (r : ℕ) (o : Role C.L) (rid : Digest) (hme : 128 ≤ o.me.val) :
    (fun k : Number => if o.q.Old k then some (C.F.prf (g.made r k) (.tag (o.tagIn rid .dealt rid k k))) else none) =
      Dealt.due C g r o rid := funext fun k => by
  unfold Dealt.due
  split
  · rename_i hk
    have : o.q.Keyed o.me k := ⟨fun e => by have := hk.1; rw [e] at this; omega, .inr ⟨hk, hme⟩⟩
    rw [Setting.tagOf, Setting.pairKey, if_pos this]
  · rfl
theorem gate (hP : Participants) (C : Setting) (c g r st) (x : Slice U8) (z) (ht : c.table = C.table)
    (h : C.NewJoined c g r st) (e : @graupel_reshare.NewJoined.add C.X st C.loaded.ring x = .ok (.Ok z)) :
    ∃ o rid, c.runs r = .joined o rid ∧
      (bytes x.val).take (32 * #o.q.signers) = row (entries (Dealt.due C g r o rid)) := by
  have hA := (hP.1 C c g r ht).2.2.2.2.1 st x h
  obtain ⟨o, rid, hrun, hj, htk⟩ := h
  refine ⟨o, rid, hrun, ?_⟩
  have hrole : C.role c r = some o := by simp [Setting.role, hrun]
  by_cases hf : ∃ m, (∃ p t, m = Msg.points p t) ∧ C.Encodes c r (bytes x.val) m
  · obtain ⟨m, ⟨p, t, rfl⟩, en⟩ := hf
    obtain ⟨out, e1, e2⟩ := ok_of (hA.1 _ ⟨⟨_, _, rfl⟩, en⟩)
    obtain rfl : out = .Ok z := Result.ok_injective (e1.symm.trans e)
    obtain ⟨o', ho', hot, hon, hx⟩ := en
    rw [hrole, Option.mem_some_iff] at ho'; subst ho'
    have e3 := e2.1
    rw [Deal.advance_points C c g r o hrun htk.1 p hon t hot] at e3
    by_cases htag : t = Dealt.due C g r o rid
    · have tl : (row (entries t)).length = 32 * #o.q.signers := by
        rw [htag, Relay.row_on_length (Dealt.on_due C g r o rid), Lead.card_olds]
      rw [hx, List.take_left' tl, htag]
    · rw [if_neg htag] at e3; cases e3
  · obtain ⟨out, e1, e2⟩ := ok_of (hA.2 fun m hm => hf ⟨m, hm⟩)
    have e3 := Result.ok_injective (e.symm.trans e1)
    rw [e2] at e3; cases e3

def farCore : Core Witness.setting.E Witness.line := ⟨(1, 1), Witness.table, Witness.setting.named, none, fun _ => .idle⟩
theorem far_joined (hP : Participants) : ∃ st c g s rid, setting.NewJoined c g 0 st ∧
    c.runs 0 = .joined ⟨request, newNo 1, s⟩ rid ∧ c.table = setting.table := by
  obtain ⟨out, e1, h1⟩ := ok_of ((((hP.1 setting farCore (store (1, 1)) 0 rfl).2.1 rfl (arr 64#usize (seed (1, 1))) (arr 32#usize 0) 2#u8
    noNames group (committee 0) (committee 1) task (arr 48#usize 0) 0 id' (bytes_arr 64#usize _) (bytes_arr 32#usize _) named group_pk
    (stands_nil noNames_val rfl)
    (seats 0) (seats 1)).2 rfl).1 id' {0, 1} rfl (bytes_slice ..))
  rcases out with s₁ | e
  swap
  · exact (h1.2 ⟨admitted, (if_neg fun c => absurd (congrArg Fin.val c.1) (show (1 : ℕ) ≠ 0 by decide)).trans (if_pos ⟨rfl, by decide, rfl⟩), rfl⟩).elim
  obtain ⟨tid, nonce, e⟩ := greet_core (C := setting) farCore (store (1, 1)) 0 request (newNo 1) (fixed 48 (arr 48#usize 0).val)
  have g1 := h1.2.2.1
  erw [e] at g1
  generalize fixed 48 (arr 48#usize 0).val = s at g1
  obtain ⟨x₂, u, caps, t, rid, a, b⟩ := greeted_ok (C := setting) (put_runs (c := farCore) (r := 0) (.greeted ⟨request, newNo 1, s⟩ tid nonce))
    (new_mem.2 (show (1 : Party).val < 3 by decide))
  obtain ⟨s₂, g₂, e2, h2, -⟩ := advance_ok ((hP.1 setting _ _ 0 rfl).2.2.1.2 _ x₂ g1) _ ⟨⟨_, _, rfl⟩, a⟩ b (by simp)
  exact ⟨_, _, _, _, _, h2, put_runs _, rfl⟩
def bad (n : ℕ) : Bytes := pack (2 ^ 28) (List.replicate (6 * n) (2 ^ 28 - 1))
theorem bad_length (n : ℕ) : (bad n).length = 21 * n := by
  rw [bad, pack_length, Residues.size_28, List.length_replicate]; omega
theorem not_bad {n : ℕ} (hn : 0 < n) (x : ℕ → ZQ) : limbBytes n x ≠ bad n := fun e => by
  rw [Values.limbBytes_eq, bad] at e
  have e := pack_inj (by rw [Values.limbList_length, List.length_replicate]) (Values.limbList_lt n x)
    (fun y hy => by rw [List.eq_of_mem_replicate hy]; norm_num) e
  have h := Values.limbList_get n x 0 0 (by norm_num) hn
  rw [e, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate] at h
  have p : 0 < prime 0 ∧ prime 0 < 2 ^ 28 := by decide +kernel
  have := Nat.mod_lt (x 0).val p.1
  omega
/-- Such a party passes on the due tags, and two replies that encode no message, of one length and with the same bytes
after the tags, give BadTag and Malformed. So both branches of unread are reached, and the kind shows whether the tags hold. -/
theorem kinds (hP : Participants) (C : Setting) (c g r st o rid) (ht : c.table = C.table) (h : C.NewJoined c g r st)
    (hrun : c.runs r = .joined o rid) (far : o.me.party ∉ Reshare.low (C.L.t o.q.new)) (hS : 0 < #o.q.signers) :
    (∃ (x : Slice U8), ∃ z, @graupel_reshare.NewJoined.add C.X st C.loaded.ring x = .ok (.Ok z)) ∧
    ∃ (x x' : Slice U8), x.length = x'.length ∧
      (bytes x.val).drop (32 * #o.q.signers) = (bytes x'.val).drop (32 * #o.q.signers) ∧
      @graupel_reshare.NewJoined.add C.X st C.loaded.ring x = .ok (.Err .BadTag) ∧
      @graupel_reshare.NewJoined.add C.X st C.loaded.ring x' = .ok (.Err .Malformed) := by
  have hA := fun x => (hP.1 C c g r ht).2.2.2.2.1 st x h
  obtain ⟨o', rid', hrun', hj, htk⟩ := h
  rw [hrun] at hrun'; cases hrun'
  have hme : 128 ≤ o.me.val := htk.1
  have hc : #o.q.signers ≤ 128 := by simpa using o.q.signers.card_le_univ
  have hrole : C.role c r = some o := by simp [Setting.role, hrun]
  have olds' {t : Number → Option Key} : On (fun k => o.q.Old k ∧ k ≠ o.me) t ↔ On (· ∈ olds o.q) t := by
    refine forall_congr' fun k => iff_congr Iff.rfl (.trans ?_ Lead.mem_olds.symm)
    exact and_iff_left_of_imp fun hk e => by have := hk.1; rw [e] at this; omega
  obtain ⟨D, hD0⟩ : ∃ D, D = row (entries (Dealt.due C g r o rid)) := ⟨_, rfl⟩
  have hD : D.length = 32 * #o.q.signers := by rw [hD0, Relay.row_on_length (Dealt.on_due C g r o rid), Lead.card_olds]
  constructor
  · let p : ByParty Point := fun j => if j ∈ o.q.signers then some 0 else none
    have hp : On (· ∈ o.q.signers) p := Witness.on_ite _ _
    have hp' : On (fun j => j ∈ o.q.signers ∧ o.me.party ∉ Reshare.low (C.L.t o.q.new)) p := fun j => (hp j).trans (by simp [far])
    have hl : (D ++ pointsBytes p).length ≤ 2 ^ 32 - 1 := by rw [List.length_append, hD, Deal.points_length hp]; omega
    have en : C.Encodes c r (bytes (slice _ (fits hl)).val) (.points p (Dealt.due C g r o rid)) :=
      ⟨o, hrole, olds'.2 (Dealt.on_due C g r o rid), hp', by rw [bytes_slice, hD0]⟩
    obtain ⟨z, -, e, -⟩ := Witness.advance_ok (hA (slice _ (fits hl))) _ ⟨⟨_, _, rfl⟩, en⟩
      (by rw [Deal.advance_points C c g r o hrun hme p hp' _ (olds'.2 (Dealt.on_due C g r o rid)), if_pos rfl]) (by simp)
    exact ⟨_, z, e⟩
  obtain ⟨Y, hY0⟩ : ∃ Y : Bytes, Y = bad 15400 ++ List.replicate (323400 * (#o.q.signers - 1)) 0 := ⟨_, rfl⟩
  have hY : Y.length = 323400 * #o.q.signers := by rw [hY0, List.length_append, bad_length, List.length_replicate]; omega
  have un (T : Bytes) (hT : T.length = 32 * #o.q.signers) (m) : ¬ ((∃ p t, m = Msg.points p t) ∧ C.Encodes c r (T ++ Y) m) := by
    rintro ⟨⟨p, t, rfl⟩, o', ho', hot, hon, hx⟩
    rw [hrole, Option.mem_some_iff] at ho'; subst ho'
    have tl : (row (entries t)).length = 32 * #o.q.signers := by rw [Relay.row_on_length (olds'.1 hot), Lead.card_olds]
    have e := (List.append_inj hx (hT.trans tl.symm)).2
    obtain ⟨j, hj, ej⟩ := exists_place (S := o.q.signers) (k := 0) hS
    obtain ⟨y, hy⟩ := (Deal.points_chunk (S := o.q.signers) (x := p) (fun j => (hon j).trans (by simp [far])) hj).1
    rw [ej, ← e, hY0] at hy
    refine not_bad (n := 15400) (by norm_num) (flat y) (hy.trans ?_)
    show ((_ : Bytes).drop (323400 * 0)).take 323400 = _
    rw [Nat.mul_zero, List.drop_zero, List.take_left' (show (bad 15400).length = 323400 from bad_length 15400)]
  have same := due_eq g r o rid hme
  have l (T : Bytes) (hT : T.length = 32 * #o.q.signers) : (T ++ Y).length ≤ 2 ^ 32 - 1 := by rw [List.length_append, hT, hY]; omega
  have hD' : (D.map (· + 1)).length = 32 * #o.q.signers := by rw [List.length_map, hD]
  have ne : D.map (· + 1) ≠ D := by
    intro e
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_pos (show 0 < D.length by omega)
    have := (List.cons.inj e).1
    exact absurd this (by clear * -; revert a; decide +kernel)
  refine ⟨slice _ (fits (l _ hD')), slice _ (fits (l _ hD)), ?_, ?_, ?_, ?_⟩
  · rw [Slice.length, Slice.length, ← bytes_length, ← bytes_length, bytes_slice, bytes_slice, List.length_append,
      List.length_append, hD, hD']
  · rw [bytes_slice, bytes_slice, List.drop_left' hD, List.drop_left' hD']
  · obtain ⟨out, e1, e2⟩ := ok_of ((hA (slice _ (fits (l _ hD')))).2 (by rw [bytes_slice]; exact un _ hD'))
    rw [e1, e2, bytes_slice]
    simp only [Setting.unread, hrun]
    rw [same, if_neg far, if_pos ⟨by rw [List.length_append, hD', hY]; omega, by rw [List.take_left' hD', ← hD0]; exact ne⟩]
  · obtain ⟨out, e1, e2⟩ := ok_of ((hA (slice _ (fits (l _ hD)))).2 (by rw [bytes_slice]; exact un _ hD))
    rw [e1, e2, bytes_slice]
    simp only [Setting.unread, hrun]
    rw [same, if_neg fun a => a.2 (by rw [List.take_left' hD, hD0])]
end Dealing
theorem gated : Gated := fun C c g r st x z ht h e => by
  obtain ⟨o, rid, hr, a⟩ := Dealing.gate Main.participants C c g r st x z ht h e
  obtain ⟨o', rid', hr', -, tk⟩ := h
  rw [hr] at hr'; cases hr'
  exact ⟨o, rid, hr, by rw [Dealing.due_eq g r o rid tk.1]; exact a⟩
theorem reached : Reached := by
  obtain ⟨st, c, g, s, rid, h, hr, ht⟩ := Dealing.far_joined Main.participants
  have far : (newNo 1).party ∉ Reshare.low 2 := by decide
  exact ⟨_, st, ⟨c, g, 0, ⟨request, newNo 1, s⟩, h, by unfold Setting.role; erw [hr]; rfl,
    show #({0, 1} : Finset Party) = 2 by decide, far⟩,
    Dealing.kinds Main.participants _ c g 0 st _ rid ht h hr far (show 0 < #({0, 1} : Finset Party) by decide)⟩
end Witness
end Refine.GraupelReshare
