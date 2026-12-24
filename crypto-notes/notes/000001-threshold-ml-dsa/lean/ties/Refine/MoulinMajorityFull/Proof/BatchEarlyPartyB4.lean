import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyRound
import Refine.MoulinMajorityFull.Proof.Game.Run.Lens
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import MoulinMajority.Proof.Packed.SizeForms
open _root_.Rust MoulinMajority MoulinMajority.ByteBlame
open moulin_majority_full.wire
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem b4_fields {H : Here G} (htr : H.l.attempts = 0) (hn : H.l.n = 3) (hb : ∃ S key, H.l.task = .batch S key H.l.task.attempts) :
    (H.staged .other).l.fields = [.sum H.l.task.dealers [(false, 3136 * H.l.task.attempts)], .octets (H.l.task.rounders.sort (· ≤ ·)),
      .toCoordinator H.l.task.partyList [(false, 40), (true, 40)], .image (1536 * H.l.task.attempts)] := by
  simp only [Here.staged, Link.fields, htr, hn, if_true]
  obtain ⟨S, key, e⟩ := hb
  rw [e]; rfl

theorem b4_round {H : Here G} (htr : H.l.attempts = 0) (hn : H.l.n = 3)
    (hb : ∃ S key, H.l.task = .batch S key H.l.task.attempts)
    {k : Usize} {fshown : wire.Field} (hsh : Field.revealed k = ok fshown) (hk : k.val = 3136 * H.l.task.attempts)
    {more : alloc.vec.Vec wire.Field}
    (hmore : List.Forall₂ (FieldIs H.l.task 3 false) more.val
      [.octets (H.l.task.rounders.sort (· ≤ ·)), .toCoordinator H.l.task.partyList [(false, 40), (true, 40)], .image (1536 * H.l.task.attempts)])
    {b : Message G} {e d0 d1 v9 : alloc.vec.Vec U8}
    (he : bytes e.val = if H.l.party ∈ H.l.task.dealers then MoulinMajority.pack [(false, 3136 * H.l.task.attempts)] b.sum else [])
    (hd0 : bytes d0.val = if H.l.party ∈ H.l.task.rounders then (H.l.audited.sort (· ≤ ·)).flatMap (H.seeds.getD · []) else [])
    (hd0l : H.l.party ∈ H.l.task.rounders → d0.val.length = 64 * H.l.task.attempts)
    (hd1 : bytes d1.val = MoulinMajority.pack [(false, 40), (true, 40)] b.toCoordinator)
    {fs' : alloc.vec.Vec wire.Field} (hfs : fs'.val = fshown :: more.val)
    {dt' : alloc.vec.Vec (alloc.vec.Vec U8)} (hdt : dt'.val = [e, d0, d1, v9]) :
    Round X.toTables fs' dt' H b ∅ false false .other := by
  have hF := b4_fields htr hn hb
  obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec k)
  obtain rfl : f' = fshown := by simpa [e'] using hsh
  have hml : more.val.length = 3 := hmore.length_eq
  have hl4 : fs'.val.length = 4 := by rw [hfs]; simp [hml]
  have hdl : dt'.val.length = fs'.val.length := by rw [hdt, hl4]; rfl
  have hlen : ∀ v : alloc.vec.Vec U8, (bytes v.val).length = v.val.length := fun v => by simp [bytes]
  have hau : H.l.task.audits = H.l.task.attempts := hb.elim fun _ h => h.elim fun _ h => audits_two (k_two h)
  have hfi : List.Forall₂ (FieldIs H.l.task H.l.n false) fs'.val (H.staged .other).l.fields := by
    rw [hF, hn, hfs, ← hk]; exact .cons (shown_fieldIs sp _ _) hmore
  refine ⟨⟨false, hfi⟩, hdl, ?_, ?_, ?_, ?_, named_plain hfi rfl (by rw [hF]; simp)⟩
  · intro i hi f hf hs
    rw [hF] at hf
    rcases i with _ | _ | _ | _ | i
    · simp at hf; subst hf
      have hd : H.l.party ∈ H.l.task.dealers := by simpa [Field.senders] using hs
      have e0 : (dt'.val[0]'(hdl ▸ hi)) = e := by simp [hdt]
      rw [e0, he, if_pos hd]
      simp only [Here.entry]
      exact gives_pure X.toTables _
    · simp at hf; subst hf
      have hr : H.l.party ∈ H.l.task.rounders := by simpa [Field.senders] using hs
      have e1 : (dt'.val[1]'(hdl ▸ hi)) = d0 := by simp [hdt]
      rw [e1, hd0, if_pos hr]
      simp only [Here.entry, Here.staged, hn]
      exact gives_pure X.toTables _
    · simp at hf; subst hf
      have e2 : (dt'.val[2]'(hdl ▸ hi)) = d1 := by simp [hdt]
      rw [e2, hd1]
      simp only [Here.entry]
      exact gives_pure X.toTables _
    · simp at hf; subst hf; simp [Field.senders] at hs
    · simp at hf
  · intro i hi f hf hs
    rw [hF] at hf
    rcases i with _ | _ | _ | _ | i
    · simp at hf; subst hf
      have hd : H.l.party ∈ H.l.task.dealers := by simpa [Field.senders] using hs
      have e0 : (dt'.val[0]'(hdl ▸ hi)) = e := by simp [hdt]
      rw [e0, ← hlen, he, if_pos hd, pack_length_size]
      simp [entrySize, sentForm, hs, sizeOf', tagCount, Form.size]
    · simp at hf; subst hf
      have hr : H.l.party ∈ H.l.task.rounders := by simpa [Field.senders] using hs
      have e1 : (dt'.val[1]'(hdl ▸ hi)) = d0 := by simp [hdt]
      rw [e1, hd0l hr]
      simp [entrySize, sentForm, hs, sizeOf', tagCount, Form.size, Here.staged, hn, List.map_replicate,
        List.sum_replicate, mul_comm, hau]
    · simp at hf; subst hf
      have e2 : (dt'.val[2]'(hdl ▸ hi)) = d1 := by simp [hdt]
      rw [e2, ← hlen, hd1, pack_length_size]
      simp [entrySize, sentForm, hs, sizeOf', tagCount, Form.size]
    · simp at hf; subst hf; simp [Field.senders] at hs
    · simp at hf
  · intro i f hf hs htag
    rw [hF] at hf
    rcases i with _ | _ | _ | _ | i <;> simp at hf <;> subst hf <;> simp [tagCount] at htag
  · intro cr i hi w xf hf
    rw [hF] at hf
    rcases i with _ | _ | _ | _ | i <;> simp at hf

theorem b4_roundK (hG : G.Ok) {x : link.Link} {H : Here G} (hx : LinkIs x H .shows) (hfit : LinkFits H.l.task)
    (htr : H.l.attempts = 0) (hn : H.l.n = 3) (hb : ∃ S key, H.l.task = .batch S key H.l.task.attempts)
    (hlen : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hruns : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    {k : Usize} {fshown : wire.Field} (hsh : Field.revealed k = ok fshown) (hk : k.val = 3136 * H.l.task.attempts)
    {more : alloc.vec.Vec wire.Field}
    (hmore : List.Forall₂ (FieldIs H.l.task 3 false) more.val
      [.octets (H.l.task.rounders.sort (· ≤ ·)), .toCoordinator H.l.task.partyList [(false, 40), (true, 40)], .image (1536 * H.l.task.attempts)])
    (hthin : ThinFields more)
    {b : Message G} {e d0 d1 v9 : alloc.vec.Vec U8}
    (he : bytes e.val = if H.l.party ∈ H.l.task.dealers then MoulinMajority.pack [(false, 3136 * H.l.task.attempts)] b.sum else [])
    (hd0 : bytes d0.val = if H.l.party ∈ H.l.task.rounders then (H.l.audited.sort (· ≤ ·)).flatMap (H.seeds.getD · []) else [])
    (hd0l : H.l.party ∈ H.l.task.rounders → d0.val.length = 64 * H.l.task.attempts)
    (hd1 : bytes d1.val = MoulinMajority.pack [(false, 40), (true, 40)] b.toCoordinator)
    {fs' : alloc.vec.Vec wire.Field} (hfs : fs'.val = fshown :: more.val)
    {dt' : alloc.vec.Vec (alloc.vec.Vec U8)} (hdt : dt'.val = [e, d0, d1, v9]) :
    LinkRoundK .shows fs' dt' H b ∅ false false .other := by
  have big := showUsizeBig
  have hFl := b4_round (X := X) htr hn hb hsh hk hmore he hd0 hd0l hd1 hfs hdt
  have hF := b4_fields htr hn hb
  obtain ⟨S, key, eT⟩ := hb
  have hK : H.l.task.attempts ≤ 32 := by
    have h := hfit.task; rw [eT] at h; exact h.2.2.2.2.1
  have hnew : H.l.task.receiverList = [] := by rw [eT]; simp [Task.receiverList, Task.receivers]
  have hnewE : H.l.task.receivers = ∅ := by rw [eT]; simp [Task.receivers]
  have hall := allParties_length_le hG hfit.task
  have hseat : H.l.party ∈ H.l.task.partyList := by
    have h := hx.place
    rw [partyOfPlace_eq] at h
    have := List.mem_of_getElem? h
    simpa [allParties, hnew] using this
  obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec k)
  obtain rfl : f' = fshown := by simpa [e'] using hsh
  obtain ⟨-, -, -, hve, hoe, hfr, -⟩ := sp
  have hel : f'.entry.val.length = 1 := hve.length_eq
  obtain ⟨c1, c2, c3, hm3⟩ := List.length_eq_three.1 hmore.length_eq
  have hm := hmore
  rw [hm3] at hm
  rcases hm with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, -⟩⟩⟩
  have hsig : H.l.task.plan.signs = 62716 * H.l.task.attempts := by rw [eT]; rfl
  refine linkRoundK_of hx hfit (fun _ _ => rfl) hlen (fun _ => hruns) (by omega) hFl ?_ ?_ ?_ ?_ ?_ (fun h => by cases h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try simp only [hF]
  · unfold HasReply; rw [hF]; simp [Here.staged, htr]
  · simp [Tagged]
  · simp [Listed, Field.senders, hseat]
  · intro g hg ht; simp at hg; rcases hg with rfl | rfl | rfl | rfl <;> simp [Tagged] at ht
  · simp [ListsPass, sentRun]
  · intro c hc; rw [hfs, hm3] at hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [hoe, hel]; omega
    · obtain ⟨-, -, -, ⟨v, ev, -⟩, ⟨v', ev', -⟩⟩ := h1; rw [ev, ev']; simp; omega
    · obtain ⟨-, -, -, he2, ho2⟩ := h2; rw [ho2, he2.length_eq]; simp; omega
    · obtain ⟨-, -, -, he3, -⟩ := h3; rw [he3.length_eq]; have := hthin c (by rw [hm3]; simp)
      exact le_trans (Nat.mul_le_mul hall (show 1 + c.other_entry.val.length + 33 ≤ 38 by simp at this ⊢; omega)) (by omega)
  · intro g hg; simp at hg; rcases hg with rfl | rfl | rfl | rfl
    · exact .inl fun _ h => by cases h
    · exact .inr hnewE
    · exact .inl fun _ h => by cases h
    · exact .inl fun _ h => by cases h
  · have hol : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties, hnew]) hall
    have b1 : (if H.l.party ∈ Field.senders H.l.task (Field.sum H.l.task.dealers [(false, 3136 * H.l.task.attempts)]) then
        entrySize (H.staged Step.other).l H.l.party (Field.sum H.l.task.dealers [(false, 3136 * H.l.task.attempts)]) +
          32 * tagCount H.l.task H.l.party (Field.sum H.l.task.dealers [(false, 3136 * H.l.task.attempts)]) else 0) ≤ 2 ^ 24 := by
      split_ifs with h
      · simp [entrySize, sentForm, h, sizeOf', tagCount, Form.size, width]; omega
      · omega
    have b2 : (if H.l.party ∈ Field.senders H.l.task (Field.octets (H.l.task.rounders.sort (· ≤ ·))) then
        entrySize (H.staged Step.other).l H.l.party (Field.octets (H.l.task.rounders.sort (· ≤ ·))) +
          32 * tagCount H.l.task H.l.party (Field.octets (H.l.task.rounders.sort (· ≤ ·))) else 0) ≤ 2 ^ 24 := by
      split_ifs with h
      · simp [entrySize, sentForm, h, sizeOf', tagCount, Form.size, Here.staged, hn, List.map_replicate,
          List.sum_replicate]
        have : H.l.task.audits ≤ 32 := by unfold Task.audits; split <;> omega
        omega
      · omega
    have b3' : (if H.l.party ∈ Field.senders H.l.task (Field.toCoordinator H.l.task.partyList [(false, 40), (true, 40)]) then
        entrySize (H.staged Step.other).l H.l.party (Field.toCoordinator H.l.task.partyList [(false, 40), (true, 40)]) +
          32 * tagCount H.l.task H.l.party (Field.toCoordinator H.l.task.partyList [(false, 40), (true, 40)]) else 0) ≤ 2 ^ 24 := by
      split_ifs with h
      · simp [entrySize, sentForm, h, sizeOf', tagCount, Form.size, width]
      · omega
    have b4' : (if H.l.party ∈ Field.senders H.l.task (Field.image (1536 * H.l.task.attempts)) then
        entrySize (H.staged Step.other).l H.l.party (Field.image (1536 * H.l.task.attempts)) +
          32 * tagCount H.l.task H.l.party (Field.image (1536 * H.l.task.attempts)) else 0) = 0 := by
      simp [Field.senders]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  · exact ⟨f', by rw [hfs]; simp, by rw [hfr]; exact fun h => by cases h⟩
  · rintro ⟨c, hc, hcn⟩; rw [hfs, hm3] at hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [hfr] at hcn; cases hcn
    · exact absurd hcn (h1.2.1 hnewE).1
    · exact absurd hcn (h2.2.1 hnewE).1
    · exact absurd hcn (h3.2.1 hnewE).1
  · intro bare
    refine ⟨?_, ?_⟩
    · simp [Loops.piecesCount, Field.common, Field.senders]; omega
    · cases bare <;> simp [Loops.piecesCount, formsOf, privateForms, replyFieldsOf, Field.sources, Field.targets]
  · intro bare
    refine ⟨?_, ?_⟩
    · simp [sizeOf', formsOf, Field.common, Field.senders, Form.size, width]; omega
    · cases bare <;> simp [sizeOf', formsOf, privateForms, replyFieldsOf, Field.sources, Field.targets] <;> omega
  · intro i g hg ht; rcases i with _ | _ | _ | _ | i <;> simp at hg <;> subst hg <;> simp [Tagged] at ht
  · intro _ g hg ht; simp at hg; rcases hg with rfl | rfl | rfl | rfl <;> simp [Tagged] at ht
  · intro _ g hg ht; simp at hg; rcases hg with rfl | rfl | rfl | rfl <;> simp [Tagged] at ht
  · intro g hg ht; omega
end Refine.MoulinMajorityFull.Batch
