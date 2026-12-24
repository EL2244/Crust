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
theorem b3_fields {H : Here G} (htr : H.l.attempts = 0) (hn : H.l.n = 2) (hb : ∃ S key, H.l.task = .batch S key H.l.task.attempts) :
    (H.staged .other).l.fields = [.sum H.l.task.dealers [(false, H.l.task.plan.signs)], .echo "dealt" H.l.task.partyList H.l.task.partyList,
      .toCoordinator (H.l.task.rounders.sort (· ≤ ·)) [(true, 5632 * H.l.task.attempts)], .word 64] := by
  simp only [Here.staged, Link.fields, htr, hn, if_true]
  obtain ⟨S, key, e⟩ := hb
  rw [e]; rfl

omit X in
theorem entry_echo_nil (t : MoulinMajority.Task G) (j : Party G) (w a b) : MoulinMajority.Field.entry t j (.echo w a b) = [] := by simp [MoulinMajority.Field.entry]

theorem b3_round {H : Here G} (htr : H.l.attempts = 0) (hn : H.l.n = 2)
    (hb : ∃ S key, H.l.task = .batch S key H.l.task.attempts)
    (hkeys : H.bare = false → ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
    {k : Usize} {fshown : wire.Field} (hsh : Field.revealed k = ok fshown) (hk : k.val = H.l.task.plan.signs)
    {more : alloc.vec.Vec wire.Field}
    (hmore : List.Forall₂ (FieldIs H.l.task 2 true) more.val
      [.echo "dealt" H.l.task.partyList H.l.task.partyList, .toCoordinator (H.l.task.rounders.sort (· ≤ ·)) [(true, 5632 * H.l.task.attempts)], .word 64])
    {bsum btold : Vals} {e v6 v7 : alloc.vec.Vec U8}
    (he : bytes e.val = if H.l.party ∈ H.l.task.dealers then MoulinMajority.pack [(false, H.l.task.plan.signs)] bsum else [])
    (hv6 : bytes v6.val = if H.l.party ∈ H.l.task.rounders then MoulinMajority.pack [(true, 5632 * H.l.task.attempts)] btold else [])
    {fs' : alloc.vec.Vec wire.Field} (hfs : fs'.val = fshown :: more.val)
    {dt' : alloc.vec.Vec (alloc.vec.Vec U8)} (hdt : dt'.val = [e, alloc.vec.Vec.new U8, v6, v7]) :
    Round X.toTables fs' dt' H { sum := bsum, toCoordinator := btold } H.l.task.parties false false .other := by
  have hF := b3_fields htr hn hb
  obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec k)
  obtain rfl : f' = fshown := by simpa [e'] using hsh
  have hml : more.val.length = 3 := hmore.length_eq
  have hl4 : fs'.val.length = 4 := by rw [hfs]; simp [hml]
  have hdl : dt'.val.length = fs'.val.length := by rw [hdt, hl4]; rfl
  refine ⟨⟨true, by rw [hF, hn, hfs, ← hk]; exact .cons (shown_fieldIs sp _ _) hmore⟩, hdl, ?_, ?_, ?_, ?_,
    named_plain (t := H.l.task) (n := 2) (kept := true) (by rw [hF, hfs, ← hk]; exact .cons (shown_fieldIs sp _ _) hmore) rfl (by simp [hF])⟩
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
      have e1 : (dt'.val[1]'(hdl ▸ hi)) = alloc.vec.Vec.new U8 := by simp [hdt]
      rw [e1]
      simp only [Here.entry, MoulinMajority.Field.entry, List.nil_append, ite_self]
      have ep : ∀ v : Vals, MoulinMajority.pack [] v = [] := fun v => by simp [MoulinMajority.pack]
      rw [ep]
      exact gives_pure X.toTables _
    · simp at hf; subst hf
      have hr : H.l.party ∈ H.l.task.rounders := by simpa [Field.senders] using hs
      have e2 : (dt'.val[2]'(hdl ▸ hi)) = v6 := by simp [hdt]
      rw [e2, hv6, if_pos hr]
      simp only [Here.entry]
      exact gives_pure X.toTables _
    · simp at hf; subst hf; simp [Field.senders] at hs
    · simp at hf
  · intro i hi f hf hs
    rw [hF] at hf
    have hlen : ∀ v : alloc.vec.Vec U8, (bytes v.val).length = v.val.length := fun v => by simp [bytes]
    rcases i with _ | _ | _ | _ | i
    · simp at hf; subst hf
      have hd : H.l.party ∈ H.l.task.dealers := by simpa [Field.senders] using hs
      have e0 : (dt'.val[0]'(hdl ▸ hi)) = e := by simp [hdt]
      rw [e0, ← hlen, he, if_pos hd, pack_length_size]
      simp [entrySize, sentForm, hs, sizeOf', tagCount, Form.size]
    · simp at hf; subst hf
      have e1 : (dt'.val[1]'(hdl ▸ hi)) = alloc.vec.Vec.new U8 := by simp [hdt]
      rw [e1]
      simp [entrySize, sentForm, sizeOf', tagCount, Form.size, entry_echo_nil, alloc.vec.Vec.new, hs,
        List.map_replicate, List.sum_replicate, mul_comm]
    · simp at hf; subst hf
      have hr : H.l.party ∈ H.l.task.rounders := by simpa [Field.senders] using hs
      have e2 : (dt'.val[2]'(hdl ▸ hi)) = v6 := by simp [hdt]
      rw [e2, ← hlen, hv6, if_pos hr, pack_length_size]
      simp [entrySize, sentForm, hs, sizeOf', tagCount, Form.size]
    · simp at hf; subst hf; simp [Field.senders] at hs
    · simp at hf
  · intro i f hf hs htag hbare
    rw [hF] at hf
    rcases i with _ | _ | _ | _ | i <;> simp at hf <;> subst hf <;> simp [tagCount] at htag
    refine ⟨by omega, fun j hj => hkeys hbare j ?_⟩
    simpa [Field.targets] using hj
  · intro cr i hi w xf hf
    rw [hF] at hf
    rcases i with _ | _ | _ | _ | i <;> simp at hf

theorem b3_roundK (hG : G.Ok) {x : link.Link} {H : Here G} (hx : LinkIs x H .shows) (hfit : LinkFits H.l.task)
    (htr : H.l.attempts = 0) (hn : H.l.n = 2) (hb : ∃ S key, H.l.task = .batch S key H.l.task.attempts)
    (hlen : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hruns : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (hkeys : H.bare = false → ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
    {k : Usize} {fshown : wire.Field} (hsh : Field.revealed k = ok fshown) (hk : k.val = H.l.task.plan.signs)
    {more : alloc.vec.Vec wire.Field}
    (hmore : List.Forall₂ (FieldIs H.l.task 2 true) more.val
      [.echo "dealt" H.l.task.partyList H.l.task.partyList, .toCoordinator (H.l.task.rounders.sort (· ≤ ·)) [(true, 5632 * H.l.task.attempts)], .word 64])
    (hthin : ThinFields more)
    {bsum btold : Vals} {e v6 v7 : alloc.vec.Vec U8}
    (he : bytes e.val = if H.l.party ∈ H.l.task.dealers then MoulinMajority.pack [(false, H.l.task.plan.signs)] bsum else [])
    (hv6 : bytes v6.val = if H.l.party ∈ H.l.task.rounders then MoulinMajority.pack [(true, 5632 * H.l.task.attempts)] btold else [])
    {fs' : alloc.vec.Vec wire.Field} (hfs : fs'.val = fshown :: more.val)
    {dt' : alloc.vec.Vec (alloc.vec.Vec U8)} (hdt : dt'.val = [e, alloc.vec.Vec.new U8, v6, v7]) :
    LinkRoundK .shows fs' dt' H { sum := bsum, toCoordinator := btold } H.l.task.parties false false .other := by
  have big := showUsizeBig
  have hFl := b3_round (X := X) htr hn hb hkeys hsh hk hmore he hv6 hfs hdt
  have hF := b3_fields htr hn hb
  obtain ⟨S, key, eT⟩ := hb
  have hK : H.l.task.attempts ≤ 32 := by
    have h := hfit.task; rw [eT] at h; exact h.2.2.2.2.1
  have hnew : H.l.task.receiverList = [] := by rw [eT]; simp [Task.receiverList, Task.receivers]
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
  have hnewE : H.l.task.receivers = ∅ := by rw [eT]; simp [Task.receivers]
  refine linkRoundK_of hx hfit (fun _ _ => rfl) hlen (fun _ => hruns) (by omega) hFl ?_ ?_ ?_ ?_ ?_ (fun h => by cases h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try simp only [hF]
  · unfold HasReply; rw [hF]; simp [Here.staged, htr, hseat]
  · simp [List.filter_cons, Tagged]
  · simp [Listed, Field.senders, hseat]
  · intro g hg ht; simp at hg; rcases hg with rfl | rfl | rfl | rfl <;> simp [Tagged] at ht
    intro j hj _; simpa [Field.senders, Task.partyList] using hj
  · simp [ListsPass, sentRun]
  · intro c hc; rw [hfs, hm3] at hc; simp at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [hoe, hel]; omega
    · obtain ⟨-, -, -, -, he1, ho1, -⟩ := h1; rw [he1.length_eq, ho1.length_eq]; simp; omega
    · obtain ⟨-, -, -, he2, ho2⟩ := h2; rw [ho2, he2.length_eq]; simp; omega
    · obtain ⟨-, -, -, ⟨v, ev, -⟩, -⟩ := h3; rw [ev]; have := hthin c (by rw [hm3]; simp)
      exact le_trans (Nat.mul_le_mul hall (show 1 + c.other_entry.val.length + 33 ≤ 38 by omega)) (by omega)
  · intro g hg; simp at hg; rcases hg with rfl | rfl | rfl | rfl <;> exact .inl fun _ h => by cases h
  · have hsig : H.l.task.plan.signs = 62716 * H.l.task.attempts := by rw [eT]; rfl
    have hol : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties, hnew]) hall
    have hole : (H.l.task.partyList.erase H.l.party).length ≤ 256 := le_trans List.length_erase_le hol
    have b1 : (if H.l.party ∈ Field.senders H.l.task (Field.sum H.l.task.dealers [(false, H.l.task.plan.signs)]) then
        entrySize (H.staged Step.other).l H.l.party (Field.sum H.l.task.dealers [(false, H.l.task.plan.signs)]) +
          32 * tagCount H.l.task H.l.party (Field.sum H.l.task.dealers [(false, H.l.task.plan.signs)]) else 0) ≤ 2 ^ 24 := by
      split_ifs with h
      · simp [entrySize, sentForm, h, sizeOf', tagCount, Form.size, width]; omega
      · omega
    have b2 : (if H.l.party ∈ Field.senders H.l.task (Field.echo "dealt" H.l.task.partyList H.l.task.partyList) then
        entrySize (H.staged Step.other).l H.l.party (Field.echo "dealt" H.l.task.partyList H.l.task.partyList) +
          32 * tagCount H.l.task H.l.party (Field.echo "dealt" H.l.task.partyList H.l.task.partyList) else 0) ≤ 2 ^ 24 := by
      split_ifs with h
      · simp [entrySize, sentForm, h, sizeOf', tagCount, Form.size, entry_echo_nil, Field.targets,
          List.map_replicate, List.sum_replicate]
        omega
      · omega
    have b3' : (if H.l.party ∈ Field.senders H.l.task (Field.toCoordinator (H.l.task.rounders.sort (· ≤ ·)) [(true, 5632 * H.l.task.attempts)]) then
        entrySize (H.staged Step.other).l H.l.party (Field.toCoordinator (H.l.task.rounders.sort (· ≤ ·)) [(true, 5632 * H.l.task.attempts)]) +
          32 * tagCount H.l.task H.l.party (Field.toCoordinator (H.l.task.rounders.sort (· ≤ ·)) [(true, 5632 * H.l.task.attempts)]) else 0) ≤ 2 ^ 24 := by
      split_ifs with h
      · simp [entrySize, sentForm, h, sizeOf', tagCount, Form.size, width]; omega
      · omega
    have b4 : (if H.l.party ∈ Field.senders H.l.task (Field.word 64) then
        entrySize (H.staged Step.other).l H.l.party (Field.word 64) + 32 * tagCount H.l.task H.l.party (Field.word 64) else 0) = 0 := by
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
    have hol : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties, hnew]) hall
    have e1 : ∀ j, MoulinMajority.Field.entry H.l.task j (Field.echo "dealt" H.l.task.partyList H.l.task.partyList) = [] := fun j => by simp [MoulinMajority.Field.entry]
    have hf : (H.l.task.partyList.filter fun x => decide (H.l.party ∈ H.l.task.partyList.erase x)).length ≤ 256 :=
      le_trans (List.length_filter_le _ _) hol
    refine ⟨?_, ?_⟩
    · simp [Loops.piecesCount, Field.common, Field.senders, e1]; omega
    · have hpc : ∀ (l : List (MoulinMajority.Field G)), (∀ f ∈ l, Loops.piecesCount (privateForms H.l.task H.l.party f) ≤ 256) →
          Loops.piecesCount (formsOf (privateForms H.l.task H.l.party) l) ≤ 256 * l.length := by
        intro l h
        induction l with
        | nil => simp [Loops.piecesCount, formsOf]
        | cons f l ih =>
          have h1 := h f (by simp)
          have h2 := ih (fun g hg => h g (by simp [hg]))
          simp only [formsOf, List.flatMap_cons, Loops.piecesCount, List.map_append, List.sum_append,
            List.length_cons] at h1 h2 ⊢
          omega
      have hpf : ∀ f ∈ [Field.sum H.l.task.dealers [(false, H.l.task.plan.signs)], Field.echo "dealt" H.l.task.partyList H.l.task.partyList,
          Field.toCoordinator (H.l.task.rounders.sort (· ≤ ·)) [(true, 5632 * H.l.task.attempts)], Field.word 64],
          Loops.piecesCount (privateForms H.l.task H.l.party f) ≤ 256 := by
        intro f hf; simp at hf
        rcases hf with rfl | rfl | rfl | rfl <;>
          simp [Loops.piecesCount, privateForms, Field.sources, Field.targets, Field.piece]
        exact le_trans (List.length_filter_le _ _) hol
      cases bare
      · exact le_trans (hpc _ hpf) (by simp [replyFieldsOf]; omega)
      · refine le_trans (hpc _ fun f hf => hpf f ?_) (by simp [replyFieldsOf, List.filter]; omega)
        simp [replyFieldsOf] at hf; simp; tauto
  · intro bare
    have hol : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties, hnew]) hall
    have hsig : H.l.task.plan.signs = 62716 * H.l.task.attempts := by rw [eT]; rfl
    have hsz : ∀ (φ : MoulinMajority.Field G → List (Form × ℕ)) (l : List (MoulinMajority.Field G)), (∀ f ∈ l, sizeOf' (φ f) ≤ 2 ^ 24) →
        sizeOf' (formsOf φ l) ≤ 2 ^ 24 * l.length := by
      intro φ l h
      induction l with
      | nil => simp [sizeOf', formsOf]
      | cons f l ih =>
        have h1 := h f (by simp)
        have h2 := ih (fun g hg => h g (by simp [hg]))
        simp only [formsOf, List.flatMap_cons, sizeOf', List.map_append, List.sum_append, List.length_cons] at h1 h2 ⊢
        omega
    have hc : ∀ f ∈ [Field.sum H.l.task.dealers [(false, H.l.task.plan.signs)], Field.echo "dealt" H.l.task.partyList H.l.task.partyList,
        Field.toCoordinator (H.l.task.rounders.sort (· ≤ ·)) [(true, 5632 * H.l.task.attempts)], Field.word 64],
        sizeOf' (Field.common H.l.task f) ≤ 2 ^ 24 := by
      intro f hf; simp at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp [sizeOf', Field.common, Form.size, width, MoulinMajority.Field.entry, Field.senders, hsig]
      omega
    have hp : ∀ f ∈ [Field.sum H.l.task.dealers [(false, H.l.task.plan.signs)], Field.echo "dealt" H.l.task.partyList H.l.task.partyList,
        Field.toCoordinator (H.l.task.rounders.sort (· ≤ ·)) [(true, 5632 * H.l.task.attempts)], Field.word 64],
        sizeOf' (privateForms H.l.task H.l.party f) ≤ 2 ^ 24 := by
      intro f hf; simp at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp [sizeOf', privateForms, Field.sources, Field.targets, Field.piece, Form.size]
      exact le_trans (Nat.mul_le_mul_right _ (le_trans (List.length_filter_le _ _) hol)) (by norm_num)
    refine ⟨le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (hsz _ _ hc)) 64) (by simp; omega), ?_⟩
    cases bare
    · exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (hsz _ _ hp)) 64) (by simp; omega)
    · refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (hsz _ _ fun f hf => hp f ?_)) 64)
        (by simp [replyFieldsOf]; omega)
      simp [replyFieldsOf] at hf; simp; tauto
  · intro i g hg ht i' hi' g' hg'
    rcases i with _ | _ | _ | _ | i <;> simp at hg <;> subst hg <;> simp [Tagged] at ht
    rcases i' with _ | i'
    · simp at hg'; subst hg'; rfl
    · simp at hi'
  · intro _ g hg ht; simp at hg; rcases hg with rfl | rfl | rfl | rfl <;> simp [Tagged] at ht
    simp only [Field.sources, Field.senders, Task.partyList]
    exact ((Finset.sortedLT_sort H.l.task.parties).pairwise).filter _
  · intro hbare g hg ht j hj; simp at hg; rcases hg with rfl | rfl | rfl | rfl <;> simp [Tagged] at ht
    simp only [Field.sources, Field.targets, Field.senders, Bool.false_eq_true, if_false, List.mem_filter] at hj
    have hne : H.l.party ≠ j := ((olds_nodup H.l.task).mem_erase_iff.1 (of_decide_eq_true hj.2)).1
    exact hkeys hbare j ((olds_nodup H.l.task).mem_erase_iff.2 ⟨fun e => hne e.symm, hj.1⟩)
  · intro g hg ht; omega

end Refine.MoulinMajorityFull.Batch
