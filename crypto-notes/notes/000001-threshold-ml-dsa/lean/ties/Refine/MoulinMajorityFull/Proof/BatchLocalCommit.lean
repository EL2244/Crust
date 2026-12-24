import Refine.MoulinMajorityFull.Proof.BatchCheckedFlow
import Refine.MoulinMajorityFull.Proof.BatchCheckedSeeds
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartySend
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.GreetCaps
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkCommit
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.PackedSumsList
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.WireReaders
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem echo_entry_nil (t : MoulinMajority.Task G) (w : String) (S S' : List (Party G)) (j : Party G) :
    (Field.echo w S S' : MoulinMajority.Field G).entry t j = [] := by
  unfold Field.entry; split_ifs <;> rfl

omit X in
theorem echo_entrySize (l : Link G) (w : String) (S S' : List (Party G)) (j : Party G) :
    entrySize l j (.echo w S S') = 0 := by
  by_cases hs : j ∈ (Field.echo w S S' : MoulinMajority.Field G).senders l.task
  · simp [entrySize, sentForm, hs, sizeOf', tagCount, echo_entry_nil, Form.size, mul_comm]
  · simp [entrySize, sentForm, hs, sizeOf']

theorem commit_round {H : Here G} (hF : (H.staged .commit).l.fields = [.echo "locked" H.l.task.partyList H.l.task.partyList])
    (hn : H.l.n ≠ 0) (hkeys : ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
    {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hc : ∀ kept, FieldIs H.l.task H.l.n kept c (.echo "locked" H.l.task.partyList H.l.task.partyList))
    {dt : alloc.vec.Vec (alloc.vec.Vec U8)} (hdt : dt.val = [alloc.vec.Vec.new U8]) :
    Round X.toTables fs dt H (({ echo := H.l.task.parties, step := .commit } : Outgoing G (PartyState G)).body H.own) H.l.task.parties false false .commit := by
  have hdl : dt.val.length = fs.val.length := by rw [hdt, hfs]; rfl
  have hfi : List.Forall₂ (FieldIs H.l.task H.l.n false) fs.val (H.staged .commit).l.fields := by
    rw [hF, hfs]; exact .cons (hc false) .nil
  refine ⟨⟨false, hfi⟩, hdl, ?_, ?_, ?_, ?_, named_plain hfi rfl (by rw [hF]; simp)⟩
  · intro i hi f hf hs
    rw [hF] at hf
    rcases i with _ | i
    · simp at hf; subst hf
      have e0 : (dt.val[0]'(hdl ▸ hi)) = alloc.vec.Vec.new U8 := by simp [hdt]
      rw [e0]
      have hent : ∀ b, (H.staged .commit).entry b (.echo "locked" H.l.task.partyList H.l.task.partyList) = pure [] := by
        intro b; show pure (MoulinMajority.pack _ _) = _; rw [echo_entry_nil]; rfl
      rw [hent]
      exact gives_pure _ _
    · simp at hf
  · intro i hi f hf hs
    rw [hF] at hf
    rcases i with _ | i
    · simp at hf; subst hf
      have e0 : (dt.val[0]'(hdl ▸ hi)) = alloc.vec.Vec.new U8 := by simp [hdt]
      rw [e0]
      rw [echo_entrySize]; rfl
    · simp at hf
  · intro i f hf hs _ hb
    rw [hF] at hf
    rcases i with _ | i
    · simp at hf; subst hf
      refine ⟨hn, fun j hj => hkeys j ?_⟩
      simpa [Field.targets] using hj
    · simp at hf
  · intro cr i hi w xf hf
    rw [hF] at hf
    rcases i with _ | i <;> simp at hf
theorem commit_roundOk {H : Here G} (hF : (H.staged .commit).l.fields = [.echo "locked" H.l.task.partyList H.l.task.partyList])
    (hold : H.l.party ∈ H.l.task.parties) :
    RoundOk H .committed (({ echo := H.l.task.parties, step := .commit } : Outgoing G (PartyState G)).body H.own) H.l.task.parties false false .commit := by
  have hs : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hold
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [HasReply, hF, hs]
  · rw [hF]; exact (List.length_filter_le _ _).trans (by simp)
  · rw [hF]; exact (List.length_filter_le _ _).trans (by simp)
  · intro f hf _ j hj _
    rw [hF] at hf; simp at hf; subst hf
    have hj' : j ∈ H.l.task.partyList := by simpa [Field.senders] using hj
    exact (Finset.mem_sort _).1 hj'
  · intro common private' x _ _ rid dg a
    simp [sentRun]
  · simp

omit X in
theorem echo_entries_nil {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {c : wire.Field} {w : String} {S S' : List (Party G)}
    (hc : FieldIs t n kept c (.echo w S S')) : c.entry.val = [] ∧ c.other_entry.val = [] := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := hc
  refine ⟨?_, ?_⟩
  · unfold VecsAre at h1; simpa using h1
  · unfold VecsAre at h2; exact List.forall₂_nil_right_iff.1 h2

omit X in
theorem commit_formFits {H : Here G} (hF : (H.staged .commit).l.fields = [.echo "locked" H.l.task.partyList H.l.task.partyList])
    {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hc : FieldIs H.l.task H.l.n false c (.echo "locked" H.l.task.partyList H.l.task.partyList))
    (hseats : 35 * (allParties H.l.task).length ≤ Usize.max) (htot : 8 * (32 * H.l.task.partyList.length) ≤ Usize.max) :
    FormFits fs H .commit := by
  obtain ⟨e1, e2⟩ := echo_entries_nil hc
  refine ⟨by omega, fun c' hc' => ?_, fun f hf => .inl fun s => by rw [hF] at hf; simp at hf; subst hf; nofun, ?_⟩
  · rw [hfs] at hc'; simp at hc'; subst hc'; rw [e1, e2]; simp; omega
  · rw [hF]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, echo_entrySize, zero_add]
    have : (H.l.task.partyList.erase H.l.party).length ≤ H.l.task.partyList.length := List.length_erase_le
    split_ifs <;> simp [tagCount, Field.targets]
    all_goals omega

omit X in
theorem commit_tradeFits {H : Here G} (hF : (H.staged .commit).l.fields = [.echo "locked" H.l.task.partyList H.l.task.partyList])
    {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hc : FieldIs H.l.task H.l.n false c (.echo "locked" H.l.task.partyList H.l.task.partyList))
    (hold : H.l.party ∈ H.l.task.parties) (hnew : H.l.task.receivers = ∅) (hn : H.l.n ≠ 0)
    (hkeys : ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
    (hbig : 8 * (32 * H.l.task.partyList.length) + 64 ≤ Usize.max)
    (hshows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max) :
    TradeFits fs H .committed .commit := by
  have hs : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hold
  have hsrc : ((Field.echo "locked" H.l.task.partyList H.l.task.partyList : MoulinMajority.Field G).sources H.l.task H.l.party).length ≤ H.l.task.partyList.length := by
    simp only [Field.sources, Field.senders]; exact List.length_filter_le _ _
  refine ⟨⟨c, by simp [hfs], fun e => ?_⟩, fun ⟨c', hc', he⟩ => ?_, fun bare => ?_, fun bare => ?_, hshows,
    fun e => absurd e (by decide), ?_, ?_, ?_, ?_⟩
  · have := hc.1; rw [e] at this; simp [sideParties, Field.senders] at this; rw [this] at hs; simp at hs
  · rw [hfs] at hc'; simp at hc'; subst hc'; exact absurd he (hc.2.1 hnew).1
  · rw [hF]
    cases bare <;> simp [Field.common, formsOf, privateForms, Loops.piecesCount, replyFieldsOf, Field.senders, Field.entry,
      Field.piece] <;> omega
  · rw [hF]
    cases bare <;> simp [Field.common, formsOf, privateForms, sizeOf', replyFieldsOf, Field.senders, echo_entry_nil,
      Field.piece, Form.size] <;> omega
  · intro i f hf _ i' hi'; rw [hF] at hf; rcases i with _ | i
    · omega
    · simp at hf
  · intro _ f hf _; rw [hF] at hf; simp at hf; subst hf
    simp only [Field.sources, Field.senders]
    exact (((olds_pairwise H.l.task).and (olds_nodup H.l.task)).imp fun h => lt_of_le_of_ne h.1 h.2).filter _
  · intro _ f hf _ j hj; rw [hF] at hf; simp at hf; subst hf
    simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter] at hj
    refine hkeys j ((List.mem_erase_of_ne fun e => ?_).2 hj.1)
    subst e
    exact (List.Nodup.not_mem_erase (olds_nodup H.l.task)) (of_decide_eq_true hj.2)
  · intro _ _ _; exact hn

theorem commit_party (hG : G.Ok) {x : link.Link} {H : Here G} (hx : LinkIs x H .shows) (hb : H.bare = false)
    (hn2 : 2 ≤ H.l.n) (htOk : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (hold : H.l.party ∈ H.l.task.parties)
    (hshort : ShortLine x.line) (hmk : ¬ (H.l.task matches .keygen _))
    (hF : (H.staged .commit).l.fields = [.echo "locked" H.l.task.partyList H.l.task.partyList]) (hnew : H.l.task.receivers = ∅) (hk0 : H.l.task.slots = 0)
    (hkeys : ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
    (hseats : 35 * (allParties H.l.task).length ≤ Usize.max) (hbig : 8 * (32 * H.l.task.partyList.length) + 64 ≤ Usize.max)
    (hshows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    {β γ : Type} {κ : Broadcast G → (Party G → Vals) → PreCommit G β} {R : core.result.Result γ End → link.Link → Last β × Here G → Prop}
    {Kc : core.result.Result Unit End × link.Link → Result (core.result.Result γ End × link.Link)}
    (hk : ∀ x' y H', LinkIs x' H' .committed → ShortLine x'.line → HeadFrame H H' false y →
      Meets X.toTables (·.line) endKind (Kc (.Ok (), x')) ((earlyP (partyRole X.K) (κ y.r y.lst)).run (quietState H' y)) x'.line R)
    (herr : ∀ e L', Kc (.Err e, L') = ok (.Err e, L')) :
    Meets X.toTables (·.line) endKind (x.commit >>= Kc)
      ((earlyP (partyRole X.K) (.send ({ echo := H.l.task.parties, step := .commit } : Outgoing G (PartyState G)) κ)).run H) x.line R := by
  have hn : H.l.n ≠ 0 := by omega
  have hfs : ∀ fs, rounds.empty .Committed = .ok fs → ∃ c, fs.val = [c] ∧ ∀ kept, FieldIs H.l.task H.l.n kept c (.echo "locked" H.l.task.partyList H.l.task.partyList) := by
    intro fs e
    obtain ⟨r, er, c, hr, hc⟩ := spec_imp_exists (rounds_empty_spec (G := G) wire.Name.Committed)
    rw [e] at er
    obtain rfl : r = fs := by simpa using er.symm
    exact ⟨c, hr, fun kept => by have := hc H.l.task H.l.n kept; rwa [targetParties_zero hk0] at this⟩
  refine meets_send_head_pure (Q := fun d x' y H' => d = () ∧ LinkIs x' H' .committed ∧ ShortLine x'.line ∧ HeadFrame H H' false y)
    ?_ ?_ herr
  · refine meets_weaken (Link.commit_spec hG hx (by decide) hk0 hb hn htOk hnp hs hold hshort ?_ (commit_roundOk hF hold) ?_ ?_)
      (fun _ _ h => h) ?_
    · intro fs dt e hdt
      obtain ⟨c, hc1, hc2⟩ := hfs fs e
      exact commit_round hF hn hkeys hc1 hc2 hdt
    · intro fs e
      obtain ⟨c, hc1, hc2⟩ := hfs fs e
      exact commit_formFits hF hc1 (hc2 false) hseats (by omega)
    · intro fs e
      obtain ⟨c, hc1, hc2⟩ := hfs fs e
      exact commit_tradeFits hF hc1 (hc2 false) hold hnew hn hkeys hbig hshows
    · rintro t x' v ⟨rfl, hx', hsl, -, -, y, hv, hfr⟩
      exact ⟨(), y, rfl, hv, rfl, hx', hsl, hfr⟩
  · rintro d x' y H' ⟨rfl, hx', hsl, hfr⟩
    have hq := party_quiet X.K y H' (by rw [hfr.n]; exact hn2) (by rw [hfr.n, hfr.t]; intro ⟨_, h⟩; exact hmk h)
    refine ⟨quietState H' y, quietState H' y, ExceptT.ext hq, rfl, hk x' y H' hx' hsl hfr⟩

theorem commit_party_alone (hG : G.Ok) {x : link.Link} {H : Here G} (hx : LinkIs x H .shows) (hb : H.bare = false)
    (hn2 : 2 ≤ H.l.n) (htOk : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (hold : H.l.party ∈ H.l.task.parties)
    (hshort : ShortLine x.line) (hmk : ¬ (H.l.task matches .keygen _))
    (hF : (H.staged .commit).l.fields = [.echo "locked" H.l.task.partyList H.l.task.partyList]) (hnew : H.l.task.receivers = ∅) (hk0 : H.l.task.slots = 0)
    (hkeys : ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
    (hseats : 35 * (allParties H.l.task).length ≤ Usize.max) (hbig : 8 * (32 * H.l.task.partyList.length) + 64 ≤ Usize.max)
    (hshows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    {β : Type} (b : β) :
    Meets X.toTables (·.line) endKind x.commit
      ((earlyP (partyRole X.K) (.send ({ echo := H.l.task.parties, step := .commit } : Outgoing G (PartyState G)) fun _ _ => .done b)).run H) x.line
      fun r x' v => r = .Ok () ∧ ∃ y H', LinkIs x' H' .committed ∧ ShortLine x'.line ∧ HeadFrame H H' false y ∧
        v = (.done b, quietState H' y) := by
  have h := commit_party (X := X) hG hx hb hn2 htOk hnp hs hold hshort hmk hF hnew hk0 hkeys hseats hbig hshows
    (κ := fun _ _ => .done b) (Kc := fun p => ok p)
    (R := fun r x' v => r = .Ok () ∧ ∃ y H', LinkIs x' H' .committed ∧ ShortLine x'.line ∧ HeadFrame H H' false y ∧
      v = (.done b, quietState H' y))
    (fun x' y H' hx' hsl hfr => meets_pure rfl rfl ⟨rfl, y, H', hx', hsl, hfr, rfl⟩) (fun _ _ => rfl)
  have e : (x.commit >>= fun p => ok p) = x.commit := bind_pure _
  rwa [e] at h

omit X in
theorem batch_rounds_commit (S : Finset (Party G)) (key : KeyInfo) (K : ℕ) :
    (Task.batch S key K : MoulinMajority.Task G).rounds.getD 16 [] =
      [.echo "locked" (Task.batch S key K : MoulinMajority.Task G).partyList (Task.batch S key K : MoulinMajority.Task G).partyList] := rfl

omit X in
theorem commit_fields {H : Here G} {S : Finset (Party G)} {key : KeyInfo} {K : ℕ} (ht : H.l.task = .batch S key K)
    (hn : H.l.n = 16) (htr : H.l.attempts = 0) :
    (H.staged .commit).l.fields = [.echo "locked" H.l.task.partyList H.l.task.partyList] := by
  simp only [Here.staged, Link.fields, htr, hn, if_true]
  rw [ht]; exact batch_rounds_commit S key K

end Refine.MoulinMajorityFull.Batch
