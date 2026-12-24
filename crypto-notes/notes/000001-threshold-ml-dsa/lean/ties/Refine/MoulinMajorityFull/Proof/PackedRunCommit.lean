import Refine.MoulinMajorityFull.Proof.BatchLocalCommit
import Refine.MoulinMajorityFull.Proof.PackedRunGive
open Refine.MoulinMajorityFull.Link MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.commit
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

structure AtCommit (x : link.Link) (H : Here G) : Prop where
  (is : LinkIs x H .shows) (bare : H.bare = false) (n : H.l.n = 17) (attempts : H.l.attempts = 0) (task : Packed.Ok H.l.task)
  (points : NewPoints H.l.task) (party : H.l.party ∈ H.l.task.parties) (short : ShortLine x.line)
  (keys : ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
  (shows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
  (wide : System.Platform.numBits = 64)
abbrev commitField (t : MoulinMajority.Task G) : MoulinMajority.Field G := .echo "locked" t.partyList (holders t true)
variable {x : link.Link} {H : Here G} {b : Message G} {E : Finset (Party G)}

omit X in
theorem small_of {t : MoulinMajority.Task G} (h : Packed.Ok t) : Small t ∧ t.receivers = ∅ ∧ t.partyList.length ≤ 128 ∧ (allParties t).length ≤ 128 := by
  have := (Packed.sizes G t h).sizes
  have new := this.2.2.2.2.2.2.2.2.2
  simp only [Small, allParties, Task.partyList, Task.receiverList, new, List.length_append, Finset.length_sort, Finset.card_empty, deg, true_and] at *
  have := Code.usize_big
  omega
omit X in
theorem signers_sub (t : MoulinMajority.Task G) : (holders t true).Sublist t.partyList := by rw [Packed.signersSort]; exact List.take_sublist _ _
omit X in
theorem AtCommit.fields (h : AtCommit x H) : (H.staged .commit).l.fields = [commitField H.l.task] := by
  have k := h.task.packed
  simp only [Here.staged, Link.fields, h.attempts, h.n, if_true]
  generalize H.l.task = t at k
  rcases t with _ | ⟨S, key, K, _ | k', w⟩ | _ <;> first | exact absurd rfl k | rfl
omit X in
theorem AtCommit.field (h : AtCommit x H) {fs} (e : committed x.quorum.val = ok fs) :
    ∃ c, fs.val = [c] ∧ FieldIs H.l.task H.l.n false c (commitField H.l.task) := by
  obtain ⟨r, er, c, hr, hc⟩ := spec_imp_exists (Packed.commit_committed_spec h.is.group)
  obtain rfl : r = fs := by simpa using er.symm.trans e
  have := hc H.l.n false
  rw [if_neg h.task.packed, targetParties_signers] at this
  exact ⟨c, hr, this⟩
theorem AtCommit.round (h : AtCommit x H) (fs dt) (e : committed x.quorum.val = ok fs) (hdt : dt.val = [alloc.vec.Vec.new U8]) :
    Round X.toTables fs dt H b E false false .commit := by
  obtain ⟨c, hfs, hc⟩ := h.field e
  have hF := h.fields
  have hdl : dt.val.length = fs.val.length := by rw [hdt, hfs]; rfl
  have hfi : List.Forall₂ (FieldIs H.l.task H.l.n false) fs.val (H.staged .commit).l.fields := by rw [hF, hfs]; exact .cons hc .nil
  have one {i : ℕ} {f} (hf : (H.staged .commit).l.fields[i]? = some f) : i = 0 ∧ f = commitField H.l.task := by
    rw [hF] at hf
    rcases i with _ | i
    · exact ⟨rfl, (Option.some.inj hf).symm⟩
    · simp at hf
  refine ⟨⟨false, hfi⟩, hdl, ?_, ?_, ?_, ?_, named_plain hfi rfl (by rw [hF]; simp)⟩
  · intro i hi f hf _
    obtain ⟨rfl, rfl⟩ := one hf
    rw [show dt.val[0]'(hdl ▸ hi) = alloc.vec.Vec.new U8 by simp [hdt],
      show (H.staged .commit).entry b (commitField H.l.task) = pure [] by show pure (MoulinMajority.pack _ _) = _; rw [Batch.echo_entry_nil]; rfl]
    exact gives_pure _ _
  · intro i hi f hf _
    obtain ⟨rfl, rfl⟩ := one hf
    rw [show dt.val[0]'(hdl ▸ hi) = alloc.vec.Vec.new U8 by simp [hdt], Batch.echo_entrySize]; rfl
  · intro i f hf _ _ _
    obtain ⟨rfl, rfl⟩ := one hf
    exact ⟨by rw [h.n]; omega, fun j hj => h.keys j (((signers_sub _).erase _).subset (by simpa [Field.targets] using hj))⟩
  · intro cr i hi w xf hf
    cases (one hf).2
omit X in
theorem AtCommit.formFits (h : AtCommit x H) (fs) (e : committed x.quorum.val = ok fs) : FormFits fs H .commit := by
  obtain ⟨c, hfs, hc⟩ := h.field e
  have hF := h.fields
  obtain ⟨e1, e2⟩ := Batch.echo_entries_nil hc
  obtain ⟨-, -, s1, s2⟩ := small_of h.task
  have := wide_max h.wide
  refine ⟨by omega, fun c' hc' => ?_, fun f hf => .inl fun s => by rw [hF] at hf; simp at hf; subst hf; nofun, ?_⟩
  · rw [hfs] at hc'; simp at hc'; subst hc'; rw [e1, e2]; simp; omega
  · rw [hF]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Batch.echo_entrySize, zero_add]
    have : ((holders H.l.task true).erase H.l.party).length ≤ H.l.task.partyList.length := List.length_erase_le.trans (signers_sub _).length_le
    split_ifs <;> simp [tagCount, Field.targets]
    all_goals omega
omit X in
theorem AtCommit.tradeFits (h : AtCommit x H) (fs) (e : committed x.quorum.val = ok fs) : TradeFits fs H .committed .commit := by
  obtain ⟨c, hfs, hc⟩ := h.field e
  have hF := h.fields
  obtain ⟨-, new, s1, s2⟩ := small_of h.task
  have := wide_max h.wide
  have hs : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 h.party
  have hsrc : ((commitField H.l.task).sources H.l.task H.l.party).length ≤ H.l.task.partyList.length := by
    simp only [Field.sources, Field.senders]; exact List.length_filter_le _ _
  refine ⟨⟨c, by simp [hfs], fun e => ?_⟩, fun ⟨c', hc', he⟩ => ?_, fun bare => ?_, fun bare => ?_, h.shows,
    fun e => absurd e (by decide), ?_, ?_, ?_, ?_⟩
  · have := hc.1; rw [e] at this; simp [sideParties, Field.senders] at this; rw [this] at hs; simp at hs
  · rw [hfs] at hc'; simp at hc'; subst hc'; exact absurd he (hc.2.1 new).1
  · rw [hF]
    cases bare <;> simp [Field.common, formsOf, privateForms, Loops.piecesCount, replyFieldsOf, Field.senders, Field.entry,
      Field.piece] <;> omega
  · rw [hF]
    cases bare <;> simp [Field.common, formsOf, privateForms, sizeOf', replyFieldsOf, Field.senders, Batch.echo_entry_nil,
      Field.piece, Form.size] <;> omega
  · intro i f hf _ i' hi'; rw [hF] at hf; rcases i with _ | i
    · omega
    · simp at hf
  · intro _ f hf _; rw [hF] at hf; simp at hf; subst hf
    simp only [Field.sources, Field.senders]
    exact (((olds_pairwise H.l.task).and (olds_nodup H.l.task)).imp fun h => lt_of_le_of_ne h.1 h.2).filter _
  · intro _ f hf _ j hj; rw [hF] at hf; simp at hf; subst hf
    simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter] at hj
    refine h.keys j ((List.mem_erase_of_ne fun e => ?_).2 hj.1)
    subst e
    exact (List.Nodup.not_mem_erase ((olds_nodup H.l.task).sublist (signers_sub _))) (of_decide_eq_true hj.2)
  · intro _ _ _; rw [h.n]; omega
theorem AtCommit.roundOk (h : AtCommit x H) (hk : H.l.party ∈ H.l.task.signers) : RoundOk H .committed b H.l.task.parties false false .commit := by
  have hF := h.fields
  have hs : H.l.party ∈ holders H.l.task true := (Finset.mem_sort _).2 hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold HasReply; rw [hF]; simpa [Here.staged] using hs
  · rw [hF]; exact (List.length_filter_le _ _).trans (by simp)
  · rw [hF]; exact (List.length_filter_le _ _).trans (by simp)
  · intro f hf _ j hj _
    rw [hF] at hf; simp at hf; subst hf
    exact (Finset.mem_sort _).1 (show j ∈ H.l.task.partyList from hj)
  · intro common private' x _ _ rid dg a
    simp [sentRun]
  · simp

theorem commit_signer (h : AtCommit x H) (hk : H.l.party ∈ H.l.task.signers) (κ : PrepResult G) :
    Meets X.toTables (·.line) endKind x.commit ((earlyP (partyRole X.K) (Frame.locking H.l.task H.l.party κ)).run H) x.line
      fun r x' v => r = .Ok () ∧ ∃ y H' x₁, LinkIs x₁ H' .committed ∧ x₁.round.val + H'.l.start = H'.l.n + 1 ∧
        x' = { x₁ with quorum := x'.quorum } ∧ QuorumIs x'.quorum.val H.l.task.afterCommit ∧ ShortLine x'.line ∧ HeadFrame H H' false y ∧
        v = (.done κ, Batch.quietState H' y) := by
  have e : Frame.locking H.l.task H.l.party κ = .send ({ echo := H.l.task.parties, step := .commit } : Outgoing G (PartyState G)) fun _ _ => .done κ := by
    simp only [Frame.locking, echo, require, if_pos hk]; rfl
  rw [e, ← bind_pure x.commit]
  refine meets_send_head_pure (Q := fun d x' y H' => d = () ∧ ∃ x₁, LinkIs x₁ H' .committed ∧ x₁.round.val + H'.l.start = H'.l.n + 1 ∧
    x' = { x₁ with quorum := x'.quorum } ∧ QuorumIs x'.quorum.val H.l.task.afterCommit ∧ ShortLine x'.line ∧ HeadFrame H H' false y) ?_ ?_ fun _ _ => rfl
  · refine meets_weaken (commit_any_spec h.task.setup h.is (by decide) h.bare (by rw [h.n]; omega) h.task.task h.points
      (small_of h.task).1 hk h.short h.round (h.roundOk hk) h.formFits h.tradeFits) (fun _ _ h => h) ?_
    rintro t x' v ⟨rfl, x₁, a1, a2, a3, -, a4, a5, -, -, y, hv, hfr⟩
    exact ⟨(), y, rfl, hv, rfl, x₁, a1, a2, a3, a4 h.task.packed, a5, hfr⟩
  · rintro d x' y H' ⟨rfl, x₁, a1, a2, a3, a4, a5, hfr⟩
    have hq := party_quiet X.K y H' (by rw [hfr.n, h.n]; omega) (by rw [hfr.n, h.n]; omega)
    exact ⟨_, _, ExceptT.ext hq, rfl, meets_pure rfl rfl ⟨rfl, y, H', x₁, a1, a2, a3, a4, a5, hfr, rfl⟩⟩
theorem commit_helper (h : AtCommit x H) (hk : H.l.party ∉ H.l.task.signers) (κ : PrepResult G) :
    Meets X.toTables (·.line) endKind x.commit_last ((earlyP (partyRole X.K) (Frame.locking H.l.task H.l.party κ)).run H) x.line
      fun r _ v => ∃ m, r = .Ok m ∧ v.1 = .last (Rust.bytes m.val) := by
  obtain ⟨⟨r, x'⟩, e, e1, m, e2, hm⟩ := spec_imp_exists (commit_last_spec (b := {}) (echo := Packed.echo H.l.task H.l.party)
    h.task.setup h.is h.bare h.task.task h.points (small_of h.task).1 h.round h.formFits)
  dsimp only at e1 e2
  subst e1 e2
  have hs : H.l.party ∉ holders H.l.task true := fun m => hk ((Finset.mem_sort _).1 m)
  have run : (earlyP (partyRole X.K) (Frame.locking H.l.task H.l.party κ)).run H = (H.staged .commit).message {} >>= fun z =>
      pure (.last z, sentRun H {} (Packed.echo H.l.task H.l.party) false false .commit) := by
    simp only [Frame.locking, earlyP, Role.oneRound, partyRole, Here.sendHead, StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind,
      LawfulMonad.bind_assoc, lift, StateT.run_lift, h.fields]
    refine bind_congr fun z => ?_
    rw [if_pos (by simpa [Here.staged] using hs)]; rfl
  rw [run, e]
  intro _
  have ex := (endsP_bind_ok (f := fun z => pure ((.last z : Last (PrepResult G)),
    sentRun H {} (Packed.echo H.l.task H.l.party) false false .commit)) (hm x.line) (endsP_pure _ _)).1
  erw [ex]
  exact ⟨_, _, rfl, rfl, m, rfl, rfl⟩
end Refine.MoulinMajorityFull.PackedRun
