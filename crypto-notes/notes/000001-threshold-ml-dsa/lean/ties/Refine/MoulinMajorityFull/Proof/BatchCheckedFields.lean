import Refine.MoulinMajorityFull.Proof.BatchCheckedSeeds
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.GreetCaps
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRoundsBase
import Refine.MoulinMajorityFull.Proof.PackedSumsList
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.WireRounds
open _root_.Rust MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup}

theorem first_spec (t : MoulinMajority.Task G) (tries : Usize) (ht : tries.val = t.attempts) (hK : t.attempts ≤ 32) :
    batch.first (kindOf t) tries ⦃ fs => ∀ kept, List.Forall₂ (FieldIs t 0 kept) fs.val [.nonces, .octets (t.rounders.sort (· ≤ ·))] ⦄ := by
  unfold batch.first
  have htold : link.TOLD.val = 192 := by simp [link.TOLD]
  step with (rounds_nonces_spec (G := G)) as ⟨c0, hc0⟩
  simp only [alloc.vec.Vec.with_capacity]
  step as ⟨fields1, fields1_post⟩
  step with Audit.candidates_spec _ tries (by omega) as ⟨i, i_post⟩
  have hi : i.val = t.candidates := by rw [i_post, ht, Audit.audits_kind]; rfl
  have hc64 : t.candidates ≤ 64 := by unfold Task.candidates Task.audits; split <;> omega
  step*
  refine spec_bind (field_new_spec _ _) fun c hc => ?_
  step*
  rename_i kept
  rw [fs_post, fields1_post]
  obtain ⟨h1, -, h3, h4, -, h6⟩ := hc
  simp only [alloc.vec.Vec.new]
  refine .cons (hc0 t 0 kept) (.cons ?_ .nil)
  refine ⟨by rw [f2_post]; rfl, fun _ => by rw [f2_post]; simp [h6, routeTo], ?_⟩
  have hv : OctetsIs v (192 * t.candidates) := by rw [i1_post, hi, htold] at v_post; exact v_post
  have he : f2.entry.val = [v] := by rw [f2_post]; simpa using h3
  refine ⟨by rw [f2_post]; simpa [routeKind] using h1, ⟨v, he, ?_⟩, ⟨v, by rw [f2_post]; simp [h4]; simpa using h3, ?_⟩⟩
  · simpa [octetsAt] using hv
  · simpa [octetsAt] using hv
theorem batch_rounds_zero (S : Finset (Party G)) (key : KeyInfo) (K : Size) :
    (Task.batch S key K : MoulinMajority.Task G).rounds.getD 0 [] = [.nonces, .octets ((Task.batch S key K : MoulinMajority.Task G).rounders.sort (· ≤ ·))] := by
  obtain ⟨K, _ | k, w⟩ := K <;> rfl

variable [X : MoulinMajority.Rust.Ext]

theorem first_round {H : Here G} (hn : H.l.n = 0) (htr : H.l.attempts = 0)
    (hfl : H.l.task.rounds.getD 0 [] = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))])
    {fs : alloc.vec.Vec wire.Field} (hfs : ∀ kept, List.Forall₂ (FieldIs H.l.task 0 kept) fs.val [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))])
    {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {nonce hashes : alloc.vec.Vec U8} (hdt : dt.val = [nonce, hashes])
    (hnonce : bytes nonce.val = H.l.nonce) (hnl : nonce.val.length = 64)
    (hhash : H.l.party ∈ H.l.task.rounders → bytes hashes.val = seedHashes H.seeds H.l.nonce (H.l.task.number H.l.party))
    (hhl : H.l.party ∈ H.l.task.rounders → hashes.val.length = 192 * H.l.task.candidates) :
    Round X.toTables fs dt H (({} : Outgoing G (PartyState G)).body H.own) ∅ false false .other := by
  have hF : (H.staged .other).l.fields = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))] := by
    simp only [Here.staged, Link.fields, htr, hn, if_true]
    exact hfl
  have hfl2 : fs.val.length = 2 := by simpa using (hfs false).length_eq
  have hdl : dt.val.length = fs.val.length := by rw [hdt, hfl2]; rfl
  refine ⟨⟨false, by rw [hF, hn]; exact hfs false⟩, hdl, ?_, ?_, ?_, ?_, fun i hi f hf hm => ?_⟩
  · intro i hi f hf hs
    rw [hF] at hf
    rcases i with _ | _ | i
    · simp at hf; subst hf
      have e0 : (dt.val[0]'(hdl ▸ hi)) = nonce := by simp [hdt]
      rw [e0, hnonce]
      exact gives_pure _ _
    · simp at hf; subst hf
      have hr : H.l.party ∈ H.l.task.rounders := by simpa [Field.senders] using hs
      have e1 : (dt.val[1]'(hdl ▸ hi)) = hashes := by simp [hdt]
      rw [e1, hhash hr]
      have := octets_first_yields (X := X) H.seeds H.l.nonce (H.l.task.number H.l.party)
      simp only [Here.entry, Here.staged, hn]
      exact this
    · simp at hf
  · intro i hi f hf hs
    rw [hF] at hf
    rcases i with _ | _ | i
    · simp at hf; subst hf
      have e0 : (dt.val[0]'(hdl ▸ hi)) = nonce := by simp [hdt]
      rw [e0, hnl]
      simp [entrySize, sentForm, hs, sizeOf', tagCount, Form.size]
    · simp at hf; subst hf
      have hr : H.l.party ∈ H.l.task.rounders := by simpa [Field.senders] using hs
      have e1 : (dt.val[1]'(hdl ▸ hi)) = hashes := by simp [hdt]
      rw [e1, hhl hr]
      simp [entrySize, sentForm, hs, sizeOf', tagCount, Form.size, Here.staged, hn]
      ring
    · simp at hf
  · intro i f hf _ htag
    rw [hF] at hf
    rcases i with _ | _ | i <;> simp at hf <;> subst hf <;> simp [tagCount] at htag
  · intro cr i hi w xf hf
    rw [hF] at hf
    rcases i with _ | _ | i <;> simp at hf
  · rw [hF] at hf
    rcases i with _ | _ | i <;> simp at hf <;> subst hf <;> simp at hm

theorem first_roundOk {H : Here G} (hn : H.l.n = 0) (htr : H.l.attempts = 0)
    (hfl : H.l.task.rounds.getD 0 [] = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))]) :
    RoundOk H .early (({} : Outgoing G (PartyState G)).body H.own) ∅ false false .other := by
  have hF : (H.staged .other).l.fields = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))] := by
    simp only [Here.staged, Link.fields, htr, hn, if_true]
    exact hfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [HasReply, hF]
  · simp [hF, Tagged]
  · rw [hF]; simp only [List.filter_cons, List.filter_nil, Listed, Bool.false_and, Bool.true_and]
    split <;> simp
  · intro f hf htag; rw [hF] at hf; simp at hf; rcases hf with rfl | rfl <;> simp [Tagged] at htag
  · intro common private' x _ _ rid dg a
    simp [sentRun]
  · simp [hn]

omit X in
theorem first_formFits {H : Here G} (hn : H.l.n = 0) (htr : H.l.attempts = 0)
    (hfl : H.l.task.rounds.getD 0 [] = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))])
    {fs : alloc.vec.Vec wire.Field} (hfs : ∀ kept, List.Forall₂ (FieldIs H.l.task 0 kept) fs.val [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))])
    (hnew : H.l.task.receivers = ∅) (hseats : 35 * (allParties H.l.task).length ≤ Usize.max)
    (htotal : 8 * (64 + 192 * H.l.task.candidates) ≤ Usize.max) : FormFits fs H .other := by
  have hF : (H.staged .other).l.fields = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))] := by
    simp only [Here.staged, Link.fields, htr, hn, if_true]
    exact hfl
  have hv : ∀ c ∈ fs.val, c.entry.val.length = 1 ∧ c.other_entry.val.length = 1 := by
    have h := hfs false
    generalize fs.val = l at h ⊢
    rcases h with _ | ⟨h0, _ | ⟨h1, h2⟩⟩
    cases h2
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · obtain ⟨-, -, -, ⟨v, e, -⟩, eo⟩ := h0; simp [e, eo]
    · obtain ⟨-, -, -, ⟨v, e, -⟩, ⟨v', e', -⟩⟩ := h1; simp [e, e']
  refine ⟨by omega, fun c hc => by rw [(hv c hc).1, (hv c hc).2]; omega, fun _ _ => .inr hnew, ?_⟩
  rw [hF]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [entrySize, sentForm, tagCount, Here.staged, hn, sizeOf']
  split_ifs <;> simp [Form.size] <;> omega

omit X in
theorem first_tradeFits {H : Here G} (hn : H.l.n = 0) (htr : H.l.attempts = 0)
    (hfl : H.l.task.rounds.getD 0 [] = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))])
    {fs : alloc.vec.Vec wire.Field} (hfs : ∀ kept, List.Forall₂ (FieldIs H.l.task 0 kept) fs.val [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))])
    (hnew : H.l.task.receivers = ∅) (hne : H.l.task.partyList ++ H.l.task.receiverList ≠ [])
    (hsize : 8 * (64 * (H.l.task.partyList ++ H.l.task.receiverList).length) + 64 ≤ Usize.max)
    (hshows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max) :
    TradeFits fs H .early .other := by
  rw [List.length_append] at hsize
  have hF : (H.staged .other).l.fields = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))] := by
    simp only [Here.staged, Link.fields, htr, hn, if_true]
    exact hfl
  have h := hfs false
  obtain ⟨c0, c1, e01⟩ : ∃ c0 c1, fs.val = [c0, c1] := by
    generalize fs.val = l at h
    rcases h with _ | ⟨_, _ | ⟨_, h2⟩⟩; cases h2; exact ⟨_, _, rfl⟩
  rw [e01] at h
  rcases h with _ | ⟨h0, _ | ⟨h1, -⟩⟩
  refine ⟨?_, ?_, ?_, ?_, hshows, (fun e => absurd e (by decide)), ?_, ?_, ?_, ?_⟩
  · refine ⟨c0, by simp [e01], fun e => hne ?_⟩
    have := h0.1; rw [e] at this; simpa [sideParties, Field.senders] using this.symm
  · rintro ⟨c, hc, hcn⟩
    rw [e01] at hc; simp at hc
    rcases hc with rfl | rfl
    · exact absurd hcn (h0.2.1 hnew).1
    · exact absurd hcn (h1.2.1 hnew).1
  · intro bare
    rw [hF]
    have hs0 : 64 ≤ Usize.max := by omega
    cases bare <;>
      simp [Field.common, formsOf, privateForms, Field.sources, Field.targets, Loops.piecesCount, replyFieldsOf] <;> omega
  · intro bare
    rw [hF]
    cases bare <;>
      simp [Field.common, formsOf, privateForms, Field.sources, Field.targets, sizeOf', replyFieldsOf,
        Form.size] <;> omega
  · intro i f hf htag; rw [hF] at hf; rcases i with _ | _ | i <;> simp at hf <;> subst hf <;> simp [Tagged] at htag
  · intro _ f hf htag; rw [hF] at hf; simp at hf; rcases hf with rfl | rfl <;> simp [Tagged] at htag
  · intro _ f hf htag; rw [hF] at hf; simp at hf; rcases hf with rfl | rfl <;> simp [Tagged] at htag
  · intro f hf htag; rw [hF] at hf; simp at hf; rcases hf with rfl | rfl <;> simp [Tagged] at htag

end Refine.MoulinMajorityFull.Batch
