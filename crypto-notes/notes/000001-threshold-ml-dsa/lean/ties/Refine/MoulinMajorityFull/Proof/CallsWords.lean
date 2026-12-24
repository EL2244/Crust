import Refine.MoulinMajorityFull.Proof.CallsSpec
import Refine.MoulinMajorityFull.Proof.PartyRefWordsKeyBase
open Refine.MoulinMajorityFull.Words Rust
open MoulinMajority moulin_majority_full.participant moulin_majority_full.signer.party moulin_majority_full.signer.values moulin_majority_full.signing
/-! # The translated approvals give their answers

Each proof follows the code's tests in order, with the exact statements on keys, committees and stored shares. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Calls
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
open Refine.MoulinMajorityFull.Code Refine.MoulinMajorityFull.Values Refine.MoulinMajorityFull.RefWords
variable [X : Rust.Ext] {p : Signer} {q : State}

omit X in
theorem pair_ne (a b : Std.Array U8 64#usize) (s t : signer.values.Title) :
    Pair.Insts.CoreCmpPartialEqPair.ne (core.cmp.PartialEqShared
      (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8))
      (core.cmp.PartialEqShared signer.values.Title.Insts.CoreCmpPartialEqTitle) (a, s) (b, t) =
      ok (decide (¬ (bytes b.val = bytes a.val ∧ bytes t.val = bytes s.val))) := by
  simp only [Pair.Insts.CoreCmpPartialEqPair.ne, core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    signer.values.Title.Insts.CoreCmpPartialEqTitle.eq, bytes_ne, bytes_eq, bind_tc_ok]
  by_cases h1 : bytes a.val = bytes b.val <;> by_cases h2 : bytes s.val = bytes t.val <;> simp [h1, h2, eq_comm]

theorem keyGeneration_answers (h : Stands X p q) (k1 : q.party.keyGens < Words.top) (k2 : q.keyGens < Words.top)
    (committee : Std.Array U8 64#usize) (title : signer.values.Title) :
    Signer.approve_key_generation p committee title ⦃ r =>
      Approved X id p r (approveKeyGeneration X.toTables q (bytes committee.val) (bytes title.val)) ⦄ := by
  have hs := h.holds
  unfold Signer.approve_key_generation approveKeyGeneration
  have e1 : List.ofFn q.committeeHash = bytes p.committee.val := by rw [← hs.committee]; exact ofFn_fixed _ _ (by simp)
  rw [pair_ne, bind_tc_ok, e1, hs.title]
  by_cases c : bytes committee.val = bytes p.committee.val ∧ bytes title.val = q.title
  swap
  · rw [if_pos (decide_eq_true c), if_pos c]; exact (spec_ok _).2 rfl
  rw [if_neg (by simpa using c), if_neg (not_not.2 c)]
  unfold Participant.approve_key_generation
  simp only [bind_assoc_eq]
  refine spec_bind (committee_hash_spec _) fun a ha => ?_
  simp only [host.Host.lacks, bind_tc_ok]
  have hl : Host.lacks p.participant.host (fixed 64 a.val) =
      q.party.host.lacks (fix 64 (committeeHash X.toTables q.party.committee)) := by
    rw [hs.party.host, fixed, ha, hs.party.committee]; rfl
  rw [hl]
  by_cases hc : q.party.host.lacks (fix 64 (committeeHash X.toTables q.party.committee)) = true
  · rw [if_pos hc, if_neg (not_not.2 hc)]
    have j1 := hs.party.keyGens
    have j2 := hs.keyGens
    simp only [Words.top] at k1 k2
    step as ⟨i, hi⟩
    simp only [if_true]
    step as ⟨j, hj⟩
    exact ⟨⟨(), rfl, rfl⟩,
      { hs with party := { hs.party with keyGens := by simp only [hi, j1] }, keyGens := by simp only [hj, j2] }⟩
  · rw [if_neg hc, if_pos hc]
    simp only [bind_tc_ok]
    exact (spec_ok _).2 rfl

/-- A call that starts with again: an error of certify ends it, and else it goes on with the key rebuilt. -/
theorem again_bind {β : Type} (k : signer.values.GroupKey) (hk : KeyForm X.toTables k)
    {f : core.result.Result signer.values.GroupKey error.Error → Result β} {post : β → Prop}
    (no : ∀ e, certify X.toTables (bytes k.reported.committee.val) (bytes k.reported.report.val) (bytes k.certificate.val) = .error e →
      f (.Err e) ⦃ post ⦄)
    (yes : ∀ k' x, certify X.toTables (bytes k.reported.committee.val) (bytes k.reported.report.val) (bytes k.certificate.val) = .ok x →
      GroupKeyIs X.toTables k' (bytes k.reported.committee.val) (bytes k.reported.report.val) x (bytes k.certificate.val) →
      f (.Ok k') ⦃ post ⦄) :
    (k.again >>= f) ⦃ post ⦄ := by
  refine spec_bind (again_spec k hk.2) fun r hr => ?_
  generalize certify X.toTables _ _ _ = z at hr no yes
  cases r <;> cases z
  · exact hr.elim
  · exact yes _ _ rfl hr
  · exact (show _ = _ from hr) ▸ no _ rfl
  · exact hr.elim

omit X in
theorem first_holds (m : signer.values.Message) :
    (do let s ← signer.values.Message.as_bytes m
        let o ← core.slice.Slice.first s
        core.option.Option.Insts.CoreCmpPartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) o
          (some key_share.HOLDS)) = ok (decide ((bytes m.val).head? = some 255)) := by
  simp only [signer.values.Message.as_bytes, core.slice.Slice.first, bind_tc_ok, Code.deref_val]
  rcases m.val with _ | ⟨b, t⟩
  · simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, bytes]
  · simp only [List.head?, core.option.Option.Insts.CoreCmpPartialEqOption.eq, key_share.HOLDS, bytes, List.map_cons]
    simp only [core.cmp.impls.PartialEqShared.eq, Option.some.injEq]
    have : (Rust.byte b = 255) ↔ b = 255#u8 := ⟨fun e => by rw [← Rust.unbyte_byte b, e]; rfl, fun e => by rw [e]; rfl⟩
    simp [this]

theorem message_answers (h : Stands X p q) (k : signer.values.GroupKey) (kept : signer.values.Kept)
    (m : signer.values.Message) (hk : KeyForm X.toTables k) :
    Signer.approve p k kept m ⦃ r => Approved X id p r (approve X.toTables q (bytes k.reported.committee.val)
      (bytes k.reported.report.val) (bytes k.certificate.val) (keptOf kept) (bytes m.val)) ⦄ := by
  have hs := h.holds
  unfold Signer.approve approve
  have e := first_holds m
  simp only [← bind_assoc_eq] at e ⊢
  rw [e]
  simp only [bind_assoc_eq, bind_tc_ok]
  by_cases c : (bytes m.val).head? = some 255
  · rw [if_pos (decide_eq_true c), if_pos c]; exact (spec_ok _).2 rfl
  rw [if_neg (by simpa using c), if_neg c]
  refine again_bind k hk (fun e he => ?_) fun k' x hx hk' => ?_
  · rw [he]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  rw [hx]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref]
  refine spec_bind (holds_spec hs h.disk h.key hk'.reported) fun r hr => ?_
  subst hr
  by_cases held : Words.holds X.toTables q (bytes k.reported.report.val)
  swap
  · simp only [if_neg held, if_pos held, bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  simp only [if_pos held, if_neg (not_not.2 held), bind_tc_ok]
  refine spec_bind (reported_is_spec hk'.reported hk.1 kept) fun r hr => ?_
  obtain rfl : r = passes (keptOf kept = keptFor X.toTables (bytes k.reported.committee.val) x) .NotMeant := hr
  by_cases c2 : keptOf kept = keptFor X.toTables (bytes k.reported.committee.val) x
  swap
  · rw [passes, if_neg c2, if_pos c2]
    simp only [bind_tc_ok, same_err]
    exact (spec_ok _).2 rfl
  rw [passes, if_pos c2, if_neg (not_not.2 c2)]
  simp only [bind_tc_ok, signer.values.Reported.impl.name, signer.values.Message.as_bytes]
  refine spec_bind (enter_spec hs _ _ none) fun p' hp' => ?_
  have e1 : Rel.dig k'.reported.name = fix 64 x.name := by rw [Rel.dig, fixed, hk'.reported.called]
  rw [e1, Code.deref_val] at hp'
  exact (spec_ok _).2 ⟨⟨(), rfl, rfl⟩, hp'⟩

omit X in
theorem flat_eq (a b : signer.values.Kept) : a.val.flatMap (·.val) = b.val.flatMap (·.val) ↔ keptOf a = keptOf b := by
  obtain ⟨a0, a1, a2, ea⟩ := List.length_eq_three.1 a.property
  obtain ⟨b0, b1, b2, eb⟩ := List.length_eq_three.1 b.property
  rw [keptOf, keptOf, ea, eb]
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons.injEq, bytes_inj, and_true]
  constructor
  · intro e
    obtain ⟨e0, e⟩ := List.append_inj e (by simp)
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    exact ⟨e0, e1, e2⟩
  · rintro ⟨e0, e1, e2⟩; rw [e0, e1, e2]

theorem certificate_answers (h : Stands X p q) (rep : signer.values.Report) (kept : signer.values.Kept) :
    Signer.vouch p rep kept ⦃ r => Approved X (fun h => bytes h.val) p r (vouch X.toTables q (bytes rep.val) (keptOf kept)) ⦄ := by
  have hs := h.holds
  unfold Signer.vouch vouch
  refine spec_bind (own_kept_spec hs h.disk h.key _) fun o ho => ?_
  rw [Code.deref_val] at ho
  generalize ownKeyShare X.toTables q (bytes rep.val) = z at ho
  cases ho with
  | none => exact (spec_ok _).2 rfl
  | @some a b hab =>
    obtain ⟨rep', nm, own⟩ := a
    obtain ⟨share, w⟩ := b
    obtain ⟨hw, hn, hk⟩ := hab
    dsimp only at hw hn hk ⊢
    refine spec_bind (Out.same_spec _ _) fun c hc => ?_
    rw [Code.deref_val, Code.deref_val, hw] at hc
    by_cases e : w = bytes rep.val
    swap
    · have : c = false := by cases c <;> simp_all
      rw [this, if_pos e]
      exact (spec_ok _).2 rfl
    rw [if_pos (hc.2 e), if_neg (not_not.2 e)]
    simp only [Std.lift, bind_tc_ok, core.slice.SliceArray.as_flattened]
    rw [dif_pos (by simp [Array.to_slice]; scalar_tac), dif_pos (by simp [Array.to_slice]; scalar_tac)]
    simp only [bind_tc_ok]
    refine spec_bind (Out.same_spec _ _) fun c2 hc2 => ?_
    have hc3 : c2 = true ↔ keptOf kept = keptFor X.toTables share.committee (share.report X.toTables) := by
      rw [hc2, bytes_inj, keptFor, ← show _ = _ from hk, ← flat_eq]
      simp [Array.to_slice]
    by_cases e2 : keptOf kept = keptFor X.toTables share.committee (share.report X.toTables)
    swap
    · have : c2 = false := by cases c2 <;> simp_all
      rw [this, if_pos e2]
      exact (spec_ok _).2 rfl
    rw [if_pos (hc3.2 e2), if_neg (not_not.2 e2)]
    simp only [participant.Participant.marked, participant.host.Host.marked, bind_tc_ok, hs.party.host]
    by_cases m : q.party.host.fault 2 = true
    swap
    · rw [if_neg m, if_pos m]
      exact (spec_ok _).2 rfl
    rw [if_pos m, if_neg (not_not.2 m)]
    refine spec_bind (holding_spec _) fun msg hmsg => ?_
    rw [Code.deref_val] at hmsg
    simp only [Code.vec_clone, bind_tc_ok]
    refine spec_bind (enter_spec hs nm _ (some msg)) fun p' hp' => ?_
    rw [hn, Code.deref_val, hmsg] at hp'
    exact (spec_ok _).2 ⟨⟨msg, rfl, hmsg⟩, by simpa [hmsg] using hp'⟩
end Refine.MoulinMajorityFull.Calls
