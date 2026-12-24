import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyDealRound
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyDealTake
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem party_deals {t : MoulinMajority.Task G} (hnh : ∀ S k ρ, t ≠ .reshare S k ρ) (hnew : t.receivers = ∅) {sz : dealt.Sizes}
    (hsz : SizesIs sz t.plan) (hsized : Check.Sized t.plan)
    (h1 : t.plan.signs + t.plan.masks + 32 + 16 * t.plan.k1 + 16 * t.plan.k2 ≤ Usize.max)
    (hk : t.plan.kept + 8 ≤ Usize.max) (hq : t.plan.keptModQ + 16 ≤ Usize.max) : sz.deals ⦃ d => DealsAre d t ⦄ :=
  spec_mono (dealt_deals_spec t hnh sz hsz hsized h1 hk hq) fun _ ⟨d0, d1, hv, k0, to0, c0, k1, to1, c1⟩ =>
    ⟨d0, d1, hv, ⟨k0, by simp [to0], c0⟩, ⟨k1, by simp [to1, hnew], c1⟩⟩

theorem partyDealOk (hG : G.Ok) (h64 : System.Platform.numBits = 64) {s : Stage} (hl : s ≠ .committed) {bare : Bool} {t : MoulinMajority.Task G} {i : Party G}
    {x : link.Link} {H : Here G} (hR : MRel s bare t i x H) (hn : H.l.n = 1) (hnh : ∀ S k ρ, t ≠ .reshare S k ρ)
    {sz : dealt.Sizes} (hsz : SizesIs sz t.plan) (hsized : Check.Sized t.plan) {rest : List (MoulinMajority.Field G)}
    (hfl : t.rounds.getD 1 [] = .deal false :: .deal true :: rest)
    {more : alloc.vec.Vec wire.Field} (hmore : List.Forall₂ (FieldIs t 1 false) more.val rest)
    (hthin : Batch.ThinFields more) {data : alloc.vec.Vec (alloc.vec.Vec U8)} (hlen : data.val.length = rest.length)
    (hsent : ∀ k (hk : k < rest.length), i ∈ rest[k].senders t →
      Yields X.toTables (H.entry (dealBody t i H.own) rest[k]) (Rust.bytes (data.val[k]'(hlen ▸ hk)).val))
    (hunsent : ∀ k (hk : k < rest.length), i ∉ rest[k].senders t → (data.val[k]'(hlen ▸ hk)).val = [])
    (hk : ∀ b, DealKeys H b) (hmade : sz.made.val ≤ 2 ^ 40)
    (hc21 : ∀ b, ceilDiv (t.plan.count t b).1 t.width < 2 ^ 21 ∧ ceilDiv (t.plan.count t b).2 t.width < 2 ^ 21)
    (hsh : t.attempts ≠ 0 → bare = false → s = .shows)
    (hcap : ∀ b, (t.plan.count t b).1 ≤ 4194302 ∧ (t.plan.count t b).2 ≤ 4194302) :
    ∃ deals own dl f n, DealsAre deals t ∧ (∃ o, own = some o ∧ deals.send x = ok (o, dl)) ∧
      DealOk link.Link.Insts.Moulin_majority_fullPrepRunning x H sz more data (LinkRoundK s)
      (MRel s bare t i) MOut (dealBody t i H.own) ∅ false false .other deals own dl f n := by
  obtain ⟨⟨hx, hn0, hb, hsl⟩, ht, hi, hst, hfit, hA, hS, hr64, htr, hlenb⟩ := hR
  subst ht hi
  have umax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, h64]
  have hnew : H.l.task.receivers = ∅ := by
    unfold Task.receivers
    split
    · rename_i S k ρ e; exact absurd e (hnh S k ρ)
    · rfl
  obtain ⟨p1, p2, p3, p4⟩ := plan_small H.l.task hsized
  obtain ⟨-, k1, -, k2, -⟩ := hsized.bounds
  obtain ⟨deals, edeals, hd⟩ := spec_imp_exists (party_deals hnh hnew hsz hsized (by rw [umax]; omega)
    (by rw [umax]; omega) (by rw [umax]; omega))
  obtain ⟨nroom, eroom, hroom⟩ := spec_imp_exists (dealt_room_spec sz (by rw [umax, hsz.2.2.1]; omega))
  obtain ⟨f, ef, hf⟩ := spec_imp_exists (dealt_fields_spec hG hfit.task hfit.small hd hx.group 1 false)
  have hc21' : ∀ b, ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ≤ 2 ^ 21 ∧
      ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ≤ 2 ^ 21 := fun b => ⟨(hc21 b).1.le, (hc21 b).2.le⟩
  have hu : ∀ b, DealUnspent H b := fun b => hA.deal hfit.task b fun f => by
    cases f
    · simp only [Bool.false_eq_true, if_false]; exact (hc21 b).1
    · simp only [if_true]; exact (hc21 b).2
  obtain ⟨r, er, hr⟩ := spec_imp_exists (dealt_send_spec hG hfit hx hl hn0 hfit.task hfit.small hfit.points hd hk hu
    hr64 hc21' h64)
  have hrest : rest = [] ∨ rest = [.octets H.l.task.partyList, .word 64] := (deal_rest hnh hfl).2
  refine ⟨deals, some r.1, r.2, f, nroom, hd, ⟨r.1, rfl, er⟩, edeals, eroom, ⟨x.quorum, rfl, ef⟩, ?_, ?_, ?_, ?_⟩
  · simp only [prep.dealing, link.Link.Insts.Moulin_majority_fullPrepRunning.link, er, bind_tc_ok]
    rcases r with ⟨a, b⟩; rfl
  ·
    have hrl : rest.length ≤ 2 := by rcases hrest with rfl | rfl <;> simp
    have h2f := hf.length_eq
    have hm := hmore.length_eq
    simp only [List.length_cons, List.length_nil] at h2f
    rw [umax]; constructor <;> omega
  ·
    intro fs' dt' hfs hdt
    exact deal_round hG h64 hx hn hfit htr (fun h1 h2 => hsh h1 (hb ▸ h2)) hlenb.1 (fun _ => hr64) hnew hc21' hrest hfl hf hmore
      hthin hr.1 hlen (fun hd b => (hr.2.1 hd b).2.2.2.2) hsent hfs hdt
  ·
    intro fs' x' s' ld y hfs' hR' hO
    refine party_taking hG h64 hl hnh hnew hd ?_ hc21 hsz hsized (by rw [hroom, hsz.2.2.1]; omega) hcap hf ?_ hfs' hR' hO
    · intro hdl b
      have h := hr.2.1 hdl b
      dsimp only at h
      cases b
      · have e : ([r.1.1, r.1.2] : List _)[(if false = true then 1 else 0)]! = r.1.1 := rfl
        rw [e] at h
        obtain ⟨a1, a2, a3, a4, -⟩ := h
        have l1 := congrArg List.length a1
        have l2 := congrArg List.length a2
        simp only [List.length_map, List.length_range] at l1 l2
        exact ⟨⟨l1, a3⟩, ⟨l2, a4⟩⟩
      · have e : ([r.1.1, r.1.2] : List _)[(if true = true then 1 else 0)]! = r.1.2 := rfl
        rw [e] at h
        obtain ⟨a1, a2, a3, a4, -⟩ := h
        have l1 := congrArg List.length a1
        have l2 := congrArg List.length a2
        simp only [List.length_map, List.length_range] at l1 l2
        exact ⟨⟨l1, a3⟩, ⟨l2, a4⟩⟩
    · intro c hc
      rcases hrest with rfl | rfl
      · rw [List.forall₂_nil_right_iff.1 hmore] at hc; simp at hc
      · obtain ⟨m0, m1, hv, h0, h1⟩ : ∃ m0 m1, more.val = [m0, m1] ∧
            FieldIs H.l.task 1 false m0 (.octets H.l.task.partyList) ∧ FieldIs H.l.task 1 false m1 (.word 64) := by
          generalize more.val = u at hmore
          rcases hmore with _ | ⟨h0, _ | ⟨h1, hnil⟩⟩
          cases hnil
          exact ⟨_, _, rfl, h0, h1⟩
        rw [hv] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rw [h0.2.2.1]; decide
        · rw [h1.2.2.1]; decide
end Refine.MoulinMajorityFull
