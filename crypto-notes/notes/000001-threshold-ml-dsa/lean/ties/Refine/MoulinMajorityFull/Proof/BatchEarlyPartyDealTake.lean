import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyDealSizes
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyShow
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.ReshareDealPartyRun
open Common MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem cutAt_noEcho {l : Link G} (h : ∀ f ∈ l.fields, ∀ w by' to' x m, f ≠ .echo w by' to' x m) (b : Bool)
    (common private' : Bytes) :
    cutAt b l common private' = l.cut common private' := by
  rw [← cutAt_false]
  cases b
  · rfl
  · unfold cutAt
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [List.filter_eq_self.2 (fun f hf => by
      cases f with
      | echo w b' t' x m => exact absurd rfl (h _ hf w b' t' x m)
      | _ => rfl)]

omit X in
theorem echo_kind {t : MoulinMajority.Task G} {n : ℕ} {k : Bool} {c : wire.Field} {g : MoulinMajority.Field G} {w : String} {by' to' : List (Party G)}
    {x m : Form} (h : FieldIs t n k c g) (he : g = .echo w by' to' x m) : c.kind.val = 2 := by
  subst he; exact h.2.2.1

omit X in
theorem fieldIs_deal_any {t : MoulinMajority.Task G} {n n' : ℕ} {k k' : Bool} {c : wire.Field} {b : Bool}
    (h : FieldIs t n k c (.deal b)) : FieldIs t n' k' c (.deal b) := h

theorem party_taking (hG : G.Ok) (h64 : System.Platform.numBits = 64) {s : Stage} (hl : s ≠ .committed) {bare : Bool}
    {t : MoulinMajority.Task G} {i : Party G} (hnh : ∀ S k ρ, t ≠ .reshare S k ρ) (hnew : t.receivers = ∅) {deals : dealt.Deals} (hd : DealsAre deals t)
    {own : DealOwn} (hown : i ∈ t.dealers → ∀ b : Bool, let w := if b then own.2 else own.1
      ((show alloc.vec.Vec field.Fp from w.1).val.length = ceilDiv (t.plan.count t b).1 t.width ∧
        Goods fpLaws (show alloc.vec.Vec field.Fp from w.1).val) ∧
      ((show alloc.vec.Vec field.Fq from w.2).val.length = ceilDiv (t.plan.count t b).2 t.width ∧
        Goods fqLaws (show alloc.vec.Vec field.Fq from w.2).val))
    (hc21 : ∀ b, ceilDiv (t.plan.count t b).1 t.width < 2 ^ 21 ∧ ceilDiv (t.plan.count t b).2 t.width < 2 ^ 21)
    {sz : dealt.Sizes} (hsz : SizesIs sz t.plan) (hsized : Check.Sized t.plan) {n : Usize}
    (hn : n.val ≤ 2 ^ 42) (hcap : ∀ b, (t.plan.count t b).1 ≤ 4194302 ∧ (t.plan.count t b).2 ≤ 4194302)
    {f more fs' : alloc.vec.Vec wire.Field} (hf : List.Forall₂ (FieldIs t 1 false) f.val [.deal false, .deal true])
    (hmore : ∀ c ∈ more.val, c.kind.val ≠ 2)
    (hfs' : fs'.val = f.val ++ more.val) {x' : link.Link} {s' : Here G} (hR : MRel s bare t i x' s')
    {ld : link.received.Received} {y : Landing G} (hO : MOut fs' ld s' y) :
    prep.taking link.Link.Insts.Moulin_majority_fullPrepRunning x' deals (some own) ld n ⦃ pts => SizesFit sz pts ⦄ := by
  obtain ⟨⟨hx, hn0, hb, hsl⟩, ht, hi, hst, hfit, hA, hS, hr64, htr, hlenb⟩ := hR
  subst ht hi
  obtain ⟨⟨kept, common, private', hL, hld, hpl, hcut⟩, -, -⟩ := hO
  have umax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, h64]
  obtain ⟨c0, c1, hc01, hc0, hc1⟩ : ∃ c0 c1, f.val = [c0, c1] ∧ FieldIs s'.l.task 1 false c0 (.deal false) ∧
      FieldIs s'.l.task 1 false c1 (.deal true) := by
    generalize f.val = u at hf
    rcases hf with _ | ⟨h0, _ | ⟨h1, hnil⟩⟩
    cases hnil
    exact ⟨_, _, rfl, h0, h1⟩
  have hF := hL.fields
  rw [hld, hfs', hc01] at hF
  obtain ⟨g0, u0, hg0, hF, e0⟩ := List.forall₂_cons_left_iff.1 hF
  obtain ⟨g1, rest', hg1, hrest', e1⟩ := List.forall₂_cons_left_iff.1 hF
  subst e1
  have eg0 : g0 = .deal false := (fieldIs_deal_any hc0).unique hg0 |>.symm
  have eg1 : g1 = .deal true := (fieldIs_deal_any hc1).unique hg1 |>.symm
  subst eg0 eg1
  have hnoe : ∀ g ∈ ({ s'.l with n := y.n } : Link G).fields, ∀ w by' to' x m, g ≠ .echo w by' to' x m := by
    rw [e0]
    intro g hg w by' to' x m he
    simp only [List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · cases he
    · cases he
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
      change List.Forall₂ _ more.val rest' at hrest'
      have hk' : k < more.val.length := by rw [hrest'.length_eq]; exact hk
      have hc : FieldIs s'.l.task y.n kept more.val[k] rest'[k] := List.Forall₂.get hrest' hk' hk
      exact hmore _ (List.getElem_mem hk') (echo_kind hc he)
  have hp : PrivateFits s'.l.task s'.l.party ({ s'.l with n := y.n } : Link G).fields private' := by
    rw [cutAt_noEcho hnoe] at hcut
    exact privateFits_of_cut hcut
  set fsg := ({ s'.l with n := y.n } : Link G).fields with efsg
  obtain ⟨hme, hseat⟩ := place_party hx.place
  have hA' := allParties_nodup hfit.task
  have hj : (allParties s'.l.task)[ld.place.val]? = some s'.l.party := by rw [← partyOfPlace_eq]; exact hpl
  have hpart : ∀ k < dealersEnd s'.l.task, k ≠ x'.place.val → placeParty s'.l.task k s'.l.party ∈ s'.l.task.partners s'.l.party := by
    intro k hk hne
    have hkA : k < (allParties s'.l.task).length := by have := dealersEnd_le s'.l.task; simp [allParties] at *; omega
    rw [placeParty_eq _ hkA]
    exact pts_partner hfit.task hkA hk (by rw [← hseat]; intro e; exact hne ((List.Nodup.getElem_inj_iff hA').1 e))
  have hdl : x'.place.val < dealersEnd s'.l.task ↔ s'.l.party ∈ s'.l.task.dealers := by
    rw [← hseat]; exact dealersEnd_parties hfit.task hme
  have hfs : fsg.take 2 = [.deal false, .deal true] := by rw [e0]; rfl
  have hfi : ∀ b : Bool, fsg[if b then 1 else 0]? = some (.deal b) := by
    intro b; rw [e0]; cases b <;> rfl
  have hfl : 2 ≤ fsg.length := by rw [e0]; simp
  have hqP : q ≠ Moulin.P := by norm_num [q, Moulin.P]
  have hgot : ∀ b : Bool, ∀ m ∈ [Moulin.P, q], ∀ k < dealersEnd s'.l.task, k ≠ x'.place.val → dealsOf s'.l.task b x'.place.val k →
      dealSize s'.l.task b * sentBefore x'.place.val (dealsOf s'.l.task b x'.place.val) k + dealStart s'.l.task b m +
        dealLength s'.l.task b m ≤ (bytesOf (privateForms s'.l.task s'.l.party) fsg (if b then 1 else 0) private').length := by
    intro b m hm k hk _ hdk
    have hkA : k < (allParties s'.l.task).length := by have := dealersEnd_le s'.l.task; simp [allParties] at *; omega
    rw [pts_bytes_length s'.l.task s'.l.party fsg _ (by split <;> omega) b (hfi b) private' hp]
    have hu : s'.l.task.Unseeded b (allParties s'.l.task)[k] s'.l.party := hseat ▸ (pts_dealsOf_iff hG hfit.task b hme hkA).1 hdk
    have hsrc : (allParties s'.l.task)[k] ∈ (Field.deal b).sources s'.l.task s'.l.party := by
      rw [pts_deal_sources]; simp [List.mem_filter, (dealersEnd_parties hfit.task hkA).1 hk, hu]
    have hidx := pts_idx_sources hG hfit.task b hme hk hdk
    rw [hseat] at hidx
    have hsb : sentBefore x'.place.val (dealsOf s'.l.task b x'.place.val) k < ((Field.deal b).sources s'.l.task s'.l.party).length := by
      rw [← hidx]; exact List.idxOf_lt_length_of_mem hsrc
    have hsl : dealStart s'.l.task b m + dealLength s'.l.task b m ≤ dealSize s'.l.task b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      unfold dealStart dealLength dealSize dealForm dealCount Form.size
      rcases hm with rfl | rfl
      · simp only [if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, decide_eq_false hqP.symm]; omega
      · simp only [hqP, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, decide_true]; omega
    have h1 := Nat.mul_le_mul_right (dealSize s'.l.task b) (show _ + 1 ≤ _ from hsb)
    rw [Nat.succ_mul] at h1; rw [Nat.mul_comm (dealSize s'.l.task b)]; omega
  have hu : ∀ b, DealUnspent s' b := fun b => hA.deal hfit.task b fun f => by
    cases f
    · simp only [Bool.false_eq_true, if_false]; exact (hc21 b).1
    · simp only [if_true]; exact (hc21 b).2
  obtain ⟨p1, p2, p3, p4⟩ := plan_small s'.l.task hsized
  obtain ⟨-, k1, -, k2, -⟩ := hsized.bounds
  have hroom : (s'.l.task.plan.count s'.l.task false).1 + n.val ≤ Usize.max := by
    have := (hcap false).1; rw [umax]; omega
  simp only [prep.taking, link.Link.Insts.Moulin_majority_fullPrepRunning.link, bind_tc_ok]
  refine spec_mono (dealt_take_at_code_spec hG hfit hx hl hn0 hfit.task hfit.small hfit.points hd hu hpart hr64 own
    (fun b h => hown (hdl.1 h) b) hL hj hp hfs hgot n hroom hcap) ?_
  rintro P ⟨⟨t0a, t0b⟩, ⟨t1a, t1b⟩⟩
  have hin : ∀ b, inSide s'.l.task (dealSide s'.l.task b) x'.place.val ↔ s'.l.party ∈ s'.l.task.holders b := by
    intro b; rw [inSide_iff hfit.task _ hme, dealSide_parties, hseat]
  intro hne
  have hd0 : s'.l.party ∈ s'.l.task.holders false := by
    by_contra h; exact hne (t0b (mt (hin false).1 h)).1
  have hd1 : s'.l.party ∈ s'.l.task.holders true := by
    simp only [Task.holders, Bool.false_eq_true, if_false, if_true, hnew] at hd0 ⊢
    rcases e : s'.l.task with ρ | ⟨S, k, K⟩ | ⟨S, k, ρ⟩
    · rw [e] at hd0; exact List.mem_of_mem_take hd0
    · rw [e] at hd0; exact List.mem_of_mem_take hd0
    · exact absurd e (hnh _ _ _)
  obtain ⟨g0, v0, -, -⟩ := t0a ((hin false).2 hd0)
  obtain ⟨g1, v1, -, -⟩ := t1a ((hin true).2 hd1)
  have l0 := congrArg List.length v0
  have l1 := congrArg List.length v1
  simp only [List.length_map, dealPointsL, List.length_range, dealCount, if_true] at l0 l1
  obtain ⟨s1, s2, s3, -, -⟩ := hsz
  have hc : ∀ b, s'.l.task.plan.count s'.l.task b = if b then (s'.l.task.plan.kept + 8, s'.l.task.plan.keptModQ + 16) else
      (s'.l.task.plan.signs + s'.l.task.plan.masks + 32 + 16 * s'.l.task.plan.k1 + 16 * s'.l.task.plan.k2, 16) := by
    intro b
    rcases e : s'.l.task with ρ | ⟨S, k, K⟩ | ⟨S, k, ρ⟩
    · simp only [Plan.count]
    · simp only [Plan.count]
    · exact absurd e (hnh _ _ _)
  rw [hc] at l0 l1
  simp only [Bool.false_eq_true, if_false, if_true] at l0 l1
  refine ⟨?_, ?_, fun a ha => g0 a ha, fun a ha => g1 a ha⟩
  · simp only [sizesDealt, Bool.false_eq_true, if_false]; rw [l0, s1, s2]; omega
  · rw [l1, s3]; omega
end Refine.MoulinMajorityFull
