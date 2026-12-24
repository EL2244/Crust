import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.LinkK1TailMeets
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.QuorumOf
import Refine.MoulinMajorityFull.Proof.ReshareDealParty
import Refine.MoulinMajorityFull.Proof.ReshareOpensParty
import MoulinMajority.Proof.PostPlan
open MoulinMajority MoulinMajority.Check
open moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem LinkIs.at' {x : link.Link} {H : Here G} {s : Stage} (h : LinkIs x H s) (hs : s ≠ .shows) (a : ℕ ⊕ ℕ) :
    LinkIs x { H with l := { H.l with runBelow := a } } s :=
  ⟨h.group, h.place, h.keys, h.sid, h.digest, h.round, h.runs, h.erased, h.early, h.seeds, h.mode,
    fun e => absurd e hs⟩

omit X in
theorem reshare_partners_le (hok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (i : Party G) : (t.partners i).length ≤ 256 := by
  have hall := allParties_length_le hok ht
  unfold Task.partners
  refine List.length_erase_le.trans ?_
  split
  · simpa [allParties] using hall
  · refine le_trans ?_ hall
    have : t.dealers.length ≤ t.partyList.length := by
      cases t <;> simp [Task.dealers, Task.partyList, Task.parties]
    simp [allParties]; omega

omit X in
theorem reshare_first_from : resharing.first ⦃ v => ∀ c ∈ v.val, c.from = .Old ∨ c.from = .All ∨ c.from = .New ⦄ := by
  unfold resharing.first ciphertext rounds.nonces
  step*
  refine spec_bind (field_new_total _ _) fun a _ => ?_
  step*
  refine spec_bind (field_new_total _ _) fun b _ => ?_
  step*
  intro c hc
  subst_vars
  change c ∈ [_, _, _] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp_all

omit X in
theorem reshare_per_lt (hok : G.Ok) {t : MoulinMajority.Task G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (ht : t.Ok)
    (hk : t = .reshare S key ρ) (b : Bool) :
    ∀ f : Bool, ceilDiv (if f then (t.plan.count t b).2 else (t.plan.count t b).1) t.width
      < 2 ^ 21 := by
  have hall := allParties_length_le hok ht
  have hw : t.width ≤ 256 := by
    unfold Task.width
    subst hk
    simp only [allParties, List.length_append, Task.dealers] at hall ⊢
    have : (Task.reshare S key ρ : MoulinMajority.Task G).partyList = S.sort (· ≤ ·) := rfl
    rw [this] at hall
    omega
  intro f
  have d1 := Nat.div_le_self ((if f then (t.plan.count t b).2 else (t.plan.count t b).1) + t.width - 1) t.width
  simp only [ceilDiv] at d1 ⊢
  subst hk
  cases b <;> cases f <;> simp only [Plan.count, Bool.false_eq_true, if_false, if_true] at d1 ⊢ <;> omega

theorem open_start (hok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {i : Party G} {x1 x3 : link.Link}
    {H H1 H3 : Here G} (hk : H.l.task = .reshare S key ρ) (hi : H.l.party = i) (hseat : i ∈ H.l.task.parties ∪ H.l.task.receivers)
    (htr : H.l.attempts = 0) (hb : H.bare = false) (htok : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (hK1 : K1Frame H H1) (h3 : dealAt x1 H1 3 x3 H3) (hled : x1.passed.bv = 0) :
    ReshareOpenAt S key ρ i x1.keys 0 x3 { H3 with l := { H3.l with runBelow := .inr 0 } } := by
  obtain ⟨hx3, hsh3, hF3, hp3, hk3⟩ := h3
  have et : H3.l.task = H.l.task := hF3.t.trans hK1.t
  have es : H3.l.party = H.l.party := hF3.party.trans hK1.party
  refine ⟨⟨hx3.at' (by decide) _, ?_, ?_, hsh3⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hk3⟩
  · show H3.l.n ≠ 0; rw [hF3.n, hK1.n]; omega
  · show H3.bare = false; rw [hF3.bare, hK1.bare, hb]
  · show H3.l.task = _; rw [et, hk]
  · show H3.l.n = 3 + min 0 2; rw [hF3.n, hK1.n]; rfl
  · show H3.l.attempts = 0; rw [hF3.attempts, hK1.attempts, htr]
  · show H3.bare = false; rw [hF3.bare, hK1.bare, hb]
  · show H3.l.party = i; rw [es, hi]
  · show H3.l.party ∈ H3.l.task.parties ∪ H3.l.task.receivers; rw [es, et, hi]; exact hseat
  · show ∀ j ∈ allParties H3.l.task, j ≠ H3.l.party → (H3.keys j).length = 64
    rw [et, es, hF3.keys]; exact hK1.keys
  · show H3.l.task.Ok; rw [et]; exact htok
  · show NewPoints H3.l.task; rw [et]; exact hnp
  · show Small H3.l.task; rw [et]; exact hs
  · show H3.seeds = []; rw [hF3.seeds, hK1.seeds]
  · show ∀ j ∈ H3.l.task.partners H3.l.party, (H3.runs j).length = 64
    rw [et, es, hF3.runs]; exact hK1.runs
  · show (H3.l.task.partners H3.l.party).length ≤ 256
    exact reshare_partners_le hok (et ▸ htok) _
  · show x3.passed.bv = _
    rw [hp3, hled]; rfl

end Refine.MoulinMajorityFull
