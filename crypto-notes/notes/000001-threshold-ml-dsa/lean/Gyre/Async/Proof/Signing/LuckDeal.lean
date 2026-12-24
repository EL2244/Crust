import Mathlib
import Gyre.Async.Proof.Model.LuckDealSets
import Gyre.Async.Proof.Signing.From
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Dealing Gyre.Async.Luck Gyre.Async.Luck.Deal

section General
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
theorem premises_from {c : Ctx K A P} (hG : c.Good) {σ : State P A} (hσ : c.From Faults.none σ) {s : Sid P A}
    {b : ℕ} {sts : Stmts P A} (he : σ.Had (.echoed (.deal s b sts))) {d : ℕ × Header P A}
    (hd : d ∈ Ctx.counted Faults.none s b sts) (hL : c.Lucky s d.1 d.2) {C : List ℕ} (hC : C.length ≤ s.f)
    (hcor : ∀ j ∈ s.members, c.honest s j = false → j ∈ C) :
    d.1 ∈ s.members ∧ d.1 ∈ C ∧
      s.f + 1 ≤ ((lowest s C).filter fun l => decide (l ∈ c.passers s d.1 d.2)).length ∧
      s.t ≤ s.m ∧ s.m ≤ s.t + s.a ∧ (∃ key item, σ.Had (.good s d.1 d.2 key item)) ∧
      ∃ i H, Dealt σ s i H ∧ H.b = d.2.b := by
  have h := inv_reachF hG hσ
  obtain ⟨x, hx, he⟩ := he
  obtain ⟨hdo, hro⟩ := h.facts x hx _ he s b sts rfl
  obtain ⟨hi, hc⟩ := counted_mem hd
  have hi1 := (members_bounds hi).1
  have hbad : c.honest s d.1 = false := by
    by_contra hon
    obtain ⟨⟨keys, sh, hH⟩, -⟩ := dealt_honest h (counted_dealt h hdo hro hi1 hc (by simpa using hon))
    exact hH.notLucky hG hL
  obtain ⟨s', k, hdec, ⟨j0, sh0, hj0⟩, hok, -⟩ := (Basic.loc_reachF c σ hσ x hx).1 _ he
  obtain rfl : s = s' := congrArg Prod.fst (Option.some.inj hdec)
  have hjoin : σ.Joined s := ⟨j0, sh0, x, hx, hj0⟩
  have hgood : ∃ key item, σ.Had (.good s d.1 d.2 key item) := by
    obtain ⟨js, -, hlt, hjs⟩ := counted_goods h hdo hro hi1 hc
    obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (by omega : 0 < js.length)
    obtain ⟨y, hy, -, -, key, item, hg⟩ := hjs j hj
    exact ⟨key, item, y, hy, hg⟩
  have hdealt : ∃ i H, Dealt σ s i H ∧ H.b = d.2.b := by
    have hsub : ((Ctx.counted Faults.none s b sts).map (·.1)).Sublist s.members := by
      unfold Ctx.counted
      induction s.members with
      | nil => simp
      | cons a l ih =>
        rw [List.filterMap_cons]
        cases Ctx.countedAt Faults.none s b sts a with
        | none => exact ih.cons _
        | some H => exact ih.cons_cons _
    have hq := honest_of_quorum hro (members_nodup.sublist hsub) (fun j hj => members_positions (hsub.subset hj))
      (by rw [List.length_map]; exact hok.1)
    obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hq)
    obtain ⟨hj1, hj2⟩ := List.mem_filter.1 hj
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hj1
    obtain ⟨hzi, hzc⟩ := counted_mem hz
    exact ⟨_, _, counted_dealt h hdo hro (members_bounds hzi).1 hzc hj2, (countedAt_spec hzc).1.trans (countedAt_spec hc).1.symm⟩
  have hopen := (Basic.openOk_spec (c.always_joinedOkF hG σ hσ s hjoin).2.2.1).2.2
  obtain ⟨a, hnd, hat, ha⟩ := counts_spec hdo.2.2 (countedAt_spec hc).2
  refine ⟨hi, hcor _ hi hbad, passers_lowest _ (sized hro).2.1 hC hnd (fun j hj => (ha j hj).1) hat
    fun j hj hjC => decide_eq_true ?_, hopen.1, hopen.2, hgood, hdealt⟩
  obtain ⟨hjm, z, hz, rfl, say, hon, hsay, hgd⟩ := ha j hj
  have hjh : c.honest s z.1 = true := by
    by_contra hn
    exact hjC (hcor _ hjm (by simpa using hn))
  obtain ⟨hsid, y, hy, hyp, hinv⟩ := honest_stmt h (hdo.2.1 z hz) hjh
  obtain ⟨key, item, hg⟩ := (hinv d.1 say hi1 hon).2 hgd
  rw [hsid, hsay] at hg
  obtain ⟨-, j', sh, hj', hor⟩ := h.facts y hy _ hg
  obtain e : z.1 = j' := party_inj (committeeOk_spec hro).1 hyp (h.facts y hy _ hj').1
  rcases hor with ⟨e', -⟩ | hp
  · rw [e, e', hbad] at hjh
    cases hjh
  · rw [e]
    exact (passer_of_pass hG hro hdo.2.2 hp).1
theorem echoed_joined {c : Ctx K A P} {σ : State P A} (hσ : c.From Faults.none σ) {s : Sid P A}
    {b : ℕ} {sts : Stmts P A} (he : σ.Had (.echoed (.deal s b sts))) : σ.Joined s := by
  obtain ⟨x, hx, he⟩ := he
  obtain ⟨s', k, hdec, ⟨j0, sh0, hj0⟩, -⟩ := (Basic.loc_reachF c σ hσ x hx).1 _ he
  obtain rfl : s = s' := congrArg Prod.fst (Option.some.inj hdec)
  exact ⟨j0, sh0, x, hx, hj0⟩
end General
end Gyre.Async.Base.Luck
