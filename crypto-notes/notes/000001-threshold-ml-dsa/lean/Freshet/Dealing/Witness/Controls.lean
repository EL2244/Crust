import Freshet.Dealing.Witness.Run
import Freshet.Dealing.Witness.Design
import Freshet.Dealing.Proof.Packed
/-! # Controls: proofs of `RefusesRepeat`, `RisingPasses`, `BeyondSupply`, `TwoFits` and `OwnScores` -/
noncomputable section
namespace Freshet.Dealing.Witness
open Common Classical Finset Function

/-! ## The table's test -/
/-- **Control: one nonce for two views is refused.** -/
theorem entries_refuse_repeat {G : Setting} (π : Plan G) (entries : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16)))
    {v v' n : Fin G.V} {w w' : Vec 6 (ZMod 16)} (hv : v ≠ v') (h : entries v = some (n, w))
    (h' : entries v' = some (n, w')) : ¬ π.Entries entries := by
  rintro ⟨-, hr⟩
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · exact lt_irrefl n (hr v v' n n w w' hlt h h')
  · exact lt_irrefl n (hr v' v n n w' w hlt h' h)
/-- **A rising table passes** once the plan supplies a nonce for every view: view `v` takes nonce `v`. -/
theorem rising_passes {G : Setting} (π : Plan G) (h : π.size = G.V) (w : Fin G.V → Vec 6 (ZMod 16)) :
    π.Entries fun v => some (v, w v) := by
  refine ⟨fun v n w' e => ?_, fun v v' n n' w₁ w₂ hv e e' => ?_⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); exact ⟨by rw [h]; exact v.isLt, rfl⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e); obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e'); exact hv
/-- A table that gives view `v` nonce `v` within the supply, and no nonce beyond it, passes under any plan. -/
theorem rising_within {G : Setting} (π : Plan G) :
    π.Entries fun v => if v.val < π.size then some (v, 0) else none := by
  have key : ∀ (v n : Fin G.V) (w : Vec 6 (ZMod 16)), (if v.val < π.size then some (v, 0) else none) = some (n, w) →
      n = v ∧ v.val < π.size := fun v n w e => by
    split at e
    · exact ⟨(Prod.mk.inj (Option.some.inj e)).1.symm, ‹_›⟩
    · exact absurd e (by simp)
  refine ⟨fun v n w e => ?_, fun v v' n n' w w' hv e e' => ?_⟩
  · obtain ⟨rfl, h⟩ := key v n w e; exact ⟨h, rfl⟩
  · obtain ⟨rfl, -⟩ := key v n w e; obtain ⟨rfl, -⟩ := key v' n' w' e'; exact hv

/-! ## The bound on the supply -/
/-- A well-formed plan in the four-party setting, with any digests: every dealer counted, lot 0 for the key and lot 1 kept
for nonces, dealers 1 to 3 passing and dealers 1 and 2 for the key. -/
def smallPlan : Plan tiny := ⟨⟨univ, 0, 0, fun _ _ => 0, fun _ _ => 1⟩, 2, passing, fun _ => keyDealers, 0, 0⟩
theorem smallPlan_ok : smallPlan.Ok ∧ smallPlan.deal.Ok ∧ smallPlan.size = 1 := by
  refine ⟨⟨fun _ => mem_univ _, fun _ i => ⟨⟨i.val, by have := i.isLt; have := tiny_D; show _ < 3; omega⟩, Fin.ext rfl⟩⟩,
    ⟨?_, fun _ => ⟨fun _ => ?_, fun k k' _ => ?_, fun _ => le_rfl, fun n hn n' hn' _ => ?_⟩⟩, ?_⟩
  · show tiny.N - tiny.f ≤ #(univ : Finset (Party tiny)); decide
  · show (0 : Fin 2).val < 1; decide
  · have h1 : k.val < 1 := k.isLt; have h2 : k'.val < 1 := k'.isLt; exact Fin.ext (by omega)
  · have h1 : n < 1 := hn; have h2 : n' < 1 := hn'; omega
  · unfold Plan.size; rw [tiny_D]; show min 2 ((2 + 1) * 1 / 2) = 1; rfl
/-- **Control: a place of a nonce beyond the supply repeats a place of a nonce within it.** Nonce 0 lies within the supply of
one nonce and nonce 1 beyond it, and place 1 of nonce 1 is place 0 of nonce 0. -/
theorem place_beyond_supply : (0 : Fin tiny.V).val < smallPlan.size ∧ smallPlan.size ≤ (1 : Fin tiny.V).val ∧
    ∃ i i' : Fin tiny.D, smallPlan.place (.inr 1) i' = smallPlan.place (.inr 0) i := by
  rw [smallPlan_ok.2.2]
  refine ⟨by decide, by decide, ⟨0, by rw [tiny_D]; omega⟩, ⟨1, by rw [tiny_D]; omega⟩, ?_⟩
  simp only [Plan.place, smallPlan, tiny_D]
  rfl

/-! ## The test of rows -/
/-- **Control: points off one polynomial fit two.** If values at the parties of `H` lie on no row of degree `f`, two sets
of `f + 1` of them fit two different rows. -/
theorem two_fits {G : Setting} (hG : G.Valid) (H : Finset (Party G)) (y : Party G → G.F) (h : ¬ Fits H y) :
    ∃ S S' : Finset (Party G), S ⊆ H ∧ S' ⊆ H ∧ #S = G.f + 1 ∧ #S' = G.f + 1 ∧ ∃ p p' : Row G, p ≠ p' ∧
      (∀ j ∈ S, y j = Locks.evalRow p (G.x j)) ∧ ∀ j ∈ S', y j = Locks.evalRow p' (G.x j) := by
  obtain ⟨H0, hsub, hc, hf⟩ := exists_false_sub hG H y h
  obtain ⟨u, hu, u', hu', hne⟩ := Finset.one_lt_card.1 (by omega : 1 < #H0)
  have c1 : #(H0.erase u) = G.f + 1 := by rw [card_erase_of_mem hu]; omega
  have c2 : #(H0.erase u') = G.f + 1 := by rw [card_erase_of_mem hu']; omega
  obtain ⟨p, hp⟩ := fits_of_card_le hG _ c1.le y
  obtain ⟨p', hp'⟩ := fits_of_card_le hG _ c2.le y
  refine ⟨_, _, (erase_subset _ _).trans hsub, (erase_subset _ _).trans hsub, c1, c2, p, p', fun e => hf ⟨p, fun j hj => ?_⟩, hp, hp'⟩
  by_cases e' : j = u
  · subst e'; rw [e]; exact hp' j (mem_erase.2 ⟨hne, hj⟩)
  · exact hp j (mem_erase.2 ⟨e', hj⟩)
/-- Values off one polynomial exist on any `f + 2` parties: one party at 1 and the others at 0. -/
theorem off_one {G : Setting} (hG : G.Valid) (H : Finset (Party G)) (hH : G.f + 2 ≤ #H) : ∃ y : Party G → G.F, ¬ Fits H y := by
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega : 0 < #H)
  refine ⟨fun j => if j = u then 1 else 0, fun ⟨p, hp⟩ => ?_⟩
  have e := evalRow_eq_of_agree hG (H.erase u) (by rw [card_erase_of_mem hu]; omega) p 0 (fun j hj => by
    have := hp j (mem_erase.1 hj).2
    simp only [if_neg (mem_erase.1 hj).1] at this
    rw [← this]; simp [Locks.evalRow]) (G.x u)
  have e' : (1 : G.F) = Locks.evalRow p (G.x u) := by simpa using hp u hu
  rw [e] at e'
  simp [Locks.evalRow] at e'
/-- At four parties, one corrupt: the three honest parties carry values off one line, and two pairs of them fit two lines. -/
theorem tiny_two_fits : ∃ y : Party tiny → tiny.F, ¬ Fits ({1, 2, 3} : Finset (Party tiny)) y ∧
    ∃ S S' : Finset (Party tiny), S ⊆ {1, 2, 3} ∧ S' ⊆ {1, 2, 3} ∧ #S = 2 ∧ #S' = 2 ∧ ∃ p p' : Row tiny, p ≠ p' ∧
      (∀ j ∈ S, y j = Locks.evalRow p (tiny.x j)) ∧ ∀ j ∈ S', y j = Locks.evalRow p' (tiny.x j) := by
  obtain ⟨y, hy⟩ := off_one tiny_valid {1, 2, 3} (by rw [tiny_f]; decide)
  exact ⟨y, hy, by simpa [tiny_f] using two_fits tiny_valid _ y hy⟩

/-! ## The scores in the deal -/
/-- A packed polynomial with one value at all its given points is that constant. -/
theorem packedAt_const {G : Setting} (hG : G.Valid) (c : Fq) (l : Party G) :
    packedAt (G := G) (fun _ => c, fun _ => c) l = c := by
  have hν : 1 ≤ G.ν := hG.2.2.2.2.1
  have hdeg : (Polynomial.C c).degree < (givenPts G).card := by
    rw [givenPts_card hG]
    exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < G.ν + G.f))
  have h := sum_lag_of_degree (givenPts G) (Polynomial.C c) hdeg (Views.ptq (St := G.views) l)
  simp only [Polynomial.eval_C] at h
  have hd : Disjoint (univ.image (Views.slotq (St := G.views))) (univ.image (extraq (G := G))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, -, rfl⟩ := mem_image.1 hx
    obtain ⟨k, -, e⟩ := mem_image.1 hx'
    exact slotq_ne_extraq hG u k e.symm
  have e : ∑ p ∈ givenPts G, lagGiven G p (Views.ptq (St := G.views) l) * c = c := h
  conv_lhs at e => arg 1; unfold givenPts
  rw [sum_union hd, sum_image (slotq_inj hG).injOn, sum_image (extraq_inj hG).injOn] at e
  exact e
/-- **Control: scores of one's own pass.** Party `l` is shown its own scores at every party, which lie on constant
polynomials. -/
theorem own_passes {G : Setting} (hG : G.Valid) (w : Weights G) (h : Holding G)
    (m : (Fin G.reps → Fq) × (Fin G.repsE → Fq)) (l : Party G) : Passes w (fun _ => h.scores w m) h m l :=
  ⟨⟨fun r => ⟨(h.scores w m).1 r, 0, fun j => by simp [poly]⟩,
    fun r => ⟨(fun _ => (h.scores w m).2 r, fun _ => (h.scores w m).2 r), fun j => (packedAt_const hG _ j).symm⟩⟩, rfl⟩

/-! ## The claims -/
theorem refuses_repeat : RefusesRepeat := fun _ π _ _ _ _ _ _ hv h h' => entries_refuse_repeat π _ hv h h'
theorem rising_passes' : RisingPasses := fun _ _ _ _ π hK =>
  ⟨fun hr => rising_passes π ((design_supply hK π).2 hr) _, rising_within π⟩
theorem beyond_supply : BeyondSupply :=
  ⟨tiny_valid, smallPlan, smallPlan_ok.1, smallPlan_ok.2.1, smallPlan_ok.2.2, place_beyond_supply.2.2⟩
theorem two_fits' : TwoFits :=
  ⟨fun _ hG H y h => two_fits hG H y h, fun _ hG H hH => off_one hG H hH,
    off_one tiny_valid {1, 2, 3} (by rw [tiny_f]; decide)⟩
theorem own_scores : OwnScores := fun _ hG w held masks =>
  ⟨fun l _ => (held l).scores w (masks l), fun l => own_passes hG w (held l) (masks l) l⟩

end Freshet.Dealing.Witness
