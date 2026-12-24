import Gyre.Async.Proof.Model.WholeProofGood

set_option linter.unusedSectionVars false

namespace Gyre.Async.Whole

open Gyre.Async.Whole.Chain

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable (c : Ctx K A P) (B : BoxP A P)

theorem evL_zero {ι : Type} (x : ι → A) : evL x (0 : AForm K A ι) = 0 := map_zero _

theorem claims_hold {s : Sid P A} {i : ℕ} {prev : List Shape} {x : Val → A} (hc : c.Claims s i prev x) :
    ∀ p ∈ dealClaims c s i prev, evL x p.1 * evL x p.2.1 = evL x p.2.2 := by
  intro p hp
  unfold dealClaims at hp
  split_ifs at hp with h0
  · obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨h1, h2⟩ := hc h0 k (List.mem_range.1 hk)
    simp only [h2, Option.getD_some, Ctx.com] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp only [map_sub, evL_proj, evL_const, evL_zero]
      linear_combination h1
    · simp [evL_apply, projF]
    · simp [evL_apply, projF]
  · simp at hp

theorem dealComplete_on {cl : DealClaims K A P} (hI : 2 ≤ c.I.N)
    (hlen : ∀ s i prev, (cl s i prev).length ≤ 2 ^ B.dealRounds s prev)
    (hold : ∀ s i prev x, c.Claims s i prev x → ∀ p ∈ cl s i prev, evL x p.1 * evL x p.2.1 = evL x p.2.2) :
    ∀ s i prev N roots x, c.Claims s i prev x →
    (dealForms c B cl s i prev N roots (dealMasked B cl s i prev N roots x) 0).ev x *
        (dealForms c B cl s i prev N roots (dealMasked B cl s i prev N roots x) 1).ev x =
      (dealForms c B cl s i prev N roots (dealMasked B cl s i prev N roots x) 2).ev x := by
  intro s i prev N roots x hc
  unfold dealForms dealMasked
  split_ifs
  swap
  · simp [Form.ev]
  refine chain_meets (half c) _ _ _ _ _ _ _ (two_half c hI) x ?_
  rw [sum_tripleAt (cl s i prev) (fun t p => evL x (dealW B s i prev N roots t • p.1) * evL x p.2.1)
    (fun t => by simp [evL_zero]) (hlen s i prev)]
  simp only [thirdSum, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hm : tripleAt (cl s i prev) t ∈ cl s i prev := by
    rw [tripleAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Finset.mem_range.1 ht)]
    exact List.getElem_mem _
  rw [mul_assoc, hold s i prev x hc _ hm]

theorem dealComplete_boxP (hI : 2 ≤ c.I.N) (hF : B.Fits c) : ∀ s i prev N roots x,
    (c.withBoxP B).Claims s i prev x →
    ((c.withBoxP B).forms s i prev N roots ((c.withBoxP B).masked s i prev N roots x) 0).ev x *
        ((c.withBoxP B).forms s i prev N roots ((c.withBoxP B).masked s i prev N roots x) 1).ev x =
      ((c.withBoxP B).forms s i prev N roots ((c.withBoxP B).masked s i prev N roots x) 2).ev x :=
  dealComplete_on c B hI hF.deal fun _ _ _ _ hc => claims_hold c hc

theorem opn_mem_layout {s : Sid P A} {k : ℕ} (hk : k < s.chunks) : Val.opn k ∈ c.layout s [] := by
  simp [Ctx.layout, hk]

theorem mask_mem_layout {s : Sid P A} {prev : List Shape} {n : ℕ} (hn : n < c.nmask s prev) :
    Val.mask n ∈ c.layout s prev := by
  simp [Ctx.layout, hn.le]

theorem claims_dealt {s : Sid P A} {i : ℕ} {prev : List Shape} {x y : Val → A}
    (hxy : ∀ v ∈ c.layout s prev, x v = y v) :
    ∀ p ∈ dealClaims c s i prev, linL x p.1 = linL y p.1 ∧ linL x p.2.1 = linL y p.2.1 ∧ linL x p.2.2 = linL y p.2.2 := by
  intro p hp
  unfold dealClaims at hp
  split_ifs at hp with h0
  · obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hp
    have ho := hxy _ (h0 ▸ opn_mem_layout c (List.mem_range.1 hk))
    have hs := hxy _ (h0 ▸ Values.share_mem_layout c (List.mem_range.1 hk))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp [linL, projF, constF, ho]
    · simp [linL, projF, ho]
    · simp [linL, projF, ho, hs]
  · simp at hp

theorem ends_congr {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (h : R) (m : ℕ) (r : Fin m → R) (ζ : R)
    (x y : ℕ → V) (S0 : V) {g g' : ℕ → V} (al be : V) (hg : ∀ j < 2 * m + 2, g j = g' j) (e : ℕ) :
    ends h m r ζ x y S0 g al be e = ends h m r ζ x y S0 g' al be e := by
  rcases e with _ | _ | e
  · rfl
  · rfl
  · simp only [ends]
    rw [sumAfter_congr h m r S0 (fun j hj => hg j (by omega)) m le_rfl, hg (2 * m) (by omega),
      hg (2 * m + 1) (by omega)]

theorem dealFormsDealt_on {cl : DealClaims K A P}
    (hmask : ∀ s prev, s.proves prev = true → 2 * B.dealRounds s prev + 4 ≤ c.nmask s prev)
    (hdealt : ∀ s i prev (x y : Val → A), (∀ v ∈ c.layout s prev, x v = y v) → ∀ p ∈ cl s i prev,
      linL x p.1 = linL y p.1 ∧ linL x p.2.1 = linL y p.2.1 ∧ linL x p.2.2 = linL y p.2.2) :
    ∀ s i prev N roots ms k (x y : Val → A), (∀ v ∈ c.layout s prev, x v = y v) →
    (dealForms c B cl s i prev N roots ms k).lin x = (dealForms c B cl s i prev N roots ms k).lin y := by
  intro s i prev N roots ms k x y hxy'
  by_cases hpr : s.proves prev = true
  swap
  · simp [dealForms, hpr]
  have hmk : ∀ n < 2 * B.dealRounds s prev + 4, x (.mask n) = y (.mask n) := fun n hn =>
    hxy' _ (mask_mem_layout c (by have := hmask s prev hpr; omega))
  have ht : ∀ t, linL x (tripleAt (cl s i prev) t).1 = linL y (tripleAt (cl s i prev) t).1 ∧
      linL x (tripleAt (cl s i prev) t).2.1 = linL y (tripleAt (cl s i prev) t).2.1 ∧
      linL x (tripleAt (cl s i prev) t).2.2 = linL y (tripleAt (cl s i prev) t).2.2 := by
    intro t
    rw [tripleAt, List.getD_eq_getElem?_getD]
    cases hp : (cl s i prev)[t]? with
    | none => simp
    | some p => exact hdealt s i prev x y hxy' p (List.mem_of_getElem? hp)
  rw [dealForms, if_pos hpr, chainForm_lin, chainForm_lin, hmk _ (by omega), hmk _ (by omega),
    ends_congr _ _ _ _ _ _ _ _ _ (fun j hj => hmk j (by omega))]
  simp only [map_smul, (ht _).1, (ht _).2.1, thirdSum, map_sum, (ht _).2.2]

theorem withBoxP_good (hG : c.Good) (hI : 2 ≤ c.I.N) (hF : B.Fits c) : (c.withBoxP B).Good :=
  { hG with
    complete := dealComplete_boxP c B hI hF
    forms_dealt := dealFormsDealt_on c B hF.masks fun _ _ _ _ _ h => claims_dealt c h
    chkComplete := chkComplete_boxP c B hI hF
    mulComplete := mulComplete_boxP c B hI hF }

theorem good_withDealer (hG : c.Good) {m f}
    (h1 : ∀ s i prev N roots x, c.Claims s i prev x → (f s i prev N roots (m s i prev N roots x) 0).ev x *
      (f s i prev N roots (m s i prev N roots x) 1).ev x = (f s i prev N roots (m s i prev N roots x) 2).ev x)
    (h2 : ∀ s i prev N roots ms k (x y : Val → A), (∀ v ∈ c.layout s prev, x v = y v) →
      (f s i prev N roots ms k).lin x = (f s i prev N roots ms k).lin y) :
    Ctx.Good { c with masked := m, forms := f } :=
  { hG with complete := h1, forms_dealt := h2 }

theorem withBoxPOn_good {cl : DealClaims K A P} (hG : c.Good) (hI : 2 ≤ c.I.N) (hF : B.Fits c)
    (hlen : ∀ s i prev, (cl s i prev).length ≤ 2 ^ B.dealRounds s prev)
    (hold : ∀ s i prev x, c.Claims s i prev x → ∀ p ∈ cl s i prev, evL x p.1 * evL x p.2.1 = evL x p.2.2)
    (hdealt : ∀ s i prev (x y : Val → A), (∀ v ∈ c.layout s prev, x v = y v) → ∀ p ∈ cl s i prev,
      linL x p.1 = linL y p.1 ∧ linL x p.2.1 = linL y p.2.1 ∧ linL x p.2.2 = linL y p.2.2) :
    (c.withBoxPOn B cl).Good :=
  good_withDealer (c.withBoxP B) (m := dealMasked B cl) (f := dealForms c B cl) (withBoxP_good c B hG hI hF)
    (dealComplete_on c B hI hlen hold) (dealFormsDealt_on c B hF.masks hdealt)

end Gyre.Async.Whole
