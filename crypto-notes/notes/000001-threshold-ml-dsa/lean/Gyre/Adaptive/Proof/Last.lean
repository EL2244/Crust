import Gyre.Adaptive.Proof.Fallen
/-! # The pads between the real coins and the reduction's last coins -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g N : ℕ} {π : Record p} {ω₁ ω₂ : Coins p}
  {F : Finset (Party p)} {t s₁ : State p}

theorem centre_sum (F G L : Finset (Party p)) (gap : Party p → Fq) (u : Prop) [Decidable u] (hu : u) {j : Party p} (hj : j ∈ G)
    (hjC : j ∉ F) (hL : ∀ a ∈ L, a ∉ F) (hne : (G ∩ L).Nonempty) (hC : ∀ a ∈ F, gap a = 0)
    (hsum : j ∈ L → ∑ a ∈ G, gap a = 0) :
    gap j = ∑ i ∈ G.erase j, signed j i (if min i j < max i j ∧ min i j ∈ G ∧ max i j ∈ G ∧ min i j ∉ F ∧ max i j ∉ F ∧ u then
      if (G ∩ L).min = (max i j : Party p) then gap (min i j) else if (G ∩ L).min = (min i j : Party p) then -gap (max i j) else 0
      else 0) := by
  obtain ⟨c, hc⟩ := min_of_nonempty hne
  obtain ⟨hcG, hcL⟩ := mem_inter.1 (mem_of_min hc)
  have key : ∀ i ∈ G.erase j, signed j i (if min i j < max i j ∧ min i j ∈ G ∧ max i j ∈ G ∧ min i j ∉ F ∧ max i j ∉ F ∧ u then
      if (G ∩ L).min = (max i j : Party p) then gap (min i j) else if (G ∩ L).min = (min i j : Party p) then -gap (max i j) else 0
      else 0) = if c = j then -gap i else if c = i then gap j else 0 := by
    intro i hi
    obtain ⟨hij, hiG⟩ := mem_erase.1 hi
    have hci : c = i → i ∉ F := fun h => h ▸ hL c hcL
    simp only [hc, WithTop.coe_inj, signed]
    by_cases hiC : i ∈ F
    · rcases lt_or_gt_of_ne hij with h | h
      · simp [min_eq_left h.le, max_eq_right h.le, hiC, hC i hiC, show c ≠ i from fun e => hci e hiC]
      · simp [min_eq_right h.le, max_eq_left h.le, hiC, hC i hiC, show c ≠ i from fun e => hci e hiC]
    · rcases lt_or_gt_of_ne hij with h | h
      · simp only [min_eq_left h.le, max_eq_right h.le, h, hiG, hj, hiC, hjC, hu, not_false_eq_true, and_self, if_true,
          if_neg h.not_gt]
        split_ifs <;> simp
      · simp only [min_eq_right h.le, max_eq_left h.le, h, hiG, hj, hiC, hjC, hu, not_false_eq_true, and_self, if_true]
        split_ifs with h1 h2 <;> first | rfl | exact (hij (h1.symm.trans h2)).elim
  rw [sum_congr rfl key]
  by_cases hcj : c = j
  · have := hsum (hcj ▸ hcL)
    rw [← add_sum_erase _ _ hj] at this
    simp only [if_pos hcj, sum_neg_distrib]
    linear_combination this
  · simp only [if_neg hcj, sum_ite_eq, mem_erase]
    rw [if_pos ⟨hcj, hcG⟩]

/-- In a group of a used batch, each member's change goes to its pad with the first locked member that never falls. -/
def last (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (F : Finset (Party p)) (π : Record p) (ω₁ ω₂ : Coins p) (x : PadIn p) : Fq :=
  let (sid, V, G', v, i, j) := x
  match π.batches.find? (·.sid = sid) with
  | none => 0
  | some b =>
    let gap (a : Party p) : Fq := weight G' a * (((polys Γ H E ω₂ sid V).getD v 0 - (polys Γ H E ω₁ sid V).getD v 0).eval (point a))
    if i < j ∧ i ∈ G' ∧ j ∈ G' ∧ i ∉ F ∧ j ∉ F ∧ True then
      if (G' ∩ (b.lockers \ F)).min = j then gap i else if (G' ∩ (b.lockers \ F)).min = i then -gap j else 0
    else 0
theorem getD_eval (l : List Fq[X]) (v : ℕ) (z : Fq) : (l.getD v 0).eval z = (l.map (eval z)).getD v 0 := by
  rw [← List.getD_map (f := eval z), eval_zero]
theorem polys_root (G : Γ.Good) (ω : Coins p) (U) {c : Poly p} {y : Fq} (h : c.poly.eval y = 0) (sid : Sid p) (V : View p) (v : ℕ) :
    ((polys Γ H E (plus ω U c) sid V).getD v 0).eval y = ((polys Γ H E ω sid V).getD v 0).eval y := by
  have := congrArg (fun c : Plan Fq => c.front.2.1) (sharing_plus_root G H E ω U c y h sid V)
  simp only [Plan.front_map] at this
  rw [getD_eval, getD_eval]; exact congrArg (·.getD v 0) this
/-- Local values have degree at most `2f` on any coins. -/
theorem Basic.low (G : Γ.Good) (hp : Bound F) (B : Basic Γ H E ω₁ F t) (hL : ¬ Lucky Γ H E ω₁ t) {sid j x} (hx : t.member sid j = some x)
    (hk : (skeleton Γ H E sid x.view).1.front.1 = 0) (ω : Coins p) (v : ℕ) : ((polys Γ H E ω sid x.view).getD v 0).natDegree ≤ 2 * p.f := by
  have h₀ : x.view ≠ [] := by intro h; rw [h] at hk; cases hk
  have low := (B.onPoly' natural G hp hL ω (mirror Γ H E ω t) hx (fun name _ _ v _ hv => by
    unfold Engine.mirror
    rw [stored_map t (fun j name i => (keyPoly Γ H E ω name i).eval (point j)), hv]; rfl) h₀ rfl).2
  rw [kind_eq natural G ω] at hk
  have : ∀ y ∈ polys Γ H E ω sid x.view, y.natDegree ≤ 2 * p.f := by
    unfold polys
    revert low hk
    cases (sharing Γ H E ω sid x.view).1 <;> intro hk low <;> first | exact low.1 | cases hk
  by_cases hv : v < (polys Γ H E ω sid x.view).length
  · rw [List.getD_eq_getElem _ _ hv]; exact this _ (List.getElem_mem hv)
  · rw [List.getD_eq_default _ _ (by omega)]; simp
variable (G : Γ.Good) (hp : Bound F) (Z : Final Γ H E g N F π ω₁ t s₁)
include G hp Z
theorem last_known (x : PadIn p) (hx : (x.2.2.2.2.1 ∈ F ∨ x.2.2.2.2.2 ∈ F) ∨
    ((x.2.2.2.2.1, x.1) ∈ t.disclosed ∨ (x.2.2.2.2.2, x.1) ∈ t.disclosed)) : last Γ H E F π ω₁ ω₂ x = 0 := by
  obtain ⟨sid, V, G', v, i, j⟩ := x
  simp only [last]
  split
  · rfl
  rename_i b hb
  obtain ⟨hb', rfl⟩ := found hb
  have no := (Z.batch G hp hb').2.2.2.2.2.2
  rw [if_neg]
  rintro ⟨-, -, -, hi, hj, -⟩
  rcases hx with (h | h) | h | h
  exacts [hi h, hj h, no _ (Z.ext.disclosed.subset h), no _ (Z.ext.disclosed.subset h)]
theorem last_gap {k : KeyDraw} {δ : Fin N → G.Draw} (L : Linked G H E F π ω₁ ω₂ k δ) (B : Basic Γ H E ω₁ F t) {sid : Sid p} {j x D h W}
    (hx : t.member sid j = some x) (hV : x.view = .dealt D h :: W) (hk : (skeleton Γ H E sid x.view).1.front.1 = 0)
    {G' : Finset (Party p)} (hG : G' ⊆ D) (hc : #G' = 2 * p.f + 1) (hj : j ∈ G') (v : ℕ) :
    weight G' j * (((polys Γ H E ω₂ sid x.view).getD v 0).eval (point j) - ((polys Γ H E ω₁ sid x.view).getD v 0).eval (point j)) =
      ∑ i ∈ G'.erase j, signed j i (last Γ H E F π ω₁ ω₂ (sid, x.view, G', v, min i j, max i j)) := by
  have hL : ¬ Lucky Γ H E ω₁ t := fun a => Z.luck (Z.ext.lucky a)
  have hun : (skeleton Γ H E sid x.view).2 = false := by
    by_contra a
    rw [hV, skeleton_dealt] at a hk
    exact no_sum_after (pre_bare sid D) (by simpa using a) hk
  have root : ∀ a ∈ F, ((polys Γ H E ω₂ sid x.view).getD v 0 - (polys Γ H E ω₁ sid x.view).getD v 0).eval (point a) = 0 := by
    intro a ha
    obtain ⟨W, e, -⟩ := L.moved
    rw [eval_sub, e, polys_root G _ _ (by rw [bumpCoef_poly hp.card, bump_root hp.ok.1 ha]), sub_self]
  rw [← eval_sub]
  by_cases hjF : j ∈ F
  · rw [root j hjF, mul_zero]
    refine (sum_eq_zero fun i _ => ?_).symm
    rw [last_known G hp Z _ (.inl ?_), signed, neg_zero, ite_self]
    rcases le_total i j with a | a
    · exact .inr (by simpa only [max_eq_right a] using hjF)
    · exact .inl (by simpa only [min_eq_right a] using hjF)
  simp only [last]
  cases hf : π.batches.find? (·.sid = sid) with
  | none =>
    obtain ⟨y, hy, gr⟩ := Z.ext.member hx
    have := Z.front_same_unlocked G hp L (fun b hb => by simpa using List.find?_eq_none.1 hf b hb) hy (V := x.view) (by simp [hV])
      (head_of_prefix gr.2.2.2.1 (by simp [hV])) hun
    simp [polys, this, signed]
  | some b =>
    obtain ⟨hb, rfl⟩ := found hf
    dsimp only
    refine centre_sum F G' (b.lockers \ F) (fun a => weight G' a * (((polys Γ H E ω₂ b.sid x.view).getD v 0 -
      (polys Γ H E ω₁ b.sid x.view).getD v 0).eval (point a))) _ trivial hj hjF (fun a ha => (mem_sdiff.1 ha).2) ?_
      (fun a ha => by rw [root a ha, mul_zero]) fun hjL => ?_
    · have h1 := (Z.batch G hp hb).2.2.2.2.2.1
      obtain ⟨D', h', W', e, -, -, ht⟩ := B.tested _ _ _ hx (by simp [hV])
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D = D' ∧ h = h') ∧ W = W' := by simpa [hV] using e
      by_contra hne
      have hdis : Disjoint G' (b.lockers \ F) := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
      have hsub : G' ∪ (b.lockers \ F) ⊆ ({i | (b.sid.2 i).isSome} : Finset (Party p)) := fun a ha => by
        rcases mem_union.1 ha with ha | ha
        · have := ht a; rw [if_pos (hG ha)] at this; simpa using this.1
        · obtain ⟨y, hy, -⟩ := Z.locker G hp hb (mem_sdiff.1 ha).1
          obtain ⟨n, hn, -⟩ := member_spec hy
          simp [hn]
      have h2 := (card_le_card hsub).trans (B.listed hx)
      rw [card_union_of_disjoint hdis] at h2
      have h3 := h1.trans (Nat.add_le_add_right ((card_le_card (filter_subset _ _)).trans hp.card) _)
      omega
    · rw [sum_weight_eval hp.ok.1 G' ((natDegree_sub_le _ _).trans_lt (by
        have := B.low G hp hL hx hk ω₁ v; have := B.low G hp hL hx hk ω₂ v; omega)), eval_sub, getD_eval, getD_eval,
        same_sums G hp Z L hb hx (mem_sdiff.1 hjL).1 hk hun, sub_self]
end Gyre.Adaptive
