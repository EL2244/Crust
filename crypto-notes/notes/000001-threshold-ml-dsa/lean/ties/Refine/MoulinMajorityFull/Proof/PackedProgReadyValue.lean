import Refine.MoulinMajorityFull.Proof.PackedCheckReady
import Refine.MoulinMajorityFull.Proof.PackedProgReadyKind
open MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {γ : ℕ → Broadcast G} {V : Dealt}

structure ValueAt (W : View) (t : MoulinMajority.Task G) (V : Dealt) (γ : ℕ → Broadcast G) (s i e j0 : ℕ) (full : Bool) : Prop where
  range : 3 ≤ e ∧ e ≤ 11 ∧ i < W.values s ∧ j0 + W.values s ≤ openedIn t e
  claim : (W.prods s i, W.v s i) = evalP V ((showsAt t (γ 3) e)[j0 + i]?.getD noClaim)
  kind : W.kind s = kdOf (kindOf t e (j0 + i))
  square : e = 3 → j0 = 0 ∧ W.values s = roots t
  outs : ∀ i', (full = true ∨ (kindOf t e (j0 + i) ≠ .Nx ∧ kindOf t e (j0 + i) ≠ .Tie)) →
    W.out s i' = (outsOf t V γ (kindOf t e (j0 + i)) e j0 (W.values s)).getD i' 0

theorem read_sub' (x y : Affine) : MoulinMajority.read V (x - y) = MoulinMajority.read V x - MoulinMajority.read V y := rfl
theorem read_add' (x y : Affine) : MoulinMajority.read V (x + y) = MoulinMajority.read V x + MoulinMajority.read V y := rfl
theorem read_zero' : MoulinMajority.read V (0 : Affine) = 0 := rfl

variable {W : View} {s i e j0 : ℕ} {full : Bool}

theorem ValueAt.kinds (h : ValueAt W t V γ s i e j0 full) (k : ℕ) :
    (W.cl k s i).map (·.kind) = if e = 3 then [.square, .square] else [kdOf (kindOf t e (j0 + i))] := by
  unfold View.cl
  rw [h.kind]
  by_cases e3 : e = 3
  · simp [e3, kindOf, kdOf]
  · simp only [e3, if_false]
    unfold kindOf
    simp only [e3, if_false]
    split_ifs <;> simp [kdOf]

theorem shown_three : openedIn t 3 = roots t := by simp [openedIn, Packed.ahead, zeroed]

theorem prods_one {W : View} {s i : ℕ} {x y : Moulin.Fp} (h : W.prods s i = [(x, y)]) :
    W.pairs s = 1 ∧ W.pair s 0 0 i = x ∧ W.pair s 0 1 i = y := by
  have hl := congrArg List.length h
  simp only [View.prods, List.length_map, List.length_range, List.length_singleton] at hl
  have h0 := congrArg (fun l => l[0]?) h
  simp [View.prods, hl] at h0
  exact ⟨hl, h0⟩

theorem ValueAt.base (ht : Ok t) (h : ValueAt W t V γ s i e j0 full) (k : ℕ) :
    (W.cl k s i).map Cl.base = (checkAt t γ e (j0 + i)).map (clBase V) := by
  obtain ⟨⟨h3, h11, hi, hj⟩, hc, hk, hsq, ho⟩ := h
  have hjs : j0 + i < openedIn t e := by omega
  unfold View.cl
  rw [hk]
  by_cases e3 : e = 3
  · subst e3
    obtain ⟨rfl, hv⟩ := hsq rfl
    rw [Nat.zero_add] at hc hjs ho ⊢
    rw [shown_three] at hjs
    rw [shows_three γ hjs] at hc
    simp only [evalP, List.map_cons, List.map_nil, Prod.mk.injEq] at hc
    obtain ⟨hp, hv'⟩ := hc
    obtain ⟨-, hpair, -⟩ := prods_one hp
    have hne : kindOf t 3 i = .Square := by simp [kindOf]
    have hβ := ho i (Or.inr (by simp [hne]))
    have hδ := ho (W.values s + i) (Or.inr (by simp [hne]))
    rw [hne] at hβ hδ
    simp only [outsOf, hv, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i < 2 * roots t by omega),
      List.getElem?_range (show roots t + i < 2 * roots t by omega), Option.map_some, Option.getD_some] at hβ hδ
    simp only [hne, kdOf, checkAt, if_true, List.map_cons, List.map_nil, Cl.base, clBase, hpair, hβ, hδ, hv', hv,
      read_sub', read_add']
    rfl
  · have hcl : ∀ x : SlotRelation, clBase V x = evalP V x := fun _ => rfl
    by_cases e5 : e = 5 ∧ j0 + i < polysPerVector t
    · have hne : kindOf t e (j0 + i) = .Mixed := by simp [kindOf, e5]
      rw [check_lead γ (.inl e5.1) e5.2]
      simp only [hne, kdOf, List.map_cons, List.map_nil, Cl.base, hcl, ← hc]
    by_cases e6 : e = 6 ∧ j0 + i < polysPerVector t
    · have hne : kindOf t e (j0 + i) = .Nx := by
        simp only [kindOf, e3, if_false]; rw [if_neg e5, if_pos e6]
      rw [check_lead γ (.inr e6.1) e6.2]
      simp only [hne, kdOf, List.map_cons, List.map_nil, Cl.base, hcl, ← hc]
    by_cases e11 : e = 11
    · subst e11
      rw [check_eleven γ ht hjs]
      have hne : kindOf t 11 (j0 + i) = .Tie ∨ kindOf t 11 (j0 + i) = .Good := by
        simp only [kindOf, if_neg (show (11 : ℕ) ≠ 3 by omega), if_neg e5, if_neg e6, if_true]; split_ifs <;> simp
      rcases hne with hne | hne <;>
        simp only [hne, kdOf, List.map_cons, List.map_nil, Cl.base, clBase, evalP] at hc ⊢ <;>
        rw [← hc]
    · have hne : kindOf t e (j0 + i) = .Masked := by
        simp only [kindOf, e3, if_false]; rw [if_neg e5, if_neg e6, if_neg e11]
      have ha : Packed.ahead t e ≤ j0 + i := by simp only [Packed.ahead]; split_ifs with h <;> omega
      rw [check_tail γ ht (by omega) (by omega) ha hjs]
      have hout := ho i (Or.inr (by simp [hne]))
      rw [hne] at hout
      simp only [outsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some] at hout
      simp only [hne, kdOf, List.map_cons, List.map_nil, Cl.base, clBase, read_sub', hout]
      simp only [evalP, Prod.mk.injEq] at hc
      rw [hc.1, hc.2]
      congr 3
      simp only [given, givenAt]
      show V false _ = V false _
      congr 1
      split_ifs with h6 <;> omega

theorem lead_z {e j : ℕ} (he : e = 5 ∨ e = 6) (hj : j < polysPerVector t) :
    ((showsAt t (γ 3) e)[j]?.getD noClaim).z = if e = 6 then nonceSlot t (γ 3) j else 0 := by
  have ha : j < Packed.ahead t e := by simp only [Packed.ahead, if_pos he]; exact hj
  simp only [showsAt, if_neg (show e ≠ 3 by omega), if_pos (show e < 11 by omega), less_lead _ _ _ ha, leading,
    List.getElem?_map, List.getElem?_range ha, Option.map_some, Option.getD_some]
  rcases he with rfl | rfl <;> simp

theorem ValueAt.low (ht : Ok t) (h : ValueAt W t V γ s i e j0 true) (hk : 0 < t.slots) :
    (W.cl t.slots s i).map (Cl.low t.slots) = (checkAt t γ e (j0 + i)).map (clOf t.slots V) := by
  have hb := h.base ht t.slots
  obtain ⟨⟨h3, h11, hi, hj⟩, hc, hkd, hsq, ho⟩ := h
  have hjs : j0 + i < openedIn t e := by omega
  have hlow : ∀ y : Cl, Cl.low t.slots y = ((Cl.base y).1, (Cl.base y).2, fun s => if s < t.slots then y.z s else 0) := fun _ => rfl
  have hclo : ∀ y : SlotRelation, clOf t.slots V y = ((clBase V y).1, (clBase V y).2, fun s => if s < t.slots then MoulinMajority.read V (y.z s) else 0) :=
    fun _ => rfl
  have hz : ∀ sl, sl < t.slots → t.slots * i + sl < t.slots * W.values s ∧ (t.slots * i + sl) / t.slots = i ∧ (t.slots * i + sl) % t.slots = sl := by
    intro sl hsl
    refine ⟨by nlinarith, by rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hsl, zero_add],
      by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsl]⟩
  unfold View.cl at hb ⊢
  rw [hkd] at hb ⊢
  by_cases e3 : e = 3
  · subst e3
    have hne : kindOf t 3 (j0 + i) = .Square := by simp [kindOf]
    simp only [hne, kdOf, checkAt, if_true, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb ⊢
    simp only [hlow, hclo, hb.1, hb.2]
    exact ⟨by congr 2, by congr 2⟩
  have hout : ∀ sl, sl < t.slots → W.out s (t.slots * i + sl) =
      (outsOf t V γ (kindOf t e (j0 + i)) e j0 (W.values s)).getD (t.slots * i + sl) 0 := fun sl _ => ho _ (.inl rfl)
  by_cases e5 : e = 5 ∧ j0 + i < polysPerVector t
  · have hne : kindOf t e (j0 + i) = .Mixed := by simp [kindOf, e5]
    rw [check_lead γ (.inl e5.1) e5.2] at hb ⊢
    simp only [hne, kdOf, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb ⊢
    simp only [hlow, hclo, hb, lead_z (γ := γ) (.inl e5.1) e5.2, if_neg (show e ≠ 6 by omega)]
    congr 2
    funext sl
    simp [View.zOf, hkd, hne, kdOf, Kd.side, read_zero']
  by_cases e6 : e = 6 ∧ j0 + i < polysPerVector t
  · have hne : kindOf t e (j0 + i) = .Nx := by
      simp only [kindOf, e3, if_false]; rw [if_neg e5, if_pos e6]
    rw [check_lead γ (.inr e6.1) e6.2] at hb ⊢
    simp only [hne, kdOf, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb ⊢
    simp only [hlow, hclo, hb, lead_z (γ := γ) (.inr e6.1) e6.2, if_pos e6.1]
    congr 2
    funext sl
    split_ifs with hsl
    · obtain ⟨hlt, hd, hm⟩ := hz sl hsl
      simp only [View.zOf, hkd, hne, kdOf, Kd.side, if_pos (show 0 < 1 by omega), hout sl hsl, outsOf,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some, hd, hm]
    · rfl
  by_cases e11 : e = 11
  · subst e11
    rw [check_eleven γ ht hjs] at hb ⊢
    have hne : kindOf t 11 (j0 + i) = .Tie ∨ kindOf t 11 (j0 + i) = .Good := by
      simp only [kindOf, if_neg (show (11 : ℕ) ≠ 3 by omega), if_neg e5, if_neg e6, if_true]; split_ifs <;> simp
    rcases hne with hne | hne <;>
    · simp only [hne, kdOf, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb ⊢
      simp only [hlow, hclo, hb]
      congr 2
      funext sl
      split_ifs with hsl
      · obtain ⟨hlt, hd, hm⟩ := hz sl hsl
        simp only [View.zOf, hkd, hne, kdOf, Kd.side, if_pos (show 0 < 2 by omega), hout sl hsl, outsOf,
          List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some, hd, hm]
      · rfl
  · have hne : kindOf t e (j0 + i) = .Masked := by
      simp only [kindOf, e3, if_false]; rw [if_neg e5, if_neg e6, if_neg e11]
    have ha : Packed.ahead t e ≤ j0 + i := by simp only [Packed.ahead]; split_ifs with h <;> omega
    rw [check_tail γ ht (by omega) (by omega) ha hjs] at hb ⊢
    simp only [hne, kdOf, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb ⊢
    simp only [hlow, hclo, hb]
    congr 2

theorem ValueAt.mixed (h : ValueAt W t V γ s i e j0 full) (k : ℕ) :
    ∀ y ∈ W.cl k s i, y.kind = .mixed → e = 5 ∧ j0 + i < polysPerVector t ∧ y.out = MoulinMajority.read V (Packed.mixed t (j0 + i)) := by
  obtain ⟨⟨h3, h11, hi, hj⟩, hc, hkd, hsq, ho⟩ := h
  intro y hy hym
  unfold View.cl at hy
  rw [hkd] at hy
  have hK : kindOf t e (j0 + i) = .Mixed ∧ y.out = W.out s i := by
    cases hK : kindOf t e (j0 + i) <;> simp only [hK, kdOf, List.mem_cons, List.not_mem_nil, or_false] at hy <;>
      first
      | (subst hy; exact ⟨rfl, rfl⟩)
      | (rcases hy with rfl | rfl <;> simp at hym)
  have hem : e = 5 ∧ j0 + i < polysPerVector t := by
    have h0 := hK.1
    unfold kindOf at h0
    split_ifs at h0 with a b
    exact b
  refine ⟨hem.1, hem.2, ?_⟩
  rw [hK.2, ho i (.inr (by simp [hK.1])), hK.1]
  simp [outsOf, hi]
end Refine.MoulinMajorityFull.Packed
