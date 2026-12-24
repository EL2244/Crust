import RangeKeys.Statement.Claims
/-! # Quorums meet in an honest party, and the layout of lots -/
noncomputable section
namespace RangeKeys
open Common ShortLived Classical Finset Function
variable {G : Setting} {E : Fin G.f ↪ Party G} {w : ℕ}

theorem Setting.Fit.card_le (h : G.Fit E w) : #G.C ≤ G.f := by
  have : G.C ⊆ univ.map E := fun j hj => by
    obtain ⟨k, rfl⟩ := h.corrupt j hj; exact mem_map_of_mem _ (mem_univ k)
  simpa using card_le_card this
theorem Setting.Fit.three (h : G.Fit E w) : 3 * G.f < G.N := by
  have := h.size.1; unfold Setting.f; omega
theorem Setting.Fit.honest (h : G.Fit E w) {p : Party G → Prop} (hp : Quorum p) :
    G.N - 2 * G.f ≤ #{j | j ∉ G.C ∧ p j} := by
  have := h.card_le; unfold Quorum at hp; omega
/-- Two quorums share an honest party. -/
theorem Setting.Fit.meet (h : G.Fit E w) {p p' : Party G → Prop} (hp : Quorum p) (hp' : Quorum p') :
    ∃ j, j ∉ G.C ∧ p j ∧ p' j := by
  by_contra hn
  have key : ∀ A B : Finset (Party G), Disjoint A B → A ∪ B ⊆ G.Cᶜ → G.N - G.f ≤ #A + #G.C → G.N - G.f ≤ #B + #G.C → False := by
    intro A B hd hs h2 h3
    have h1 := card_le_card hs
    rw [card_union_of_disjoint hd, card_compl, Fintype.card_fin] at h1
    have := h.card_le; have := h.three; omega
  refine key _ _ ?_ ?_ hp hp'
  · rw [disjoint_left]; intro j h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hn ⟨j, h1.1, h1.2, h2.2⟩
  · intro j hj
    simp only [mem_union, mem_filter, mem_univ, true_and] at hj
    rw [mem_compl]; rcases hj with hj | hj <;> exact hj.1
theorem Quorum.mono {p p' : Party G → Prop} (hp : Quorum p) (h : ∀ j, j ∉ G.C → p j → p' j) : Quorum p' := by
  refine hp.trans (Nat.add_le_add_right (card_le_card fun j hj => ?_) _)
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, h j hj.1 hj.2⟩

theorem agree : Agree := by
  intro G E w h s κ l l'
  refine ⟨fun d d' h1 h2 => ?_, fun π π' h1 h2 => ?_, fun π π' v r r' h1 => ⟨h.honest h1.2.2, fun h2 => ?_⟩⟩
  · obtain ⟨j, -, a, b⟩ := h.meet h1.2 h2.2; exact Option.some.inj (a.symm.trans b)
  · obtain ⟨j, -, a, b⟩ := h.meet h1.2 h2.2; exact Option.some.inj (a.symm.trans b)
  · obtain ⟨j, -, ⟨a, x, hx, a1, a2⟩, b, y, hy, b1, b2⟩ := h.meet h1.2.2 h2.2.2
    have : x = y := Option.some.inj ((Option.mem_def.1 hx).symm.trans (Option.mem_def.1 hy))
    subst this
    exact ⟨Option.some.inj (a.symm.trans b), a1.symm.trans b1, a2.symm.trans b2⟩

/-! ## The layout -/
theorem Plan.Ok.wide {π : Plan G} (h : π.Ok) : G.D ≤ π.r + 1 := by
  choose g hg using h.2
  have : Injective g := fun i j e => π.K.injective (by rw [← hg i, ← hg j, e])
  simpa using Fintype.card_le_of_injective g this
theorem Plan.row_lt {π : Plan G} {v : ℕ} (hv : v < π.size) (i : Fin G.D) : (v * G.D + i) / (π.r + 1) < G.ny := by
  have h1 : v < (π.r + 1) * G.ny / G.D := lt_of_lt_of_le hv (min_le_right _ _)
  have h2 : (v + 1) * G.D ≤ (π.r + 1) * G.ny := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).1 h1
  have := i.isLt
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _), mul_comm G.ny]
  nlinarith
/-- The dealers at the places of the key or of a nonce are distinct. -/
theorem Plan.dealer_inj {π : Plan G} (h : π.Ok) (w : Option ℕ) : Injective fun i => (π.place w i).1 := by
  intro i j e
  cases w with
  | none => exact π.K.injective e
  | some v =>
    have e1 : (v * G.D + i) % (π.r + 1) = (v * G.D + j) % (π.r + 1) := congrArg Fin.val (π.P.injective e)
    have := h.wide; have hi := i.isLt; have hj := j.isLt
    have e2 : (i : ℕ) % (π.r + 1) = j % (π.r + 1) := Nat.ModEq.add_left_cancel' _ e1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
    exact Fin.ext e2
theorem Setting.Fit.some_honest (hG : G.Fit E w) {g : Fin G.D → Party G} (hg : Injective g) : ∃ i, g i ∉ G.C := by
  by_contra hn
  push Not at hn
  have : univ.map ⟨g, hg⟩ ⊆ G.C := fun j hj => by obtain ⟨i, -, rfl⟩ := mem_map.1 hj; exact hn i
  have h1 := card_le_card this
  have := hG.card_le
  simp only [card_map, card_univ, Fintype.card_fin, Setting.D] at h1; omega

theorem layout : Layout := by
  intro G E n hG π h hd w hw
  refine ⟨hG.some_honest (Plan.dealer_inj h w), fun i => ?_⟩
  have kind : ∀ w (i : Fin G.D), ((π.place w i).2.val < G.ks) ↔ w = none := fun w i => by
    cases w with
    | none => simpa [Plan.place] using (hd.2 _).1
    | some v => simpa [Plan.place] using (hd.2 _).2.1 _
  refine ⟨?_, ?_, kind w i, fun w' i' hw' e => ?_⟩
  · cases w with
    | none => obtain ⟨k, hk⟩ := h.2 i; simpa [Plan.place, ← hk] using h.1 k
    | some v => exact h.1 _
  · cases w with
    | none => exact fun hs => hs.2.1 rfl
    | some v => exact fun hs => hs.2.2 _ (Plan.row_lt (hw v rfl) i) rfl
  · cases w with
    | none =>
      have : w' = none := (kind w' i').1 (e ▸ (kind none i).2 rfl)
      subst this; exact ⟨rfl, Plan.dealer_inj h none (congrArg Prod.fst e)⟩
    | some v => cases w' with
      | none => exact absurd ((kind (some v) i).1 (e ▸ (kind none i').2 rfl)) (by simp)
      | some v' =>
        have e1 : π.P (.ofNat _ (v * G.D + i)) = π.P (.ofNat _ (v' * G.D + i')) := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        simp only [Plan.place, ← e1] at e2
        have e3 := (hd.2 _).2.2 (Plan.row_lt (hw v rfl) i) (Plan.row_lt (hw' v' rfl) i') e2
        have e4 : (v * G.D + i) % (π.r + 1) = (v' * G.D + i') % (π.r + 1) := congrArg Fin.val (π.P.injective e1)
        have e5 : v * G.D + i = v' * G.D + i' := by
          rw [← Nat.div_add_mod (v * G.D + i) (π.r + 1), ← Nat.div_add_mod (v' * G.D + i') (π.r + 1), e3, e4]
        have hi := i.isLt; have hi' := i'.isLt
        have e6 : v = v' := by
          have := congrArg (· / G.D) e5
          simp only [mul_comm _ G.D] at this
          rwa [Nat.mul_add_div (Nat.succ_pos _), Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi'] at this
        subst e6
        exact ⟨rfl, Fin.ext (by omega)⟩
end RangeKeys
