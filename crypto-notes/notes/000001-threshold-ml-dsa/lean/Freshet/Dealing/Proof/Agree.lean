import Freshet.Dealing.Statement.Claims
/-! # Quorums meet in an honest party, and the layout of lots with several keys

The proofs follow range keys' (`RangeKeys.Proof.Agree`), on the plan whose keys each have `D` dealers. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function
variable {G : Setting}

theorem Setting.Valid.card_le (h : G.Valid) : #G.C ≤ G.f := h.2.2.1.le
theorem Setting.Valid.three (h : G.Valid) : 3 * G.f < G.N := by
  have := h.1; show 3 * ((G.N - 1) / 3) < G.N; omega
/-- Two quorums share an honest party. -/
theorem Setting.Valid.meet (h : G.Valid) {p p' : Party G → Prop} (hp : Quorum p) (hp' : Quorum p') :
    ∃ j, j ∉ G.C ∧ p j ∧ p' j := by
  by_contra hn
  have key : ∀ A B : Finset (Party G), Disjoint A B → A ∪ B ⊆ G.Cᶜ → G.N - G.f ≤ #A + #G.C →
      G.N - G.f ≤ #B + #G.C → False := by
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

theorem agree : Agree := by
  intro G h s κ l l'
  refine ⟨fun d d' h1 h2 => ?_, fun π π' h1 h2 => ?_⟩
  · obtain ⟨j, -, a, b⟩ := h.meet h1.2 h2.2; exact Option.some.inj (a.symm.trans b)
  · obtain ⟨j, -, a, b⟩ := h.meet h1.2 h2.2; exact Option.some.inj (a.symm.trans b)

/-! ## The layout -/
theorem Deal.Ok.kept_ge {d : Deal G} (h : d.Ok) (i : Party G) (n : ℕ) : G.ks ≤ (d.kept i n).val := (h.2 i).2.2.1 _
theorem Plan.Ok.wide {π : Plan G} (hK : 1 ≤ G.K) (h : π.Ok) : G.D ≤ π.r + 1 := by
  have k : Fin G.K := ⟨0, hK⟩
  choose g hg using h.2 k
  have : Injective g := fun i j e => (π.Kd k).injective (by rw [← hg i, ← hg j, e])
  simpa using Fintype.card_le_of_injective g this
theorem Plan.row_lt {π : Plan G} {v : Fin G.V} (hv : v.val < min G.V ((π.r + 1) * G.ny / G.D)) (i : Fin G.D) :
    (v.val * G.D + i) / (π.r + 1) < G.ny := by
  have h1 : v.val < (π.r + 1) * G.ny / G.D := lt_of_lt_of_le hv (min_le_right _ _)
  have h2 : (v.val + 1) * G.D ≤ (π.r + 1) * G.ny := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).1 h1
  have := i.isLt
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _), mul_comm G.ny]
  nlinarith
/-- The dealers at the places of a key or of a nonce are distinct. -/
theorem Plan.dealer_inj {π : Plan G} (hK : 1 ≤ G.K) (h : π.Ok) (w : Fin G.K ⊕ Fin G.V) :
    Injective fun i => (π.place w i).1 := by
  intro i j e
  cases w with
  | inl k => exact (π.Kd k).injective e
  | inr v =>
    have e1 : (v.val * G.D + i) % (π.r + 1) = (v.val * G.D + j) % (π.r + 1) := by
      simpa [Plan.place, Fin.val_ofNat] using congrArg Fin.val (π.P.injective e)
    have := h.wide hK; have hi := i.isLt; have hj := j.isLt
    have e2 : (i : ℕ) % (π.r + 1) = j % (π.r + 1) := Nat.ModEq.add_left_cancel' _ e1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
    exact Fin.ext e2
theorem Setting.Valid.some_honest (hG : G.Valid) {g : Fin G.D → Party G} (hg : Injective g) : ∃ i, g i ∉ G.C := by
  by_contra hn
  push Not at hn
  have : univ.map ⟨g, hg⟩ ⊆ G.C := fun j hj => by obtain ⟨i, -, rfl⟩ := mem_map.1 hj; exact hn i
  have h1 := card_le_card this
  have := hG.card_le
  simp only [card_map, card_univ, Fintype.card_fin, RangeKeys.Setting.D] at h1; omega

theorem layout : Layout := by
  intro G hG π h hd w hw
  have hK : 1 ≤ G.K := hG.2.2.2.1
  refine ⟨hG.some_honest (Plan.dealer_inj hK h w), fun i => ?_⟩
  have kind : ∀ w (i : Fin G.D), ((π.place w i).2.val < G.ks) ↔ w.isLeft := fun w i => by
    cases w with
    | inl k => simpa [Plan.place] using (hd.2 _).1 k
    | inr v => simpa [Plan.place] using hd.kept_ge _ _
  refine ⟨?_, ?_, kind w i, fun w' i' hw' e => ?_⟩
  · cases w with
    | inl k => obtain ⟨m, hm⟩ := h.2 k i; simpa [Plan.place, ← hm] using h.1 m
    | inr v => exact h.1 _
  · cases w with
    | inl k => exact fun hs => hs.2.1 k rfl
    | inr v => exact fun hs => hs.2.2 _ (Plan.row_lt hw i) rfl
  · cases w with
    | inl k => cases w' with
      | inl k' =>
        have e1 : π.Kd k i = π.Kd k' i' := congrArg Prod.fst e
        have e2 : π.deal.key (π.Kd k i) k = π.deal.key (π.Kd k i) k' := by
          have := congrArg Prod.snd e; simp only [Plan.place] at this; rw [this, e1]
        have hk : k = k' := (hd.2 _).2.1 e2
        subst hk
        exact ⟨rfl, (π.Kd k).injective e1⟩
      | inr v' => exact absurd ((kind (.inr v') i').1 (e ▸ (kind (.inl k) i).2 rfl)) (by simp)
    | inr v => cases w' with
      | inl k' => exact absurd ((kind (.inr v) i).1 (e ▸ (kind (.inl k') i').2 rfl)) (by simp)
      | inr v' =>
        have e1 : π.P (.ofNat _ (v.val * G.D + i)) = π.P (.ofNat _ (v'.val * G.D + i')) := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        simp only [Plan.place, ← e1] at e2
        have e3 := (hd.2 _).2.2.2 (Plan.row_lt hw i) (Plan.row_lt hw' i') e2
        have e4 : (v.val * G.D + i) % (π.r + 1) = (v'.val * G.D + i') % (π.r + 1) := by
          simpa [Fin.val_ofNat] using congrArg Fin.val (π.P.injective e1)
        have e5 : v.val * G.D + i = v'.val * G.D + i' := by
          rw [← Nat.div_add_mod (v.val * G.D + i) (π.r + 1), ← Nat.div_add_mod (v'.val * G.D + i') (π.r + 1), e3, e4]
        have hi := i.isLt; have hi' := i'.isLt
        have e6 : v.val = v'.val := by
          have := congrArg (· / G.D) e5
          simp only [mul_comm _ G.D] at this
          rwa [Nat.mul_add_div (Nat.succ_pos _), Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hi,
            Nat.div_eq_of_lt hi'] at this
        have e7 : v = v' := Fin.ext e6
        subst e7
        exact ⟨rfl, Fin.ext (by omega)⟩
end Freshet.Dealing
