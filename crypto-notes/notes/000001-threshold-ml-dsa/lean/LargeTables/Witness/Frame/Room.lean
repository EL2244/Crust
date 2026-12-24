import LargeTables.Witness.Plan

/-! # Room in streams and lists, the numbers of names, and the lengths of rows -/
noncomputable section
namespace LargeTables.Witness
open Common Finset Function Classical SeedEngine LargeTables.Setting Fintype
variable {G : Setting}

/-- The positions of one draft. -/
abbrev Spot (G : Setting) := ((ρ : G.Rg) × G.Held ρ) ⊕ ((ρ : G.Rg) × G.Veil ρ) ⊕ (ρ : G.Rg) × G.Lift ρ
theorem exists_read {W I : Type} [AddCommGroup W] [Fintype I] (proj : (ρ : G.Rg) → W →+ G.P ρ) (inj : (ρ : G.Rg) → G.P ρ →+ W)
    (h : ∀ ρ y, proj ρ (inj ρ y) = y) {n : ℕ} (hn : card I * card (Spot G) ≤ n) :
    ∃ (read : (Fin n → W) →+ I → G.Drafts) (pack : (I → G.Drafts) →+ Fin n → W), LeftInverse read pack := by
  obtain ⟨e⟩ : Nonempty (I × Spot G ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa only [card_prod, Fintype.card_fin] using hn)
  let val (y : I → G.Drafts) : I × Spot G → W := fun
    | (i, .inl z) => inj z.1 ((y i).1 z.1 z.2) | (i, .inr (.inl z)) => inj z.1 ((y i).2.1 z.1 z.2) | (i, .inr (.inr z)) => inj G.bit ((y i).2.2 z.1 z.2)
  have add (y y' : I → G.Drafts) : val (y + y') = val y + val y' := by
    funext ⟨i, z⟩; rcases z with z | z | z <;> exact map_add _ _ _
  refine ⟨.mk' (fun a i => (fun ρ x => proj ρ (a (e (i, .inl ⟨ρ, x⟩))), fun ρ x => proj ρ (a (e (i, .inr (.inl ⟨ρ, x⟩)))),
    fun ρ x => proj G.bit (a (e (i, .inr (.inr ⟨ρ, x⟩)))))) fun a b => ?_, .mk' (fun y => extend e (val y) 0) fun y y' => ?_, fun y => ?_⟩
  · funext i; ext <;> exact map_add _ _ _
  · rw [add, ← Function.extend_add, add_zero]
  · funext i; ext <;> simp only [AddMonoidHom.mk'_apply, e.injective.extend_apply, val, h]
theorem exists_reads {W : Type} [AddCommGroup W] (proj : (ρ : G.Rg) → W →+ G.P ρ) (inj : (ρ : G.Rg) → G.P ρ →+ W)
    (h : ∀ ρ y, proj ρ (inj ρ y) = y) {n : ℕ} (hn : 256 * Nat.card G.H * Nat.card G.H * Nat.card (Spot G) ≤ n) :
    ∃ (read : (Fin n → W) →+ Fin 256 → G.H → G.H → G.Drafts) (pack : (Fin 256 → G.H → G.H → G.Drafts) →+ Fin n → W), LeftInverse read pack := by
  obtain ⟨r, k, e⟩ := exists_read (I := Fin 256 × G.H × G.H) proj inj h (n := n) (by simpa only [card_prod, Fintype.card_fin, mul_assoc, Nat.card_eq_fintype_card] using hn)
  refine ⟨.mk' (fun a t j l => r a (t, j, l)) fun a b => by funext t j l; simp, .mk' (fun y => k fun z => y z.1 z.2.1 z.2.2) fun a b => map_add k _ _, fun y => ?_⟩
  funext t j l
  simp only [AddMonoidHom.mk'_apply, e _]

theorem card_held (ρ : G.Rg) : card (G.Held ρ) =
    card (G.Wire ρ) + 3 * card (G.Lift ρ) + 3 * (G.kind ρ).ℓ + (14 * G.top + 2) * (G.kind ρ).d := by
  rw [card_congr (proxy_equiv% G.Held ρ).symm]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
  ring
theorem card_veil (ρ : G.Rg) : card (G.Veil ρ) = card (G.Cover ρ) + card (G.Lift ρ) + (G.kind ρ).ℓ := by
  rw [card_congr (proxy_equiv% G.Veil ρ).symm]
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring
theorem card_row (ρ : G.Rg) : card (G.Row ρ) ≤ card (G.Value ρ) + card (G.Held ρ) * (card G.σ * (G.kind ρ).w) +
    (2 * card (G.Lift ρ) + card ((ρ : G.Rg) × G.Lift ρ)) * card (G.Pos ρ) + card (G.Further ρ) := by
  let f : G.Row ρ → G.Value ρ ⊕ G.Held ρ × G.σ × Fin (G.kind ρ).w ⊕ (G.Lift ρ ⊕ G.Lift ρ ⊕ (ρ : G.Rg) × G.Lift ρ) × G.Pos ρ ⊕ G.Further ρ
    | .value v => .inl v | .guard x i => .inr (.inl (x, i)) | .square l a => .inr (.inr (.inl (.inl l, a)))
    | .inverse l a => .inr (.inr (.inl (.inr (.inl l), a))) | .bits ρ' l _ a => .inr (.inr (.inl (.inr (.inr ⟨ρ', l⟩), a))) | .further e => .inr (.inr (.inr e))
  have inj : Injective f := by
    rintro (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) e <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at e
    · rw [e]
    · rw [e.1, e.2]
    · rw [e.1, e.2]
    · rw [e.1, e.2]
    · obtain ⟨e, rfl⟩ := e; cases e; rfl
    · rw [e]
  refine (card_le_of_injective f inj).trans_eq ?_
  simp only [Fintype.card_sum, card_prod, Fintype.card_fin]
  ring
theorem card_names (rings : Nat.card G.Rg ≤ 4) (top : G.top ≤ 64) (σ : Nat.card G.σ ≤ 32)
    (h : ∀ ρ, Nat.card (G.Wire ρ) ≤ 2 ^ 31 ∧ Nat.card (G.Cover ρ) ≤ 2 ^ 31 ∧ Nat.card (G.Value ρ) ≤ 2 ^ 38 ∧ Nat.card (G.Lift ρ) ≤ 2 ^ 21)
    (more : ∀ ρ, Nat.card (G.Further ρ) ≤ 2 ^ 38)
    (r : ∀ ρ, (G.kind ρ).w ≤ 8 ∧ Nat.card (G.kind ρ).Lane ≤ 4 ∧ (G.kind ρ).d ≤ 32 ∧ (G.kind ρ).ℓ ≤ 256) :
    (∀ ρ, card (G.Held ρ) ≤ 2 ^ 32 ∧ card (G.Row ρ) ≤ 2 ^ 41) ∧ Nat.card (Spot G) ≤ 2 ^ 36 := by
  simp only [Nat.card_eq_fintype_card] at *
  have all {X : G.Rg → Type} [∀ ρ, Fintype (X ρ)] {n : ℕ} (h : ∀ ρ, card (X ρ) ≤ n) : card ((ρ : G.Rg) × X ρ) ≤ 4 * n := by
    rw [Fintype.card_sigma]
    exact (sum_le_card_nsmul _ _ n fun ρ _ => h ρ).trans (Nat.mul_le_mul_right n rings)
  have held (ρ) : card (G.Held ρ) ≤ 2 ^ 32 := by rw [card_held]; grw [(h ρ).1, (h ρ).2.2.2, (r ρ).2.2.1, (r ρ).2.2.2, top]; norm_num
  have veil (ρ) : card (G.Veil ρ) ≤ 2 ^ 32 := by rw [card_veil]; grw [(h ρ).2.1, (h ρ).2.2.2, (r ρ).2.2.2]; norm_num
  have lifts := all fun ρ => (h ρ).2.2.2
  refine ⟨fun ρ => ⟨held ρ, (card_row ρ).trans ?_⟩, ?_⟩
  · rw [Fintype.card_prod]; grw [(h ρ).2.2.1, held, σ, (r ρ).1, (h ρ).2.2.2, lifts, (r ρ).2.1, more]; norm_num
  · have a := all held; have b := all veil
    rw [Fintype.card_sum, Fintype.card_sum]; omega

theorem row_length {P : G.Program} {K : ℕ} (h2 : 2 ≤ K) (hσ : card G.σ ≤ K) (hv : ∀ ρ v u, P.value ρ v = some u → (P.reads u.how).length < K)
    (hl : ∀ ρ l u, P.lift ρ l = some u → ∀ φ ∈ u.form, φ.length < K) (hf : ∀ ρ e, (P.further ρ e).length ≤ K) (ρ : G.Rg) (y : G.Pts) (z : G.Row ρ) : (P.row y z).length ≤ K := by
  cases z with
  | value v =>
    rcases e : P.value ρ v with _ | u
    · simp [Program.row, e]
    · simpa [Program.row, e] using hv ρ v u e
  | further e => simpa [Program.row] using hf ρ e
  | guard x i =>
    simp only [Program.row]; split_ifs
    · simp
    · simpa using (card_le_univ _).trans hσ
  | square l a => simp only [Program.row]; split_ifs <;> simp; omega
  | inverse l a => simp only [Program.row]; split_ifs <;> simp; omega
  | bits ρ' l h a =>
    cases h
    show (P.bitsRow y l a).length ≤ K
    rcases e : P.lift ρ' l with _ | u
    · simp [Program.bitsRow, e]
    · rcases e' : u.form with _ | φ
      · simp [Program.bitsRow, e, e']; omega
      · simpa [Program.bitsRow, e, e'] using hl ρ' l u e φ e'

end LargeTables.Witness
