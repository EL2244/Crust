import LargeTables.Witness.Frame.Rules

/-! # The numbers of names and the lengths of forms, from caps on circuits and sizes -/
noncomputable section
namespace LargeTables.Witness
open Common Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame Fintype
open MoulinCores.Run (Quad)
variable {p : Profile} {F : Frame p}

/-- Caps on the circuits and the sizes of a frame. -/
structure Capped (F : Frame p) : Prop where
  drawn : F.wide.drawn ≤ 2 ^ 10 ∧ F.narrow.drawn ≤ 2 ^ 10 ∧ F.kit.drawn ≤ 2 ^ 10 ∧ F.key.drawn ≤ 2 ^ 10
  gates : card F.wide.gates.Gate ≤ 2 ^ 12 ∧ card F.narrow.gates.Gate ≤ 2 ^ 12 ∧ card F.kit.toss.Gate ≤ 2 ^ 12 ∧ card F.kit.cells.Gate ≤ 2 ^ 12 ∧
    card F.key.gates.Gate ≤ 2 ^ 12 ∧ card F.compare.gates.Gate ≤ 2 ^ 12
  forms : (∀ g, (F.wide.gates.form g).prods.length ≤ 128) ∧ (∀ g, (F.narrow.gates.form g).prods.length ≤ 128) ∧ (∀ g, (F.kit.toss.form g).prods.length ≤ 128) ∧
    (∀ g, (F.kit.cells.form g).prods.length ≤ 128) ∧ (∀ g, (F.key.gates.form g).prods.length ≤ 128) ∧ ∀ g, (F.compare.gates.form g).prods.length ≤ 128
  outs : (∀ b, (F.wide.out b).prods.length ≤ 128) ∧ (∀ b, (F.narrow.out b).prods.length ≤ 128) ∧ (∀ b, (F.kit.low b).prods.length ≤ 128) ∧
    (∀ b, (F.kit.verdict b).prods.length ≤ 128) ∧ ∀ b, (F.key.out b).prods.length ≤ 128
  sizes : F.most ≤ 2 ^ 10 ∧ F.sets ≤ 128 ∧ F.us ≤ 2 ^ 16 ∧ F.rhos ≤ 2 ^ 10 ∧ F.keys ≤ 512 ∧ F.κz ≤ 32 ∧ card F.σ ≤ 32 ∧ p.T ≤ 128 ∧ F.top ≤ 64
  rings : ∀ ρ, (F.kind ρ).w ≤ 8 ∧ card (F.kind ρ).Lane ≤ 4 ∧ (F.kind ρ).d ≤ 32 ∧ (F.kind ρ).ℓ ≤ 256

theorem quad_length {V : Type} (g : V → F.setting.Line .bit) (φ : Quad Unit V) : (quad g φ).length = φ.prods.length + 1 := by simp [quad]
theorem star_length {ρ} (x s : Entry → F.setting.Line ρ) (k a c) : (Frame.star x s k a c).length = 2816 := by simp [Frame.star]
theorem Capped.short (h : Capped F) (o s) (e : F.sketch o = some s) : Short s (2 ^ 12) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.forms
  obtain ⟨o1, o2, o3, o4, o5⟩ := h.outs
  have q {V : Type} (g : V → F.setting.Line .bit) {φ : Quad Unit V} (l : φ.prods.length ≤ 128) : (quad g φ).length < 2 ^ 12 := by rw [quad_length]; omega
  have kz := h.sizes.2.2.2.2.2.1
  cases o with
  | attempts kid n =>
    obtain ⟨-, rfl⟩ := Rules.made_ite e
    refine ⟨fun ρ x sh m o e => ?_, fun ρ l u e φ hφ => ?_⟩
    · cases ρ <;> cases x <;> (try cases e)
      case short.x i a => rcases a with a | a <;> obtain ⟨-, ⟨⟩⟩ := Rules.made_ite e <;> simp
      case short.key.refl => trivial
      case short.u.refl => intro a l hl; obtain ⟨_, -, -, e⟩ := Rules.named_eq hl; rw [e, star_length]; norm_num
      all_goals obtain ⟨-, ⟨⟩⟩ := Rules.made_ite e; first | trivial | exact q _ (f1 _) | exact q _ (f2 _)
    · cases ρ <;> (try exact l.elim) <;> cases l <;> (try cases e) <;> obtain ⟨-, ⟨⟩⟩ := Rules.made_ite e <;> cases hφ
      exacts [q _ (o1 _), q _ (o2 _)]
  | kits kid n =>
    obtain ⟨-, rfl⟩ := Rules.made_ite e
    refine ⟨fun ρ x sh m o e => ?_, fun ρ l u e φ hφ => ?_⟩
    · cases ρ <;> cases x <;> (try cases e)
      case long.rho.refl => intro a l hl; obtain ⟨_, -, -, rfl⟩ := Rules.named_eq hl; simp
      case bit.verdict => obtain ⟨-, ⟨⟩⟩ := Rules.made_ite e; intro a l hl; rw [(Rules.once_eq hl).1, List.length_map]; exact q _ (o4 _)
      all_goals obtain ⟨-, ⟨⟩⟩ := Rules.made_ite e; first | trivial | exact q _ (f3 _) | exact q _ (f4 _)
    · cases ρ <;> (try exact l.elim) <;> cases l <;> (try cases e) <;> obtain ⟨-, ⟨⟩⟩ := Rules.made_ite e <;> cases hφ
      exact q _ (o3 _)
  | first =>
    cases e
    refine ⟨fun ρ x sh m o e => ?_, fun ρ l u e φ hφ => ?_⟩
    · cases ρ <;> cases x <;> cases e
      case long.packed.refl => simp
      case long.equal.refl | long.gram.refl => intro a l hl; rw [(Rules.once_eq hl).1]; simp
      case long.gramEq.refl => intro a l hl; rw [(Rules.once_eq hl).1, star_length]; norm_num
      case long.squares.refl => intro a l hl; rw [(Rules.once_eq hl).1, List.length_map]; exact (List.length_filter_le ..).trans_lt (by simp)
      case long.masks.refl => intro a l hl; obtain ⟨_, -, -, rfl⟩ := Rules.named_eq hl; simp
      all_goals first | trivial | exact q _ (f5 _)
    · cases ρ <;> (try exact l.elim) <;> cases l <;> cases e <;> cases hφ
      exact q _ (o5 _)
  | second g o =>
    cases e
    refine ⟨fun ρ x sh m o e => ?_, fun ρ l u e φ hφ => ?_⟩
    · cases ρ <;> cases x <;> (try cases e)
      case res.copy.refl => intro a l hl; rw [(Rules.once_eq hl).1]; simp
      case res.turn => obtain ⟨-, ⟨⟩⟩ := Rules.made_ite e; simp; omega
      all_goals first | trivial | exact q _ (f6 _)
    · cases ρ <;> (try exact l.elim) <;> cases e

theorem Capped.wires (h : Capped F) (ρ : Rg) : Nat.card (F.Wires ρ) ≤ 2 ^ 31 ∧ Nat.card (F.Lifts ρ) ≤ 2 ^ 21 := by
  obtain ⟨d1, d2, d3, d4⟩ := h.drawn
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.gates
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := h.sizes
  have d : F.bits.d ≤ 32 := (h.rings .bit).2.2.1
  have l : card F.bits.Lane ≤ 4 := (h.rings .bit).2.1
  cases ρ
  · refine ⟨(Nat.card_congr (proxy_equiv% F.BitWire).symm).trans_le ?_, by simp⟩
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, sum_const, card_univ, smul_eq_mul]
    grw [d1, d2, d3, d4, g1, g2, g3, g4, g5, g6, s1, s2, s5, s8, d]; norm_num
  · refine ⟨(Nat.card_congr (proxy_equiv% F.ShortWire).symm).trans_le ?_, (Nat.card_congr (proxy_equiv% F.ShortLift).symm).trans_le ?_⟩ <;>
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_const, card_univ, smul_eq_mul] <;> omega
  · refine ⟨(Nat.card_congr (proxy_equiv% F.LongWire).symm).trans_le ?_, (Nat.card_congr (proxy_equiv% F.LongLift).symm).trans_le ?_⟩ <;>
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit, Fintype.card_punit, sum_const, card_univ,
      smul_eq_mul] <;> omega
  · refine ⟨(Nat.card_congr (proxy_equiv% F.ResWire).symm).trans_le ?_, by simp⟩
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
    grw [s1, s5, s6, l]; norm_num
theorem Capped.names (h : Capped F) : (∀ ρ, card (F.setting.Held ρ) ≤ 2 ^ 32 ∧ card (F.setting.Row ρ) ≤ 2 ^ 41) ∧ Nat.card (Spot F.setting) ≤ 2 ^ 36 := by
  have σ : Nat.card F.σ ≤ 32 := Nat.card_eq_fintype_card.trans_le h.sizes.2.2.2.2.2.2.1
  have l (ρ) : Nat.card (F.kind ρ).Lane ≤ 4 := Nat.card_eq_fintype_card.trans_le (h.rings ρ).2.1
  have all (ρ) : Nat.card (F.Wires ρ × F.σ × (F.kind ρ).Lane) ≤ 2 ^ 38 := by rw [Nat.card_prod, Nat.card_prod]; grw [(h.wires ρ).1, σ, l ρ]; norm_num
  refine card_names (G := F.setting) ((Nat.card_congr (proxy_equiv% Rg).symm).trans_le (by simp)) h.sizes.2.2.2.2.2.2.2.2 σ
    (fun ρ => ⟨(h.wires ρ).1, (h.wires ρ).1, ?_, (h.wires ρ).2⟩) (fun ρ => ?_) fun ρ => ⟨(h.rings ρ).1, l ρ, (h.rings ρ).2.2⟩
  · exact all ρ
  · cases ρ <;> first | exact all .long | exact (Nat.card_of_isEmpty (α := Empty)).trans_le (Nat.zero_le _)

end LargeTables.Witness
