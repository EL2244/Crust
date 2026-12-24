import MoulinCores.Witness.Engine.Row

/-! # The sizes of the frame on the row 17 of 25, and of the circuits for both chains -/
noncomputable section
namespace MoulinCores.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame MoulinCores.Witness

theorem within_mono {Pub I : Type} {c : Circuit Pub I} {g d k n g' d' k' n'} (h : c.Within g d k n) (a : g = g') (b : d = d') (e : k = k') (f : n = n') :
    c.Within g' d' k' n' := a ▸ b ▸ e ▸ f ▸ h
/-- **The figures of both chains.** At `f = 12` a group of five places takes 766 gates, and an attempt 19 at a place. At `f = 8` a group of six places
takes 664, and an attempt 14. A new group takes 25 layers and an attempt five, and a place keeps 18 bits. -/
theorem chain_figures : ∀ x ∈ [(twelve, 13, 766, 19, 52), (eight, 9, 664, 14, 45)], ∃ c : CoreCircuit x.1, c.holders = x.2.1 ∧ c.Ok 11 10 ∧
    c.kept = 18 ∧ c.make.Within x.2.2.1 25 1 x.2.2.2.2 ∧ c.carry.Within x.2.2.2.1 5 (x.2.1 + 1) (2 * x.2.1 + 12) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  obtain ⟨c, h, ok, a, -, b, -, d, -⟩ := circuitsCounted.2.2 twelve 11 10 13 engines_ok.1 (by decide)
  obtain ⟨c', h', ok', a', -, b', -, d', -⟩ := circuitsCounted.2.2 eight 11 10 9 engines_ok.2 (by decide)
  exact ⟨⟨c, h, ok, a, within_mono b (by decide +kernel) (by decide) rfl (by decide +kernel), within_mono d (by rw [h]; rfl) rfl (by rw [h]) (by rw [h]; rfl)⟩,
    c', h', ok', a', within_mono b' (by decide +kernel) (by decide) rfl (by decide +kernel), within_mono d' (by rw [h']; rfl) rfl (by rw [h']) (by rw [h']; rfl)⟩

theorem core_sizes : core.kept = 18 ∧ core.make.Within 664 25 1 45 ∧ core.carry.Within 14 5 10 30 := by
  obtain ⟨a, -, b, -, d, -⟩ := exists_core.choose_spec.2.2
  have h : exists_core.choose.holders = 9 := core_holders
  exact ⟨a, within_mono b (by decide +kernel) (by decide) rfl (by decide +kernel), within_mono d (by rw [h]; rfl) rfl (by rw [h]) (by rw [h]; rfl)⟩
theorem rows_eq {p : Profile} (F : Frame p) : rows F = F.most * (F.e.groups * (F.e.dealers * 29 + Fintype.card F.core.make.Gate) + 258 + 3 * p.N +
    1536 * Fintype.card F.core.carry.Gate + 1280 * (Fintype.card F.nonce.gates.Gate + 11) + Fintype.card F.kit.toss.Gate + 41 +
    Fintype.card F.kit.add.Gate) + (2 + p.N * (parts F.deep + 1)) := by
  rw [rows, ← Fintype.card_congr (proxy_equiv% F.Spot)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
  ring
theorem rows_frame : rows frame ≤ 2 ^ 26 := by
  obtain ⟨-, ⟨a, -⟩, b, -⟩ := core_sizes
  obtain ⟨-, ⟨c, -⟩, -⟩ := nonceCircuit_small.choose_spec.2
  obtain ⟨-, ⟨d, -⟩, -, ⟨e, -⟩, -⟩ := (kitCircuit_small (k := 480) (.inr (.inr rfl))).choose_spec.2
  rw [rows_eq]
  exact le_trans (b := 128 * (272 * (21 * 29 + 664) + 258 + 3 * 25 + 1536 * 14 + 1280 * (86 + 11) + 678 + 41 + 137) + (2 + 25 * (210 + 1)))
    (Nat.add_le_add (Nat.mul_le_mul_left _ (by gcongr <;> exact le_rfl)) le_rfl) (by norm_num)
theorem products_frame : products frame ≤ 1300 := by
  have up {ι : Type} [Fintype ι] {g : ι → ℕ} {n} (h : ∀ i, g i ≤ n) : univ.sup g ≤ n := Finset.sup_le fun i _ => h i
  obtain ⟨-, ⟨-, -, a⟩, -, -, b⟩ := core_sizes
  obtain ⟨-, ⟨-, -, c⟩, c'⟩ := nonceCircuit_small.choose_spec.2
  obtain ⟨-, ⟨-, -, d⟩, -, ⟨-, -, e⟩, -⟩ := (kitCircuit_small (k := 480) (.inr (.inr rfl))).choose_spec.2
  have := up fun i => (a i).1; have := up fun i => (b i).1; have := up fun i => (exists_core.choose_spec.2.2.2.1 i).1
  have := up fun i => (c i).1; have := up fun i => (c' i).1; have := up fun i => (d i).1; have := up fun i => (e i).1
  exact le_trans (by unfold products; gcongr <;> assumption) (by norm_num : 1280 + 1 + 10 + 2 + 1 + 1 + 1 + 1 ≤ 1300)

/-- **A frame with counted sizes meets the premises of the joined claims** on the row 17 of 25 beside 8: counted circuits, one turn, batches of up to
128, trees of 20 layers, 13 levels, and two vectors of `2^13` weights. -/
theorem cheap_row : ∃ F : Frame seventeen, F.nonce.Counted ∧ F.kit.Counted ∧ F.core.Counted ∧
    (F.core.kept = 18 ∧ F.core.make.Within 664 25 1 45 ∧ F.core.carry.Within 14 5 10 30) ∧
    (F.most = 128 ∧ F.turns = 0 ∧ F.deep = 20 ∧ F.top = 13 ∧ Fintype.card F.A = 2 ^ 13 ∧ Fintype.card F.B = 2 ^ 13) ∧ F.rings.Ok (bits 252) ∧
    ∀ (C : Finset seventeen.Party) (C' : Sets seventeen.Party seventeen.f), C ⊆ C'.1 →
      ∀ read, ∃ layout, Joined (F := F) (C := C) (C' := C') ⟨layout, read⟩ (Common.q ^ 11) := by
  have fits (t a : ℕ) (h₁ : 2 ^ 26 ≤ a * a) (h₂ : 2 ^ 26 * 1300 < 8 ^ t) : Roomy (resize frame t a) := by
    refine ⟨(by norm_num : 128 * 272 * 23 + 9 * 66 ≤ 2 ^ 20), ?_, ?_⟩ <;> rw [rows_resize]
    · have : Fintype.card (resize frame t a).A = a := Fintype.card_fin _
      exact rows_frame.trans (h₁.trans_eq (congrArg₂ (· * ·) this this).symm)
    · exact (Nat.mul_le_mul rows_frame products_frame).trans_lt h₂
  have room := fits 13 (2 ^ 13) (by norm_num) (by norm_num)
  have small : Common.q ^ 11 ≤ 2 ^ 260 := le_trans (by norm_num) (pow_le (m := 253) (by norm_num))
  refine ⟨resize frame 13 (2 ^ 13), nonceCircuit_small.choose_spec.2, (kitCircuit_small (k := 480) (.inr (.inr rfl))).choose_spec.2,
    exists_core.choose_spec.2.2, core_sizes, ⟨rfl, rfl, rfl, rfl, Fintype.card_fin _, Fintype.card_fin _⟩, rings_ok _ _, fun C C' h read => ?_⟩
  obtain ⟨layout, ok⟩ := layouts_exist (frame_ok _ _) room C C' read
  refine ⟨layout, seventeen_ok, frame_ok _ _, setting_ok _ _ h, ok, by norm_num, fun c => ?_⟩
  rcases c with _ | _ | b
  · exact le_of_le_of_eq small (sized _ _ C C').1.two.symm
  · exact (residues_galoisField Common.q 11).ge
  · exact le_of_le_of_eq small ((sized _ _ C C').2 b).symm

end MoulinCores.Run.Witness
