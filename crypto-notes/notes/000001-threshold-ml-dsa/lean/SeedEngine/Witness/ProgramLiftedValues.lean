import SeedEngine.Witness.ProgramLifted
import SeedEngine.Witness.ProgramFrame
import SeedEngine.Proof.PlainWires
import SeedEngine.Proof.PlainRun

/-! # The program with a lifted bit: shape and values -/
noncomputable section
namespace SeedEngine.Witness.Lifted
open Finset Function Classical Setting Setting.Program Proof.Plain

/-- The lifted value. -/
def lift (e : ZMod 2) (θ ϱ : ZMod 16) : ZMod 16 := slope e θ * ϱ + (e.val - slope e θ * root θ)

theorem lift_true : ∀ (ϱ : ZMod 16) (φ : ZMod 2), lift (φ - par ϱ) (ϱ ^ 2 + ϱ) ϱ = φ.val := by decide +kernel
theorem pair_inj : ∀ a b : ZMod 16, a ^ 2 + a = b ^ 2 + b → par a = par b → a = b := by decide +kernel
theorem pair_onto : ∀ (a : ZMod 16) (v : ZMod 2), ∃ b, b ^ 2 + b = a ^ 2 + a ∧ par b = v := by decide +kernel
theorem root_even : ∀ θ : ZMod 16, par θ = 0 → par (root θ) = 0 ∧ root θ ^ 2 + root θ = θ ∧
    (-1 - 2 * root θ) ^ 3 * (-1 - 2 * root θ) = 1 := by decide +kernel

variable (Z : Sizes)

theorem unlinked : ¬ (program Z).Linked := not_nonempty_empty

theorem framed : Sizes.Framed (program Z) := ⟨rfl, rfl, rfl, fun h => (unlinked Z h).elim, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem placed_lifted {b : Prop} : (program Z).Placed b (lifted Z) :=
  placed_add _ (placed_map _ (placed_drawn _ _ _) _) (placed_public _ _ _) rfl

theorem shape (width) : (program Z).Shape (Sizes.profile (parse Z) width) := by
  refine (framed Z).shape _ _ ?_ ⟨?_, fun c => c.elim⟩ (fun _ => .inl rfl) ?_ one_le_two (fun c => c.elim) ?_
    (fun h => (unlinked Z h).elim) (fun j h => (notMem_empty j h).elim) fun ι => ι.2.elim
  · have := Fintype.card_le_of_injective (α := Place) (β := Fin 4)
      (fun | .square => 0 | .gate => 1 | .shown => 2 | .tag => 3) (by rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> simp_all)
    change Fintype.card Place + Fintype.card Empty ≤ _
    rw [Fintype.card_fin] at this
    rw [Fintype.card_empty]
    omega
  · rintro (_ | _ | _ | _) S φ - (h | ⟨how, h⟩) <;> cases h <;> simp
  · rintro (_ | _ | _ | _)
    · refine ⟨⟨le_rfl, (framed Z).panel _, ⟨fun t ht => ?_, fun w hw => ?_⟩, (framed Z).checks _⟩, one_le_two⟩
      · cases List.mem_singleton.1 ht
        exact ⟨placed_drawn _ _ _, placed_drawn _ _ _, rfl⟩
      · cases List.mem_singleton.1 hw
        exact placed_drawn _ _ _
    · refine ⟨⟨le_rfl, (framed Z).panel _, ⟨fun t ht => ?_, by simp⟩, (framed Z).checks _⟩, one_le_two⟩
      cases List.mem_singleton.1 ht
      exact ⟨placed_drawn _ _ _, placed_drawn _ _ _, rfl⟩
    · refine ⟨⟨one_le_two, (framed Z).panel _, ⟨by simp, fun w hw => ?_⟩, (framed Z).checks _⟩, le_rfl⟩
      rcases List.mem_pair.1 hw with rfl | rfl
      exacts [placed_held _ _ _ _ _, placed_drawn _ _ _]
    · refine ⟨⟨one_le_two, (framed Z).panel _, ⟨by simp, fun w hw => ?_⟩, fun _ _ => mem_univ _⟩, le_rfl⟩
      cases List.mem_singleton.1 hw
      exact placed_lifted Z
  · rintro (_ | _ | _ | _) (_ | _) u h <;> cases h
    exacts [⟨placed_lifted Z, by simp⟩, ⟨placed_mask _ _ _ _, by simp⟩]

variable {Z} (h : (G Z).Hand) (x : Fin Z.N → Unit) (e : (G Z).Replies)

theorem val_rho : (program Z).wire (rho Z) none h e = Z.word.up (total Z (·.1) h.t) :=
  (wire_drawn_none _ _ _ _ _).trans (map_sum (algebraMap (ZMod 16) small.R) _ _).symm

theorem val_bit (i) : (program Z).wire (bit Z i) none h e = Z.bit.up (total Z (·.2.2 i) h.t) :=
  (wire_drawn_none _ _ _ _ _).trans (map_sum (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm

theorem masked_gate : (program Z).masked .gate none h = Z.bit.up (par (total Z (·.1) h.t)) := by
  refine (masked_kept (program Z) none h (p := .gate) rfl).trans ?_
  rw [total, map_sum]
  exact (map_sum (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm

theorem masked_tag : (program Z).masked .tag none h = Z.word.up (total Z (·.2.1) h.t) :=
  (masked_loose (program Z) none h (p := .tag) rfl).trans (map_sum (algebraMap (ZMod 16) small.R) _ _).symm

theorem val_gate : (program Z).wire (gate Z) none h e = Z.bit.up (par (total Z (·.1) h.t) + e .gate) := by
  refine (wire_kept (program Z) none h e (p := .gate) rfl).trans ?_
  rw [masked_gate]
  exact (map_add (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm

theorem val_lifted : (program Z).wire (lifted Z) none h e = Z.word.up (lift (e .gate) (e .square) (total Z (·.1) h.t)) := by
  rw [lifted, wire_add_none, wire_map, wire_public, val_rho, lift]
  exact ((map_add (algebraMap (ZMod 16) small.R) _ _).trans (congrArg (· + _) (map_mul _ _ _))).symm

theorem val_mask : (program Z).wire (.mask 0 none (mask Z .tag)) none h e = Z.word.up (total Z (·.2.1) h.t) :=
  (wire_loose (program Z) none h e (p := .tag) rfl).trans (masked_tag h)

theorem truth_square : (program Z).truth h x e .square = total Z (·.1) h.t ^ 2 + total Z (·.1) h.t := by
  change Z.word.pr ((program Z).form ⟨[(rho Z, rho Z)], [rho Z]⟩ 1 none h _ - 0) = _
  rw [form_one, List.map_singleton, List.sum_singleton, List.map_singleton, List.sum_singleton, val_rho, sub_zero, sq]
  exact (congrArg _ ((map_add (algebraMap (ZMod 16) small.R) _ _).trans (congrArg (· + _) (map_mul _ _ _))).symm).trans
    (Z.word.pr_up _)

theorem truth_gate : (program Z).truth h x e .gate =
    total Z (·.2.2 0) h.t * total Z (·.2.2 1) h.t - par (total Z (·.1) h.t) := by
  change Z.bit.pr ((program Z).form ⟨[(bit Z 0, bit Z 1)], []⟩ 1 none h _ - (program Z).masked .gate none h) = _
  rw [form_one, List.map_singleton, List.sum_singleton, List.map_nil, List.sum_nil, add_zero, val_bit, val_bit, masked_gate]
  exact (congrArg _ ((map_sub (ZMod.castHom (dvd_refl 2) FieldE) _ _).trans (congrArg (· - _) (map_mul _ _ _))).symm).trans
    (Z.bit.pr_up _)

theorem truth_shown : (program Z).truth h x e .shown = par (total Z (·.1) h.t) + e .gate + total Z (·.2.2 2) h.t := by
  change Z.bit.pr ((program Z).form ⟨[], [gate Z, bit Z 2]⟩ 1 none h ((program Z).before 2 e) - 0) = _
  rw [form_one, List.map_nil, List.sum_nil, zero_add, List.map_cons, List.map_singleton, List.sum_pair, val_gate, val_bit, sub_zero]
  exact (congrArg _ (map_add (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm).trans (Z.bit.pr_up _)

theorem truth_tag : (program Z).truth h x e .tag =
    lift (e .gate) (e .square) (total Z (·.1) h.t) - total Z (·.2.1) h.t := by
  change Z.word.pr ((program Z).form ⟨[], [lifted Z]⟩ 1 none h ((program Z).before 2 e) - (program Z).masked .tag none h) = _
  rw [form_one, List.map_nil, List.sum_nil, zero_add, List.map_singleton, List.sum_singleton, val_lifted, masked_tag]
  exact (congrArg _ (map_sub (algebraMap (ZMod 16) small.R) _ _).symm).trans (Z.word.pr_up _)

theorem summed_zero (p) : (program Z).summed h e p = 0 := by rcases p with _ | _ | _ | _ <;> rfl

end SeedEngine.Witness.Lifted
