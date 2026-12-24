import Aggregate.More.Proof.Systems
import Aggregate.Outer.Proof.Systems.Top
open Aggregate.Iop.Decoder Aggregate.Iop.Fields Aggregate.Iop.Levels

/-! # The outer check on honest trees, at all matrices -/

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.More
open Aggregate.Iop Aggregate.Iop.CoreWit Aggregate.Iop.Front

/-- For all matrices and each statement that fits the layout, the honest tree of each witness is not doomed at 2^-28, and
the honest tree of each table that is zero from `top` on and is no witness is doomed at 2^-142. If word 0 of the
statement is not zero, the zero table is such a table. That a witness exists is not part of the claim. -/
def Parts (p : Pin) (kd : Kind) : Prop := ∃ l rest, kd.levels = l :: rest ∧
  ∀ (Ms : ℕ → Fin 4 → ℕ → ℕ → E4) (stmt : List K), stmt.length ≤ 2 ^ p.ly.sl → let S := p.sys kd.gm Ms stmt
    (∀ W, S.Witness W → ¬ Doomed (ENNReal.ofReal ((1 / 2 ^ 28 : ℚ) : ℝ)) (fun _ => True)
      (S.check 5 cm (l :: rest) (treeOf p.ly.mu l W))) ∧
    (∀ W, (∀ y, p.ly.top ≤ y → W y = 0) → ¬ S.Witness W → Doomed (ENNReal.ofReal ((1 / 2 ^ 142 : ℚ) : ℝ)) (fun _ => True)
      (S.check 5 cm (l :: rest) (treeOf p.ly.mu l W))) ∧
    (stmt.getD 0 0 ≠ 0 → ¬ S.Witness 0)

theorem phys_onto (ly : Layout) (y : ℕ) : ∃ x, ly.phys x = y := by
  have h : 0 < 2 ^ ly.lu := Nat.two_pow_pos _
  refine ⟨y / 2 ^ ly.lu % 64 + 64 * (y % 2 ^ ly.lu + 2 ^ ly.lu * (y / 2 ^ ly.lu / 64)), ?_⟩
  have a : (y / 2 ^ ly.lu % 64 + 64 * (y % 2 ^ ly.lu + 2 ^ ly.lu * (y / 2 ^ ly.lu / 64))) / 64 =
      y % 2 ^ ly.lu + 2 ^ ly.lu * (y / 2 ^ ly.lu / 64) := by omega
  have b : (y / 2 ^ ly.lu % 64 + 64 * (y % 2 ^ ly.lu + 2 ^ ly.lu * (y / 2 ^ ly.lu / 64))) % 64 =
      y / 2 ^ ly.lu % 64 := by omega
  rw [Layout.phys, a, b, Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ h,
    Nat.div_eq_of_lt (Nat.mod_lt _ h), Nat.zero_add, Nat.mod_add_div, Nat.mod_add_div]

theorem parts_of {p : Pin} {kd : Kind} (hP : PinOk target p kd) (hC : ClassOk (2 ^ 128) 5 target kd) (hR : Room p kd)
    (hl : kd.levels ≠ []) (sound : ∀ (Ms : ℕ → Fin 4 → ℕ → ℕ → E4) (stmt : List K) (l : Lv) (rest : List Lv)
      (f : ℕ → ℕ → K), kd.levels = l :: rest → stmt.length ≤ 2 ^ p.ly.sl → (∀ x t, p.cols ≤ t → f x t = 0) →
      (∀ W ∈ Candidates cm p.ly.mu l f, ¬ (p.sys kd.gm Ms stmt).Witness W) →
      Doomed (ENNReal.ofReal ((1 / 2 ^ 142 : ℚ) : ℝ)) (fun _ => True) ((p.sys kd.gm Ms stmt).check 5 cm (l :: rest) f)) :
    Parts p kd := by
  obtain ⟨l, rest, hl⟩ := List.exists_cons_of_ne_nil hl
  refine ⟨l, rest, hl, fun Ms stmt hs => ?_⟩
  intro S
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := hP
  have hk := hC.2
  rw [hl, ← h1, ← fintypeCard_E2] at hk
  have hS : S.Ok := ⟨partsL_eq_zero, h3, h4, h5, h6, h7, h8, hs, Nat.two_pow_pos _, h9, h10⟩
  have hgq : ∀ l' ∈ l :: rest, (1 : ℚ) / 2 ^ 28 < Iop.pass l'.gq := fun l' hl' =>
    (hR.2.2.2.2.2.2.2 l' (hl ▸ hl')).elim (·.1) (·.2)
  have hdeg : 2 ^ (p.ly.mu - l.k) - 1 + l.k < l.A - 1 :=
    (hR.2.2.2.2.2.2.2 l (hl ▸ List.mem_cons_self)).elim (·.2) fun h => absurd (by simp [hl]) h.1
  refine ⟨fun W hW => ?_, fun W zero hno => ?_, fun h0 h => h0 (h.2.1.2.2 0 (Nat.two_pow_pos _)).symm⟩
  · have zero : ∀ y, 2 ^ p.ly.mu ≤ y → W y = 0 := fun y hy => by
      obtain ⟨x, rfl⟩ := phys_onto p.ly y
      refine hW.1 x (not_lt.1 fun hx => ?_)
      have : p.ly.phys x < p.ly.top := by
        rw [hR.2.2.1]; exact phys_lt_mul _ (hR.2.2.1 ▸ hx)
      exact absurd (this.trans_le hR.2.2.2.1) (not_lt.2 hy)
    exact core_complete K E2 E4 S 5 target (1 / 2 ^ 28) cm l rest _ _ hS h11 hk ⟨zero, fun _ _ _ _ => rfl⟩ hW
      (by positivity) hR.2.2.2.2.1 hR.2.2.2.2.2.1 hR.2.2.2.2.2.2.1 (by rw [fintypeCard_E2]; exact fold_room) hgq
  · have hLam : Candidates cm p.ly.mu l (treeOf p.ly.mu l W) = {W} :=
      lam_honest hk.1 hk.2.1.2.1 hdeg hk.2.1.2.2.1 hk.2.1.2.2.2.2.2.2.1 cm_injOn_rows
        ⟨fun y hy => zero y (hR.2.2.2.1.trans hy), fun _ _ _ _ => rfl⟩
    rw [hl] at h12
    have e : p.cols * 2 ^ (p.ly.mu - l.k) = p.ly.top := h12.1
    refine sound _ _ l rest _ hl hs (fun x t ht => OpWit.enc_zero _ (fun j => zero _ ?_) _) fun W' hW => ?_
    · rw [← e]
      exact (Nat.mul_le_mul_right _ ht).trans (Nat.le_add_right _ _)
    · rw [hLam] at hW
      rw [show W' = W from hW]
      exact hno

/-- **At all matrices,** for the twelve systems of the module digest and the 40 systems of the other forms. -/
theorem anyMatrices : (∀ c ∈ Mod.Systems.systems, Parts c.pin c.kind) ∧ ∀ c ∈ systems, Parts c.pin c.kind :=
  ⟨fun c hc => parts_of (Mod.Systems.pins_ok c hc) (Mod.Systems.class_ok hc) (Mod.Systems.pins_room c hc)
      (Mod.Systems.have_levels c hc) (Mod.Systems.rounds_all c hc).2.2,
    fun c hc => parts_of (pins_ok c hc) (class_ok hc) (pins_room c hc) (have_levels c hc) (Proof.rounds c hc).2.2⟩

end Aggregate.More
