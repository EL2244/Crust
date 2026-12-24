import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Outer.Proof.Opening.Wit
import Aggregate.Outer.Proof.Verifier.Top
import Aggregate.Outer.Proof.Verifier.Wit
import Aggregate.Outer.Statement.Systems
/-! # Round errors of the twelve outer systems

The proofs, with a witness and controls. -/
open Aggregate.Iop.Decoder Aggregate.Iop.Fields Aggregate.Iop.Levels


open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Mod.Systems

theorem kinds_eq : systems.map System.kind = (classes.drop 12).map Prod.snd := rfl

theorem class_ok {c : System} (hc : c ∈ systems) : ClassOk (2 ^ 128) 5 Levels.target c.kind := by
  have h : c.kind ∈ (classes.drop 12).map Prod.snd := kinds_eq ▸ List.mem_map_of_mem hc
  obtain ⟨x, hx, e⟩ := List.mem_map.1 h
  exact e ▸ classes_ok x (List.mem_of_mem_drop hx)

theorem levels_all : LevelsStmt := ⟨kinds_eq, by decide +kernel, fun _ hc => class_ok hc⟩

theorem pins_ok : ∀ c ∈ systems, PinOk Levels.target c.pin c.kind := by decide +kernel

theorem rounds_all : RoundsStmt := by
  intro c hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := pins_ok c hc
  refine ⟨h1, h2, fun Ms stmt l rest f hl hs hf hLam => ?_⟩
  have hk := (class_ok hc).2
  rw [hl, ← h1, ← fintypeCard_E2] at hk
  rw [hl] at h12
  rw [← fintypeCard_E2] at h13
  exact core_sound _ _ _ (c.pin.sys c.kind.gm Ms stmt) 5 c.pin.cols Levels.target cm l rest f
    ⟨partsL_eq_zero, h3, h4, h5, h6, h7, h8, hs, Nat.two_pow_pos _, h9, h10⟩ h11 h12 h13
    (by norm_num) hk cm_injOn_rows hf hLam

theorem runs_all : RunsStmt := by unfold RunsStmt; decide +kernel

theorem rows_ok : ∀ c ∈ systems, ∃ l ∈ c.kind.levels.take 1, ∃ x ∈ choices,
    RowOk c.pin.cols c.kind.mu l x := by decide +kernel

theorem ext_all : ExtStmt := by
  intro c hc
  obtain ⟨l, hl, ⟨A, m, B, M, low⟩, hx, hA, hL, hS, ⟨h1, h2, hD, hlow⟩, hcols, hg⟩ := rows_ok c hc
  dsimp only at hA hL hS h1 h2 hlow hg
  obtain ⟨rest, hrest⟩ : ∃ rest, c.kind.levels = l :: rest := by
    cases h : c.kind.levels with
    | nil => simp [h] at hl
    | cons l' rest =>
      simp only [h, List.take_succ_cons, List.take_zero, List.mem_singleton] at hl
      exact ⟨rest, by rw [hl]⟩
  refine ⟨l, rest, m, B, M, low, hrest, hA ▸ hx, hL, hS, exists_solver _ hS.1,
    ⟨h1, h2, fun B' M' h => ?_⟩, hcols, hg⟩
  exact absurd (h.1.trans_le ((unknowns_le hD B' h.2).trans hlow)) (lt_irrefl _)

theorem fold_all : FoldStmt := by unfold FoldStmt; decide +kernel

theorem systems_all : LevelsStmt ∧ RoundsStmt ∧ RunsStmt ∧ ExtStmt ∧ FoldStmt :=
  ⟨levels_all, rounds_all, runs_all, ext_all, fold_all⟩

open Aggregate.Iop.CoreWit Aggregate.Iop.Front Aggregate.Iop.Fields

theorem pins_room : ∀ c ∈ systems, Room c.pin c.kind := by decide +kernel

theorem have_levels : ∀ c ∈ systems, c.kind.levels ≠ [] := by decide +kernel

/-- At each system the check tells a witness from a table that is none, at the toy matrices `stack`. A witness exists, and its honest tree is zero past
the committed columns and is not doomed at 2^-28. The honest tree of the zero table has the list {0}, which holds no
witness, so the hypotheses of `RoundsStmt` hold there and that tree is doomed at 2^-142. -/
theorem parts : ∀ c ∈ systems, ∃ l rest, c.kind.levels = l :: rest ∧
    let S := c.pin.sys c.kind.gm (stack c.pin.ly) [1]
    S.Commits c.pin.cols l.k ∧ S.Witness (table c.pin.ly) ∧
    Honest cm c.pin.ly.mu l (table c.pin.ly) (treeOf c.pin.ly.mu l (table c.pin.ly)) ∧
    (∀ x t, c.pin.cols ≤ t → treeOf c.pin.ly.mu l (table c.pin.ly) x t = 0) ∧
    ¬ Doomed (ENNReal.ofReal ((1 / 2 ^ 28 : ℚ) : ℝ)) (fun _ => True)
      (S.check 5 cm (l :: rest) (treeOf c.pin.ly.mu l (table c.pin.ly))) ∧
    ([1] : List K).length ≤ 2 ^ c.pin.ly.sl ∧
    (∀ x t, c.pin.cols ≤ t → treeOf c.pin.ly.mu l 0 x t = 0) ∧
    Candidates cm c.pin.ly.mu l (treeOf c.pin.ly.mu l 0) = {0} ∧ ¬ S.Witness 0 ∧
    Doomed (ENNReal.ofReal (target : ℝ)) (fun _ => True)
      (S.check 5 cm (l :: rest) (treeOf c.pin.ly.mu l 0)) := by
  intro c hc
  obtain ⟨l, rest, hl⟩ := List.exists_cons_of_ne_nil (have_levels c hc)
  refine ⟨l, rest, hl, ?_⟩
  intro S
  have hR := pins_room c hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := pins_ok c hc
  have hk := (class_ok hc).2
  rw [hl, ← h1, ← fintypeCard_E2] at hk
  rw [hl] at h12
  have hS : S.Ok :=
    ⟨partsL_eq_zero, h3, h4, h5, h6, h7, h8, Nat.one_le_two_pow, Nat.two_pow_pos _, h9, h10⟩
  have hH : Honest cm c.pin.ly.mu l (table c.pin.ly) (treeOf c.pin.ly.mu l (table c.pin.ly)) :=
    ⟨fun y hy => table_zero hR (hR.2.2.2.1.trans hy), fun _ _ _ _ => rfl⟩
  have hgq : ∀ l' ∈ l :: rest, (1 : ℚ) / 2 ^ 28 < pass l'.gq := fun l' hl' =>
    (hR.2.2.2.2.2.2.2 l' (hl ▸ hl')).elim (·.1) (·.2)
  have hdeg : 2 ^ (c.pin.ly.mu - l.k) - 1 + l.k < l.A - 1 :=
    (hR.2.2.2.2.2.2.2 l (hl ▸ List.mem_cons_self)).elim (·.2) fun h => absurd (by simp [hl]) h.1
  have hLam : Candidates cm c.pin.ly.mu l (treeOf c.pin.ly.mu l 0) = {0} :=
    lam_honest hk.1 hk.2.1.2.1 hdeg hk.2.1.2.2.1 hk.2.1.2.2.2.2.2.2.1 cm_injOn_rows
      ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hno : ¬ S.Witness 0 := fun h =>
    zero_ne_one (show (0 : K) = 1 from h.2.1.2.2 0 (Nat.two_pow_pos _))
  have hz : ∀ x t, c.pin.cols ≤ t → treeOf c.pin.ly.mu l 0 x t = 0 :=
    fun x t _ => OpWit.enc_zero _ (fun _ => rfl) _
  refine ⟨h12, table_witness hR _, hH, fun x t ht => OpWit.enc_zero _ (fun j => table_zero hR ?_) _,
    ?_, Nat.one_le_two_pow, hz, hLam, hno, ?_⟩
  · have e : c.pin.cols * 2 ^ (c.pin.ly.mu - l.k) = c.pin.ly.top := h12.1
    rw [← e]
    exact (Nat.mul_le_mul_right _ ht).trans (Nat.le_add_right _ _)
  · exact core_complete K E2 E4 S 5 Levels.target (1 / 2 ^ 28) cm l rest _ _ hS h11 hk hH
      (table_witness hR _) (by positivity) hR.2.2.2.2.1 hR.2.2.2.2.2.1 hR.2.2.2.2.2.2.1
      (by rw [fintypeCard_E2]; exact fold_room) hgq
  · exact (rounds_all c hc).2.2 _ _ l rest _ hl Nat.one_le_two_pow hz fun W hW => by
      rw [hLam] at hW
      rw [show W = 0 from hW]
      exact hno

/-- No system meets a smaller target, and each fails with one bit less of grinding in step 6 or with one column less. -/
theorem tight : ∀ c ∈ systems, ¬ PinOk (Levels.target - 1 / 2 ^ 300) c.pin c.kind ∧
    ¬ PinOk Levels.target c.pin { c.kind with gm := c.kind.gm - 1 } ∧
    ¬ PinOk Levels.target { c.pin with cols := c.pin.cols - 1 } c.kind := by decide +kernel

/-- One query less at any level fails the target. -/
theorem query_less : ∀ c ∈ systems, ∀ i < c.kind.levels.length,
    ¬ ClassOk (2 ^ 128) 5 Levels.target (modLevel c.kind i lessQuery) := by decide +kernel

end Aggregate.Iop.Mod.Systems
