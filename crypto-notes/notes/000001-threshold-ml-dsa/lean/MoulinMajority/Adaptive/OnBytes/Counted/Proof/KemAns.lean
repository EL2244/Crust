import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Answer
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemPlan
/-! # The solver's answers to the queries that it does not log -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option exponentiation.threshold 2100
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
open Classical Shared.Games Moulin.Proof MoulinMajority Cost.Val Common Query
open Cost.Data (code)
open Circuits (UniformCell)
open MoulinMajority.Counted.Forgery (Ans.Row Ans.Row.steps')
open MoulinMajority.Counted.Answer (kept_low)
open MoulinMajority.Counted.Programs.Ans (run_above rest ex_yes ex_no size_fn)
open MoulinMajority.Counted.Programs.Ans renaming above → past
variable {G : Setup} {Q : Type} {R : Q → Type} {s : Safe G} {cell : (z : UniformCell × Part) → Prog Q R z.2.Ans}

theorem head_at {x t} : ∀ {l : List (Bytes × ℕ × Bytes × Bytes)}, (l.map (·.2.1)).Nodup → x ∈ l →
    (l.map fun x => ((((3 : Fin 4), x.2.1, label "source", x.2.2.1), .head x.2.2.2, 0) : Place × Stated × ℕ)).lookup (3, x.2.1, label "source", t) =
      if t = x.2.2.1 then some (.head x.2.2.2, 0) else none
  | z :: l, h, m => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons, List.lookup_cons]
    rcases List.mem_cons.1 m with rfl | m
    · by_cases e : t = x.2.2.1
      · simp [e]
      · rw [if_neg e, beq_false_of_ne (by simpa using e), List.lookup_eq_none_iff]
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, bne_iff_ne]
        exact fun y hy q => h.1 (List.mem_map.2 ⟨y, hy, (congrArg (·.2.1) q).symm⟩)
    · rw [beq_false_of_ne fun q => h.1 (List.mem_map.2 ⟨x, m, congrArg (·.2.1) q⟩)]; exact head_at h.2 m
theorem gen_eq (h : (s.opened.map (·.2.1)).Nodup) (w y i) : gen cell s w y i = piece (asStore s) {} cell (Stored.target (asStore s) (.g w y)) i := by
  simp only [gen, Stored.target, asStore, List.find?_map, Function.comp_def, List.find?_nil]
  cases e : s.opened.find? _ with
  | none => rfl
  | some x =>
    obtain rfl : w = label "source" := by have := List.find?_some e; simp only [decide_eq_true_eq] at this; exact this.1
    simp only [Option.map_some, piece, known, head_at h (List.mem_of_find?_eq_some e)]
    split_ifs
    exacts [rfl, id_map _]
/-- The steps of the five kinds of queries, from place 48 on. -/
def nums : ℕ → ℕ := MoulinMajority.Counted.Forgery.rowsAt [[12530, 3, 3], [192850, 0, 300], [4950, 3, 2], [1124550, 34, 28], [84400, 3, 17]]
abbrev plain : Code := .comp chunkCode (.comp (.pair (.pair (.num 0) (.pair (.num 2) (.pair .fst (.pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd))))))
  (.comp .snd (.comp .snd .snd))) rest)
abbrev replying : Code := .ite (past 12) plain (.ite (past 10) (.comp (answering (.num 0)) (.pair .fst (.pair .snd (.num 0))))
  (.ite (past 9) (.comp (.keep 2) rest) (.comp fetch (.pair (.pair (.num 1) rest) (.num 2048)))))
theorem answered : Answered nums := by
  refine ⟨replying, Sized.out.trans (by decide +kernel), fun G Z V E π _ _ T e n ora cell s v mat H H' h z hz => ?_⟩
  have r : Ans.Row nums 0 [12530, 3, 3] ∧ Ans.Row nums 1 [192850, 0, 300] ∧ Ans.Row nums 2 [4950, 3, 2] ∧ Ans.Row nums 3 [1124550, 34, 28] ∧
    Ans.Row nums 4 [84400, 3, 17] ∧ Ans.Row Code.nums 2 [4900, 3, 2] ∧ Ans.Row Code.nums 3 [1124500, 34, 28] ∧ Ans.Row Code.nums 4 [863300, 27, 17] := by
    unfold Ans.Row; decide
  have low (z : Counted.Call G) (o k) := Ex.after (v := pair (code z) v) (c' := .pair .fst (.pair .snd (.num 0))) (r := sized (2 ^ 18))
    (n := MoulinMajority.Counted.Forgery.steps π Code.nums z.kind (code z).size - (code z).size) ⟨(celled (E := E) (π := π) (ρ := 2 ^ 14) (c := .num 0) (hash := fun y => ora (.h y)) (rho := 0) (A := 0)
      (set := fun _ => none) (t := num 0) H H' h.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2 z o k).mono fun _ _ _ q => ⟨q.1, by have := q.2; omega⟩⟩ rfl
  obtain ⟨ℓ, l⟩ : ∃ ℓ, (code z).size = ℓ := ⟨_, rfl⟩
  suffices X : ∃ m, Ex E 0 (Port.low E Counted.Kem.Asked (2 ^ 14) e n) (pair (code z) v) (answers ora cell s z) (sized (2 ^ 18)) replying m ∧
      m + ℓ ≤ MoulinMajority.Counted.Forgery.steps π nums z.kind ℓ from let ⟨_, a, b⟩ := X; l ▸ a.out.mono fun _ _ _ q => ⟨q.1, by have := q.2; omega⟩
  cases z with
  | h y =>
    obtain ⟨o, f, he, hf, ho⟩ := H (.h y)
    change (pair (num 9) (code y)).size = ℓ at l
    refine ⟨_, ex_no (run_above (i := 9)) (ex_no (run_above (i := 9)) (ex_no (run_above (i := 9)) (((ho ▸ ex_fetch (n := 256) he hf ℓ (by simp +ground only [Val.size] at l ⊢; omega)).after rfl).mono
      (fun _ _ => sized_le (by norm_num)) le_rfl))), le_of_le_of_eq (by simp +ground only []; omega) (r.1.steps' ℓ).symm⟩
  | a y =>
    have fit (B : Mat) : sized (2 ^ 18) B (code B) := ⟨rfl, (Core.size_mat B).trans (by norm_num)⟩
    refine ⟨_, ex_no (run_above (i := 10)) (ex_no (run_above (i := 10)) (ex_yes (w := num 1) (run_above (i := 10)) (by simp) (((kept_low H (.a y)).after (k := 3) rfl).mono
      (n' := 192520 + 300 * π.g) (fun B _ q => ?_) ?_))), le_of_le_of_eq ?_ (r.2.1.steps' ℓ).symm⟩
    · obtain ⟨B', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((mat _).1 ▸ q.2)
      exact (q.1.trans (decode_code B')) ▸ fit B'
    · have := (mat (code y)).2; have := T.mat (code y)
      change E.fee 2 (code y) + 2 * (code y).size + E.toll (.inr (2, code y)) + 3 + 1 ≤ _
      rw [size_fn y] at *; omega
    · change (pair (num 10) (code y)).size = ℓ at l
      simp +ground only [Val.size, size_fn y] at l; omega
  | hash y =>
    refine ⟨_, ex_no (run_above (i := 11)) (ex_yes (w := num 1) (run_above (i := 11)) (by simp) (low (.hash y) rfl le_rfl)), le_of_le_of_eq ?_ (r.2.2.1.steps' ℓ).symm⟩
    rw [l, show (Counted.Call.hash (G := G) y).kind = 2 from rfl, r.2.2.2.2.2.1.steps']; simp only [Nat.size_zero]; omega
  | g w y i =>
    rw [answers, gen_eq h.2]
    refine ⟨_, ex_no (run_above (i := 12)) (ex_yes (w := num 2) (run_above (i := 12)) (by simp) (low (.g w y i) rfl (Nat.le_succ 2))), le_of_le_of_eq ?_ (r.2.2.2.1.steps' ℓ).symm⟩
    rw [l, show (Counted.Call.g (G := G) w y i).kind = 3 from rfl, r.2.2.2.2.2.2.1.steps']; simp only [Nat.size_zero]; omega
  | prf key w y i =>
    change (pair (num 13) (pair (code key) (pair (code w) (pair (code y) (code i))))).size = ℓ at l
    refine ⟨_, ex_yes (w := num 1) (run_above (i := 13)) (by simp) (((ex_cell H' ℓ (.pub (.prf key w y)) i ?_).after rfl).mono
      (fun _ _ => sized_le (by norm_num)) le_rfl), le_of_le_of_eq ?_ (r.2.2.2.2.1.steps' ℓ).symm⟩
    · change (pair (num 0) (code (Fun.prf key w y))).size ≤ _
      simp +ground only [Val.size, size_prf] at l ⊢; omega
    · simp +ground only []; omega
  | _ => cases hz
end MoulinMajority.Adaptive.OnBytes.Code.Solver
