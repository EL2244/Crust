import Gyre.Async.Proof.Digests.Alg
import Gyre.Async.Proof.Digests.Vals
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename.DA
open Classical Function Gyre.Async.Rename.Mv Gyre.Async.Rename
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {x : Proc P A} {au au' : P → Signed P A → Bool}

theorem gateDeal_proc (s : Sid P A) (b : ℕ) :
    Ctx.gateDeal .none (m.proc x) s b = (Ctx.gateDeal .none x s b).map (onSts m.leaf) := by
  simp only [Ctx.gateDeal, Ctx.gateDec, Faults.none, Bool.false_eq_true, if_false, heldDec_proc]
  cases x.heldDec s (.deal b) with
  | none => rfl
  | some e => cases e <;> rfl
theorem countedHere_proc (s : Sid P A) (b i : ℕ) :
    Ctx.countedHere .none (m.proc x) s b i = (Ctx.countedHere .none x s b i).map (onHd m.leaf) := by
  simp only [Ctx.countedHere, gateDeal_proc]
  cases Ctx.gateDeal .none x s b with
  | none => rfl
  | some D => simp only [Option.map_some, Option.bind_some, countedAt_onSts leaf_inj]
theorem countedAt_b {s : Sid P A} {b : ℕ} {D : Stmts P A} {i : ℕ} {H : Header P A}
    (h : Ctx.countedAt .none s b D i = some H) : H.b = b := by
  simp only [Ctx.countedAt, Faults.none, Bool.false_or, Bool.false_and] at h
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1
theorem countedHere_b {s : Sid P A} {b i : ℕ} {H : Header P A} (h : Ctx.countedHere .none x s b i = some H) : H.b = b := by
  simp only [Ctx.countedHere] at h
  obtain ⟨D, -, hD⟩ := Option.bind_eq_some_iff.1 h
  exact countedAt_b hD
theorem mapM_length {α β : Type} (f : α → Option β) : ∀ (l : List α) (ds : List β), l.mapM f = some ds → ds.length = l.length
  | [], ds, h => by simp at h; simp [← h]
  | a :: l, ds, h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hfa, hl] at h
      | some bs =>
        simp only [hfa, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h; simp [mapM_length f l bs hl]
theorem prevFor_length {c : Ctx K A P} {s : Sid P A} {b : ℕ} {prev : List Shape} (h : c.prevFor .none x s b = some prev) :
    prev.length = b - 1 := by
  simp only [Ctx.prevFor, Ctx.heldDeals] at h
  obtain ⟨ds, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [Ctx.shapes, List.length_map, List.length_zipIdx]
  rw [mapM_length _ _ _ hd, List.length_range']

theorem mem_proc : (m.proc x).mem = x.mem.map (m.fact x.party) := rfl
theorem stmtsOf_proc (ha : ∀ q b, au' q (onSigned m.leaf b) = au q b) (s : Sid P A) (b l : ℕ) :
    Ctx.stmtsOf .none au' (m.proc x) s b l = (Ctx.stmtsOf .none au x s b l).map (onStmt m.leaf) := by
  unfold Ctx.stmtsOf
  rw [mem_proc, List.flatMap_map, List.map_flatMap]
  congr 1; funext y
  cases y with
  | got s' h pay =>
    simp only [Mv.fact]
    cases pay with
    | stmt st =>
      simp only [Mv.pay, onPay, onStmt_b]
      by_cases hc : s' = s ∧ h = l ∧ st.b = b <;> simp [hc]
    | answer b' D ls =>
      simp only [Mv.pay, onSts, List.filter_map, List.map_map]
      split_ifs
      · simp [Function.comp_def, stmtOk_on leaf_inj .none ha]
      · simp
    | _ => simp [Mv.pay, onPay]
  | _ => simp [Mv.fact]

section
variable (ha : ∀ q b, au' q (onSigned m.leaf b) = au q b)
include ha
theorem firstGood_proc (s : Sid P A) (l i : ℕ) (H : Header P A) :
    Ctx.firstGood .none au' (m.proc x) s l i (onHd m.leaf H) = (Ctx.firstGood .none au x s l i H).map (onStmt m.leaf) := by
  unfold Ctx.firstGood
  rw [onHd_b, stmtsOf_proc ha, ← List.map_reverse, List.find?_map]
  simp only [Function.comp_def, goodOn_onStmt leaf_inj]
theorem countsGood_proc (s : Sid P A) (j l i : ℕ) (H : Header P A) :
    Ctx.countsGood .none au' (m.proc x) s j l i (onHd m.leaf H) = Ctx.countsGood .none au x s j l i H := by
  simp only [Ctx.countsGood, saysGood_proc, firstGood_proc ha, Option.isSome_map]
theorem goodCount_proc (s : Sid P A) (j i : ℕ) (H : Header P A) :
    Ctx.goodCount .none au' (m.proc x) s j i (onHd m.leaf H) = Ctx.goodCount .none au x s j i H := by
  simp only [Ctx.goodCount, countsGood_proc ha]
theorem saysDone_proc (s : Sid P A) (j i : ℕ) (H : Header P A) :
    Ctx.saysDone .none au' (m.proc x) s j i (onHd m.leaf H) = Ctx.saysDone .none au x s j i H := by
  simp only [Ctx.saysDone, saysGood_proc, countsGood_proc ha, madeTo_proc, onHd_b]
theorem aboutNow_proc (s : Sid P A) (b j : ℕ) :
    Ctx.aboutNow .none au' (m.proc x) s b j = (Ctx.aboutNow .none au x s b j).map (·.map (onSay m.leaf)) := by
  simp only [Ctx.aboutNow, List.map_map, firstHd_proc]
  refine List.map_congr_left fun i _ => ?_
  cases h : x.firstHd s b i <;> simp [h, onSay, saysGood_proc, saysDone_proc ha]
end
theorem lagged_map (left undone : List ℕ) (about : List (Option (Say P A))) :
    lagged left undone (about.map (·.map (onSay m.leaf))) = (lagged left undone about).map (·.map (onSay m.leaf)) := by
  simp only [lagged, List.zipIdx_map, List.map_map]
  refine List.map_congr_left fun y _ => ?_
  rcases y with ⟨_ | z, k⟩
  · simp [Option.filter]
  · by_cases h : k + 1 ∈ left
    · simp [Option.filter, h]
    · simp [Option.filter, h, onSay]
end Gyre.Async.Rename.DA
