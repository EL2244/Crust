import Rime.Counted.Proof.Answers.View
import Rime.Counted.Proof.Bytes.Own
open Cost Rime.Counted.Strings Rime.Encoding
noncomputable section
set_option linter.unusedVariables false
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 7000
namespace Rime.Counted.Answers
open Classical Finset Cost.Val Rime.Keygen
open Rime
open Common (Bytes)
open Rime.Encoding (le16 le64)
variable (x : Caps)

def partyOf {α : Type} (j : ℕ) (d : α) (f : Party x.G → α) : α := if h : j < x.ρ.n then f ⟨j, h⟩ else d
def cmCut : ℕ := 8 * (64 + 192 * bits 1 * x.ρ.K)
def pars : Pars where
  h := x.W.h
  ld := x.dl
  set := setNo x.U.1
  cor j := partyOf x j false fun i => i ∈ x.W.C
  en j := partyOf x j false fun i => x.U ∈ sent (G := x.G) x.dl i
  len j := partyOf x j 1 fun i => max 1 (sent (G := x.G) x.dl i).length
  slot j := partyOf x j 0 fun i => if x.U ∈ sent (G := x.G) x.dl i then slot (G := x.G) x.U x.dl i else 0
  led j := partyOf x j 0 fun i => (dealtBy i).length
  cm := cmCut x
abbrev deep (c : Code) : Code := .comp c (down 51)
def askC : Code := .comp .ask (deep (.comp strC (.comp .snd (.comp .snd .snd))))
def restOf (n : ℕ) (up sis : Bool) (P : Pars) : Code := restC (spec n up P) 51 (deep (atC (base up ++ nth 6 ++ [true]))) (if sis then askC else .num 0)
def altOf (n : ℕ) (up sis : Bool) (P : Pars) : Code :=
  if up then altC (spec n up P) 51 (restOf n up sis P) (deep .fst) (deep (atC [true, false, true, true])) else restOf n up sis P
def shaC (n : ℕ) (up sis : Bool) (P : Pars) (test : Code) : Code :=
  topC 3 6657 test (progC (cx up) 0 (prog n up sis P)) (mainC (spec n up P) 51 (altOf n up sis P))
variable {x} {n : ℕ} {up sis : Bool} {P : Pars}

theorem led_most (h : x.ρ ∈ Rime.rows) (i : Party x.G) : (dealtBy i).length ≤ most x.ρ.n := by
  have u : ((dealtBy i).map Subtype.val).toFinset ⊆ powersetCard (x.ρ.t - 1) (univ.erase i) := fun S hS => by
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hS)
    have g : dealer C = some i := by simpa using (List.mem_filter.1 hC).2
    have : i ∉ C.1 := by simpa using List.find?_some g
    exact mem_powersetCard.2 ⟨fun j hj => mem_erase.2 ⟨fun e => this (e ▸ hj), mem_univ j⟩, C.2⟩
  have := card_le_card u
  have d : (dealtBy i).Nodup := (Rime.Keygen.Shell.On.nodup_parts x.G).filter _
  rw [List.toFinset_card_of_nodup (d.map Subtype.val_injective), List.length_map,
    card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
  exact this.trans ((by decide : ∀ ρ ∈ Rime.rows, (ρ.n - 1).choose (ρ.t - 1) ≤ most ρ.n) _ h)
theorem pars_ok (h : x.ρ ∈ Rime.rows) : (pars x).Ok x.ρ.n := by
  have r := row_small h
  have m : 1 ≤ most x.ρ.n := by unfold most; split <;> omega
  refine ⟨⟨by omega, r.1⟩, x.W.h.2, fun j => ?_⟩
  have s (i : Party x.G) : (sent (G := x.G) x.dl i).length ≤ most x.ρ.n := (List.length_filter_le ..).trans (led_most h x.dl)
  simp only [pars, partyOf]; split_ifs with c e
  · exact ⟨by omega, max_le m (s _), (List.idxOf_lt_length_of_mem e).trans_le (s _)⟩
  · exact ⟨by omega, max_le m (s _), m⟩
  · omega
theorem cor_count (f : Bound.Fit (G := x.G) x.U x.dl) (h : x.ρ ∈ Rime.rows) : progN (prog n up sis (pars x)) ≤ if up then x.ρ.t - 1 else 0 := by
  have c : #x.W.C ≤ x.ρ.t - 1 := (card_le_card f.sub).trans x.U.2.le
  have e : progN (prog n up sis (pars x)) = ∑ j ∈ range 5, if up && (pars x).cor j then 1 else 0 := by
    have w (b e) : (when b e).calls = 0 := by cases b <;> rfl
    have d (j) : (digLine up (pars x) j).calls = if up && (pars x).cor j then 1 else 0 := by unfold digLine; cases up && (pars x).cor j <;> rfl
    simp only [progN, prog, padLine, dealLine, List.map, List.sum_cons, List.sum_nil, w, d, show ∀ e, (Line.set e).calls = 0 from fun _ => rfl, sum_range_succ, range_zero, sum_empty]; omega
  rw [e, ← card_filter]
  cases up; · simp
  refine le_trans (card_le_card_of_injOn (t := x.W.C.image Fin.val) id (fun j hj => ?_) fun _ _ _ _ => id) (card_image_le.trans c)
  simp only [pars, partyOf, coe_filter, Set.mem_ofPred_eq, Bool.true_and] at hj
  split_ifs at hj with q
  exacts [mem_coe.2 (mem_image.2 ⟨⟨j, q⟩, by simpa using hj.2, rfl⟩), by simp at hj]

theorem lit_ok {y : Bytes} {m : ℕ} (h : y.length = m) : body y < 2 ^ (8 * m) := h ▸ body_lt y
theorem head_len {s : String} (l : ℕ) (h : s.length ≤ 26 := by decide) : (headOf s l).length = 72 := by
  rw [headOf, List.length_append, padded_len h, le64_length]
theorem le16_len (k : ℕ) : (le16 k).length = 2 := rfl
theorem mid_len (j k : ℕ) : (mid j k).length = 18 := by simp only [mid, List.length_append, le64_length, le16_len]
theorem prog_ok (o : P.Ok n) : ProgOk keyBitsOf 0 (prog n up sis P) := by
  have a (s l) (h : s.length ≤ 26) : body (headOf s l) < 2 ^ 576 := lit_ok (head_len l h)
  have b (j k) : body (mid j k) < 2 ^ 144 := lit_ok (mid_len j k)
  have c (j) : body (le64 j) < 2 ^ 64 := lit_ok (le64_length j)
  have d (j) : body (le16 j) < 2 ^ 16 := lit_ok (le16_len j)
  have e (j k) : body (le64 j ++ le16 k) < 2 ^ 80 ∧ body (le16 j ++ le64 k) < 2 ^ 80 :=
    ⟨lit_ok (m := 10) (by simp only [List.length_append, le64_length, le16_len]), lit_ok (m := 10) (by simp only [List.length_append, le64_length, le16_len])⟩
  have f (b : Bool) : b.toNat < 2 ^ 1 := by cases b <;> decide
  have l0 := o.len 0; have l1 := o.len 1; have l2 := o.len 2; have l3 := o.len 3; have l4 := o.len 4; have := o.h
  obtain ⟨h1, h2⟩ := o.row
  interval_cases n <;> cases up <;> cases sis <;>
    simp (decide := true) only [prog, ProgOk, when, off, digLine, dealLine, padLine, Line.Ok, ands, ors, and', or', not', picks, cat, agrees, X.Ok, fld, top, pk, past, len,
      cst, partyIs, coinAt, flag, List.range_succ, List.range_zero, List.map, List.foldr, List.nil_append, List.cons_append, most, cutAt, keyBitsOf, if_true, if_false,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, a, b, c, d, e, f, Nat.reduceMul, true_and, and_true, false_implies, Nat.reduceAdd,
      Nat.reduceSub] at * <;> omega
theorem prog_erase (h : 2 ≤ n ∧ n ≤ 5) : (prog n up sis P).map Line.erase = (prog n up sis .zero).map Line.erase := by
  obtain ⟨h1, h2⟩ := h
  interval_cases n <;> cases up <;> cases sis <;>
    simp only [prog, when, off, digLine, dealLine, padLine, ands, ors, and', or', not', picks, cat, agrees, fld, top, pk, past, len, cst, partyIs, coinAt, flag,
      List.range_succ, List.range_zero, List.map, List.foldr, List.nil_append, List.cons_append, if_true, if_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, Line.erase, X.erase, apply_ite Line.erase]
end Rime.Counted.Answers
