import Rime.Counted.Proof.Answers.Ctrl
import Rime.Counted.Proof.Answers.Top
import Rime.Counted.Proof.Bytes.Typed
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
open Common Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 7000
namespace Rime.Counted.Answers
open Classical Cost.Val Function Shared.Games Shared.GamesRime Cost.Flat
open Rime.Encoding (le16 le64)
variable {av σ kw hv : ℕ → ℕ} {tv : ℕ → ℕ → ℕ}

variable (av tv) in
def Obeys (D : ℕ) (l : List Line) (σ : ℕ → ℕ) : Prop := ∀ i (h : i < l.length) e, l[i] = .set e → σ (D + i) = e.val σ av tv
theorem sig_obeys {l D} (o : ProgOk kw D l) : Obeys av tv D l (sig hv av tv D l σ) := fun i h e q => by rw [sig_at l D σ o i h, q]; rfl
section
variable {Q : Type} {R : Q → Type} {hash : ℕ → Prog Q R ℕ} {E : Library} {J : Port Q R} {tail : Val} {τ : ℕ} {C : Cx} {K : Wd} {Γ : ℕ → ℕ × ℕ}
theorem prog_run' (H : Reads E C K kw av tv tail) (h : ∀ u < 2 ^ 1488, _root_.Cost.Ex E 0 J (num (u + 2 ^ 1488)) (hash u) (numOf 512) digC τ) :
    ∀ (l : List Line) D σ, ProgOk kw D l → fits K Γ D l → (∀ l < D, (σ l).size ≤ (Γ l).1) →
    _root_.Cost.Ex E 0 J (stack σ tail D) (play hash av tv D l σ) (fun σ' w => (w = stack σ' tail (D + l.length) ∧ ∀ i < D + l.length, (σ' i).size ≤ (Γ i).1) ∧
                  (∀ i < D, σ' i = σ i) ∧ Obeys av tv D l σ') (progC C D l) (progSteps K Γ D l + τ * progN l)
  | [], D, σ, _, _, hσ => (ex_of (To.now (j := 1) rfl) ⟨⟨rfl, hσ⟩, fun _ _ => rfl, fun _ h => nomatch h⟩).mono (fun _ _ => id) (by simp only [progSteps]; omega)
  | s :: l, D, σ, o, z, hσ => by
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at z
    rw [List.length_cons, show D + (l.length + 1) = D + 1 + l.length by omega]
    have run : _root_.Cost.Ex E 0 J (stack σ tail D) (s.play hash av tv σ) (fun v w => numOf (s.w K Γ).1 v w ∧ ∀ e, s = .set e → v = e.val σ av tv) (s.code C D)
        (s.steps K Γ D + τ * s.calls) := by
      cases s with
      | set e => exact (ex_of (e.run H hσ o.1) ⟨⟨rfl, e.size H hσ o.1⟩, fun _ q => by cases q; rfl⟩).mono (fun _ _ => id) (by simp only [Line.steps]; omega)
      | dig => exact (Line.run H h hσ _ o.1).mono (fun _ _ q => ⟨q, fun _ e => nomatch e⟩) le_rfl
    refine (ex_beside run fun v w q => ?_).mono (fun _ _ => id)
      (show _ + (progSteps K Γ (D + 1) l + τ * progN l) + 3 ≤ _ by simp only [progSteps, progN, List.map_cons, List.sum_cons, Nat.mul_add]; omega)
    have := prog_run' H h l (D + 1) (update σ D v) o.2 z.2 fun i hi => by
      by_cases c : i = D
      · rw [c, update_self]; exact q.1.2.trans z.1.1.2
      · rw [update_of_ne c]; exact hσ i (by omega)
    rw [stack, update_self, stack_update v le_rfl, ← q.1.1] at this
    refine this.mono (fun σ' _ u => ?_) le_rfl
    have low (i) (hi : i < D) : σ' i = σ i := (u.2.1 i (by omega)).trans (update_of_ne (by omega) ..)
    refine ⟨u.1, low, fun | 0, _, e, c => ?_ | i + 1, hi, e, c => ?_⟩
    · have c : s = .set e := c
      subst c
      exact (u.2.1 D (by omega)).trans ((update_self ..).trans ((q.2 e rfl).trans (e.val_congr (fun i hi => (low i hi).symm) o.1)))
    · rw [show D + (i + 1) = D + 1 + i by omega]; exact u.2.2 i (by simpa using hi) e c
end

theorem when_set (b : Bool) (e : X) : when b e = .set (if b then e else .lit 0 0) := by cases b <;> rfl
theorem yes_when {b : Bool} {e : X} : Yes av tv σ (if b then e else .lit 0 0) ↔ b ∧ Yes av tv σ e := by cases b <;> simp [yes_zero]
theorem val_when {b : Bool} {e : X} : (if b then e else .lit 0 0 : X).val σ av tv = if b then e.val σ av tv else 0 := by cases b <;> rfl
theorem val_fld (a m) : (fld a m).val σ av tv = slice (σ 0) a m := rfl
theorem yes_len {k} : Yes av tv σ (len k) ↔ σ 0 / 2 ^ (8 * k) = 1 := yes_is
theorem yes_cst {a m y} : Yes av tv σ (cst a m y) ↔ slice (σ 0) a m = body y := yes_is
theorem yes_party {j} : Yes av tv σ (partyIs j) ↔ slice (σ 0) 144 2 = body (le16 (j + 1)) := yes_is
theorem yes_past {a} : Yes av tv σ (past a) ↔ σ 0 / 2 ^ (8 * a) ≠ 0 := Iff.rfl
theorem picks_one {d v} : ∀ {l : List (X × X)}, (∃ p ∈ l, Yes av tv σ p.1) → (∀ p ∈ l, Yes av tv σ p.1 → p.2.val σ av tv = v) → (picks l d).val σ av tv = v
  | p :: l, e, h => val_ite.trans (by
    split_ifs with c
    · exact h p (by simp) c
    · exact picks_one (by simpa [c] using e) fun q hq => h q (by simp [hq]))
variable {n : ℕ} {up sis : Bool} {P : Pars} (O : Obeys av tv 0 (prog n up sis P) σ)
include O
theorem lv (i : ℕ) (e : X) (h : i < 51 := by decide) (q : (prog n up sis P)[i]'h = .set e := by first | rfl | exact when_set ..) : σ i = e.val σ av tv := by
  have := O i h e q; rwa [Nat.zero_add] at this
theorem lvY (i : ℕ) (e : X) (h : i < 51 := by decide) (q : (prog n up sis P)[i]'h = .set e := by first | rfl | exact when_set ..) : σ i ≠ 0 ↔ Yes av tv σ e := by
  rw [Yes, ← lv O i e h q]
theorem e0 : σ 0 = short (av 1) (cutAt n) := (lv O 0 _).trans rfl
theorem e1 : σ 1 ≠ 0 ↔ σ 0 / 2 ^ (8 * (144 + 32 * n)) = 1 ∧ slice (σ 0) 0 72 = body (headOf "rime/masked-65/dkg/rho" 64) ∧ slice (σ 0) 136 8 = body (le64 (32 * n)) ∧
    slice (σ 0) (144 + 32 * P.h) 32 + 2 ^ 256 = av 7 := (lvY O 1 _).trans (by simp only [ands, yes_and, yes_len, yes_cst, yes_eq]; rfl)
theorem e2 : σ 2 ≠ 0 ↔ up ∧ σ 1 ≠ 0 ∧ slice (σ 0) 72 64 = av 8 % 2 ^ 512 := (lvY O 2 _).trans (by simp only [yes_when, yes_and, yes_var, yes_eq]; rfl)
theorem e3 : σ 3 = if up then body (headOf "rime/masked-65/dkg/coin" 64) + av 5 % 2 ^ 512 * 2 ^ 576 else 0 := (lv O 3 _).trans val_when
theorem e9 : σ 9 ≠ 0 ↔ up ∧ σ 2 ≠ 0 ∧ ∀ j < n, if P.cor j then σ (4 + j) = av (14 + j) % 2 ^ 512 else j ≠ P.h → slice (σ 0) (144 + 32 * j) 32 = av (9 + j) % 2 ^ 256 :=
  (lvY O 9 _).trans (by
    simp only [yes_when, yes_and, yes_var, yes_ands, List.forall_mem_map, List.mem_range, agrees, yes_ite, yes_flag, yes_eq, yes_one, decide_eq_true_eq]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j _ => ?_
    split_ifs <;> simp_all <;> rfl)
theorem e10 : σ 10 ≠ 0 ↔ σ 0 / 2 ^ (8 * 186) = 1 ∧ slice (σ 0) 0 72 = body (headOf "rime/masked-65/dkg/coin" 64) ∧ slice (σ 0) 136 18 = body (mid P.h 32) ∧
    σ 0 / 2 ^ (8 * 154) = av 7 := (lvY O 10 _).trans (by simp only [ands, yes_and, yes_len, yes_cst, yes_eq]; rfl)
theorem e11 : σ 11 ≠ 0 ↔ σ 0 / 2 ^ (8 * 186) = 1 ∧ slice (σ 0) 0 72 = body (headOf "rime/masked-65/piece/key" 32) ∧ slice (σ 0) 104 8 = body (le64 64) ∧
    slice (σ 0) 176 10 = body (le64 2 ++ le16 P.set) := (lvY O 11 _).trans (by simp only [ands, yes_and, yes_len, yes_cst])
theorem e12 : σ 12 ≠ 0 ↔ σ 0 / 2 ^ (8 * 196) ≠ 0 ∧ slice (σ 0) 0 72 = body (headOf "rime/masked-65/dkg/deal" 64) ∧ slice (σ 0) 136 18 = body (mid P.ld 2) :=
  (lvY O 12 _).trans (by simp only [ands, yes_and, yes_past, yes_cst])
theorem e13 {j} (h : j < 5) : σ (13 + j) ≠ 0 ↔ σ 12 ≠ 0 ∧ P.en j ∧ σ 0 / 2 ^ (8 * (164 + 32 * P.len j)) = 1 ∧
    slice (σ 0) 154 10 = body (le16 (j + 1) ++ le64 (32 * P.len j)) := by
  interval_cases j <;> exact (lvY O _ _).trans (by simp only [ands, yes_and, yes_var, yes_flag, yes_is, yes_cst]; rfl)
theorem e18 : σ 18 = if σ 11 ≠ 0 then slice (σ 0) 72 32 else
    (picks ((List.range n).map fun j => (.var (13 + j), .low (.shr (.var 0) (8 * (164 + 32 * P.slot j)) 1312) 256 256)) (.lit 0 0)).val σ av tv :=
  (lv O 18 _).trans (val_ite.trans (by simp only [yes_var]; rfl))
theorem e19 : σ 19 ≠ 0 ↔ ∃ j < n, σ (13 + j) ≠ 0 := (lvY O 19 _).trans (by simp [yes_ors, yes_var])
theorem e20 : σ 20 = if σ 11 ≠ 0 ∨ σ 19 ≠ 0 then tv 0 (σ 18 % 2 ^ 256) else 0 := (lv O 20 _).trans (val_ite.trans (by simp only [yes_or, yes_var]; split_ifs <;> rfl))
theorem e21 : σ 21 ≠ 0 ↔ σ 19 ≠ 0 ∧ σ 20 ≠ 0 := (lvY O 21 _).trans (by simp only [yes_and, yes_not, yes_var, not_not])
theorem e22 : σ 22 ≠ 0 ↔ σ 11 ≠ 0 ∧ σ 20 ≠ 0 := (lvY O 22 _).trans (by simp only [yes_and, yes_not, yes_var, not_not])
theorem e23 : σ 23 ≠ 0 ↔ σ 0 / 2 ^ (8 * 202) = 1 ∧ slice (σ 0) 136 8 = body (le64 2) ∧ slice (σ 0) 146 8 = body (le64 48) :=
  (lvY O 23 _).trans (by simp only [ands, yes_and, yes_len, yes_cst])
theorem e24 : σ 24 ≠ 0 ↔ σ 23 ≠ 0 ∧ slice (σ 0) 0 72 = body (headOf "rime/masked-65/dkg/image" 64) := (lvY O 24 _).trans (by simp only [yes_and, yes_var, yes_cst])
theorem e25 : σ 25 ≠ 0 ↔ up ∧ σ 23 ≠ 0 ∧ slice (σ 0) 0 72 = body (headOf "rime/masked-65/commit" 64) ∧ ∃ j < n, slice (σ 0) 144 2 = body (le16 (j + 1)) :=
  (lvY O 25 _).trans (by simp [yes_when, ands, yes_and, yes_var, yes_cst, yes_ors, yes_party])
theorem e26 {j} (h : j < 5) : σ (26 + j) ≠ 0 ↔ (up ∧ j < n) ∧ σ 24 ≠ 0 ∧ slice (σ 0) 144 2 = body (le16 (j + 1)) := by
  interval_cases j <;> exact (lvY O _ _).trans (yes_when.trans (by simp only [yes_and, yes_var, yes_party, Bool.and_eq_true, decide_eq_true_eq]))
theorem e31 : σ 31 ≠ 0 ↔ σ 24 ≠ 0 ∧ slice (σ 0) 144 2 = body (le16 (P.ld + 1)) ∧ av 19 ≠ 0 ∧ σ 0 / 2 ^ (8 * 154) = av 21 :=
  (lvY O 31 _).trans (by simp only [ands, yes_and, yes_var, yes_party, yes_st, yes_eq]; rfl)
theorem e32 : σ 32 ≠ 0 ↔ σ 31 ≠ 0 ∧ slice (σ 0) 72 64 = av 20 % 2 ^ 512 := (lvY O 32 _).trans (by simp only [yes_and, yes_var, yes_eq]; rfl)
theorem e33 : σ 33 ≠ 0 ↔ up ∧ (∃ j < n, σ (26 + j) ≠ 0) ∧ σ 31 = 0 := (lvY O 33 _).trans (by simp [yes_when, yes_and, yes_ors, yes_var, yes_not])
theorem e34 : σ 34 = if up ∧ av 1 / 2 ^ 6656 = 1 then tv 1 (av 1 % 2 ^ 6656) else 0 :=
  (lv O 34 _).trans (val_when.trans (by rw [val_ite]; simp only [yes_is]; cases up <;> simp <;> rfl))
theorem e35 : σ 35 = σ 34 % 2 ^ 1 := (lv O 35 _).trans rfl
theorem e36 : σ 36 ≠ 0 ↔ sis ∧ av 2 = 0 ∧ σ 35 = 0 := (lvY O 36 _).trans (by simp only [yes_when, yes_and, yes_not, yes_var, yes_st, not_not])
theorem e37 : σ 37 ≠ 0 ↔ σ 35 ≠ 0 ∨ σ 36 ≠ 0 := (lvY O 37 _).trans yes_or
theorem e38 : σ 38 ≠ 0 ↔ σ 9 ≠ 0 ∨ σ 35 ≠ 0 := (lvY O 38 _).trans yes_or
theorem e39 : σ 39 = if up then if σ 9 ≠ 0 then av 3 % 2 ^ 256 + av 4 % 2 ^ 512 * 2 ^ 256 else σ 34 / 2 ^ 1 % 2 ^ 2048 else 0 :=
  (lv O 39 _).trans (val_when.trans (by rw [val_ite]; simp only [yes_var]; rfl))
theorem e40 : σ 40 ≠ 0 ↔ σ 33 ≠ 0 ∨ σ 25 ≠ 0 := (lvY O 40 _).trans yes_or
theorem e41 : σ 41 ≠ 0 ↔ σ 1 ≠ 0 ∨ σ 10 ≠ 0 ∨ σ 21 ≠ 0 ∨ σ 22 ≠ 0 ∨ σ 31 ≠ 0 ∨ σ 40 ≠ 0 := (lvY O 41 _).trans (by simp only [ors, yes_or, yes_var, yes_zero, or_false])
theorem e42 : σ 42 ≠ 0 ↔ up ∧ σ 25 ≠ 0 ∧ slice (σ 0) 72 64 + 2 ^ 512 = av 22 := (lvY O 42 _).trans (by simp only [yes_when, yes_and, yes_var, yes_eq]; rfl)
theorem e43 : σ 43 = av 0 := (lv O 43 _).trans rfl
theorem e44 : σ 44 = if σ 10 ≠ 0 then 2 else if σ 2 ≠ 0 then 6 else if σ 1 ≠ 0 then 3 else if σ 21 ≠ 0 then 4 else if σ 22 ≠ 0 then 5 else if σ 31 ≠ 0 then 8
    else if σ 33 ≠ 0 then 7 else 9 := (lv O 44 _).trans (by simp only [picks, List.foldr, val_ite, yes_var]; split_ifs <;> rfl)
theorem e45 : σ 45 = if σ 2 ≠ 0 then 2 ^ 512 else if σ 22 ≠ 0 then slice (σ 0) 112 64 + 2 ^ 512 else slice (σ 0) 72 64 + 2 ^ 512 :=
  (lv O 45 _).trans (by simp only [picks, List.foldr, val_ite, yes_var]; split_ifs <;> rfl)
theorem e46 : σ 46 = if σ 21 ≠ 0 then (σ 20 - 1) * 2 ^ 3 + (slice (σ 0) 154 2 - 1) else if σ 22 ≠ 0 then σ 20 - 1
    else if σ 31 ≠ 0 ∨ σ 40 ≠ 0 then slice (σ 0) 144 2 - 1 else 0 :=
  (lv O 46 _).trans (by simp only [picks, List.foldr, val_ite, yes_var, yes_or]; split_ifs <;> rfl)
theorem e47 : σ 47 = if σ 2 ≠ 0 then (cat 256 ((List.range n).map fun j => .ite (flag (P.cor j || j = P.h)) (.lit 0 0) (coinAt j)) (.lit 0 0)).val σ av tv +
      ((cat 512 ((List.range n).map fun j => .var (4 + j)) (.lit 0 0)).val σ av tv + 2 ^ (512 * n)) * 2 ^ (256 * n)
    else if σ 1 ≠ 0 then σ 0 / 2 ^ (8 * 144) - av 7 % 2 ^ 256 * 2 ^ (256 * P.h)
    else if σ 21 ≠ 0 then σ 0 / 2 ^ (8 * 164) -
      (picks ((List.range n).map fun j => (.var (13 + j), .shl (.var 18) (256 * P.slot j) (256 * (most n - 1)))) (.lit 0 0)).val σ av tv
    else if σ 40 ≠ 0 then σ 43 + 2 ^ 512 else 1 :=
  (lv O 47 _).trans (by simp only [picks.eq_1 [_, _, _, _], List.foldr, val_ite, yes_var]; split_ifs <;> rfl)
theorem e48 : σ 48 = if up then slice (σ 0) 144 2 - 1 else 0 := (lv O 48 _).trans val_when
theorem e49 : σ 49 = if up then σ 0 / 2 ^ (8 * 154) % 2 ^ 385 else 0 := (lv O 49 _).trans val_when
theorem e50 : σ 50 ≠ 0 ↔ σ 10 ≠ 0 ∨ σ 21 ≠ 0 := (lvY O 50 _).trans yes_or
end Rime.Counted.Answers
