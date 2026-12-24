import Quantum.Proof.WalkChainRuleCut
import Rime.Counted.Proof.Answers.XLay
import Rime.Counted.Proof.Library.Answers.BitsPick
import Rime.Counted.Proof.Library.Game.Answer
import Rime.Counted.Proof.Library.Game.Open
import Rime.Counted.Proof.Library.MainLow
import Rime.Counted.Proof.Library.Potential.Kept
import Rime.Counted.Proof.Library.Replies.Answer
import Rime.Counted.Proof.Library.Replies.Lead
open Common Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2100
namespace Rime.Counted.Answers
open Cost.Val Shared.Games Shared.GamesRime Function Cost.Flat Cost.Circuit.Lazy
open Cost.Circuit
open Rime.Counted.Library.Programs.Ans (ex_yes ex_no)

inductive Line | set (e : X) | dig (use : Bool) (f e : X)
abbrev digC : Code := by' .low (.keep 3) 512
variable (C : Cx) (K : Wd) (kw : ℕ → ℕ) (Γ : ℕ → ℕ × ℕ)
def Line.code (D : ℕ) : Line → Code
  | set e => e.code C D | dig false .. => .num 0
  | dig true f e => .ite (f.code C D) (.comp digC (by' .add (by' .low (e.code C D) 1488) (2 ^ 1488))) (.num 0)
def Line.Ok (D : ℕ) : Line → Prop | set e => e.Ok kw D | dig _ f e => f.Ok kw D ∧ e.Ok kw D ∧ D ≤ 16
def Line.w : Line → ℕ × ℕ | set e => (e.w K Γ, e.s K Γ) | dig _ f _ => (if f.w K Γ = 0 then 0 else 512, 0)
def perDig : ℕ := 11700
def Line.slim : Line → Bool | set e => e.slim K Γ | dig _ f e => f.slim K Γ && e.slim K Γ && f.w K Γ + e.w K Γ < 2 ^ 30 &&
  (f.w K Γ = 0 || e.u K Γ 16 + e.s K Γ + f.w K Γ + 5700 ≤ perDig)
def Line.u (D : ℕ) : Line → ℕ | set e => e.u K Γ D | dig _ f e => f.u K Γ D + 2
def Line.r : Line → ℕ × ℕ | set e => e.r K Γ | dig _ f e => f.r K Γ + e.r K Γ
def Line.calls : Line → ℕ | dig true .. => 1 | _ => 0
def Line.dead : Line → Bool | dig _ f _ => f.w K Γ = 0 | _ => true
def Line.steps (D : ℕ) : Line → ℕ | set e => e.steps K Γ D | dig _ f e => f.steps K Γ D + e.steps K Γ D + e.w K Γ + 4600
def progC : ℕ → List Line → Code | _, [] => .id | D, s :: l => .comp (progC (D + 1) l) (.pair (s.code C D) .id)
def ProgOk : ℕ → List Line → Prop | _, [] => True | D, s :: l => s.Ok kw D ∧ ProgOk (D + 1) l
def fits : ℕ → List Line → Bool
  | _, [] => true | D, s :: l => s.slim K Γ && (s.w K Γ).1 ≤ (Γ D).1 && (s.w K Γ).2 ≤ (Γ D).2 && fits (D + 1) l
def progU : ℕ → List Line → ℕ | _, [] => 1 | D, s :: l => s.u K Γ D + 3 + progU (D + 1) l
def progR (l : List Line) : ℕ × ℕ := (l.map (·.r K Γ)).sum
def progN (l : List Line) : ℕ := (l.map (·.calls)).sum
def progSteps : ℕ → List Line → ℕ | _, [] => 1 | D, s :: l => s.steps K Γ D + 3 + progSteps (D + 1) l
variable {C K kw Γ}

theorem X.u_le {D D' : ℕ} (h : D ≤ D') (e : X) : e.u K Γ D ≤ e.u K Γ D' := by induction e <;> simp only [u] <;> (try split_ifs) <;> omega
section
variable {L : Lent} {a g D : ℕ} {T : Shape → Prop} (H : Lays L a g C K kw T) (h : Gp L a g digC (Num 1490 1490) (Num 512 0) (2100 + 2 * g))
include H h
theorem Line.lay : ∀ s : Line, s.Ok kw D → s.slim K Γ → Gp L a g (s.code C D) (stackP Γ T D) (Num (s.w K Γ).1 (s.w K Γ).2)
    (s.u K Γ D + reads a (s.r K Γ) + if s.dead K Γ then 0 else (2 * g + perDig) * s.calls)
  | set e, o, z => (e.lay H o z).gp fun _ => by simp only [u, r]; omega
  | dig false f e, o, z => (gp_num.into fun _ e => e ▸ num_zero).gp fun _ => by simp only [u]; omega
  | dig true f e, o, z => by
    simp only [slim, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at z
    have x := f.lay (Γ := Γ) H o.1 z.1.1.1
    have y : Gp L a g (.num 0) (stackP Γ T D) (Num 0 0) 1 := gp_num.into fun _ e => e ▸ num_zero
    simp only [w, u, r, dead, calls, decide_eq_true_eq, reads_add]
    split_ifs with c
    · exact (lp_no (c ▸ x) y).gp fun _ => by omega
    · have s1 : Nat.size 1488 = 11 := by decide +kernel
      have k := gp_top (gp_by (e.lay H o.2.1 z.1.1.2) (gt_lowBy (i := 1488))) (min_le_right ..) (by omega)
      refine ((lp_ite x (k.then h) y).into fun _ y => y.mono (by omega) (by split_ifs <;> omega)).gp fun d => ?_
      have := cut_most d (max 512 0 + 1); have := z.2.resolve_left c; have := e.u_le (K := K) (Γ := Γ) o.2.2
      omega
theorem prog_lay : ∀ (l : List Line) D, ProgOk kw D l → fits K Γ D l → Gp L a g (progC C D l) (stackP Γ T D) (stackP Γ T (D + l.length))
    (progU K Γ D l + reads a (progR K Γ l) + if l.all (·.dead K Γ) then 0 else (2 * g + perDig) * progN l)
  | [], D, _, _ => lp_id.gp fun _ => by simp only [progU]; omega
  | s :: l, D, o, z => by
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at z
    have x := ((s.lay H h o.1 z.1.1.1).into fun _ y => y.mono z.1.1.2 z.1.2).with (lp_id.gp fun _ => le_rfl)
    rw [List.length_cons, show D + (l.length + 1) = D + 1 + l.length by omega]
    refine (Lp.then (Q := stackP Γ T (D + 1)) x (prog_lay l (D + 1) o.2 z.2)).gp fun _ => ?_
    simp only [progU, progR, progN, List.map_cons, List.sum_cons, reads_add, List.all_cons, Bool.and_eq_true, Nat.mul_add]
    split_ifs <;> simp_all <;> omega
end

variable {Q : Type} {R : Q → Type} (hash : ℕ → Prog Q R ℕ) (av : ℕ → ℕ) (tv : ℕ → ℕ → ℕ)
def Line.play (σ : ℕ → ℕ) : Line → Prog Q R ℕ
  | set e => pure (e.val σ av tv) | dig use f e => if use ∧ f.val σ av tv ≠ 0 then hash (e.val σ av tv % 2 ^ 1488) else pure 0
def play : ℕ → List Line → (ℕ → ℕ) → Prog Q R (ℕ → ℕ) | _, [], σ => pure σ | D, s :: l, σ => (s.play hash av tv σ).bind fun v => play (D + 1) l (update σ D v)
variable {hash av tv} {E : Library} {J : Port Q R} {tail : Val} {τ D : ℕ} {σ : ℕ → ℕ}
theorem stack_update (v : ℕ) {D' : ℕ} : ∀ {D}, D ≤ D' → stack (update σ D' v) tail D = stack σ tail D
  | 0, _ => rfl | D + 1, h => by rw [stack, stack, update_of_ne (by omega), stack_update v (by omega)]
theorem ex_of {α : Type} {v w : Val} {c : Code} {n : ℕ} {x : α} {r : _root_.Cost.Rep α} (h : To E v c w n) (e : r x w) : _root_.Cost.Ex E 0 J v (pure x) r c n :=
  Ex.pure (h := h.ev e)
theorem ex_from {α : Type} {v w : Val} {c c' : Code} {m n : ℕ} {p : Prog Q R α} {r : _root_.Cost.Rep α} (h : To E v c' w m) (h' : _root_.Cost.Ex E 0 J w p r c n) :
    _root_.Cost.Ex E 0 J v p r (.comp c c') (m + n + 1) := let ⟨_, a, b⟩ := h; (h'.after b).mono (fun _ _ => id) (by omega)
theorem ex_if {α : Type} {v : Val} {b c c' : Code} {i m n : ℕ} {p : Prog Q R α} {r : _root_.Cost.Rep α} (h : To E v b (num i) m) (e : i ≠ 0) (h' : _root_.Cost.Ex E 0 J v p r c n) :
    _root_.Cost.Ex E 0 J v p r (.ite b c c') (m + n + 1) := let ⟨_, a, q⟩ := h; (ex_yes q (fun u => e (num.inj u)) h').mono (fun _ _ => id) (by omega)
theorem ex_else {α : Type} {v : Val} {b c c' : Code} {m n : ℕ} {p : Prog Q R α} {r : _root_.Cost.Rep α} (h : To E v b (num 0) m) (h' : _root_.Cost.Ex E 0 J v p r c' n) :
    _root_.Cost.Ex E 0 J v p r (.ite b c c') (m + n + 1) := let ⟨_, a, q⟩ := h; (ex_no q h').mono (fun _ _ => id) (by omega)
theorem ex_beside {α β : Type} {v : Val} {c c' : Code} {m n : ℕ} {p : Prog Q R α} {k : α → Prog Q R β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β}
    (h : _root_.Cost.Ex E 0 J v p r c m) (h' : ∀ x w, r x w → _root_.Cost.Ex E 0 J (pair w v) (k x) r' c' n) : _root_.Cost.Ex E 0 J v (p.bind k) r' (.comp c' (.pair c .id)) (m + n + 3) := ⟨by
  simp only [run]
  refine (congrArg _ (bind_bind ..)).mpr (h.out.bind fun x y g q => ?_)
  exact (h' x y.1 q.1).out.right _ fun _ _ _ u => ⟨u.1, by have := u.2; have := q.2; simp only; omega⟩⟩
theorem ex_behind {α β : Type} {v u : Val} {b c c' : Code} {j m n : ℕ} {p : Prog Q R α} {k : α → Prog Q R β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} (B : To E v b u j)
    (h : _root_.Cost.Ex E 0 J v p r c m) (h' : ∀ x w, r x w → _root_.Cost.Ex E 0 J (pair u w) (k x) r' c' n) : _root_.Cost.Ex E 0 J v (p.bind k) r' (.comp c' (.pair b c)) (j + m + n + 2) := ⟨by
  obtain ⟨i, hi, e⟩ := B
  simp only [run, e]
  change Sim _ _ _ _ (Prog.bind (Prog.bind (run E c v) _) _)
  refine (congrArg _ (bind_bind ..)).mpr (h.out.bind fun x y g q => ?_)
  exact (h' x y.1 q.1).out.right _ fun _ _ _ u => ⟨u.1, by have := u.2; have := q.2; simp only; omega⟩⟩
def numOf (w : ℕ) : _root_.Cost.Rep ℕ := fun x v => v = num x ∧ x.size ≤ w
variable (H : Reads E C K kw av tv tail) (h : ∀ u < 2 ^ 1488, _root_.Cost.Ex E 0 J (num (u + 2 ^ 1488)) (hash u) (numOf 512) digC τ)
include H h
theorem Line.run (hσ : ∀ l < D, (σ l).size ≤ (Γ l).1) : ∀ s : Line, s.Ok kw D →
    _root_.Cost.Ex E 0 J (stack σ tail D) (s.play hash av tv σ) (numOf (s.w K Γ).1) (s.code C D) (s.steps K Γ D + τ * s.calls)
  | set e, o => (ex_of (e.run H hσ o) ⟨rfl, e.size H hσ o⟩).mono (fun _ _ => id) (by simp only [steps]; omega)
  | dig false f e, o => by
    rw [Line.play, if_neg (by simp)]; exact (ex_of (To.lit 0) ⟨rfl, Nat.zero_le _⟩).mono (fun _ _ => id) (by simp only [steps, Nat.size_zero]; omega)
  | dig true f e, o => by
    have x := f.run H hσ o.1
    rw [Line.play]; split_ifs with c
    · have lt := Nat.mod_lt (e.val σ av tv) (Nat.two_pow_pos 1488)
      have := e.size H hσ o.2.1; have := f.size H hσ o.1; have := Nat.size_le.2 lt; have s1 : Nat.size 1488 = 11 := by decide +kernel
      have : f.w K Γ ≠ 0 := fun q => c.2 (Nat.size_eq_zero.1 (by omega))
      refine (ex_if x c.2 (ex_from (((e.run H hσ o.2.1).low (.lit 1488)).add (.lit (2 ^ 1488))) (h _ lt))).mono
        (fun _ _ q => by simpa only [w, if_neg this] using q) ?_
      simp only [steps, calls, Nat.size_pow]; omega
    · rw [not_not.1 fun q => c ⟨rfl, q⟩] at x
      exact (ex_else x (ex_of (To.lit 0) ⟨rfl, Nat.zero_le _⟩)).mono (fun _ _ => id) (by simp only [steps, Nat.size_zero]; omega)
end Rime.Counted.Answers
