import Rime.Counted.Proof.Answers.Main
import Rime.Counted.Proof.Answers.Prog
import Rime.Counted.Proof.Library.AnsListKey
open Common Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Answers
open Cost.Val Shared.Games Shared.GamesRime Cost.Flat Cost.Circuit.Lazy
open Cost.Circuit
open Cost.Circuit.Ab (nat kn)
open Rime.Counted.Library.Tables.Ans (lev)

abbrev strC : Code := .comp .snd (.comp .snd .fst)
abbrev preC (K : ℕ) (test : Code) : Code := .pair (.ite (by' .shr strC K) (.num 0) (by' .low strC K)) (.pair test .id)
abbrev topC (j K : ℕ) (test ctrl main : Code) : Code :=
  .comp (.comp (.comp main (.pair (.comp ctrl .fst) .snd)) headed) (.pair (preC K test) (.comp (.keep j) strC))
def short (y K : ℕ) : ℕ := if y / 2 ^ K = 0 then y % 2 ^ K else 0

section
variable {L : Lent} {a g i j k m m' r w K W Y ρ : ℕ} {P Q V X : Shape → Prop} {c test ctrl main : Code} {Φ : ℕ → ℕ} {o : _root_.Cost.Op}
def Str (w : ℕ) (t : Shape) : Prop := t = .cell w (.known (num 0)) (.known (num 0))
abbrev In (j w : ℕ) (V : Shape → Prop) : Shape → Prop := Nd (Nd (Is 0) (Nd (Is j) (Str w))) V
abbrev Tail (j w Y : ℕ) (V : Shape → Prop) : Shape → Prop := Nd (Reg 1 512) (Nd (Num Y 0) (Nd (Num 1 1) (In j w V)))
theorem gp_fst : Gp L a g .fst (Nd P Q) P 1 := lp_fst.gp fun _ => le_rfl
theorem gp_snd : Gp L a g .snd (Nd P Q) Q 1 := lp_snd.gp fun _ => le_rfl
theorem gp_id : Gp L a g .id P P 1 := lp_id.gp fun _ => le_rfl
theorem gp_str : Gp L a g strC (In j w V) (Str w) 5 := (gp_fst.then gp_snd).then gp_snd
theorem gp_onStr {u s : ℕ} (h : Gp L a g c P (Str w) m) (H : Gt L a g (.op o) (.node (Ab.nat w 0) (kn (num i))) (Ab.nat u s) k)
    (h1 : o ≠ .get := by nofun) (h2 : o ≠ .put := by nofun) : Gp L a g (by' o c i) P (Num u s) (m + k + 3) :=
  ((h.with gp_num).then (.of (.of H) (fun t q => ⟨q.1, by rw [show t.left = _ from q.2.1]; exact ⟨le_rfl, rfl, rfl⟩, q.2.2⟩) fun _ _ _ e => op_num e h1 h2)).gp fun _ => by omega
theorem gp_pre (hK : K < 2 ^ 20) (hY : min w K ≤ Y) (h : Gp L a g test (In j w V) (Num 1 1) m) :
    Gp L a g (preC K test) (In j w V) (Nd (Num Y 0) (Nd (Num 1 1) (In j w V))) (m + w + w / 2 ^ 61 + 80) := by
  have := sz hK
  have x := gp_onStr (gp_str (L := L) (a := a) (g := g) (j := j) (w := w) (V := V)) (gt_shrBy (i := K))
  have y := gp_onStr (gp_str (L := L) (a := a) (g := g) (j := j) (w := w) (V := V)) (gt_lowBy (i := K))
  refine (Lp.with (m := w + w / 2 ^ 61 + 76) ?_ (h.with gp_id)).gp fun _ => by omega
  by_cases c : w ≤ K
  · exact ((lp_no (Nat.sub_eq_zero_of_le c ▸ x) y).into fun _ q => q.mono hY (by omega)).gp fun _ => by omega
  · exact ((lp_ite x (gp_num.into (Q' := Num 0 0) fun _ e => e ▸ num_zero) y).into fun _ q => q.mono (by omega) (by simp)).gp fun d => by
      have := cut_most d (max 0 (min w K) + 1); omega
theorem Str.whole {t : Shape} (h : Str w t) : t.whole ≤ w + 5 + w / 2 ^ 64 ∧ t.size ≤ max (w + 1) 3 := by
  subst h; simp only [Shape.whole, Shape.reads, Shape.text, Shape.size, Val.size, Need.cut, Need.fst, Need.snd, Nat.size_zero]; omega
theorem pz_top (hK : K < 2 ^ 20) (hY : min w K ≤ Y) (hW : W < 2 ^ 30) (h : Gp L a g test (In j w V) (Num 1 1) m)
    (hc : Pz L a g (.keep i) (Str w) (Reg W W) W fun n => w + 5 + w / 2 ^ 64 + min n (W + 1) + 2 + spent g (max (w + 1) 3) ρ W n)
    (h₁ : Gp L a g ctrl (Tail j w Y V) X m') (h₂ : Rz L a g main (Nd X (Reg W W)) Q k Φ W id) :
    Pz L a g (topC i K test ctrl main) (In j w V) Q k fun n => Φ n + m + m' + 2 * w + w / 2 ^ 60 + 140 + max n 513 + spent g (max (w + 1) 3) ρ W (max n 513) :=
  (rz_with (rz_headed (rz_first h₂ h₁) (by omega)) (gp_pre hK hY h) (Rz.after gp_str hc)).le le_rfl fun n => ⟨by simp only [id]; omega, le_rfl⟩
theorem Pz.ends {t : Shape} (H : Pz L a g c P Q k Φ) (ht : P t) (hk : k ≤ W + 1) (hρ : 2 ≤ ρ) : ∃ x ∈ lay L a g c t, ∀ d : Need, ∃ n,
    n ≤ ρ * ((d.cut W + ρ - 2) / ρ) + 3 ∧ (min n W + ρ - 2) / ρ ≤ (d.cut W + ρ - 2) / ρ ∧ x.pre + (x.back d).1 ≤ Φ n := by
  obtain ⟨F, N, h1, h2⟩ := H
  obtain ⟨x, k1, -, k3⟩ := h1 t ht
  refine ⟨x, k1, fun d => ⟨lev d k, ?_, ?_, (k3 d d (Lazy.le_refl d)).1.trans (h2 d _ le_rfl).1⟩⟩
  · have := Nat.div_add_mod (d.cut W + ρ - 2) ρ; have := Nat.mod_lt (d.cut W + ρ - 2) (show 0 < ρ by omega)
    cases d <;> simp only [lev, Need.cut] at * <;> omega
  · by_cases c : lev d k ≤ 1
    · rw [Nat.div_eq_of_lt (by omega)]; exact Nat.zero_le _
    · exact Nat.div_le_div_right (by cases d <;> simp only [lev, Need.cut] at * <;> omega)
theorem spent_le {z n p : ℕ} (h : (min n W + ρ - 2) / ρ ≤ p) : spent g z ρ W n ≤ g * ((z - 1) / 1088 + 1 + (p - 1)) := by
  unfold spent; split_ifs; exacts [Nat.zero_le _, Nat.mul_le_mul_left g (by omega)]
theorem spent_head {z n p : ℕ} (h : (min n W + ρ - 2) / ρ ≤ p) (hρ : 600 ≤ ρ) : spent g z ρ W (max n 513) ≤ g * ((z - 1) / 1088 + 1 + (p - 1)) := by
  refine (spent_le (p := max p 1) ?_).trans (Nat.mul_le_mul_left g (by omega))
  by_cases c : n ≤ 513
  · exact (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))).trans (le_max_right p 1)
  · rw [max_eq_left (by omega)]; omega
end

variable {Q : Type} {R : Q → Type} {E : Library} {J : Port Q R} {v : Val} {i j y K T W m m' n τ : ℕ} {test ctrl main : Code}
def tailV (d y T j y₀ : ℕ) (v : Val) : Val := pair (num d) (pair (num y) (pair (num T) (pair (pair (num 0) (pair (num j) (num y₀))) v)))
theorem ex_top {α β γ : Type} {p : Prog Q R α} {f : α → ℕ} {q : α → Prog Q R β} {k : α → β → Prog Q R γ} {r : α → _root_.Cost.Rep β} {r' : _root_.Cost.Rep γ} (hK : K < 2 ^ 20)
    (h : To E (pair (pair (num 0) (pair (num j) (num y))) v) test (num T) m) (hc : _root_.Cost.Ex E 0 J (num y) p (fun o w => w = num (f o) ∧ (f o).size ≤ W) (.keep i) τ)
    (h₁ : ∀ o, _root_.Cost.Ex E 0 J (tailV (f o % 2 ^ 512) (short y K) T j y v) (q o) (r o) ctrl m') (h₂ : ∀ o x w, (f o).size ≤ W → r o x w → _root_.Cost.Ex E 0 J (pair w (num (f o))) (k o x) r' main n) :
    _root_.Cost.Ex E 0 J (pair (pair (num 0) (pair (num j) (num y))) v) (p.bind fun o => (q o).bind (k o)) r' (topC i K test ctrl main) (τ + m + m' + n + 2 * y.size + W + 160) := by
  have := sz hK
  have Y : To E (pair (pair (num 0) (pair (num j) (num y))) v) strC (num y) 5 := .now rfl
  have pre : To E (pair (pair (num 0) (pair (num j) (num y))) v) (.ite (by' .shr strC K) (.num 0) (by' .low strC K)) (num (short y K)) (2 * y.size + 100) := by
    unfold short; split_ifs with c
    · exact (To.no (c ▸ Y.shr (.lit K)) (Y.low (.lit K))).le (by omega)
    · exact (To.yes (Y.shr (.lit K)) (fun e => c (num.inj e)) (.lit 0)).le (by simp only [Nat.size_zero]; omega)
  refine (ex_behind (n := m' + n + W + 40) (pre.pair (h.pair (.now (j := 1) rfl))) (ex_from Y hc) ?_).mono (fun _ _ => id) (by omega)
  rintro o _ ⟨rfl, ho⟩
  have s : Nat.size 512 = 10 := by decide +kernel
  refine (ex_from (((to_snd.low (.lit 512)).pair to_fst).pair to_snd) (n := m' + n + 5) ⟨?_⟩).mono (fun _ _ => id) (by omega)
  rw [run, run]
  refine (congrArg _ (bind_bind ..)).mpr ((ex_from (to_fst (y := num (f o))) (h₁ o)).out.bind fun x z g u => ?_)
  exact (h₂ o x z.1 ho u.1).out.right _ fun _ _ _ e => ⟨e.1, by have := e.2; have := u.2; simp only; omega⟩
end Rime.Counted.Answers
