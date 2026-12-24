import Model.Reject.Model
import Model.Smooth.Pmf
import Model.Iface
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

open Skel (Dist prodF setAt)

namespace LawsA
variable {α β γ : Type}

theorem vecE_zero (E : (α → ℝ) → ℝ) (a₀ : α) (F : (Nat → α) → ℝ) : vecE E a₀ 0 F = F (fun _ => a₀) := by
  unfold vecE expPow
  congr 1

theorem vecE_congr (E : (α → ℝ) → ℝ) (a₀ : α) (n : Nat) {F G : (Nat → α) → ℝ}
    (h : ∀ x, (∀ i, n ≤ i → x i = a₀) → F x = G x) : vecE E a₀ n F = vecE E a₀ n G := by
  unfold vecE
  refine expPow_congr E (fun l hl => h _ (fun i hi => ?_))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

noncomputable def bE (F : Bool → ℝ) : ℝ := (F false + F true) / 2

theorem lin_bE : LinExp bE := ⟨fun _ _ => by unfold bE; grind, fun _ _ => by unfold bE; grind⟩

theorem comm_bE : Comm bE := fun β E' h F => by
  have a := h.add (F false) (F true)
  have b := h.smul (1 / 2) (fun b => F false b + F true b)
  show (E' (F false) + E' (F true)) / 2 = E' (fun b => (F false b + F true b) / 2)
  rw [show (fun b => (F false b + F true b) / 2) = fun b => 1 / 2 * (F false b + F true b) by funext b; grind, b, a]
  grind

theorem fairBit_E (g : Bool → Rat) : ofRat (E2E.fairBit.E g) = bE (fun b => ofRat (g b)) := by
  have e : E2E.fairBit.E g = (g false + g true) / 2 := by
    unfold E2E.fairBit
    rw [Dist.E_unif, Skel.lsum_cons, Skel.lsum_cons, Skel.lsum_nil,
      show (([false, true].length : Nat) : Rat) = 2 from rfl]
    grind
  rw [e, Real.ofRat_div, Real.ofRat_add]; rfl

theorem draws_E (n : Nat) (g : (Nat → Bool) → Rat) :
    ofRat ((E2E.draws E2E.fairBit false n).E g) = vecE bE false n (fun b => ofRat (g b)) := by
  unfold E2E.draws
  induction n generalizing g with
  | zero => rw [vecE_zero]; exact congrArg ofRat (Dist.E_pure _ _)
  | succ n ih =>
    rw [prodF_range_succ, ih, vecE_snoc]
    congr 1; funext x
    exact fairBit_E _

def app (a : Nat) (x y : Nat → α) : Nat → α := fun i => if i < a then x i else y (i - a)

theorem vecE_append (E : (α → ℝ) → ℝ) (a₀ : α) (a b : Nat) (F : (Nat → α) → ℝ) :
    vecE E a₀ (a + b) F = vecE E a₀ a (fun x => vecE E a₀ b (fun y => F (app a x y))) := by
  induction b generalizing F with
  | zero =>
    refine vecE_congr E a₀ a (fun x hx => ?_)
    rw [vecE_zero]; congr 1; funext i
    unfold app; split
    · rfl
    · exact hx i (by omega)
  | succ b ih =>
    rw [← Nat.add_assoc, vecE_snoc, ih]
    congr 1; funext x
    rw [vecE_snoc]
    congr 1; funext y; congr 1; funext u; congr 1; funext i
    unfold app upd
    dsimp only
    by_cases h1 : i < a
    · rw [if_neg (by omega), if_pos h1, if_pos h1]
    · by_cases h2 : i = a + b
      · rw [if_pos h2, if_neg h1, if_pos (by omega)]
      · rw [if_neg h2, if_neg h1, if_neg h1, if_neg (by omega)]

theorem upd_cut (n : Nat) (f : Nat → γ) (c d : γ) (f' : Nat → γ) (h1 : ∀ l, l < n → f' l = f l) (h2 : f' n = c) :
    (fun l => if l < n + 1 then f' l else d) = upd (fun l => if l < n then f l else d) n c := by
  funext l
  unfold upd
  dsimp only
  by_cases e : l = n
  · rw [if_pos e, if_pos (by omega), e, h2]
  · rw [if_neg e]
    by_cases h : l < n
    · rw [if_pos (by omega), if_pos h, h1 l h]
    · rw [if_neg (by omega), if_neg h]

theorem upd_lt (x : Nat → α) {n l : Nat} (a : α) (h : l < n) : upd x n a l = x l := if_neg (by omega)
theorem upd_self (x : Nat → α) (n : Nat) (a : α) : upd x n a n = a := if_pos rfl

theorem vecE_map (E : (α → ℝ) → ℝ) (a₀ : α) (ψ : α → γ) (d : γ) (n : Nat) (Φ : (Nat → γ) → ℝ) :
    vecE E a₀ n (fun x => Φ (fun l => if l < n then ψ (x l) else d))
      = vecE (fun F : γ → ℝ => E (fun a => F (ψ a))) d n Φ := by
  induction n generalizing Φ with
  | zero => rw [vecE_zero, vecE_zero]; congr 1
  | succ n ih =>
    rw [vecE_snoc, vecE_snoc, ← ih]
    congr 1; funext x; congr 1; funext a; congr 1
    exact upd_cut n (fun l => ψ (x l)) (ψ a) d _ (fun l hl => by rw [upd_lt x a hl]) (by rw [upd_self])

theorem vecE_pair {E₁ : (α → ℝ) → ℝ} {E₂ : (β → ℝ) → ℝ} (h₁ : LinExp E₁) (h₂ : Comm E₂) (a₀ : α) (b₀ : β)
    (g : α → β → γ) (d : γ) (n : Nat) (Φ : (Nat → γ) → ℝ) :
    vecE E₁ a₀ n (fun x => vecE E₂ b₀ n (fun y => Φ (fun l => if l < n then g (x l) (y l) else d)))
      = vecE (fun F : γ → ℝ => E₁ (fun a => E₂ (fun b => F (g a b)))) d n Φ := by
  induction n generalizing Φ with
  | zero => rw [vecE_zero, vecE_zero, vecE_zero]; congr 1
  | succ n ih =>
    rw [vecE_snoc, vecE_snoc (E := fun F : γ → ℝ => E₁ (fun a => E₂ (fun b => F (g a b)))), ← ih]
    congr 1; funext x
    rw [h₂.vec b₀ n α E₁ h₁ (fun y a => E₂ (fun b => Φ (upd (fun l => if l < n then g (x l) (y l) else d) n (g a b))))]
    congr 1; funext a
    rw [vecE_snoc]
    congr 1; funext y; congr 1; funext b; congr 1
    exact upd_cut n (fun l => g (x l) (y l)) (g a b) d _ (fun l hl => by rw [upd_lt x a hl, upd_lt y b hl])
      (by rw [upd_self, upd_self])

theorem vecE_point (d : γ) (n : Nat) (Φ : (Nat → γ) → ℝ) : vecE (fun F : γ → ℝ => F d) d n Φ = Φ (fun _ => d) := by
  induction n generalizing Φ with
  | zero => exact vecE_zero _ _ _
  | succ n ih =>
    rw [vecE_snoc, ih]
    show Φ (upd (fun _ => d) n d) = _
    congr 1; funext i; unfold upd; split <;> rfl

def cols (a₀ : α) (n m : Nat) (b : Nat → α) : Nat → Nat → α :=
  fun l => if l < n then (fun r => if r < m then b (n * r + l) else a₀) else fun _ => a₀

theorem vecE_cols {E : (α → ℝ) → ℝ} (h₁ : LinExp E) (h₂ : Comm E) (a₀ : α) (n m : Nat) (Φ : (Nat → Nat → α) → ℝ) :
    vecE E a₀ (n * m) (fun b => Φ (cols a₀ n m b)) = vecE (vecE E a₀ m) (fun _ => a₀) n Φ := by
  induction m generalizing Φ with
  | zero =>
    rw [Nat.mul_zero, vecE_zero, show vecE E a₀ 0 = fun F : (Nat → α) → ℝ => F (fun _ => a₀) from funext (vecE_zero E a₀),
      vecE_point]
    congr 1; funext l; unfold cols; split <;> rfl
  | succ m ih =>
    have lin : LinExp (vecE E a₀ m) := by
      have := h₁.pow m
      exact ⟨fun F G => by unfold vecE; exact this.add _ _, fun c F => by unfold vecE; exact this.smul _ _⟩
    rw [show vecE E a₀ (m + 1) = fun F : (Nat → α) → ℝ => vecE E a₀ m (fun c => E (fun a => F (upd c m a)))
        from funext (vecE_snoc a₀ m), ← vecE_pair lin h₂ (fun _ => a₀) a₀ (fun c a => upd c m a) (fun _ => a₀) n Φ,
      ← ih, Nat.mul_succ, vecE_append]
    congr 1; funext x; congr 1; funext y; congr 1; funext l
    unfold cols
    by_cases hl : l < n
    · rw [if_pos hl, if_pos hl, if_pos hl]
      funext r
      unfold upd app
      dsimp only
      by_cases e : r = m
      · rw [if_pos (by omega), if_pos e, e, if_neg (by omega)]; congr 1; omega
      · rw [if_neg e]
        by_cases hr : r < m
        · have : n * (r + 1) ≤ n * m := Nat.mul_le_mul_left n hr
          rw [Nat.mul_succ] at this
          rw [if_pos (by omega), if_pos hr, if_pos (by omega)]
        · rw [if_neg (by omega), if_neg hr]
    · rw [if_neg hl, if_neg hl]

theorem en_congr {s s' : Nat → Int} (h : ∀ r, r < 14 → s r = s' r) {b b' : Nat → Int} (k : ∀ e, e < 7 → b e = b' e) :
    en s (nbOf b) = en s' (nbOf b') := by
  have i : ∀ w, ip14 w s = ip14 w s' := fun w => sumTo_congr (fun r hr => by rw [h r hr])
  unfold en nbOf
  rw [i, i, sumTo_congr k]

def eOfC (c : Nat → Bool) : Int := en (fun r => E2E.sgn (c r)) (nbOf fun e => E2E.bitI (c (14 + e)))
def site (c : Nat → Bool) : Int × Int := (eOfC c, E2E.sgn (c 21))

theorem bE_sgn : (fun F : Int → ℝ => bE (fun u => F (E2E.sgn u))) = sgnR := by
  funext F; show (F (-1) + F 1) / 2 = (F 1 + F (-1)) / 2; grind
theorem bE_bit : (fun F : Int → ℝ => bE (fun u => F (E2E.bitI u))) = bitR := rfl

theorem site_en (H : Int → ℝ) : vecE bE false 21 (fun c => H (eOfC c)) = enR H := by
  have e : enR H = vecE bitR 0 7 (fun bs => vecE sgnR 0 14 (fun sg => H (en sg (nbOf bs)))) := by
    unfold enR vecE; rfl
  have lin : LinExp (vecE bE false 14) := by
    have := lin_bE.pow 14
    exact ⟨fun F G => by unfold vecE; exact this.add _ _, fun c F => by unfold vecE; exact this.smul _ _⟩
  rw [e, ← bE_bit, ← vecE_map bE false E2E.bitI 0 7, show 21 = 14 + 7 from rfl, vecE_append,
    ← comm_bE.vec false 7 _ _ lin (fun y x => H (eOfC (app 14 x y)))]
  congr 1; funext y
  rw [← bE_sgn, ← vecE_map bE false E2E.sgn 0 14]
  congr 1; funext x; congr 1
  refine en_congr (fun r hr => ?_) (fun e he => ?_)
  · unfold app; rw [if_pos hr, if_pos hr]
  · unfold app; rw [if_pos he, if_neg (by omega)]; congr 2; omega

theorem site_law : (fun F : Int × Int → ℝ => vecE bE false 22 (fun c => F (site c)))
    = fun F => enR (fun e => sgnR (fun o => F (e, o))) := by
  funext F
  rw [← site_en, show 22 = 21 + 1 from rfl, vecE_snoc]
  congr 1; funext c
  rw [← bE_sgn]
  show bE _ = bE _
  congr 1; funext u; congr 1
  unfold site
  rw [upd_self]
  congr 1
  exact en_congr (fun r hr => by rw [upd_lt c u (by omega)]) (fun e he => by rw [upd_lt c u (by omega)])

theorem xBlock_congr {o o' e e' : Nat → Int} {j : Nat} (h : o j = o' j) (k : ∀ l, l < 11264 → e l = e' l) :
    xBlock o e j = xBlock o' e' j := by
  unfold xBlock xMixed
  rw [h, sumTo_congr (fun l hl => by rw [k l hl])]

end LawsA
open LawsA

theorem blockLaw_E (g : (Nat → Int) → Rat) : ofRat (E2E.blockLaw.E g) = blockR (fun x => ofRat (g x)) := by
  let Ψ : (Nat → Int × Int) → ℝ := fun z => ofRat (g (xBlock (fun l => (z l).2) (fun l => (z l).1)))
  have r : blockR (fun x => ofRat (g x))
      = vecE (fun F : Int × Int → ℝ => enR (fun e => sgnR (fun o => F (e, o)))) (0, 0) 11264 Ψ := by
    rw [blockR_eq, ← vecE_pair mean_en.toLinExp comm_sgn 0 0 (fun e o => (e, o)) (0, 0) 11264 Ψ]
    refine vecE_congr _ _ _ (fun e he => ?_)
    unfold sgnE
    refine vecE_congr _ _ _ (fun o ho => ?_)
    refine congrArg (fun x => ofRat (g x)) (funext fun j => xBlock_congr ?_ (fun l hl => by dsimp only; rw [if_pos hl]))
    dsimp only
    by_cases hj : j < 11264
    · rw [if_pos hj]
    · rw [if_neg hj]; exact ho j (by omega)
  rw [r, ← site_law, ← vecE_map (vecE bE false 22) (fun _ => false) site (0, 0) 11264 Ψ,
    ← vecE_cols lin_bE comm_bE false 11264 22]
  unfold E2E.blockLaw
  rw [Dist.E_map, draws_E, show 22 * 11264 = 11264 * 22 from Nat.mul_comm _ _]
  refine congrArg (vecE bE false (11264 * 22)) (funext fun b => congrArg (fun x => ofRat (g x)) (funext fun j => ?_))
  by_cases hj : j < 11264
  · rw [if_pos hj]
    unfold E2E.blockOf
    refine xBlock_congr ?_ (fun l hl => ?_)
    · show _ = (if j < 11264 then site (cols false 11264 22 b j) else (0, 0)).2
      rw [if_pos hj]; unfold site cols; rw [if_pos hj]; rfl
    · show _ = (if l < 11264 then site (cols false 11264 22 b l) else (0, 0)).1
      rw [if_pos hl]; unfold site cols eOfC; rw [if_pos hl]
      exact en_congr (fun r hr => by rw [if_pos (show r < 22 by omega)])
        (fun e he => by rw [if_pos (show 14 + e < 22 by omega)])
  · rw [if_neg hj]
    show 0 = (if j < 11264 then site (cols false 11264 22 b j) else (0, 0)).2 * _
    rw [if_neg hj]; exact (Int.zero_mul _).symm

end Rej
