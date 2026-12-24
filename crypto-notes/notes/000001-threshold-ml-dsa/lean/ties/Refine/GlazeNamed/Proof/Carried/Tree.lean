import Refine.GlazeNamed.Proof.Grown
import Refine.GlazeNamed.Proof.Carried.Eval
/-! # The tree of a pool in the text and in the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup} {δ : Type} (N : δ → δ → δ)

theorem fixed_grow (g : (z : Ora₃ Y.G) → z.Ans) (d : ℕ) (x : ℕ → Dig) :
    fixed g (HashTree.grow (fun l r => ora₃ (.tree l r)) d x) = .pure (grown (fun l r => g (.tree l r)) d x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => rw [HashTree.grow, fix_bind, ih, PMF.pure_bind, fix_bind, ih, PMF.pure_bind]; rfl
variable {H : Hash} {T : Dig → Dig → Dig} (hT : ∀ l r, str (T l r) = node H (str l) (str r))
include hT
theorem up_lev (L : List Bytes) (x : ℕ → Dig) (d : ℕ) (hL : L.length = 2 ^ d) (hx : ∀ a < 2 ^ d, L[a]! = str (x a)) (j : ℕ) (hj : j ≤ d) :
    ((up H)^[j] L).length = 2 ^ (d - j) ∧ ∀ a < 2 ^ (d - j), ((up H)^[j] L)[a]! = str (lev T x j a) := by
  induction j with
  | zero => exact ⟨hL, hx⟩
  | succ j ih =>
    obtain ⟨l, e⟩ := ih (by omega)
    have two : 2 ^ (d - j) = 2 * 2 ^ (d - (j + 1)) := by rw [show d - j = d - (j + 1) + 1 by omega]; ring
    rw [Function.iterate_succ_apply', up]
    refine ⟨by simp [l, two], fun a ha => ?_⟩
    rw [getElem!_pos _ a (by simp [l, two, ha]), List.getElem_map, List.getElem_range, e _ (by omega), e _ (by omega), lev, hT]
/-- **The tree of the text is the tree of the game.** -/
theorem levels_grown (L : List Bytes) (x : ℕ → Dig) (hx : ∀ a < L.length, L[a]! = str (x a)) (hz : ∀ a, L.length ≤ a → x a = 0) :
    let d := Glaze.depth L.length
    root (levels H L) = str (grown T d x).top ∧ ∀ p < L.length, path (levels H L) p = ((grown T d x).path d p).reverse.map str := by
  intro d
  have le : L.length ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) _
  have key := up_lev hT (L ++ .replicate (2 ^ d - L.length) (.replicate 64 0)) x d (by simp; omega) fun a ha => by
    by_cases c : a < L.length
    · rw [← hx a c]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left c]
    · rw [hz a (by omega), getElem!_pos _ a (by simp; omega), List.getElem_append_right (by omega), List.getElem_replicate]; rfl
  have len : (levels H L).length = d + 1 := by simp [levels, d]
  have lv (j) (hj : j ≤ d) : (levels H L)[j]! = (up H)^[j] (L ++ .replicate (2 ^ d - L.length) (.replicate 64 0)) := by
    rw [getElem!_pos _ _ (by omega)]; simp only [levels, List.getElem_map, List.getElem_range]; rfl
  refine ⟨by rw [root, len, Nat.add_sub_cancel, lv d le_rfl, (key d le_rfl).2 0 (by simp), grown_top], fun p hp => ?_⟩
  rw [grown_path _ _ _ _ (hp.trans_le le), path, len, Nat.add_sub_cancel, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  rw [lv j hj.le, (key j hj.le).2]; · rfl
  rw [show d - j = d - j - 1 + 1 by omega]
  refine Nat.xor_lt_two_pow (Nat.div_lt_of_lt_mul ?_) (Nat.one_lt_two_pow (by omega))
  rw [← pow_add, show j + (d - j - 1 + 1) = d by omega]; exact hp.trans_le le
omit hT

/-! ## Paths -/
def rise : δ × ℕ → δ → δ × ℕ := fun (h, a) s => (if a % 2 = 0 then N h s else N s h, a / 2)
theorem rise_fold (l : List δ) (x : δ) (c p : ℕ) (hp : p < 2 ^ l.length) :
    l.foldl (rise N) (x, 2 ^ l.length * c + p) = ((l.foldl (rise N) (x, p)).1, c) := by
  induction l generalizing x p with
  | nil => obtain rfl : p = 0 := by simpa using hp
           simp
  | cons s l ih =>
    rw [List.length_cons, pow_succ] at hp
    rw [List.foldl_cons, List.foldl_cons, rise, rise, List.length_cons]
    have e : 2 ^ (l.length + 1) * c + p = 2 * (2 ^ l.length * c) + p := by ring
    rw [e, show (2 * (2 ^ l.length * c) + p) % 2 = p % 2 by omega, show (2 * (2 ^ l.length * c) + p) / 2 = 2 ^ l.length * c + p / 2 by omega]
    exact ih _ _ (by omega)
theorem fixed_climb₅ (g : (z : Ora₃ Y.G) → z.Ans) (s : List Dig) (p : ℕ) (x : Dig) :
    fixed g (HashTree.climb (fun l r => ora₃ (.tree l r)) s.length p x s) =
      .pure (if p < 2 ^ s.length then some (s.reverse.foldl (rise fun l r => g (.tree l r)) (x, p)).1 else none) := by
  induction s generalizing p with
  | nil => by_cases c : p = 0 <;> simp [HashTree.climb, c] <;> rfl
  | cons y s ih =>
    have two : 2 ^ (s.length + 1) = 2 * 2 ^ s.length := by ring
    rw [List.length_cons, HashTree.climb, fix_bind, ih, PMF.pure_bind, List.reverse_cons, List.foldl_append]
    have f := rise_fold (fun l r => g (.tree l r)) s.reverse x
    rw [List.length_reverse] at f
    by_cases a : p < 2 ^ s.length
    · have := f 0 p a
      rw [Nat.mul_zero, Nat.zero_add] at this
      simp only [if_pos a, if_pos (show p < 2 ^ (s.length + 1) by omega)]
      rw [this]; rfl
    · by_cases b : p < 2 ^ (s.length + 1)
      · have := f 1 (p - 2 ^ s.length) (by omega)
        rw [show 2 ^ s.length * 1 + (p - 2 ^ s.length) = p by omega] at this
        simp only [if_neg a, if_pos b, if_pos (show p - 2 ^ s.length < 2 ^ s.length by omega)]
        rw [this]; rfl
      · simp only [if_neg a, if_neg b, if_neg (show ¬ p - 2 ^ s.length < 2 ^ s.length by omega)]; rfl
include hT in
theorem rise_str (l : List Dig) (x : Dig) (p : ℕ) :
    (l.map str).foldl (fun (h, a) s => (if a % 2 = 0 then node H h s else node H s h, a / 2)) (str x, p) =
      (str (l.foldl (rise T) (x, p)).1, (l.foldl (rise T) (x, p)).2) := by
  induction l generalizing x p with
  | nil => rfl
  | cons s l ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, rise]
    dsimp only
    rw [← ih, apply_ite str, hT, hT]
/-- **A path leads to the root in the text just if the game's climb ends there.** -/
theorem leads_climb (g : (z : Ora₃ Y.G) → z.Ans) (hT : ∀ l r, str (g (.tree l r)) = node H (str l) (str r)) (s : List Dig) (p : ℕ)
    (x z : Dig) : ∃ o, fixed g (HashTree.climb (fun l r => ora₃ (.tree l r)) s.length p x s) = .pure o ∧
      (o = some z ↔ Leads H (str z) (str x) p (s.reverse.map str)) := by
  refine ⟨_, fixed_climb₅ g s p x, ?_⟩
  rw [Leads, rise_str (T := fun l r => g (.tree l r)) hT]
  have f := rise_fold (fun l r => g (.tree l r)) s.reverse x (p / 2 ^ s.length) (p % 2 ^ s.length)
  rw [List.length_reverse, Nat.div_add_mod] at f
  have idx := congrArg Prod.snd (f (Nat.mod_lt _ (by positivity)))
  rw [Prod.mk.injEq, idx]
  dsimp only
  split
  · rename_i c
    exact ⟨fun e => ⟨congrArg str (Option.some.inj e), Nat.div_eq_of_lt c⟩, fun e => congrArg some (List.ofFn_injective e.1)⟩
  · rename_i c
    exact ⟨nofun, fun e => (c ((Nat.div_eq_zero_iff_lt (by positivity)).1 e.2)).elim⟩

end Refine.Glaze.Play
