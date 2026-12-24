import Rime.Mldsa87.Masked.Proof.Box.Base
import Rime.Mldsa87.Masked.Proof.Box.Dom
import Rime.Proof.Figures.Bridge
open Rime.Constants
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Constants (Table)
open Rime.Mldsa87.Constants (onCoset)
open scoped ENNReal
variable {α β : Type}

theorem avg_comm (p : PMF α) (p' : PMF β) (φ : α → β → ℝ≥0∞) :
    Common.avg p (fun a => Common.avg p' (φ a)) = Common.avg p' fun b => Common.avg p (φ · b) := by
  simp only [Common.avg, ← ENNReal.tsum_mul_left, mul_left_comm (p _)]; exact ENNReal.tsum_comm
theorem avg_zero (p : PMF α) : Common.avg p (fun _ => 0) = 0 := avg_const p 0
theorem avg_given (p : PMF α) (f : α → β) (φ : α → ℝ≥0∞) :
    Common.avg p φ = Common.avg (p.map f) fun u => Common.avg (given p (f · = u)) φ := by
  have e (u : β) : p.map f u * Common.avg (given p (f · = u)) φ = ∑' x, if f x = u then p x * φ x else 0 := by
    have m : p.map f u = ∑' y, if f y = u then p y else 0 := by
      rw [PMF.map_apply]; exact tsum_congr fun y => if_congr eq_comm rfl rfl
    by_cases h : ∃ x, f x = u ∧ p x ≠ 0
    · have h0 : p.map f u ≠ 0 := by
        obtain ⟨x, hx, h⟩ := h
        rw [m]; exact fun z => h (by simpa [hx] using ENNReal.tsum_eq_zero.1 z x)
      simp only [Common.avg, given_apply h, ← m, mul_assoc, ENNReal.tsum_mul_left]
      rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (PMF.apply_ne_top _ _), one_mul]
      exact tsum_congr fun x => by split_ifs <;> simp
    · push Not at h
      rw [m, ENNReal.tsum_eq_zero.2 fun y => by split_ifs with k; exacts [h y k, rfl], zero_mul]
      exact (ENNReal.tsum_eq_zero.2 fun y => by split_ifs with k; exacts [by rw [h y k, zero_mul], rfl]).symm
  unfold Common.avg at e ⊢
  simp only [e]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun x => by rw [tsum_eq_single (f x) fun u hu => if_neg hu.symm, if_pos rfl]
theorem given_mem {p : PMF α} {E : α → Prop} (h : ∃ x, E x ∧ p x ≠ 0) {x : α} (hx : x ∈ (given p E).support) : E x := by
  by_contra k; exact hx (by rw [given_apply h, if_neg k, mul_zero])
section
variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
theorem avg_equiv (e : α ≃ β) (φ : β → ℝ≥0∞) : Common.avg (unif α) (fun a => φ (e a)) = Common.avg (unif β) φ := by
  rw [← avg_map, unif_map_equiv]
theorem avg_prod (φ : α × β → ℝ≥0∞) : Common.avg (unif (α × β)) φ = Common.avg (unif α) fun a => Common.avg (unif β) fun b => φ (a, b) := by
  simp only [Common.avg, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [ENNReal.tsum_prod', ENNReal.mul_inv (.inr (by simp)) (.inl (by simp))]
theorem avg_update {n : ℕ} (J : Fin n) (φ : (Fin n → α) → ℝ≥0∞) :
    Common.avg (unif α) (fun x => Common.avg (unif (Fin n → α)) fun o => φ (update o J x)) = Common.avg (unif (Fin n → α)) φ := by
  let e : α × (Fin n → α) ≃ α × (Fin n → α) := Involutive.toPerm (fun p => (p.2 J, update p.2 J p.1)) fun p => by simp
  have := avg_equiv e fun p => φ p.2
  rw [avg_prod, avg_prod] at this
  exact this.trans (avg_const (unif α) (Common.avg (unif (Fin n → α)) φ))
end
theorem avg_shift (t : Vec 8 Fq) (φ : Vec 8 Fq → ℝ≥0∞) : Common.avg (unif _) φ = Common.avg (unif _) fun w => φ (w + t) :=
  (avg_equiv (Equiv.addRight t) φ).symm
theorem avg_one_of (p : Option (Fin 8)) (φ : Fin 8 → ℝ≥0∞) :
    8 * Common.avg (unif (Fin 8)) (fun J => if p = some J then φ J else 0) = p.elim 0 φ := by
  cases p with
  | none => simp [Common.avg]
  | some j =>
    simp only [Common.avg, PMF.uniformOfFintype_apply, Fintype.card_fin, Option.some.injEq, mul_ite, mul_zero, Option.elim]
    rw [tsum_eq_single j fun J h => if_neg h.symm, if_pos rfl, ← mul_assoc]
    rw [show ((8 : ℕ) : ℝ≥0∞) = 8 from rfl, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
theorem avg_take (φ : (Fin 8 → B 64) → ℝ≥0∞) :
    Common.avg (unif (Fin 8 → Out)) (fun o => φ fun j => B.take 64 (o j)) = Common.avg (unif _) φ := by
  let e : (Fin 8 → B 64) × (Fin 8 → B 192) ≃ (Fin 8 → Out) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (.refl _) (Fin.appendEquiv 64 192))
  rw [← avg_equiv e, avg_prod]
  refine congrArg _ (funext fun x => (congrArg _ (funext fun y => congrArg φ ?_)).trans (avg_const _ _))
  funext j i
  have h : 0 + i.val < 256 := by have := i.2; omega
  simp only [B.take, B.slice, h, dif_pos]
  have : (⟨0 + i.val, h⟩ : Fin 256) = Fin.castAdd 192 i := Fin.ext (Nat.zero_add _)
  rw [this]; exact Fin.append_left (x j) (y j) i
theorem put_congr (s : Cover) (y : Fin 8 → Bytes) {v v' : Fin 8 → Option Out} {keep keep' : Fin 8 → Prop}
    (hk : ∀ j, keep j ↔ keep' j) (h : ∀ j, keep j → v j = v' j) : s.put y v keep = s.put y v' keep' := by
  obtain rfl : keep = keep' := funext fun j => propext (hk j)
  funext x; unfold Cover.put; split_ifs with e
  exacts [h _ e.choose_spec.1, rfl]

variable (F : Frame) (A : Mat) (g : Constants.Table) (star key : Vec 8 Fq) (a : Try F.t)
def ch (o : Fin 8 → Out) (j : Fin 8) : Challenge := sampleInBall (g (B.take 64 (o j)))
abbrev Round := Fin 8 × Pair × (Fin 8 → Out)
def roundLaw : PMF Round := (unif (Fin 8 × Out)).bind fun x => (a.law F (sampleInBall (g (B.take 64 x.2)))).bind fun Z =>
  (unif (Fin 8 → Out)).map fun o => (x.1, Z, update o x.1 x.2)
def Round.w (t : Round) : Vec 8 Fq := image A t.2.1 - a.target F star (ch g t.2.2 t.1)
def pk (w : Vec 8 Fq) (o : Fin 8 → Out) : Option (Fin 8) := choose F.hidden key (a.cells F A w) (ch g o)
def pts (w : Vec 8 Fq) : Fin 8 → Bytes := points a.mu (a.cells F A w)
def Round.Hit (t : Round) : Prop := pk F A g key a (t.w F A g star a) t.2.2 = some t.1
def keptAt (s : Cover) (w : Vec 8 Fq) (o : Fin 8 → Out) (Z : Option Pair) : Kept :=
  ⟨w, o, (pk F A g key a w o).map (pickAt a.mu (a.cells F A w) o (ch g o)), Z, s.put (pts F A a w) (some <| o ·) fun _ => True⟩
def Round.after (all : Bool) (t : Round) (s : Cover) : Cover :=
  if all then s.put (pts F A a (t.w F A g star a)) (some <| t.2.2 ·) (· ≠ t.1) else s
def how (all : Bool) : Write := if all then .all else .kept
theorem put_put (s : Cover) {y : Fin 8 → Bytes} (hy : Injective y) (v : Fin 8 → Option Out) (J : Fin 8) :
    (s.put y v (· ≠ J)).put y v (· = J) = s.put y v fun _ => True := by
  funext x
  by_cases h : ∃ j, y j = x
  · obtain ⟨j, rfl⟩ := h
    rw [put_at (keep := fun _ => True) hy trivial]
    by_cases e : j = J
    · exact put_at hy e
    · rw [put_off fun i hi k => e ((hy k).symm.trans hi), put_at hy e]
  · rw [put_off fun j _ k => h ⟨j, k⟩, put_off fun j _ k => h ⟨j, k⟩, put_off fun j _ k => h ⟨j, k⟩]
variable (G : Bytes → Out)
theorem fixed_ret (x : α) : fixed G (pure x : P α) = .pure x := rfl
theorem chals_ch (o : Fin 8 → Out) : chals (some g) o = pure (ch g o) := chals_some g o
theorem values_some (all : Bool) (y : Fin 8 → Bytes) (J : Fin 8) (out : Out) (s : Cover) :
    values (some g) (how all) y (some (J, out)) s = (fun o => (update o J out,
      if all then s.put y (some <| update o J out ·) (· ≠ J) else s)) <$> sample (unif (Fin 8 → Out)) := by
  cases all
  · rfl
  · refine congrArg (· <$> _) (funext fun o => congrArg (_, ·) ?_)
    refine (put_congr s y (fun j => ?_) fun j hj => ?_).trans (if_pos rfl).symm
    · simp [eq_comm]
    · rw [update_of_ne (by simpa [eq_comm] using hj)]
theorem values_none (all : Bool) (y : Fin 8 → Bytes) (s : Cover) : values (some g) (how all) y none s =
    (fun o => (o, if all then s.put y (some <| o ·) (fun _ => True) else s)) <$> sample (unif (Fin 8 → Out)) := by
  cases all
  · rfl
  · exact congrArg (· <$> _) (funext fun o => congrArg (_, ·) (put_congr s y (fun j => by simp) fun _ _ => rfl))
theorem put_kept (all : Bool) (s : Cover) {y : Fin 8 → Bytes} (hy : Injective y) (v : Fin 8 → Option Out) (J : Fin 8) :
    (if all then s.put y v (· ≠ J) else s).put y v (fun j => how all = .kept ∨ j = J) = s.put y v fun _ => True := by
  cases all
  · exact put_congr s y (fun j => by simp [how]) fun _ _ => rfl
  · exact (put_congr _ y (fun j => by simp [how]) fun _ _ => rfl).trans (put_put s hy v J)
theorem put_first (all : Bool) (s : Cover) (y : Fin 8 → Bytes) (v : Fin 8 → Option Out) :
    (if all then s.put y v (fun _ => True) else s).put y v (fun _ => how all = .kept) = s.put y v fun _ => True := by
  cases all
  · exact put_congr s y (fun j => by simp [how]) fun _ _ => rfl
  · exact put_none _ _ _ fun j => by simp [how]
open Shared.Games.Lifted (fixed_bind fixed_map fixed_sample) in
theorem again_succ (all : Bool) (n : ℕ) (s : Cover) : fixed G (again F A (some g) star key a (how all) (n + 1) s) =
    (roundLaw F g a).bind fun t => if t.Hit F A g star key a then
      .pure (some (keptAt F A g key a s (t.w F A g star a) t.2.2 (some t.2.1)))
      else fixed G (again F A (some g) star key a (how all) n (t.after F A g star a all s)) := by
  rw [again, roundLaw]
  simp only [fixed_bind, fixed_sample, base_take, chals_ch, fixed_ret, PMF.bind_bind, PMF.bind_map, PMF.pure_bind,
    values_some, fixed_map]
  refine congrArg _ (funext fun x => congrArg _ (funext fun Z => congrArg _ (funext fun o => ?_)))
  have c : Round.w F A g star a (x.1, Z, update o x.1 x.2) = image A Z - a.target F star (sampleInBall (g (B.take 64 x.2))) := by
    simp only [Round.w, ch, update_self]
  simp only [comp, Round.Hit, Round.after, c]
  generalize image A Z - a.target F star (sampleInBall (g (B.take 64 x.2))) = w
  by_cases h : pk F A g key a w (update o x.1 x.2) = some x.1
  · rw [if_pos h, if_pos (show choose _ _ _ _ = _ from h), keptAt, h, fixed_ret, put_kept all s (y := points a.mu (a.cells F A w)) (points_injective _ _ _ _)]; rfl
  · rw [if_neg h, if_neg (show ¬ choose _ _ _ _ = _ from h)]; rfl
open Shared.Games.Lifted (fixed_bind fixed_map fixed_sample) in
theorem attempt_loop (all ok : Bool) (s : Cover) : fixed G (attempt F A (some g) star key a (.loop (how all)) ok s) =
    (unif (Vec 8 Fq)).bind fun w => (unif (Fin 8 → Out)).bind fun o => if (pk F A g key a w o).isSome ∧ ok then
      fixed G (again F A (some g) star key a (how all) F.tries (if all then (keptAt F A g key a s w o none).set else s))
      else .pure (some (keptAt F A g key a s w o none)) := by
  unfold attempt
  simp only [fixed_bind, fixed_sample, chals_ch, fixed_ret, PMF.pure_bind, values_none, fixed_map, PMF.bind_map]
  refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
  have e : choose F.hidden key (a.cells F A w) (ch g o) = pk F A g key a w o := rfl
  simp only [comp, put_first, keptAt, pts, e]
  generalize pk F A g key a w o = p
  cases p <;> cases ok <;> rfl
open Shared.Games.Lifted (fixed_bind fixed_map fixed_sample) in
theorem attempt_plain (ok : Bool) (s : Cover) : fixed G (attempt F A (some g) star key a .plain ok s) =
    (unif (Vec 8 Fq)).bind fun w => (unif (Fin 8 → Out)).bind fun o => match pk F A g key a w o, ok with
      | some J, true => (Constants.onCoset A (a.law F (ch g o J)) (w + a.target F star (ch g o J))).map fun Z =>
        some (keptAt F A g key a s w o (some Z))
      | _, _ => .pure (some (keptAt F A g key a s w o none)) := by
  unfold attempt
  have e := values_none g false
  simp only [how, Bool.false_eq_true, if_false] at e
  simp only [fixed_bind, fixed_sample, chals_ch, fixed_ret, PMF.pure_bind, e, fixed_map, PMF.bind_map]
  refine congrArg _ (funext fun w => congrArg _ (funext fun o => ?_))
  simp only [comp, keptAt, pts, pk]
  generalize choose F.hidden key (a.cells F A w) (ch g o) = p
  cases p <;> cases ok
  iterate 3 rfl
  show fixed G (_ <$> sample _) = _
  simp only [fixed_map, fixed_sample, Option.map, pickAt]
end Rime.Mldsa87.MaskedForm.Core
