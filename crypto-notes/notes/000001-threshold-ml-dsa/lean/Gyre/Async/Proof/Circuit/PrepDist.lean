import Gyre.Async.Proof.Arith.PrepDist
import Gyre.Async.Proof.Circuit.PrepGood
import Gyre.Async.Proof.Circuit.PrepNum
import Gyre.Async.Proof.Circuit.PrepSlots
open Gyre.Async.Arith Gyre.Async.Arith.Prepare Common Common.Coin

noncomputable section
namespace Gyre.Async.Circuit.Prep
open Classical Finset
open Gyre.Async.Arith.Prepare (Seen Masks cons cons_bind app_sub bit_eq cut_values nth_of_lt numOf_bits)

variable {α : Type} {A : Arith.Mat}

attribute [local irreducible] Coin.unif passing tailNoise slots

theorem last_eq (hc : Carry) (lam xi : Vec 5 Fq) (lam' R : Vec 6 Fq) (u : Vec 6 (ZMod 16)) :
    last A lam lam' u (fun c => (xi c).val) (fun c => (R c).val) =
      tailNoise (xAt A (lam, lam', xi, u) - R) >>= fun l =>
        pure (l, some (ready A (lam, lam', xi, u) (xAt A (lam, lam', xi, u) - R))) := by
  have ex : 16 • (A.app (yOf xi - lam) + lam' + const 261880) + (fun c => ((u c).val : Fq))
      = xAt A (lam, lam', xi, u) := by
    unfold xAt xOf
    rw [app_sub, sub_add]
  have exi : (fun c => ((xi c).val : Fq)) = xi := funext fun c => ZMod.natCast_zmod_val _
  have eR : (fun c => ((R c).val : Fq)) = R := funext fun c => ZMod.natCast_zmod_val _
  unfold last ready
  dsimp only
  rw [hc, exi, eR, ← ex, sub_add_cancel]
  rfl

def widen (n m : ℕ) : (Fin n → Fin m) × (Fin n → Fin 9) ≃ (Fin n → Fin (m * 9)) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv)
abbrev Wide := Vec 5 (Fin (575 + 1)) × Vec 6 (Fin (17 + 1)) × Vec 6 (ZMod 16)
def wide : Rest × Nines ≃ Wide where
  toFun z := (widen _ 64 (z.1.1, z.2.1), widen _ 2 (z.1.2.1, z.2.2), z.1.2.2)
  invFun w := ((((widen _ 64).symm w.1).1, ((widen _ 2).symm w.2.1).1, w.2.2), ((widen _ 64).symm w.1).2,
    ((widen _ 2).symm w.2.1).2)
  left_inv z := by simp only [Equiv.symm_apply_apply]
  right_inv w := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    exacts [(widen _ 64).apply_symm_apply w.1, (widen _ 2).apply_symm_apply w.2.1]

theorem draws_wide (k : Masks → Coin.P α) : Eqv (draws >>= k) (Coin.unif Wide >>= fun ρ => Coin.unif (Vec 5 Fq) >>= fun xi =>
    k (fun c => ((-288 + (ρ.1 c).val : ℤ) : Fq), fun c => ((-9 + (ρ.2.1 c).val : ℤ) : Fq), xi, ρ.2.2)) := by
  refine Eqv.trans ?_ ((Eqv.unif_prod _).trans (Eqv.bind_right fun l _ => Eqv.unif_prod _)).symm
  unfold draws Arith.box
  rw [bind_assoc, bind_map_left]
  refine Eqv.bind_right fun l _ => ?_
  rw [bind_assoc, bind_map_left]
  refine Eqv.bind_right fun l' _ => Eqv.trans (Eqv.of_eq ?_) (Eqv.comm _ _ _)
  rw [bind_assoc]
  refine bind_congr fun xi => ?_
  rw [bind_assoc]
  rfl

theorem draws_form (k : Masks → Coin.P α) : Eqv (draws >>= k) (Coin.unif Rest >>= fun ρ => Coin.unif Nines >>= fun δ =>
    Coin.unif (Vec 5 Fq) >>= fun xi => k (fun c => ((-288 + ((δ.1 c).val + 9 * (ρ.1 c).val : ℕ) : ℤ) : Fq),
      fun c => ((-9 + ((δ.2 c).val + 9 * (ρ.2.1 c).val : ℕ) : ℤ) : Fq), xi, ρ.2.2)) :=
  (draws_wide k).trans ((Eqv.unif_equiv wide _).symm.symm.trans (Eqv.unif_prod _))

theorem good_after (hc : Carry) : Good A (Coin.unif Rest >>= fun ρ => Coin.unif Nines >>= fun δ => Coin.unif (Fin 2816 → Fq) >>= fun V =>
    after A ρ δ fun c i => Fin.ofNat 2 ((V c).val / 2 ^ i.val)) := by
  refine Good.congr ?_ (Good.congr (draws_form _).symm (Good.draws tailNoise))
  refine Eqv.bind_right fun ρ _ => Eqv.bind_right fun δ _ => Eqv.trans (Eqv.bind_right fun V _ => Eqv.of_eq ?_) (cut_values _)
  have hV (c : Fin 2816) : (V c).val < 2 ^ 23 := (ZMod.val_lt _).trans (by norm_num)
  rw [← last_eq hc]
  exact congrArg₂ (last A _ _ _) (funext fun c => numOf_bits (hV _)) (funext fun c => numOf_bits (hV _))

theorem good_tests (hs : SlotDist) (hc : Carry) : Good A (Coin.unif Rest >>= fun ρ => Coin.unif Nines >>= fun δ =>
    Coin.unif (Fin 2830 → Fin 23 → Fin 2) >>= fun β => Coin.unif (Fin 2830 → Fq) >>= fun a =>
      tested A ρ δ (fun s => a s ^ 2 * slotX (β s), (passing 2816 fun s => ¬ IsSquare (a s ^ 2 * slotX (β s))).map
        fun slot (c : Fin 2816) => nth β (slot c))) := by
  refine Good.congr (Eqv.bind_right fun ρ _ => Eqv.bind_right fun δ _ =>
    Eqv.trans (Eqv.of_eq ?_) (Eqv.bind_left hs (tested A ρ δ))) ?_
  · rw [bind_assoc]
    refine bind_congr fun β => ?_
    rw [bind_assoc]
    rfl
  simp only [bind_assoc, pure_bind]
  refine Good.congr ((Eqv.bind_right fun ρ _ => Eqv.comm _ _ _).trans (Eqv.comm _ _ _)) (Good.bind _ fun β => ?_)
  refine Good.congr ((Eqv.bind_right fun ρ _ => Eqv.comm _ _ _).trans (Eqv.comm _ _ _)) (Good.bind _ fun a => ?_)
  unfold tested
  dsimp only
  simp only [← cons_bind]
  refine Good.cons _ ?_
  cases passing 2816 fun s => ¬ IsSquare (a s ^ 2 * slotX (β s)) with
  | none => exact Good.bind _ fun ρ => Good.bind _ fun δ => Good.bind _ fun V => Good.void _
  | some slot => exact good_after hc

def second (A : Arith.Mat) (τ : (Fin 2830 → Fin 23 → Fin 2) × Rest) : Coin.P Seen :=
  Coin.unif (Fin 5635 → Fq) >>= fun t => Coin.unif (Fin 5660 → Fq) >>= fun g => Prepare.cons (List.ofFn (Fin.append g fun i => t i * (t i * t i)))
    ((passing 5632 fun i => t i * (t i * t i) ≠ 0).elim (pure ([], none)) fun _ => Coin.unif Nines >>= fun δ =>
      Coin.unif (Fin 2830 → Fq) >>= fun a => tested A τ.2 δ (fun s => a s ^ 2 * slotX (τ.1 s),
        (passing 2816 fun s => ¬ IsSquare (a s ^ 2 * slotX (τ.1 s))).map fun slot (c : Fin 2816) => nth τ.1 (slot c)))

attribute [local irreducible] tested tests in
theorem slots_second {bit : ℕ → Fq} {τ : (Fin 2830 → Fin 23 → Fin 2) × Rest} (hf : Fits bit τ.1 τ.2) :
    Eqv (Coin.unif (Fin 5635 → Fq) >>= fun t => whole Coin.call (slots A t (t * t) bit)) (second A τ) := by
  refine (Eqv.bind_right fun t _ => slots_form t).trans ((Key.redraw (K := Fin 3) (fun k x => Key.ω ^ k.val * x)
    (fun x => x * (x * x)) Key.tritOf (fun k => ((k.val : ℕ) : Fq) - 1)
    (fun k => mul_right_injective₀ (pow_ne_zero _ Key.ω_ne)) Key.cube_moves Key.trit_moves 5635 5632 (cubed A bit)).trans ?_)
  unfold second cubed
  refine Eqv.bind_right fun t _ => (Eqv.comm _ _ _).trans (Eqv.bind_right fun g _ => ?_)
  simp only [← cons_bind]
  refine Prepare.Eqv.cons ?_ _
  cases passing 5632 fun i => t i * (t i * t i) ≠ 0 with
  | none => exact (Eqv.drop _ _).trans (Eqv.drop _ _)
  | some place =>
    simp only [Option.map_some, Option.elim_some]
    refine Eqv.trans (Eqv.bind_right fun b _ => Eqv.bind_right fun a _ => tests_form hf (δ := Key.pairDigits b)
      ⟨fun c => Key.coefOf_digit b (by omega), fun c => Key.coefOf_digit b (by omega)⟩ a) ?_
    exact (Eqv.unif_bijective Key.pairDigits_bijective fun δ => Coin.unif (Fin 2830 → Fq) >>= fun a => tested A τ.2 δ
      (fun s => a s ^ 2 * slotX (τ.1 s), (passing 2816 fun s => ¬ IsSquare (a s ^ 2 * slotX (τ.1 s))).map
        fun slot (c : Fin 2816) => nth τ.1 (slot c))).symm

attribute [local irreducible] tested in
theorem good_slots (hs : SlotDist) (hc : Carry) : Good A (Coin.unif (Fin 80450 → Fin 2) >>= fun bits =>
    Coin.unif (Fin 5635 → Fq) >>= fun t => whole Coin.call (slots A t (t * t) (nth fun i => ((bits i).val : Fq)))) := by
  refine Good.congr (cut_bits fun bits τ hf => slots_second hf) ?_
  unfold second
  refine Good.congr (Eqv.comm _ _ _) (Good.bind _ fun t => Good.congr (Eqv.comm _ _ _) (Good.bind _ fun g => ?_))
  rw [← cons_bind]
  refine Good.cons _ ?_
  cases passing 5632 fun i => t i * (t i * t i) ≠ 0 with
  | none => exact Good.bind _ fun τ => Good.void _
  | some place =>
    refine Good.congr ((Eqv.unif_prod _).trans ((Eqv.comm _ _ _).trans (Eqv.bind_right fun ρ _ => Eqv.comm _ _ _))) ?_
    exact good_tests hs hc

def squared (A : Arith.Mat) (g : Fin 5635 → Fq) (s : Fin 80453 → Fq) (o : Option (Fin 80450 → Fq)) : Coin.P Seen :=
  Prepare.cons (List.ofFn (Fin.append s g)) (o.elim (pure ([], none)) fun bits =>
    Coin.unif (Fin 5635 → Fq) >>= fun t => whole Coin.call (slots A t (t * t) (nth bits)))

theorem cons_elim {β γ : Type} (s : Coin.P γ) (v : List Fq) (o : Option β) (f : β → γ → Coin.P Seen) :
    Eqv (s >>= fun t => Prepare.cons v (o.elim (pure ([], none)) fun b => f b t))
      (Prepare.cons v (o.elim (pure ([], none)) fun b => s >>= f b)) := by
  rw [← cons_bind]
  refine Prepare.Eqv.cons ?_ _
  cases o with
  | none => exact Eqv.drop _ _
  | some b => exact Eqv.refl _

theorem prepare_form (A : Arith.Mat) : Eqv (whole Coin.call (prepare A)) (Coin.unif (Fin 5635 → Fq) >>= fun g =>
    Coin.unif (Fin 80453 → Fq) >>= fun a => squared A g (a * a) ((passing 80450 fun i => (a * a) i ≠ 0).map
      fun place (i : Fin 80450) => bitOf (nth a (place i)))) := by
  rw [prepare_eq, whole_fresh]
  refine Eqv.trans (Eqv.bind_right fun a _ => ?_) (Eqv.comm _ _ _)
  have step (t : Fin 5635 → Fq) : Eqv (whole Coin.call (fresh 5635 >>= fun l =>
      multiply (Fin.append a t) (Fin.append a t) (Fin.append 0 l) >>= fun one =>
        (passing 80450 fun i : Fin 80453 => one (.castAdd _ i) ≠ 0).elim (pure none) fun place =>
          slots A t (fun i => one (.natAdd _ i) • (1 : Fq) + l i) fun i =>
            (2 : Fq)⁻¹ • (1 + (root (nth (fun i : Fin 80453 => one (.castAdd _ i)) (place i)))⁻¹ • nth a (place i))))
      (Coin.unif (Fin 5635 → Fq) >>= fun g => Prepare.cons (List.ofFn (Fin.append (a * a) g))
        (((passing 80450 fun i => (a * a) i ≠ 0).map fun place (i : Fin 80450) => bitOf (nth a (place i))).elim
          (pure ([], none)) fun bits => whole Coin.call (slots A t (t * t) (nth bits)))) := by
    rw [whole_fresh]
    refine Eqv.trans (Eqv.of_eq (bind_congr fun l => ?_)) (Eqv.unif_equiv (Equiv.subLeft (t * t)) _).symm
    rw [whole_multiply, append_open, sub_zero]
    simp only [Fin.append_left, Fin.append_right, Equiv.subLeft_apply]
    unfold Prepare.cons
    rw [show (fun i => (t * t - l) i • (1 : Fq) + l i) = t * t from funext fun i => by simp]
    generalize List.ofFn (Fin.append (a * a) (t * t - l)) = v
    generalize passing 80450 (fun i => (a * a) i ≠ 0) = o
    refine congrArg _ ?_
    cases o with
    | none => rfl
    | some place =>
      simp only [Option.elim_some, Option.map_some]
      refine congrArg (whole Coin.call) (slots_congr (fun i hi => ?_) _ _)
      rw [nth_of_lt _ hi]
      exact bit_eq a _
  rw [whole_fresh]
  refine (Eqv.bind_right fun t _ => step t).trans ((Eqv.comm _ _ _).trans (Eqv.bind_right fun g _ => ?_))
  exact cons_elim _ _ _ fun bits t => whole Coin.call (slots A t (t * t) (nth bits))

theorem good_elim {β γ δ : Type} (s : Coin.P γ) (v : List Fq) (o : Option δ) (e : γ → δ → β) (f : β → Coin.P Seen)
    (h : ∀ d, Good A (s >>= fun c => f (e c d))) :
    Good A (s >>= fun c => Prepare.cons v ((o.map (e c)).elim (pure ([], none)) f)) := by
  rw [← cons_bind]
  refine Good.cons _ ?_
  cases o with
  | none => exact Good.bind _ fun _ => Good.void _
  | some d => exact h d

theorem good_squared (hs : SlotDist) (hc : Carry) (g : Fin 5635 → Fq) (s : Fin 80453 → Fq) (o : Option (ℕ → ℕ)) :
    Good A (Coin.unif (Fin 80450 → Fin 2) >>= fun β => squared A g s (o.map fun _ (i : Fin 80450) => ((β i).val : Fq))) :=
  good_elim (Coin.unif (Fin 80450 → Fin 2)) (List.ofFn (Fin.append s g)) o (fun β _ (i : Fin 80450) => ((β i).val : Fq))
    (fun bits => Coin.unif (Fin 5635 → Fq) >>= fun t => whole Coin.call (slots A t (t * t) (nth bits))) fun _ => good_slots hs hc

end Gyre.Async.Circuit.Prep

namespace Gyre.Async.Circuit
open Gyre.Async.Circuit.Prep
open Gyre.Async.Arith.Prepare (cons_bind)

attribute [local irreducible] Coin.unif passing slots squared

theorem prepareDist : BitDist → SlotDist → Carry → PrepareDist := by
  intro hb hs hc A
  show Good A (whole Coin.call (prepare A))
  refine Good.congr (prepare_form A) (Good.bind _ fun g => ?_)
  refine Good.congr (Eqv.trans (Eqv.of_eq ?_) (Eqv.bind_left (hb 80453 80450) fun r => squared A g r.1 r.2)) ?_
  · simp only [bind_assoc, pure_bind]
  simp only [bind_assoc, pure_bind]
  exact Good.bind _ fun a => good_squared hs hc g _ _

end Gyre.Async.Circuit
