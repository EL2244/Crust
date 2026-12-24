-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.SimBend`.
import MoulinMajority.Adaptive.Counted.Proof.Code.SimBatch
open Cost Moulin
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code.Simulator
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open scoped ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
variable {E : Library} {v : Val} {c c' : Code} {m m' n b : ℕ}

def casted (x : Pair) : Vals := fun k => ((flat x k : ℤ) : Twin)
theorem casted_sub (x y : Pair) : casted (x - y) = casted x - casted y := by
  funext k; simp only [casted, flat, nth, Pi.sub_apply]; split_ifs <;> simp
theorem casted_sum {ι : Type} (s : Finset ι) (x : ι → Pair) : casted (∑ i ∈ s, x i) = ∑ i ∈ s, casted (x i) := by
  have z : casted 0 = 0 := by simpa using casted_sub 0 0
  induction s using Finset.induction_on with
  | empty => exact z
  | insert i s e ih => rw [sum_insert e, sum_insert e, ← ih, ← sub_eq_iff_eq_add, ← casted_sub, add_sub_cancel_right]
theorem casted_made : Made (2 ^ 11) fun g => ∀ E (z : Held (pairs 70)), Ev E z.w (casted z.a) vals g (2 ^ 27) :=
  ⟨_, fun E z => by
    have e (k : ℕ) : casted z.a k = ((if h : k < 5 * 256 then (z.a.1 ⟨k, h⟩ : Fp) else
        if h : k - 1280 < 6 * 256 then (z.a.2 ⟨k - 1280, h⟩ : Fp) else 0), if h : k < 5 * 256 then (z.a.1 ⟨k, h⟩ : Fq) else
        if h : k - 1280 < 6 * 256 then (z.a.2 ⟨k - 1280, h⟩ : Fq) else 0) := by
      unfold casted flat nth; split_ifs <;> rfl
    have := Has.mk z.ok.1
    exact (ev_vals (ev_upto (N := 2816) (by decide)) (by decide) (fun i _ => by simp only [e]; exact Code.ev_twin inferInstance)
      fun i l => by rw [e, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; rfl).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ev_casted {x : Pair} (h : Ev E v x (pairs 70) c m) : Ev E v (casted x) vals (.comp casted_made.code c) (m + 2 ^ 27 + 1) :=
  h.comp fun u p => casted_made.spec E ⟨_, u, p⟩
def byTry (g : ℕ → Vals) : OutputShares := fun | .nonce τ => g τ | _ => 0
abbrev byTryCode (c : Code) : Code := upToBy (.num 32) (.num 0)
  (.comp updateK.code (.pair .snd (.pair (.pair (.num 0) (.comp .snd .fst)) (.comp c .fst))))
theorem ev_byTry {g : ℕ → Vals} (h : ∀ i : Held (upto 31), Ev E (pair v i.w) (g i.a) vals c m) :
    Ev E v (byTry g) keep (byTryCode c) (32 * m + 2 ^ 19 + 2 ^ 11) := by
  let f (i : ℕ) : OutputShares := fun x => if ∃ τ, i ≤ τ ∧ x = .nonce τ then 0 else byTry g x
  have e₀ : f 0 = 0 := by funext x; cases x <;> simp [f, byTry]
  have e (i : ℕ) : f (i + 1) = Function.update (f i) (.nonce i) (g i) := by
    funext x; by_cases h : x = .nonce i
    · subst h; simp [f, byTry]
    · rw [Function.update_of_ne h]; cases x <;> simp [f]
      exact if_congr (by simp at h; omega) rfl rfl
  have step (i : Held (upto 31)) (s : Held keep) :=
    call2 (f := fun o (y : Output × Vals) => Function.update o y.1 y.2) (updateK.spec E) (ev_snd (v := pair v i.w) s.ok)
      (ev_pair (ev_nx ((evAt (.comp .snd .fst) i.ok rfl).as fun _ => upto_sized) (Nat.lt_succ_of_le i.ok.2)) (h i).inRound)
  refine ((ev_loop (f := f) keep (ev_upto (N := 32) (by decide)) (e₀ ▸ Ev.blank (x := (0 : OutputShares))) fun i l u p =>
    e i.a ▸ step ⟨i.a, i.w, i.ok.1, Nat.le_of_lt_succ l⟩ ⟨_, u, p⟩).as fun w p => ⟨p.1, fun x h => ?_⟩).le (by simp only [nsz]; omega)
  have := p.2 x h
  rwa [show f 32 x = byTry g x from if_neg fun ⟨τ, l, q⟩ => absurd (h.out τ (.inl q)) (by omega)] at this
def castK (d : ℕ → Pair) (l : ℕ → ℕ) : OutputShares := byTry fun τ => casted (d (l τ))
theorem castK_made : Made (2 ^ 13) fun g => ∀ E (z : Held (_root_.Cost.both (lower 64 (pairs 70)) (lower 32 (upto 63)))),
    Ev E z.w (castK z.a.1 z.a.2) keep g (2 ^ 32 + 2 ^ 20) :=
  ⟨_, fun E z => (ev_byTry fun i =>
    have C := ev_live (E := E) (v := pair z.w i.w) (f := z.a.2) inferInstance (ev_snd i.ok)
    ev_casted (ev_at (f := z.a.1) inferInstance (C.as fun _ => upto_sized) (Nat.lt_succ_of_le C.most))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem castR_made : Made (2 ^ 13) fun g => ∀ E (z : Held (table (pairs 70) : _root_.Cost.Rep (Fin 32 → Pair))),
    Ev E z.w (castK (nth z.a) id) keep g (2 ^ 32 + 2 ^ 20) :=
  ⟨_, fun E z => (ev_byTry fun i => ev_casted (ev_at (f := nth z.a) (n := 32)
    (evAt .fst (fun j e => by rw [nth, dif_pos e]; exact z.ok ⟨j, e⟩) rfl) ((ev_snd i.ok).as fun _ => upto_sized)
    (Nat.lt_succ_of_le i.ok.2))).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def liftOne : Fp := ((q : Fp) * Class.c32.row.lift1)⁻¹
def liftTwo : Fp := ((q : Fp) * Class.c32.row.lift2)⁻¹
instance : Ev E v liftOne fp (.num liftOne.val) 45 := ⟨_, _, rfl, ⟨rfl, size_fp _⟩, size_fp _⟩
instance : Ev E v liftTwo fp (.num liftTwo.val) 45 := ⟨_, _, rfl, ⟨rfl, size_fp _⟩, size_fp _⟩
instance (priority := 1100) : Sized (.num liftOne.val) 45 := ⟨size_fp _⟩
instance (priority := 1100) : Sized (.num liftTwo.val) 45 := ⟨size_fp _⟩
def bent (x y : Vals) : Vals := fun k => ((x k).1 - (y k).1 * if k < 1280 then liftOne else liftTwo, (x k).2 + (y k).2)
theorem bent_made : Made (2 ^ 10) fun g => ∀ E (z : Held (_root_.Cost.both vals vals)), Ev E z.w (bent z.a.1 z.a.2) vals g (2 ^ 36) :=
  ⟨_, fun E z => (ev_vals (ev_upto long_le) le_rfl (fun i _ => by unfold bent; exact Code.ev_twin inferInstance) fun i l => by
    simp [bent, z.ok.1.2 i l, z.ok.2.2 i l]).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def bend (tot s : OutputShares) : OutputShares := byTry fun τ => bent (tot (.nonce τ)) (s (.nonce τ))
theorem bend_made : Made (2 ^ 12) fun g => ∀ E (z : Held (_root_.Cost.both keep keep)), Ev E z.w (bend z.a.1 z.a.2) keep g (2 ^ 41 + 2 ^ 20) :=
  ⟨_, fun E z => (ev_byTry fun i => call2 (f := bent) (bent_made.spec E) (inferInstance : Ev E (pair z.w i.w) (z.a.1 (.nonce i.a)) _ _ _)
    (inferInstance : Ev E (pair z.w i.w) (z.a.2 (.nonce i.a)) _ _ _)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem offset_bent (x : Vals) (ρ : Pair) (sh j) : offset (bent x (casted ρ)) sh j =
    both (fun k => (x k).1 - sh (2816 * j + k)) - unlift Class.c32.row ρ := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp [offset, both, bent, casted, unlift, flat, nth, liftOne, liftTwo, div_eq_mul_inv] <;> ring
theorem lessY_bent (x : Vals) (ρ y : Pair) : lessY (bent x (casted ρ)) y = ofQ fun k => (x k).2 - (flat (y - ρ) k : ℤ) := by
  unfold lessY; congr 1; funext k
  have := congrArg (fun f : Vals => (f k).2) (casted_sub y ρ)
  simp only [casted, Pi.sub_apply, Prod.snd_sub, Prod.snd_intCast] at this
  simp only [bent, casted, Prod.snd_intCast, this]; ring
end MoulinMajority.Adaptive.Code.Simulator
