import Gyre.Async.Proof.Runs.AcceptBits
import Gyre.Async.Proof.Runs.RunAttemptLive
open Gyre.Async.Arith Common

noncomputable section
namespace Gyre.Async
namespace JoinRun
open Gyre.Async.Arith Finset Gyre.Async.JoinAccept

variable {α : Type} {F : ℕ → Fq}

def LiveWith (F : ℕ → Fq) (c : Circ Fq (Option α)) (u m : ℕ) (Q : α → Prop) : Prop :=
  ∃ ans a, ans.length = m ∧ RunOn F c u ans (some a) ∧ Q a

variable {n u m : ℕ} {f : (Fin n → Fq) → Circ Fq (Option α)} {Q : α → Prop}

theorem LiveWith.pure {a : α} (h : Q a) : LiveWith F (Pure.pure (some a)) u 0 Q := ⟨[], a, rfl, .ret _ _, h⟩
theorem LiveWith.fresh (o : ∀ a, a = (fun i : Fin n => F (u + i)) → LiveWith F (f a) (u + n) m Q) :
    LiveWith F (Arith.fresh n >>= f) u m Q :=
  let ⟨ans, a, e, r, q⟩ := o _ rfl; ⟨ans, a, e, .fresh r, q⟩
theorem LiveWith.reveal {v : Fin n → Fq} (o : ∀ a, a = v → LiveWith F (f a) u m Q) :
    LiveWith F (Arith.reveal v >>= f) u (m + 1) Q :=
  let ⟨_, a, e, r, q⟩ := o v rfl; ⟨_, a, congrArg (· + 1) e, .reveal r, q⟩
theorem LiveWith.multiply {x y l : Fin n → Fq} (o : ∀ z, z = x * y - l → LiveWith F (f z) u m Q) :
    LiveWith F (Arith.multiply x y l >>= f) u (m + 1) Q :=
  let ⟨_, a, e, r, q⟩ := o _ rfl; ⟨_, a, congrArg (· + 1) e, .multiply r, q⟩
theorem LiveWith.product {x y : Fin n → Fq} (o : ∀ z, z = x * y → LiveWith F (f z) (u + n) m Q) :
    LiveWith F (Arith.product x y >>= f) u (m + 1) Q :=
  let ⟨_, a, e, r, q⟩ := o (fun i => (x * y - fun i : Fin n => F (u + i)) i • (1 : Fq) + F (u + i)) (by funext i; simp)
  ⟨_, a, congrArg (· + 1) e, .fresh (.multiply r), q⟩
theorem LiveWith.differ {a b : Vec 6 Fq} {f : Vec 6 Fq → Circ Fq (Option α)}
    (o : ∀ z, LiveWith F (f z) (u + 6 * 256) m Q) : LiveWith F (Arith.differ a b >>= f) u (m + 1) Q :=
  let ⟨_, a, e, r, q⟩ := o _; ⟨_, a, congrArg (· + 1) e, .fresh (.multiply r), q⟩

def GivesOne (a : Fq) : Prop := a ≠ 0 ∧ root (a * a) = a

theorem givesOne_pos {k : ℕ} (h0 : 0 < k) (h1 : k ≤ q / 2) : GivesOne (k : Fq) := by
  have hq : q = 8380417 := rfl
  have hv : (k : Fq).val = k := ZMod.val_cast_of_lt (by omega)
  have hk : (k : Fq) ≠ 0 := fun e => by rw [e, ZMod.val_zero] at hv; omega
  refine ⟨hk, ?_⟩
  obtain ⟨r1, r2⟩ := Classical.epsilon_spec (p := fun s : Fq => s.val ≤ q / 2 ∧ s * s = (k : Fq) * (k : Fq))
    ⟨k, by rw [hv]; exact h1, rfl⟩
  rcases mul_self_eq_mul_self_iff.1 r2 with e | e
  · exact e
  · exfalso
    rw [e, ZMod.neg_val, if_neg hk, hv] at r1
    omega

def bitF (u : ℕ) : Fq := (bitN u : Fq)

def numF (i len : ℕ) : Fq := ∑ j ∈ range len, 2 ^ j • bitF (i + j)

theorem not_sq_of_jacobi {a : ℤ} (h : jacobiSym a q = -1) : ¬ IsSquare (a : Fq) := by
  have h2 : legendreSym q a = -1 := by rw [jacobiSym.legendreSym.to_jacobiSym]; exact h
  exact (legendreSym.eq_neg_one_iff q).1 h2

theorem not_square_slot {g : Fq} (hg : g ≠ 0) :
    ¬ IsSquare (g * (((9 : ℕ) : Fq) + 296) * (g * (((9 : ℕ) : Fq) + (941781 + (13 - ((4 : ℕ) : Fq)))))) := by
  have k := not_sq_of_jacobi (a := ((9 : ℕ) + 296) * ((9 : ℕ) + (941781 + (13 - (4 : ℕ))))) (by norm_num)
  push_cast at k ⊢
  rintro ⟨r, hr⟩
  refine k ⟨r / g, ?_⟩
  field_simp
  linear_combination hr

end JoinRun
end Gyre.Async
