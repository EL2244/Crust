import Shamir.Protocol.Defs
/-! Additive maps of many sharings commute with the forms of the scheme. -/
namespace Faest.Shamir.Pv
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses Pairs Secret)
open List (finRange range)
variable {n ν : Nat} {ι κ : Type}

def Add (φ : (κ → K) → K) : Prop := ∀ M N, φ (fun c => M c + N c) = φ M + φ N

theorem Add.zero {φ : (κ → K) → K} (h : Add φ) : φ (fun _ => 0) = 0 := by
  have := h (fun _ => 0) (fun _ => 0)
  simp only [K.add_zero] at this
  grind

theorem Add.total {φ : (κ → K) → K} (h : Add φ) (l : List ι) (f : ι → κ → K) :
    φ (fun c => total l (f · c)) = total l fun i => φ (f i) := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact (h (f a) _).trans (congrArg _ ih)

theorem Add.times {φ : (κ → K) → K} (h : Add φ) (b) (M : κ → K) : φ (fun c => times b (M c)) = times b (φ M) := by
  cases b
  · exact h.zero
  · rfl

theorem Add.eval {φ : (κ → K) → K} (h : Add φ) (c : Table n ν) (X : κ → Sharing n ν) :
    c.eval (fun i p => φ (X · i p)) = φ fun w => c.eval (X w) := by
  simp only [Table.eval, sum]
  rw [h.total]
  refine total_congr fun i _ => ?_
  rw [h.total]
  exact total_congr fun p _ => (h.times ..).symm

theorem Add.value {φ : (κ → K) → K} (h : Add φ) (X : κ → Sharing n ν) :
    value (fun i p => φ (X · i p)) = φ fun w => value (X w) := by
  simp only [Shamir.value, sum]
  rw [h.total]
  refine total_congr fun i _ => ?_
  rw [h.total]

theorem Add.valid {φ : (κ → K) → K} (h : Add φ) (S : Scheme n) (X : κ → Sharing n S.ν) (v : ∀ w, S.valid (X w) = true) :
    S.valid (fun i p => φ (X · i p)) = true := by
  simp only [Scheme.valid, List.all_eq_true, decide_eq_true_eq] at v ⊢
  intro c hc
  rw [h.eval]
  simp only [fun w => v w c hc]
  exact h.zero

theorem sum_add (f g : Fin n → K) : (sum fun i => f i + g i) = sum f + sum g := total_add ..

/-- The local inner products add up to the inner product of the values. -/
theorem inner_sum {S : Scheme n} (L : S.Laws) (uv : Pairs) (a : ∀ q ∈ uv, q.1.Additive ∧ q.2.Additive)
    (Y : Cell → Sharing n S.ν) (v : ∀ c, S.valid (Y c) = true) :
    (sum fun i => sum fun k => Three.inner uv (Y · i k)) = Three.inner uv fun c => value (Y c) := by
  induction uv with
  | nil => simp [Three.inner, sum]
  | cons q uv ih =>
    have e (M : Memory) : Three.inner (q :: uv) M = q.1 M * q.2 M + Three.inner uv M := rfl
    have ⟨a1, a2⟩ := a q (List.mem_cons_self ..)
    simp only [e, sum_add, ih fun x hx => a x (List.mem_cons_of_mem _ hx)]
    congr 1
    have := L.product _ _ (Add.valid a1 S Y v) (Add.valid a2 S Y v)
    rw [Add.value a1, Add.value a2] at this
    exact this

theorem Add.worth {φ : (κ → K) → K} (h : Add φ) (S : Scheme n) (H) (X : κ → Sharing n S.ν) :
    Shamir.value (S.recovered H fun i p => φ (X · i p)) = φ fun w => Shamir.value (S.recovered H (X w)) := by
  rw [← h.value]
  exact congrArg Shamir.value (funext fun i => funext fun p => h.eval ..)

end Faest.Shamir.Pv
