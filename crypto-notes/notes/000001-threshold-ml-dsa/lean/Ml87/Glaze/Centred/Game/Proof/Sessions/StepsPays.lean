import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsCosts
import Ml87.Glaze.Centred.Game.Proof.Sessions.Runs
-- A copy of `Glaze.Centred.Game.Proof.Sessions.StepsPays` at the constants of ML-DSA-87.
/-! # Sessions: weighted counts with a test of the result and the budget that is left, and the pools that were joined -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

/-- On each path the calls cost at most `n`, and the result meets `P` with the budget that is left. -/
def Pays {Q α : Type} {R : Q → Type} (c : Q → ℕ) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .draw p k, n, P => ∀ b ∈ p.support, Pays c (k b) n P
  | .ask x k, n, P => c x ≤ n ∧ ∀ r, Pays c (k r) (n - c x) P
namespace Pays
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ} {a b n : ℕ} {P : α → ℕ → Prop}
  {P' : β → ℕ → Prop}
theorem pure {x : α} (h : P x n) : Pays c (Pure.pure x : Prog Q R α) n P := h
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Pays c p n P) (hf : ∀ x m, P x m → Pays c (f x) m P') :
    Pays c (p >>= f) n P' := by
  induction p generalizing n with
  | ret x => exact hf x n hp
  | draw q k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem map {p : Prog Q R α} {f : α → β} (hp : Pays c p n fun x => P' (f x)) : Pays c (f <$> p) n P' := hp.bind fun _ _ h => h
theorem imp {P₂ : α → ℕ → Prop} {p : Prog Q R α} (hp : Pays c p n P) (i : ∀ x m, P x m → P₂ x m) : Pays c p n P₂ := by
  have := hp.bind (f := Pure.pure) (P' := P₂) i
  rwa [bind_pure] at this
theorem of_costs {p : Prog Q R α} (hp : Costs c p a) (l : a + b ≤ n) : Pays c p n fun _ m => b ≤ m := by
  induction p generalizing a n with
  | ret x => exact le_of_add_le_right l
  | draw q k ih => exact fun x hx => ih x (hp x hx) l
  | ask x k ih => exact ⟨by have := hp.1; omega, fun r => ih r (hp.2 r) (by have := hp.1; omega)⟩
theorem costs {p : Prog Q R α} (hp : Pays c p n P) : Costs c p n := by
  induction p generalizing n with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
/-- A first part of cost `a`. -/
theorem cost_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Costs c p a) (l : a + b ≤ n) (hf : ∀ x m, b ≤ m → Pays c (f x) m P') :
    Pays c (p >>= f) n P' := (of_costs hp l).bind hf
/-- A first part that costs nothing. -/
theorem free_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Costs c p 0) (hf : ∀ x m, n ≤ m → Pays c (f x) m P') :
    Pays c (p >>= f) n P' := cost_bind hp (by omega) hf
theorem sample_bind {p : PMF α} {f : α → Prog Q R β} (hf : ∀ x, Pays c (f x) n P') : Pays c (Common.sample p >>= f) n P' :=
  fun x _ => hf x
theorem ite {C : Prop} {_ : Decidable C} {p p' : Prog Q R α} (h : C → Pays c p n P) (h' : ¬ C → Pays c p' n P) :
    Pays c (if C then p else p') n P := by split_ifs with e; exacts [h e, h' e]
theorem elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : o = none → Pays c p n P) (h' : ∀ b, o = some b → Pays c (f b) n P) :
    Pays c (o.elim p f) n P := by cases o; exacts [h rfl, h' _ rfl]
theorem foldlM {l : List β} {f : α → β → Prog Q R α} (hf : ∀ s x m, P s m → Pays c (f s x) m P) {s : α} (hs : P s n) :
    Pays c (l.foldlM f s) n P := by
  induction l generalizing s n with
  | nil => exact hs
  | cons x l ih => exact (hf s x n hs).bind fun _ _ h => ih h
/-- The host keeps an invariant of its state and the budget, at the calls that the program makes. -/
theorem serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → ℕ → Prop} {ok : Q → Prop} {T : α → Prop}
    (hh : ∀ x s m, ok x → I s m → Pays c' (h x s) m fun r => I r.2) {p : Prog Q R α} (hp : Runs ok T p) {s : σ} (hs : I s n) :
    Pays c' (p.serve h s) n fun r => I r.2 := by
  induction p generalizing s n with
  | ret x => exact hs
  | draw q k ih => exact fun x _ => ih x (hp x) hs
  | ask x k ih => exact (hh x s n hp.1 hs).bind fun r _ e => ih r.1 (hp.2 r.1) e
theorem and_runs {ok : Q → Prop} {T : α → Prop} {p : Prog Q R α} (hp : Pays c p n P) (hT : Runs ok T p) :
    Pays c p n fun x m => P x m ∧ T x := by
  induction p generalizing n with
  | ret x => exact ⟨hp, hT⟩
  | draw q k ih => exact fun x hx => ih x (hp x hx) (hT x)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r) (hT.2 r)⟩
/-- The host keeps an invariant of its state, and answers each call within its weight. -/
theorem serve_costs {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (hh : ∀ x s, I s → Costs c' (h x s) (c x))
    (keep : ∀ x s, I s → Runs (fun _ => True) (fun r => I r.2) (h x s)) {p : Prog Q R α} (hp : Pays c p a P)
    (l : a ≤ n) {s : σ} (hs : I s) : Pays c' (p.serve h s) n fun r m => ∃ m' ≤ m, P r.1 m' := by
  induction p generalizing a n s with
  | ret x => exact ⟨a, l, hp⟩
  | draw q k ih => exact fun x hx => ih x (hp x hx) l hs
  | ask x k ih =>
    exact ((of_costs (b := a - c x) (hh x s hs) (by have := hp.1; omega)).and_runs (keep x s hs)).bind fun r m e =>
      ih r.1 (hp.2 r.1) e.1 e.2
end Pays

/-- A sum falls by `d` if one term does and no term grows. -/
theorem sum_drop {ι : Type} {S : Finset ι} {f g : ι → ℕ} {d : ℕ} (h : ∀ x ∈ S, f x ≤ g x) {x : ι} (hx : x ∈ S) (e : f x + d ≤ g x) :
    ∑ y ∈ S, f y + d ≤ ∑ y ∈ S, g y := by
  rw [← add_sum_erase S f hx, ← add_sum_erase S g hx]
  have := sum_le_sum (s := S.erase x) fun y hy => h y (mem_of_mem_erase hy)
  omega
/-- New terms are paid from the room that is left under a cap. -/
theorem sum_room {ι : Type} {J J' : Finset ι} {f size : ι → ℕ} {c Q : ℕ} (h : ∀ x, f x ≤ c * size x) (s : J ⊆ J')
    (cap : ∑ x ∈ J', size x ≤ Q) :
    ∑ x ∈ J', f x + c * (Q - ∑ x ∈ J', size x) ≤ ∑ x ∈ J, f x + c * (Q - ∑ x ∈ J, size x) := by
  rw [← sum_sdiff s (f := f)]
  rw [← sum_sdiff s (f := size)] at cap ⊢
  have e : ∑ x ∈ J' \ J, f x ≤ c * ∑ x ∈ J' \ J, size x := by rw [mul_sum]; exact sum_le_sum fun x _ => h x
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le cap
  rw [Nat.add_sub_cancel_left, show ∀ a b r : ℕ, a + b + r - b = a + r by omega, Nat.mul_add]
  omega

variable {Γ : Setting}
/-- The joined pools after a step. -/
def joinsAfter (w : Log (scheme Γ)) : Command (types Γ) ⊕ In Γ → Finset (B32 × Order Γ)
  | .inr (.join id _ B) => insert (id, B) (joins w)
  | _ => joins w
theorem joins_after_step (w : Log (scheme Γ)) (i run x o n) : joins (w.add (.step i run x o n)) = joinsAfter w x := by
  rcases x with x | x
  · rfl
  · cases x <;> first | rfl | simp [joins, joinsAfter, Log.add]
theorem joins_le_after (w : Log (scheme Γ)) (x) : joins w ⊆ joinsAfter w x := by
  unfold joinsAfter; split; exacts [subset_insert .., Subset.rfl]
theorem joinsAfter_cap {Qa Qs : ℕ} {w : Log (scheme Γ)} {i run x} (h : (model Γ Qa Qs).allows w i run x)
    (cap : ∑ p ∈ joins w, p.2.size ≤ Qa) : ∑ p ∈ joinsAfter w x, p.2.size ≤ Qa := by
  unfold joinsAfter; split; exacts [h, cap]
theorem joins_first (u) (l : List (Party Γ.ρ)) : joins (Γ := Γ) ⟨u, l.map .corrupt⟩ = ∅ := by
  simp [joins]
/-- On each row the threshold and the block are not empty, and at most nine parties lie outside a set of `T - 1`. -/
theorem row_hidden {ρ : Row} (h : ρ ∈ rows) : 1 ≤ ρ.K ∧ ρ.T - 1 < ρ.T' ∧ ρ.N - (ρ.T - 1) ≤ 9 :=
  (by decide +kernel : ∀ ρ ∈ rows, 1 ≤ ρ.K ∧ ρ.T - 1 < ρ.T' ∧ ρ.N - (ρ.T - 1) ≤ 9) ρ h

end Glaze.Game.Sess
