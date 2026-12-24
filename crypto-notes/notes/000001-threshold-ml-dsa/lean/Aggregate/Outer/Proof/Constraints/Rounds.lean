import Aggregate.Outer.Proof.Constraints.Batch
import Aggregate.Outer.Statement.BaseField
import Aggregate.Outer.Statement.OpeningByRuns

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop
namespace Front

section Trees
variable {A B : Type}

theorem rounds_bind {q : A → Prot B} {m : ℕ} (hq : ∀ a, Rounds (q a) m) :
    ∀ {p : Prot A} {n : ℕ}, Rounds p n → Rounds (p.bind q) (n + m)
  | .done none, _, _ => trivial
  | .done (some a), n, h => by
    obtain rfl : n = 0 := h
    rw [Nat.zero_add]; exact hq a
  | .send _ _, _, h => fun x => rounds_bind hq (h x)
  | .chal _ _ _, n, h => ⟨by have := h.1; omega, fun c => by
    rw [show n + m - 1 = n - 1 + m by have := h.1; omega]
    exact rounds_bind hq (h.2 c)⟩

theorem rounds_map (g : A → B) {p : Prot A} {n : ℕ} (h : Rounds p n) : Rounds (p.map g) n :=
  rounds_bind (q := fun a => ret (g a)) (m := 0) (fun _ => rfl) h

theorem rounds_check {b : Prop} [Decidable b] {k : Prot A} {n : ℕ} (h : Rounds k n) :
    Rounds (check b k) n := by
  unfold Prot.check
  split
  · exact h
  · trivial

theorem rounds_ground {C : Type} [Fintype C] [Nonempty C] {k : C → Prot A} {n gv : ℕ}
    (h : ∀ c, Rounds (k c) n) : Rounds (ground gv C k) (n + 1) :=
  ⟨by omega, fun c => rounds_check (h c.2)⟩

end Trees

variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [Field E4]
  [Algebra E E4] [Algebra K E] (S : Sys K E E4)

theorem rounds_rows (τ : ℕ → E) : ∀ (k : ℕ) (st : E × (ℕ → E)), Rounds (rowRounds τ k st) k
  | 0, _ => rfl
  | k + 1, _ => by
    unfold rowRounds
    split_ifs
    · exact fun _ => rounds_ground fun _ => rounds_rows τ k _
    · exact fun _ => rounds_ground fun _ => rounds_rows τ k _

theorem rounds_steps456 (rp : ℕ → E) (s : Fin 64 → E) : Rounds (S.steps456 rp s) (S.ly.m + 2) := by
  rw [steps456_eq]
  refine rounds_ground (n := S.ly.m + 1) fun _ => rounds_bind (fun st => ?_) (rounds_rows _ _ _)
  intro v
  refine rounds_check (rounds_ground (n := 0) fun _ => ?_)
  rfl

theorem rounds_front {step3 : Prot ((ℕ → E) × (Fin 64 → E))} {n : ℕ} (h : Rounds step3 n) :
    Rounds (S.front step3) (n + (S.ly.m + 2)) := by
  have key : ∀ o : (ℕ → E) × (Fin 64 → E), Rounds ((S.steps456 o.1 o.2).map
      fun c => (c.1, fun y => c.2 (bitsOf y))) (S.ly.m + 2) := by
    intro o
    have := rounds_steps456 S o.1 o.2
    generalize S.steps456 o.1 o.2 = p at this
    exact rounds_map _ this
  have := rounds_bind key h
  unfold Sys.front
  with_reducible exact this

end Front
end Aggregate.Iop
