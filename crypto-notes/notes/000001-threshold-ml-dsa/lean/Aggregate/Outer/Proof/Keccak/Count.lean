import Aggregate.Outer.Statement.Keccak
import Aggregate.Outer.Statement.OpeningByRuns

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Keccak.Count

variable {S T : Type}

theorem rounds_bind {q : S → Prot T} {n : ℕ} (hq : ∀ s, Rounds (q s) n) :
    ∀ {p : Prot S} {m : ℕ}, Rounds p m → Rounds (p.bind q) (m + n)
  | .done none, _, _ => trivial
  | .done (some s), m, h => by
      simp only [Rounds] at h
      subst h
      simpa [Prot.bind] using hq s
  | .send _ _, _, h => fun x => rounds_bind hq (h x)
  | .chal _ _ _, m, h => ⟨by have := h.1; omega, fun c => by
      have h1 := h.1
      rw [show m + n - 1 = m - 1 + n by omega]
      exact rounds_bind hq (h.2 c)⟩

theorem rounds_ret (s : S) : Rounds (ret s) 0 := rfl

theorem rounds_check {b : Prop} [Decidable b] {k : Prot S} {m : ℕ} (h : Rounds k m) :
    Rounds (check b k) m := by
  unfold check
  split
  · exact h
  · trivial

theorem rounds_ground {gv : ℕ} {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {m : ℕ}
    (h : ∀ c, Rounds (k c) m) : Rounds (ground gv C k) (m + 1) :=
  ⟨Nat.succ_pos m, fun c => rounds_check (h c.2)⟩

variable {E : Type} [Field E] [Fintype E]

theorem rounds_rounds {round : ℕ → E → Prot (E × E)} (h : ∀ k claim, Rounds (round k claim) 1)
    (claim : E) : ∀ n, Rounds (rounds round claim n) n
  | 0 => rfl
  | n + 1 => by
      unfold rounds
      exact rounds_bind (n := 1)
        (fun o => rounds_bind (n := 0) (fun _ => rounds_ret _) (h n o.1)) (rounds_rounds h claim n)

theorem cubic_one (c : E) : Rounds (cubic c) 1 := fun _ => rounds_ground fun _ => rounds_ret _
theorem eq_one (n : ℕ) (o c : E) : Rounds (eqRound n o c) 1 :=
  fun _ => rounds_ground fun _ => rounds_ret _
theorem close_one (w : Fin 5 → E) (c : E) : Rounds (close w c) 1 :=
  fun _ => rounds_ground fun _ => rounds_ret _
theorem column_one (c : E) : Rounds (column c) 1 := fun _ => rounds_ground fun _ => rounds_ret _

theorem top_rounds (ly : Layout) : Rounds (top (E := E) ly) (9 + ly.fv + 1 + 1) :=
  rounds_ground fun _ => rounds_bind (n := 1)
    (fun _ => rounds_bind (n := 0) (fun _ => rounds_ret _) (close_one _ _))
    (rounds_rounds (fun _ c => eq_one _ _ c) _ _)

theorem lower_rounds (ly : Layout) (i : ℕ) (f : Form E) : Rounds (lower ly i f) (9 + ly.fv + 1) :=
  rounds_bind (n := 1) (fun _ => rounds_bind (n := 0) (fun _ => rounds_ret _) (close_one _ _))
    (rounds_rounds (fun k c => by
      by_cases hk : k < 9
      · simpa only [hk, if_true] using cubic_one c
      · simpa only [hk, if_false] using eq_one 2 _ c) _ _)

theorem lincheck_rounds (ly : Layout) (f : Form E) : Rounds (lincheck ly f) (6 + ly.lf) := by
  unfold lincheck
  refine rounds_bind (n := 0) (fun o => ?_) (rounds_rounds (fun _ c => column_one c) _ _)
  exact fun _ => rounds_check (rounds_ret _)

theorem step3_rounds (ly : Layout) : Rounds (step3 (E := E) ly) (67 + 6 * ly.fv + ly.lf) := by
  have low := fun i => lower_rounds (E := E) ly i
  have h := rounds_bind (lincheck_rounds ly) (rounds_bind (low 0) (rounds_bind (low 1)
    (rounds_bind (low 2) (rounds_bind (low 3) (rounds_bind (low 4) (top_rounds ly))))))
  rw [show 67 + 6 * ly.fv + ly.lf = 9 + ly.fv + 1 + 1 + (9 + ly.fv + 1) + (9 + ly.fv + 1) +
    (9 + ly.fv + 1) + (9 + ly.fv + 1) + (9 + ly.fv + 1) + (6 + ly.lf) by omega]
  exact h

end Aggregate.Iop.Keccak.Count
