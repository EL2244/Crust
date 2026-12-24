import Sylvanite.Spec.Uc.DataSealed
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-! The bounds on the calls of the simulators: each is broken by a simulator that makes one call too many, and the
claim has them with the numbers that the paper states. -/
namespace Sylvanite.Witness.UcFrugal
open Final Uc Model

/-- Strings are numbers, and those from 8 on belong to other protocols. -/
noncomputable abbrev M₁ : Model ℕ fun _ => Unit := fixed fun _ => ()
noncomputable def W₁ : World ℕ (fun _ => Unit) Unit :=
  { M := fixed fun | .inl _ => () | .inr _ => (), gate := fun _ e => e.elim, bytes := fun _ => [], blank := () }
abbrev out (b : ℕ) : Prop := 8 ≤ b

/-- The program that asks the queries `l` and returns `a`. -/
def asks {G α} {RG : G → Type} (a : α) : List G → Comp G RG α
  | [] => pure a
  | q :: l => .query q fun _ => asks a l

theorem asks_le {G α} {RG : G → Type} [∀ q, Inhabited (RG q)] {a : α} {l w n} (h : (asks (RG := RG) a l).Cost w n) :
    (l.map w).sum ≤ n := by
  induction l generalizing n with
  | nil => exact Nat.zero_le n
  | cons q l ih => have := h.of_query.1; have := ih (h.of_query.2 default); simp only [List.map_cons, List.sum_cons]; omega

/-! ### Our functionality -/

abbrev Query := (W₁.M.E ⊕ (ℕ ⊕ Point)) ⊕ Triple
abbrev hashes (b : ℕ) : Query := .inl (.inr (.inl b))
abbrev reads : Query := .inl (.inr (.inr (.other [] none, [], [])))
abbrev buys : Query := .inr (0, [], [])

instance (q : Query) : Inhabited (SumR (SumR W₁.M.RE (SumR (fun _ => Unit) fun _ => Unit)) (fun _ => Option Unit) q) := by
  rcases q with (e | _ | _) | _
  exacts [e.elim, ⟨()⟩, ⟨()⟩, ⟨none⟩]

/-- A simulator that asks `a q` on the hash query `q` and `b` on a compromise. -/
noncomputable def busy (a : ℕ → List Query) (b : List Query) : Simulator M₁ W₁ Unit where
  σ := Unit
  init := ()
  step
    | .inl (.inl e), _ => e.elim
    | .inl (.inr q), s => asks ((), s) (a q)
    | .inr (.corrupt _), s => asks (none, s) b
    | .inr (.key _), s | .inr (.upkeep _), s | .inr (.load _), s | .inr (.start ..), s | .inr (.finish ..), s =>
      pure (([], none), s)
    | .inr (.accept ..), s | .inr (.permit ..), s => pure (([], false), s)
    | .inr (.respond ..), s | .inr (.verdict ..), s => pure ([], s)

/-- At most two hashes for a hash query and one for a call. -/
abbrev Cheap (a : ℕ → List Query) (b : List Query) : Prop := (busy a b).Cheap out 2 fun _ => 1

theorem three_hashes : ¬ Cheap (fun _ => [hashes 0, hashes 1, hashes 2]) [] := fun h => absurd (asks_le (h.1 0 ()).1) (by decide)
theorem two_values : ¬ Cheap (fun _ => [reads, buys]) [] := fun h => absurd (asks_le (h.1 0 ()).2.1) (by decide)
theorem foreign_twice : ¬ Cheap (fun q => [hashes q, hashes q]) [] := fun h =>
  absurd (asks_le (h.1 8 ()).2.2.1) (by simp [wOn])
theorem foreign_other : ¬ Cheap (fun q => [hashes (q + 1)]) [] := fun h => absurd (asks_le (h.1 8 ()).2.2.2) (by simp [wOn])
theorem call_hashes : ¬ Cheap (fun _ => []) [hashes 0, hashes 1] := fun h => absurd (asks_le (h.2 (.corrupt 0) ()).1) (by decide)
theorem call_value : ¬ Cheap (fun _ => []) [buys] := fun h => absurd (asks_le (h.2 (.corrupt 0) ()).2.1) (by decide)
theorem call_foreign : ¬ Cheap (fun _ => []) [hashes 8] := fun h => absurd (asks_le (h.2 (.corrupt 0) ()).2.2) (by simp [wOn])

/-! ### Fig. 3 of JKX18 -/

namespace Fig3
open Jkx

instance (q : Act W₁) : Inhabited (q.Ans W₁) := by
  rcases q with _ | ⟨_, e⟩ | _
  exacts [⟨()⟩, e.elim, ⟨none⟩]

/-- A simulator that does `a q` on the hash query `q` and `b` on any other activation. -/
noncomputable def busy (a : ℕ → List (Act W₁)) (b : List (Act W₁)) : Jkx.Simulator W₁ M₁ Unit where
  σ := Unit
  init := ()
  step
    | .inl (.inl e), _ => e.elim
    | .inl (.inr q), s => asks ((), s) (a q)
    | .inr _, s => asks (([], []), s) b

/-- At most two hashes for a hash query and one for any other activation. -/
abbrev Cheap (a : ℕ → List (Act W₁)) (b : List (Act W₁)) : Prop := (busy a b).Cheap out 2 1
abbrev offline : Act W₁ := .cmd (.offline (.own 0, []) [])
abbrev completes : Act W₁ := .cmd (.rcv 0 true (.own 0, []))
abbrev four : List (Act W₁) := .replicate 4 (.cmd (.sndr 0))

theorem three_hashes : ¬ Cheap (fun _ => [.hash 0, .hash 1, .hash 2]) [] := fun h => absurd (asks_le (h.1 0 ()).1) (by decide)
theorem two_values : ¬ Cheap (fun _ => [offline, completes]) [] := fun h => absurd (asks_le (h.1 0 ()).2.1) (by decide)
theorem four_messages : ¬ Cheap (fun _ => four) [] := fun h => absurd (asks_le (h.1 0 ()).2.2.1) (by decide)
theorem foreign_twice : ¬ Cheap (fun q => [.hash q, .hash q]) [] := fun h =>
  absurd (asks_le (h.1 8 ()).2.2.2.1) (by simp [Jkx.wOn])
theorem foreign_other : ¬ Cheap (fun q => [.hash (q + 1)]) [] := fun h =>
  absurd (asks_le (h.1 8 ()).2.2.2.2) (by simp [Jkx.wOn])
theorem call_hashes : ¬ Cheap (fun _ => []) [.hash 0, .hash 1] := fun h => absurd (asks_le (h.2 .init ()).1) (by decide)
theorem call_value : ¬ Cheap (fun _ => []) [offline] := fun h => absurd (asks_le (h.2 .init ()).2.1) (by decide)
theorem call_messages : ¬ Cheap (fun _ => []) four := fun h => absurd (asks_le (h.2 .init ()).2.2.1) (by decide)
theorem call_foreign : ¬ Cheap (fun _ => []) [.hash 8] := fun h => absurd (asks_le (h.2 .init ()).2.2.2) (by simp [Jkx.wOn])
end Fig3

/-! ### The numbers -/

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : Nizk.ClientCfg P K}
  {k : Nizk.KeyCfg P} {D : Data C (proofs C.hashes c k)} {Leak : Type} {f : ℕ → Leak} {real} (h : D.Frugal f real)
include h

/-- A hash query costs at most 2^31 hashes and a call at most 2^42. -/
theorem numbers (s) : (∀ q, ((D.ucSim.mapLeak f).step (.inl (.inr q)) s).Cost wQ (2 ^ 31)) ∧
    ∀ q, ((D.ucSim.mapLeak f).step (.inr q) s).Cost wQ (2 ^ 42) :=
  ⟨fun q => (h.1.1 q s).1, fun q => (h.1.2 q s).1.mono (by cases q <;> norm_num [SimQ.cost])⟩

theorem numbers_fig3 (tag len) :
    (Jkx.simulator (D.spec.mapLeak f) (D.ucSim.mapLeak f) false ⊤ tag len).Cheap (outside C) (2 ^ 31) (2 ^ 42) :=
  h.2.1 tag len

end Sylvanite.Witness.UcFrugal
