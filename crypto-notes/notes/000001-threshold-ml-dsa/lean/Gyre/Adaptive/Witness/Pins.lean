import Gyre.Adaptive.Statement
/-! # Witness: a fall shows the party's coins and its points in each dealing -/
noncomputable section
namespace Gyre.Adaptive.Witness
open Common Classical Finset Gyre.Engine
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem infix_flatMap {α β : Type} {l : List α} {a : α} (f : α → List β) (h : a ∈ l) : f a <:+: l.flatMap f := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem h
  rw [List.flatMap_append, List.flatMap_cons]
  exact ⟨_, _, List.append_assoc ..⟩
/-- In the real game a fall within the bound shows the coins of each process of the party, and its points from each process that has dealt. -/
theorem fall_history (s : State p) (u : Inner p) (j : Party p) (hj : j ∉ u.fallen) (hc : #u.fallen < p.f) :
    ∃ r, answer (Q := Empty) (R := fun _ => Unit) (σ := Unit) Γ H E (fun _ _ _ _ _ _ v z => pure (v, z)) (fun _ s u _ => (s, u))
        (.fall j) ((s, u), ()) = pure (r, (s, { u with fallen := insert j u.fallen }), ()) ∧
      ∀ n x, s.procs[n]? = some x → (x.party = j → (List.ofFn (u.coins.of n)).flatMap List.ofFn <:+: r) ∧
        ∀ k ∈ x.own, pointsFrom u.coins k.rows n j <:+: r := by
  refine ⟨history u.coins s j, by simp only [answer, if_pos (And.intro hj hc)], fun n x hx => ?_⟩
  have m : (x, n) ∈ s.procs.zipIdx := List.mem_zipIdx_iff_getElem?.2 hx
  have i := (infix_flatMap (fun x : Proc p × ℕ => (if x.1.party = j then (List.ofFn (u.coins.of x.2)).flatMap List.ofFn else []) ++
    x.1.own.elim [] fun k => pointsFrom u.coins k.rows x.2 j) m).trans (List.prefix_append _
      (s.disk.flatMap fun x => if x.1 = j then List.ofFn x.2.2 else [])).isInfix
  refine ⟨fun e => List.IsInfix.trans ?_ i, fun k hk => List.IsInfix.trans ?_ i⟩
  · rw [if_pos e]; exact (List.prefix_append _ _).isInfix
  · rw [show x.own = some k from hk]; exact (List.suffix_append _ _).isInfix
end Gyre.Adaptive.Witness
