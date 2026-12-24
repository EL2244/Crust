import Aggregate.Circuit.Proof.Fidelity.Elems
import Aggregate.Circuit.Proof.Fidelity.WalkRules
import Aggregate.Circuit.Statement.Fidelity.Rows
import Aggregate.Circuit.Statement.Fidelity.TreeMeaning
import Aggregate.Inner.Statement.Machine
open Aggregate.Iop.Inner

open Aggregate.Circuit.Rounds

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

omit [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E] in
theorem times_succ (n : ℕ) (ss : List (Step K)) : times (n + 1) ss = ss ++ times n ss := by
  simp [times, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]

omit [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E] in
theorem times_cons {α : Type} (k : α) (ks : List α) (ss : List (Step K)) :
    times (k :: ks).length ss = ss ++ times ks.length ss := times_succ _ _

theorem liftT_flush : SpecT X σ (lift (flush X.O)) fun m (_ : Unit) m' => m' = m :=
  monoT (liftT spec_flush) fun _ _ _ _ h => h.2

theorem closedT {α : Type} {p : T R α} {Φ : Mach K → α → Mach K → Prop} (h : SpecT X σ p Φ) :
    SpecT X σ (closed X.O p) Φ :=
  monoT (bindT h fun a => bindT liftT_flush fun _ => pureT a) fun _ _ _ _ h => by
    obtain ⟨a, m₁, h1, u, m₂, h2, h3, h4⟩ := h
    rw [h3, h4, h2]; exact h1

theorem scopeT_spec {α : Type} {p : T R α} {Φ : Mach K → α → Mach K → Prop} (h : SpecT X σ p Φ) :
    SpecT X σ (Top.scopeT X.O p) Φ :=
  monoT (bindT liftT_flush fun _ => bindT h fun a => bindT liftT_flush fun _ => pureT a)
    fun _ _ _ _ h => by
      obtain ⟨u, m₁, h1, a, m₂, h2, v, m₃, h3, h4, h5⟩ := h
      rw [h4, h5, h3, ← h1]; exact h2

theorem over_runs {S : List (Step K)} (r : Lc R → Lc R → T R (Lc R × Lc R))
    (t : E → E → Prot (E × E))
    (hr : ∀ q c, SpecT X σ (r q c) fun m o m' =>
      Runs X (t (val φ σ q) (val φ σ c)) S m (val φ σ o.1, val φ σ o.2) m') :
    ∀ (ks : List ℕ) (st : Lc R × Pt R), SpecT X σ (along X.O r ks st) fun m o m' =>
      Runs X (Trees.overCoords t ks (sv φ σ st)) (times ks.length S) m (sv φ σ o) m'
  | [], st => monoT (pureT st) fun _ _ _ _ h => by
      rw [h.1, h.2]; exact .ret _ _
  | k :: ks, st => by
    refine monoT (bindT liftT_flush fun _ => bindT (hr (st.2 k) st.1) fun o =>
      over_runs r t hr ks (o.1, Tree.put st.2 k o.2)) ?_
    rintro _ m o m' ⟨u, m₁, rfl, a, m₂, h1, h2⟩
    rw [times_cons]
    refine Runs.bind h1 ?_
    simpa [sv, pv_put] using h2

theorem closed_over_runs {S : List (Step K)} (r : Lc R → Lc R → T R (Lc R × Lc R))
    (t : E → E → Prot (E × E))
    (hr : ∀ q c, SpecT X σ (r q c) fun m o m' =>
      Runs X (t (val φ σ q) (val φ σ c)) S m (val φ σ o.1, val φ σ o.2) m')
    (ks : List ℕ) (st : Lc R × Pt R) : SpecT X σ (closed X.O (along X.O r ks st)) fun m o m' =>
      Runs X (Trees.overCoords t ks (sv φ σ st)) (times ks.length S) m (sv φ σ o) m' :=
  closedT (over_runs r t hr ks st)

theorem rounds_runs {S : List (Step K)} (r : Lc R → T R (Lc R × Lc R)) (t : E → Prot (E × E))
    (hr : ∀ c, SpecT X σ (r c) fun m o m' =>
      Runs X (t (val φ σ c)) S m (val φ σ o.1, val φ σ o.2) m')
    (ks : List ℕ) (c : Lc R) : SpecT X σ (Rows.rounds X.O r ks c) fun m o m' =>
      Runs X (machRounds t ks (val φ σ c)) (times ks.length S) m (sv φ σ o) m' := by
  have h := closed_over_runs (S := S) (fun _ c => r c) (fun _ c => t c) (fun _ c => hr c) ks
    (c, fun _ => [])
  refine monoT h fun _ m o m' h => ?_
  simpa [sv, pv_nil, machRounds] using h

variable [Fintype K] [Nonempty K]

omit [Field K] [Field E] [Algebra K E] in
theorem overCoords_follows {S : List (Step K)} (t : E → E → Prot (E × E))
    (ht : ∀ q c, Follows (t q c) S) :
    ∀ (ks : List ℕ) (st : E × (ℕ → E)), Follows (Trees.overCoords t ks st) (times ks.length S)
  | [], _ => .ret _
  | k :: ks, st => by
    rw [times_cons]
    exact Follows.bind (ht _ _) fun o => overCoords_follows t ht ks _

theorem machRounds_follows {S : List (Step K)} (t : E → Prot (E × E)) (ht : ∀ c, Follows (t c) S)
    (ks : List ℕ) (c : E) : Follows (machRounds t ks c) (times ks.length S) :=
  overCoords_follows (fun _ c => t c) (fun _ c => ht c) ks _

end Aggregate.Iop.Fidelity.Rows
