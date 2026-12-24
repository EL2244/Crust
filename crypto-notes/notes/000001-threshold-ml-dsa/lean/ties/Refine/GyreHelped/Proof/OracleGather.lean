import Refine.GyreHelped.Proof.OracleMid
/-! # Reading many points of a table -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open scoped ENNReal

variable {N : ℕ} {ι : Type} (inp : ι → Inp)

/-- Both parts of the stream at the input of `i`. -/
def both (N : ℕ) (i : ι) : Reading N (Blk N) := do
  let h ← call (R := Point.V N) (.head (inp i))
  let t ← call (R := Point.V N) (.tail (inp i))
  pure (h, t)

theorem gather_known {u : ι → Blk N} {T : Table N} {l : List ι}
    (h : ∀ i ∈ l, T (.head (inp i)) = some (u i).1 ∧ T (.tail (inp i)) = some (u i).2) :
    ((gather (both inp N) l).serve (peek (Point.law N)) T : Pg _) = pure (fun i => if i ∈ l then u i else 0, T) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := h i List.mem_cons_self
    simp only [gather, both, serve_seq, serve_call, serve_pure, peek_some _ h1, peek_some _ h2, pure_bind,
      ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
    congr 2
    funext j
    by_cases c : j = i
    · subst c; simp
    · simp [c]

theorem unif_update {A B : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B] [Fintype (ι → A × B)] (i : ι) :
    lawOf (sample (unif (ι → A × B))) = lawOf (sample (unif A) >>= fun a => sample (unif B) >>= fun b =>
      sample (unif (ι → A × B)) >>= fun v => pure (update v i (a, b))) := by
  have := Layer.map_unif_onto (AddMonoidHom.mk' (fun x : A × B × (ι → A × B) => update x.2.2 i (x.1, x.2.1)) fun x y => by
    funext j
    by_cases c : j = i
    · subst c; simp
    · simp [c]) fun v => ⟨((v i).1, (v i).2, v), update_eq_self i v⟩
  simp only [lawOf, Env.law_sample, Env.law_sample_seq, Env.law_pure]
  rw [← this]
  refine ext_mean fun g => ?_
  rw [mean_map, mean_unif_prod, mean_bind]
  refine mean_congr _ fun a _ => ?_
  rw [mean_unif_prod, mean_bind]
  refine mean_congr _ fun b _ => ?_
  rw [this, mean_bind]
  simp only [mean_pure]; rfl

theorem gather_fresh [Fintype (ι → Blk N)] (inj : Injective inp) {T : Table N} {l : List ι} (nd : l.Nodup)
    (h : ∀ i ∈ l, T (.head (inp i)) = none ∧ T (.tail (inp i)) = none) :
    Sim (fun r u => (∀ i ∈ l, r.1 i = u i ∧ r.2 (.head (inp i)) = some (u i).1 ∧ r.2 (.tail (inp i)) = some (u i).2) ∧
        ∀ z, (∀ i ∈ l, z ≠ .head (inp i) ∧ z ≠ .tail (inp i)) → r.2 z = T z)
      ((gather (both inp N) l).serve (peek (Point.law N)) T) (sample (unif (ι → Blk N))) := by
  induction l generalizing T with
  | nil => exact Sim.of_forall _ fun _ => ⟨fun _ t => absurd t List.not_mem_nil, fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := h i List.mem_cons_self
    obtain ⟨new, nd⟩ := List.nodup_cons.1 nd
    have ne {j} (hj : j ∈ l) : inp j ≠ inp i := fun t => new (inj t ▸ hj)
    unfold Sim
    rw [show Env.closed.law _ = _ from unif_update i]
    simp only [gather, both, serve_seq, serve_call, serve_pure, peek_none _ h1, LawfulMonad.bind_assoc, pure_bind]
    refine Sim.same _ fun a => ?_
    rw [peek_none _ ((update_of_ne (by simp) _ _).trans h2), LawfulMonad.bind_assoc]
    refine Sim.same _ fun b => ?_
    rw [pure_bind]
    dsimp only
    refine (ih nd fun j hj => ?_).bind fun r u ⟨e1, e2⟩ => Sim.pure ⟨fun j hj => ?_, fun z hz => ?_⟩
    · obtain ⟨k1, k2⟩ := h j (List.mem_cons_of_mem _ hj)
      exact ⟨by rw [update_of_ne (by simp), update_of_ne (by simpa using ne hj), k1],
        by rw [update_of_ne (by simpa using ne hj), update_of_ne (by simp), k2]⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · simp only [update_self, true_and]
        rw [e2 _ fun k hk => ⟨by simpa using (ne hk).symm, by simp⟩, e2 _ fun k hk => ⟨by simp, by simpa using (ne hk).symm⟩,
          update_of_ne (by simp), update_self, update_self]
        exact ⟨rfl, rfl⟩
      · have : j ≠ i := fun t => new (t ▸ hj)
        simpa only [update_of_ne this] using e1 j hj
    · rw [e2 z fun k hk => hz k (List.mem_cons_of_mem _ hk), update_of_ne (hz i List.mem_cons_self).2,
        update_of_ne (hz i List.mem_cons_self).1]
end Refine.GyreHelped
