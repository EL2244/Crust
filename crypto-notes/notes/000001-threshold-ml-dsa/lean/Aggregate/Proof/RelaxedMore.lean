import Aggregate.Proof.Relaxed
import Quantum.Lift.Proof.Ladder
import Common.Ladder.Main
/-! # Relaxed forgery at a uniform matrix, and the lift of its reductions -/
noncomputable section
namespace Aggregate.Relaxed
open Classical Common Common.Ladder Quantum Quantum.Lifting Function

theorem atUniform : AtUniform := fun Z V ν L qh qs B h => by
  intro W F
  have c (k) : (F k).Calls Sum.isLeft (qh + (L + 2) * qs) := (Sim.calls_sim (h k).1 (h k).2 []).map
  refine ⟨?_, fun a t => ⟨(c (a, t)).bind fun _ => ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide,
    fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    (c (a, t)).bind fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  have a := onIdealDraws Z V ν (unif _) L qh qs B h
  have b := irregular_le
  rw [mean_ind] at b
  refine a.trans (add_le_add_right (α := ℝ) ?_ _)
  linarith

theorem published : Published := fun Z V ν L qh qs B hB => by
  intro W F
  obtain ⟨h1, c⟩ := atUniform Z V ν L qh qs B hB
  obtain ⟨-, e1, e2, e3, e4⟩ := sideOracles Z V ν
  have c' := fun a t => e4 _ _ _ (c a t).2
  obtain ⟨o1, o2⟩ := oneOracle 724481 _ _ (by norm_num) c'
  have o3 := uniform_ball.2.2.2 724481 _ _ o2
  simp only [World.mlwe65, World.stmsis65, e1, e3] at h1 ⊢
  simp only [oracleLoss, stmsisPublished] at ⊢
  push_cast at o1 o3 ⊢
  rw [add_assoc _ (2 : ℝ) 1, show (2 : ℝ) + 1 = 3 by norm_num] at o3
  exact close h1 o1 o3

section
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (L : ℕ) {β : Type}
variable {q d h qs : ℕ} {A : Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes)
  (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Forgery)} {enc} (c : A.Usual Sum.isLeft enc q d h)
  (hs : Sends Sum.isLeft A.shadow qs)
include c hs
theorem served (last : Bytes × Forgery → ((Rho × Mat) × Vec 6 Fq) × Written → (World.romWith ν).Prog β) (n)
    (hl : ∀ r s, Law.Calls (fun _ => true) (last r s) n) {F}
    (e : ∀ p j, F p j = pure j >>= fun k => (p k).serve (simHost ν L k) [] >>= fun r => last r.1 (k, r.2)) :
    Lifts F A (fun _ => true) (Known (fun _ => true) fun y => enc (.inl y)) q d ((L + 2) * qs + h + n) := by
  refine lifts_served ⟨c.1, fun i => (c.2 i).mono (fun _ => .inl) le_rfl le_rfl le_rfl⟩ pure id (fun k => simHost ν L k) []
    last (fun _ => trivial) ?_ (fun k => own_of_calls (m := (!·.isLeft)) (fun x hx => by simpa using hx) ?_ (hs k) _) hl e
  · rintro k ((x | z) | m) s hx
    · cases e : s.lookup x with
      | none => exact .inr ⟨.inl x, id, rfl, by simp only [simHost, Ladder.overlay, e]; rfl, fun _ => rfl⟩
      | some y => exact .inl ⟨y.1, by simp only [simHost, Ladder.overlay, e]; rfl⟩
    · exact .inr ⟨.inr z, id, rfl, rfl, fun _ => rfl⟩
    · simp at hx
  · rintro (x | m) s hx
    · simp at hx
    · exact Law.calls_map.2 (Nat.add_comm 2 L ▸ calls_bind_add (law_calls (calls_digest (c := 1) _ _
        (calls_overlay ν s.2))) fun _ => calls_attempts ..)
end

theorem lifting : Lifting := fun Z V ν L q d h qs A enc c hs => by
  intro W
  have hk (y) : ((World.romWith ν).hash y).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  refine ⟨served ν L c hs (fun r s => accepts (World.romWith ν).hash (.of s.1.1 s.1.2) r.1 r.2) 4
      (fun _ _ => law_calls ?_) fun _ _ => Law.map_bind ..,
    served ν L c hs (fun r s => (World.romWith ν).hash (PK.of s.1.1 s.1.2).encode >>= fun a =>
      (World.romWith ν).hash (take 64 a ++ r.1) >>= fun b => pure (take 64 b, r.2)) 2
      (fun _ _ => law_calls ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩)
      fun p j => Law.map_bind Prod.fst ((p j).serve (simHost ν L j) []) _⟩
  rw [accepts_eq]
  exact calls_bind (calls_digest (c := 1) _ _ hk) (m := 2) fun _ => calls_bind (hk _) (m := 1) fun _ =>
      calls_bind (hk _) (m := 0) fun _ => trivial
end Aggregate.Relaxed
