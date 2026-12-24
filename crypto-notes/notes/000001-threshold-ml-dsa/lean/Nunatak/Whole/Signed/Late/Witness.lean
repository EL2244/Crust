import Nunatak.Whole.Signed.Late.Main
import Nunatak.Whole.Signed.Witness.Play
/-! # The game with the wider win is won and lost, and the sizes of the header -/
noncomputable section
namespace Nunatak.Whole.Signed.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Signed (Scheme Said Plain)
open Nunatak.Engine.Keygen.Signed.Witness (Sure)
open Nunatak.Whole.Bytes (Both)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option exponentiation.threshold 600
/-- A forger with no bound on its work that follows key generation wins the game with the wider win. -/
theorem later_won {G : FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party)
  (code : Party → Said κ → Bytes) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Engine.Wire.Record F M L)
  (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat) (dg : Keygen.Signed.Digest G κ Γ) (H : Bytes → Out)
  (C : Engine.Wire.Code F M L) (ik : Γ.PK) (pl : Plain Γ code) (sure : Sure Γ) (hd : ∀ ik ρ hs, NoDraw (dg ik ρ hs)) [EarlyRule] (strong : Bool)
  (ρ : Roles) : ∃ B, 1 - 3 * κ.fails ≤ Late.later c code e e' Fw D nm Mac prf expandA dg H C strong Set.univ B := by
  obtain ⟨out, h⟩ := winnable c e e' Fw D nm Mac prf expandA H C ik pl sure hd strong ρ
  exact ⟨_, h.trans (Late.wider' H expandA G κ Γ F M e e' L L' C D nm Mac Fw prf c code dg strong _ _ pl)⟩
/-- The follower keeps the counts of the bounds whatever it outputs. It wins with some output, and with a signature that sets every hint
it wins only by the failures of ML-KEM. -/
theorem later_counts {G : FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party)
  (code : Party → Said κ → Bytes) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Engine.Wire.Record F M L)
  (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat) (dg : Keygen.Signed.Digest G κ Γ) (H : Bytes → Out)
  (C : Engine.Wire.Code F M L) (ik : Γ.PK) (pl : Plain Γ code) (sure : Sure Γ) (hd : ∀ ik ρ hs, NoDraw (dg ik ρ hs)) [EarlyRule] (strong : Bool)
  (ρ : Roles) (b : Budget) :
    let B (out : Nunatak.Key → Sig) := follower (κ := κ) (F := F) (M := M) c D nm Mac prf expandA H ik ρ out
    (∀ out, Starts c (B out) 1 1 ∧ Generates c (B out) 20 2160 ∧ (B out).Counts 0 0 ∧ (B out).Within b ∧ (B out).Requests 0) ∧
    (∃ out, 1 - 3 * κ.fails ≤ Late.later c code e e' Fw D nm Mac prf expandA dg H C strong Set.univ (B out)) ∧
    Late.later c code e e' Fw D nm Mac prf expandA dg H C strong Set.univ (B fun _ => ⟨[], 0, fun _ => true⟩) ≤ 3 * κ.fails := by
  obtain ⟨out, h⟩ := winnable c e e' Fw D nm Mac prf expandA H C ik pl sure hd strong ρ
  refine ⟨fun out => met c D nm Mac prf expandA H ik ρ out 0 0 0 b,
    ⟨out, h.trans (Late.wider' H expandA G κ Γ F M e e' L L' C D nm Mac Fw prf c code dg strong _ _ pl)⟩, ?_⟩
  have l := follow_then c D nm Mac prf expandA ik pl sure hd ρ (fun _ => (0, ·) <$> after (X := signed G κ Γ L c) c e e' Fw H expandA C
    strong 0 fun pk _ => pure ([], ⟨[], 0, fun _ => true⟩)) (fun y _ => ¬ y.2) fun pk sg own s h _ => ?_
  · rw [Keygen.Signed.chance, ← Functor.map_map _ Not, Env.pr_not] at l
    have k : Late.later c code e e' Fw D nm Mac prf expandA dg H C strong Set.univ
        (follower c D nm Mac prf expandA H ik ρ fun _ => ⟨[], 0, fun _ => true⟩) ≤ Keygen.Signed.chance c code D nm Mac prf expandA dg
        (fun y _ => y.2) (outside c e e' Fw expandA H C strong (follower c D nm Mac prf expandA H ik ρ fun _ => ⟨[], 0, fun _ => true⟩)) := by
      rw [← Keygen.Signed.same_game, Late.later, Keygen.Signed.timed_eq c D nm Mac prf expandA dg pl,
        Keygen.Signed.timed_eq c D nm Mac prf expandA dg pl]
      exact Env.pr_mono_map _ _ fun y _ h => h.1.1
    rw [follower_outside, Keygen.Signed.chance] at k
    linarith
  obtain ⟨u, v, -, e₁⟩ := Bound.Witness.after_ended c e e' Fw D nm Mac prf expandA Keygen.Signed.flat H C strong
    (fun _ => ⟨[], 0, fun _ => true⟩) h
  rw [serve_map, after_up c code e e' Fw D nm Mac prf expandA dg Keygen.Signed.flat H C strong 0 fun _ => ([], ⟨[], 0, fun _ => true⟩), e₁]
  intro hp
  have e₂ : (_ ∧ weight (fun _ => true) ≤ 55) = _ :=
    Prog.ret.inj (accepts_pure (Q := Empty) (R := fun _ => Unit) H (.of u.key.1 u.key.2) [] ⟨[], 0, fun _ => true⟩)
  have := (e₂ ▸ hp : _ ∧ weight (fun _ => true) ≤ 55).2
  simp [weight] at this
/-- The numbers of the header, at heuristic prices that are linear in the work. -/
theorem later_sizes : (2 : ℝ) * (2 ^ 128 / 2 ^ 181) = 1 / 2 ^ 52 ∧ (2 : ℝ) * (2 ^ 157 / 2 ^ 181) = 1 / 2 ^ 23 ∧ (2 : ℝ) * (2 ^ 157 / 2 ^ 252) = 1 / 2 ^ 94 ∧
    ((2:ℝ) ^ 128 + 301 * 2 ^ 64) ^ 2 / 2 ^ 512 + (2 ^ 20) ^ 2 / 2 ^ 255 < 1 / 2 ^ 214 ∧
    (1 : ℝ) / 2 ^ 214 < ((2:ℝ) ^ 128 + 301 * 2 ^ 64) ^ 2 / 2 ^ 512 + (2 ^ 20) ^ 2 / 2 ^ 255 + (2 ^ 20) ^ 2 / 2 ^ 255 ∧
    ((2:ℝ) ^ 128 + 301 * 2 ^ 64) ^ 2 / 2 ^ 512 + (2 ^ 20) ^ 2 / 2 ^ 255 + (2 ^ 20) ^ 2 / 2 ^ 255 < 1 / 2 ^ 213 ∧
    (1 : ℝ) / 2 ^ 31 < 2 * (2 ^ 150 / 2 ^ 181) * 2 ∧ (2 : ℝ) * (2 ^ 150 / 2 ^ 181) = 1 / 2 ^ 30 := by norm_num
end Nunatak.Whole.Signed.Witness
