import Stateless.Steps.Statement.Party
import Stateless.Proof.Completes
/-! # Steps 6 to 9 on true values give the signature on nonce 0 -/
noncomputable section
namespace Stateless.Steps
open Classical Finset Function Common
open Stateless.Sessions Stateless.Sessions.Honest
open Nunatak (ctOf signature)

/-- The message of step 8 has the form that step 9 asks for. -/
theorem formed8_send8 (V : Values) (S : Session) (m7 : Claims) : Formed8 S m7 (send8 V S m7) := by
  intro i e he
  rw [Option.mem_def, send8] at he
  by_cases h1 : UpTo S (Opens m7) i ∧ Opens m7 i
  swap
  · rw [if_neg h1] at he; cases he
  refine ⟨h1.1, h1.2, fun h => ?_⟩
  rw [if_pos h1] at he
  by_cases h2 : Fails8 V S m7 i
  · rw [if_pos h2, Option.some.injEq] at he
    rw [← he] at h
    exact absurd h Bool.false_ne_true
  rw [if_neg h2] at he
  by_cases h3 : LowerFailed S (Opens m7) (Fails8 V S m7) i.1
  swap
  · rw [if_neg h3] at he; cases he
  rw [if_pos h3, Option.some.injEq] at he
  refine ⟨by rw [← he]; rfl, fun ν hν r hr => (h3 ν hν r hr).imp_left fun ⟨a, hu, ho, hf⟩ => ⟨a, hu, ho, ?_⟩⟩
  exact ⟨_, (if_pos ⟨hu, ho⟩).trans (if_pos hf)⟩

/-- If a listed attempt of nonce 0 signs, step 9 on the true messages gives its signature. -/
theorem send9_first (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (J : Party) (key : Party → KeyPiece) (F : Pieces)
    (κ : Party → Party → TagKey) (S : Session) (x : Index) (hs : Gyre.Online.Short s) (hl : S.Lists (0, x)) :
    let t := image a.2 s; let pk := PK.of a t; let mu := muOf H pk S.msg
    let V := trueValues H a.2 s key F κ mu
    Signs H a.2 s F mu (0, x) → ∃ σ ∈ send9 H a.2 pk t V S (send6 V S) (send8 V S (send7 H pk t V S (send6 V S))) (0, x),
      IsSignature H a.2 s J F mu σ ∧ LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash H) 55 pk S.msg σ) True = 1 := by
  intro t pk mu V hsig
  have hw : ∀ j, V.w1 j = (trueView H a.2 s F mu j).1 := fun _ => rfl
  have ht : ∀ j, V.total j = polys (trueView H a.2 s F mu j).2.2 (trueView H a.2 s F mu j).2.1 := fun _ => rfl
  have none' {O G : Item → Prop} : LowerFailed S O G 0 := fun ν hν => absurd hν (Fin.not_lt_zero _)
  have hU : UpTo S (Pass7 H pk t V S (send6 V S)) (0, x) :=
    ⟨hl, fun y hy hly hp => hsig.1 y hy ((pass7_iff hw ht hly).1 hp)⟩
  have hP : Pass7 H pk t V S (send6 V S) (0, x) := (pass7_iff hw ht hl).2 hsig.2.1
  have hR : RespT (trueView H a.2 s F mu) (0, x) := hsig.2.2
  have hO : Opens (send7 H pk t V S (send6 V S)) (0, x) := (opens_iff _).2 ⟨hU, hP⟩
  have h8 : send8 V S (send7 H pk t V S (send6 V S)) (0, x) =
      some (claimOf V S.E₂ S.E₁ (0, x) respPolys, some (V.opens S.E₁ (0, x))) := by
    rw [send8_eq, if_pos ⟨(upTo_opens _).2 hU, hO⟩, if_neg fun h => (fails8_iff ht hO).1 h hR, if_pos none']
  obtain ⟨σ, hσ⟩ : ∃ σ, (settle H a.2 s J (F (label mu) 0).1 ((F (label mu) 0).2 x) mu).2 = some σ := by
    unfold settle; dsimp only; rw [if_pos (by exact hsig.2)]; exact ⟨_, rfl⟩
  have hval := Gyre.Online.passOut_valid (a := a) (m := S.msg) hs (passOut_of_settle hs hσ)
  have hacc : LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash H) 55 pk S.msg σ) True = 1 := by
    rw [hval, Gyre.Online.law_pure]; simp
  have e : sig9 H a.2 pk t V S (send6 V S) (0, x) (claimOf V S.E₂ S.E₁ (0, x) respPolys) (V.opens S.E₁ (0, x)).1
      (V.opens S.E₁ (0, x)).2 = σ := by
    unfold sig9
    rw [low6_eq ht hl, seen_resp _ _ _ _ _ (fun p => resp_mem p), ht, resp_polys,
      update_eq_self S.E₁ (fun j => (V.opens j (0, x)).1), update_eq_self S.E₁ (fun j => (V.opens j (0, x)).2)]
    unfold settle at hσ; dsimp only at hσ; rw [if_pos (by exact hsig.2)] at hσ
    exact Option.some.inj hσ
  refine ⟨σ, ?_, ⟨(0, x), hsig, fun ν hν => absurd hν (Fin.not_lt_zero _), hσ⟩, hacc⟩
  unfold sig9 at e
  rw [Option.mem_def, send9, h8]
  dsimp only
  rw [e, if_pos ⟨hU, hP, rfl, fun h => ((fails9_iff ht _).1 h).2 hR, none', hacc⟩]
end Stateless.Steps
