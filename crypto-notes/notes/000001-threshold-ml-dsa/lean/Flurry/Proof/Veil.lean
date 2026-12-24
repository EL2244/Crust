import Flurry.Proof.VeilEarly
import Flurry.Proof.VeilLate
import Flurry.Proof.BoxTop
import Common.Basic
import Common.OracleGames.Statement.Hide
import Common.Oracle
import Common.Prog
import Common.MLDSA
import Common.OracleGames.Proof.CountLaw
import Common.OracleGames.Statement.Base
import Common.OracleGames.Proof.Chains
import Common.OracleGames.Statement.Rules
import Common.OracleGames.Statement.Relay
/-! # The step Veils -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
namespace Veiled
variable {G : Setting} {σ α : Type}
/-- The calls of the box's oracle. Messages and side calls do not count. -/
abbrev reads : VeilCall G ⊕ Bytes ⊕ Own G → Bool := Sum.elim (fun c => !c matches .send _) fun _ => false
theorem side_calls (p : Act σ (Plain G) α) : ACalls reads (p.via toSide) 0 := fun s => by
  show Law.Calls _ ((p.run s).via toSide) 0
  generalize p.run s = u
  induction u with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih => exact ⟨le_rfl, ih⟩
theorem shut_calls (m : Mem G) (st x v) : ACalls reads (shutBox m st x v) 0 :=
  (ACalls.up (p := closed st m.next) (n := 0) ⟨le_rfl, fun _ => trivial⟩).bind fun _ => (ACalls.modify _).bind fun _ => .pure _
theorem shown_calls (j : ℕ) : ACalls (σ := σ) (reads (G := G)) (up (shown j)) 0 := .up ⟨le_rfl, fun _ => trivial⟩
theorem parts (A : Mat) (m : Mem G) :
    Parts (fun n _ p => ACalls reads p n) (veiling A) ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ m where
  h x := calls_H fun _ => by cases x <;> exact ⟨by simp, fun _ => trivial⟩
  f _ := calls_fips fun _ => ⟨le_rfl, fun _ => trivial⟩
  offer _ _ := (ACalls.sample _).bind fun _ => (shut_calls m _ _ _).bind fun _ => (side_calls _).bind fun _ => .pure _
  «open» _ _ := (shown_calls _).bind fun _ => (ACalls.modify _).bind fun _ => .pure _
  keep _ _ _ _ _ := side_calls _
  enter _ _ _ _ _ _ := side_calls _
  commit _ := (ACalls.sample _).bind fun _ => shut_calls m _ _ _
  reveal _ _ _ _ := (shown_calls _).bind fun _ => (ACalls.modify _).bind fun _ => .pure _
  answer _ _ _ _ _ _ _ := side_calls _
  give _ _ _ := side_calls _
  take _ _ _ _ := side_calls _
theorem own_calls (A rho x s) {o} (e : ∀ c, o c = reads c) :
    Law.Calls o ((step (guard (veiling (G := G) A)) rho A x).run s) (2 * G.N + 8) := by
  rw [funext e]
  exact Law.calls_mono (step_calls rho A x s ((parts A s.1).guard (graded_calls _)))
    (by cases x <;> simp only [Costs.step] <;> omega)
end Veiled
open Veiled in
theorem veils_step (relays : Relays) (keeping : Keeping) : Veils := by
  intro G E 𝒜 qS qD v x e hC hP hx he hs rule
  obtain ⟨run, fits⟩ := relays G _ _ _ (VeilReply G) (Plain G) plainLaw (fun A => guard (veiling A)) (pure (.empty 0))
    (goal E) 𝒜
  have res := rule _ _ _ _ (relay plainLaw (fun A => guard (veiling A)) (pure (.empty 0)) (goal E)) (fits _ _ 1 qS qD v hs
    fun A => ⟨fun x _ => by cases x <;> exact ⟨rfl, one_pos, fun _ => trivial⟩, fun _ _ => ⟨rfl, one_pos, fun _ => trivial⟩,
      fun _ _ => ⟨Nat.zero_le _, fun _ => trivial⟩, fun rho x s _ =>
        own_calls A rho x s fun c => by rcases c with (_ | _ | _) | _ <;> rfl⟩)
  rw [run] at res
  obtain ⟨Z, V, C, out, ok, hid, h1, h2⟩ := Box.carry (Label G) Seed (Cell G) (fun _ => unif _) qD (player E 𝒜)
  have card : (Fintype.card Seed : ℝ) = 2 ^ 384 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [card] at hid h1
  have near := res Z V C out ok hid
  have first : Near (safe masked E 𝒜).toReal (Hide.chance C true (player E 𝒜) out) 0 (qD ^ 2 / 2 ^ 385) :=
    chains.1 _ _ _ (((early keeping hC hP E 𝒜 hs).trans h1).trans_eq (by rw [← pow_succ']))
  have second : Near (Hide.chance C true (player E 𝒜) out) (safe (opened · False) E 𝒜).toReal x e :=
    chains.2.2.1 _ _ _ _ _ _ _ (add_le_add (h2.trans (late keeping hC hP E 𝒜 hs)) le_rfl) le_rfl near
  have all := chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg he)
    (div_nonneg (sq_nonneg _) (pow_nonneg zero_le_two _)) hx first second
  rwa [zero_add] at all
end Flurry
