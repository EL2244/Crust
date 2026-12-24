import Graupel.Proof.Tamper.Through
import Graupel.Turns.Keys.Strong.Proof.Plain.Mus
import Graupel.Turns.Keys.Strong.Proof.Plain.MsisCosts
/-! # After key generation, the strong forms of Graupel: the counts of the reductions to the PRF and to the hash -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_via costs_of_calls)
open Graupel.Out.Mu (spends_more)
open Graupel.Marked.Up (steps)
open Graupel.Release.Marks (Mark beyondGoal)
open Graupel.Tamper.Release (Opens)
open Upper (begun_empty hosted_grows)
attribute [local irreducible] Tamper.Short
variable {α : Type} {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin) (C : Finset Party) (win : Aim F T N α) {d e : ℕ}

theorem costs_opening {Q : Type} {R : Q → Type} {w : Q → ℕ} {ora : (z : Oracle) → Prog Q R z.Ans} (h : ∀ z, Proof.Whole.Costs w (ora z) d) :
    Proof.Whole.Costs w (((graupel F T N C).opening C).via ora) (d * 3) :=
  costs_via (w := fun _ => d) h (costs_map (costs_map (costs_of_calls (c := fun _ => true)
    (fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => (mul_one d).ge)))
theorem quiet (test κ g z r) : noting F T N test κ g (.oracle z) r = [] := rfl

/-! ## The reduction to the PRF -/
/-- A call to the problem weighs e, and a call to an oracle of the reduction weighs nothing. -/
theorem pays_toPrf : Pays (toPrf F T N o C win) (fun _ => e) 0 (fun x => if isOracle o x then 0 else 8960 * 0 + 14504 * e) (0 * 3) 0 :=
  pays_stages (costs_opening F T N C fun _ => costs_call _ le_rfl) (Graupel.pays_toPrf F T N .opened C).host
    fun _ _ _ => costs_map (Crew.Priced.free_via (fun _ => by exact costs_call _ le_rfl) _)
theorem profile_toPrf : (toPrf F T N o C win).Profile (isOracle o) (fun _ => false) fun _ => 1 := by
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr z), oracle_stages (fun _ _ => rfl) (quiet F T N _) z s, fun _ => weigh_side _ le_rfl⟩
theorem asks_prf {A : Caller F T N o α} {M : ℕ} (sends : Sends (isOracle o) A M) :
    Asks ((toPrf F T N o C win).run A ()) (2 ^ 14 * (M + 2)) :=
  Pass.sends_layer (profile_toPrf F T N o C win) ((pays_toPrf F T N o C win (e := 1)).own (k := 2 ^ 14) sends
    (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)) ()
/-- The reduction makes at most 2 ^ 15 calls of its own oracles for each message. -/
theorem budget_toPrf (M : ℕ) : ∃ left, (toPrf F T N o C (beyondGoal F T N)).Budget (isOracle o) (Solver.oracles fun _ => false)
    left M (2 ^ 15 * (M + 2)) := by
  have side (z : Oracle) : Proof.Whole.Costs (sided (fun _ : PrfCall => 0) 1)
    (call (Sum.inr z) : Prog _ (Two PrfCall.Ans Oracle.Ans) _) 1 := costs_call _ le_rfl
  have mark : ∀ y : PrfCall ⊕ Oracle, (Solver.oracles (fun _ => false) y).toNat ≤ sided (fun _ => 0) 1 y := by
    rintro (_ | _) <;> exact le_rfl
  have pay : Pays (toPrf F T N o C fun _ (_ : Unit) _ => pure True) (fun _ => 0) 1
      (fun x => if isOracle o x then 1 else 8960 * 1 + 14504 * 0) (1 * 3) 0 :=
    pays_stages (costs_opening F T N C side) (Graupel.pays_toPrf F T N .opened C).host fun _ _ _ => trivial
  have step := pay.host
  unfold toPrf Graupel.toPrf at step ⊢
  dsimp only at step ⊢
  rw [Dealt.playing_eq] at step ⊢
  refine ⟨fun (s : Staged (Dealt.Held (scheme F T N) Unit Mark)) m => 17920 * m + 8960 * steps F T N s.2.2.1.2.1.log + 4,
    fun _ => spends_more (k := 1 * 3) ((costs_map (costs_opening F T N C side)).calls mark) (begun_empty F T N C _ _) (by omega)
      fun y r h e => by obtain ⟨a, b⟩ := h; omega,
    fun x s m hx => spends_more (((step x s).mono (if_neg hx).le).calls mark) (hosted_grows F T N o C _ _ _ x s) (by omega)
      fun y r h e => by obtain ⟨a, b⟩ := h; omega, fun a s m => ?_⟩
  obtain ⟨t, _ | b, s⟩ := s
  exacts [trivial, Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (Release.Marks.Up.calls_beyond F T N
    (c := fun _ => true) (j := 1) (fun _ _ _ _ => le_rfl) s.2 a s.1.2.1) fun _ => calls_one _) (by dsimp only; omega)))]

/-! ## The reduction to the hash -/
theorem pays_toCollision :
    Pays (toCollision F T N o C) (fun _ => 0) d (fun x => if isOracle o x then d else 8960 * d + 14504 * d) (d * 3) 0 :=
  pays_stages (costs_opening F T N C fun _ => costs_call _ le_rfl) (Graupel.pays_toCollision F T N C).host fun _ _ _ => trivial
theorem profile_toCollision : (toCollision F T N o C).Profile (isOracle o) (fun _ => false) fun _ => 1 := by
  rintro (((z | _ | _ | _) | _) | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr (Sum.inl z)), oracle_stages (fun _ _ => rfl) (quiet F T N _) z s, fun _ => weigh_side _ le_rfl⟩
end Graupel.Turns.Keys.Strong.Plain
