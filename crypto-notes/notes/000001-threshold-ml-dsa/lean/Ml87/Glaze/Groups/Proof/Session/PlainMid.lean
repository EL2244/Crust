import Ml87.Glaze.Groups.Proof.Session.PlainCore
-- A copy of `Ml87.Glaze.Joined.Proof.Session.PlainMid` for keys on small groups.
/-! # Sessions: the middle layer, with its hooks removed, is the simulator of the statement -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

section General
variable {Q Q' Q'' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (h : (x : Q) → Prog Q' R' (R x))
theorem via_elim (o : Option β) (p : Prog Q R α) (f : β → Prog Q R α) : (o.elim p f).via h = o.elim (p.via h) fun b => (f b).via h := by
  cases o <;> rfl
theorem via_dite (c : Prop) [Decidable c] (p : c → Prog Q R α) (p' : ¬ c → Prog Q R α) :
    (if e : c then p e else p' e).via h = if e : c then (p e).via h else (p' e).via h := by split <;> rfl
theorem via_foldlM (l : List β) (f : α → β → Prog Q R α) (a : α) : (l.foldlM f a).via h = l.foldlM (fun a b => (f a b).via h) a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [List.foldlM_cons, via_bind, ih]
theorem via_forM_pure (l : List β) (f : β → Prog Q R Unit) (e : ∀ b, (f b).via h = pure ()) : (l.forM f).via h = pure () := by
  induction l with
  | nil => rfl
  | cons b l ih => exact (via_bind h (f b) fun _ => l.forM f).trans (by rw [e, pure_bind, ih])
theorem via_cell {ι : Type} (t : ι → Option α) (n : ι) (p : Prog Q R α) : (cell t n p).via h = cell t n (p.via h) := by
  simp only [cell, via_elim, via_map, via_pure]
/-- Draws one after another are one draw. -/
theorem each_draws (l : PMF α) (n : ℕ) : (each n fun _ => sample l : Prog Q R _).Same (sample (each n fun _ => l)) := by
  induction n with
  | zero => exact (Prog.Same.sample_pure (Fin.elim0 : Fin 0 → α) pure).symm
  | succ n ih =>
    refine (Prog.Same.right _ fun a => .left ih _).trans fun τ g t => ?_
    rw [lawWith_sample]
    simp only [lawWith_sample_seq, lawWith_pure]
    show _ = PMF.map _ (PMF.bind l fun a => PMF.bind _ fun v => PMF.pure _)
    simp only [PMF.map_bind, PMF.pure_map]
end General

variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ)
theorem via_serve_pool {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (tossing dealing)
    (p : Pool Γ) (c x) : (p.serve (M := Prog Q R) sample tossing dealing c x).via h =
      p.serve sample (fun p n => (tossing p n).via h) (fun p τ n => (dealing p τ n).via h) c x := by
  cases c <;> cases x <;> simp only [Pool.serve, via_ite, via_elim, via_map, via_bind, via_pure, via_cell, via_sample]
theorem via_ora {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (z : Ora Γ) (s : Sim Γ) :
    (Sim.ora z s).via (α := no_index _) h = Sim.ora z s := by simp only [Sim.ora, via_elim, via_map, via_sample, via_pure]
theorem via_low (x : Low U Z) : (low x).via (α := no_index _) (lower U Z) = lower U Z x := via_call ..
theorem check_lower (s : Sim Γ) (c x) : (midCheck U Z j s c x).via (α := no_index _) (lower U Z) = s.check U Z j c x := by
  simp only [midCheck, Sim.check, via_elim, via_pure, via_map, via_serve_pool, via_sample, via_dite, via_bind, via_low, lower]
theorem opening_lower (i id b p ω sd padded last) (s : Sim Γ) (n) :
    (midOpening U Z i id b p ω sd padded last s n).via (lower U Z) = opening U Z i id b p ω sd padded last s n := by
  simp only [midOpening, opening, via_bind, via_elim, via_map, via_low, lower, via_pure, via_serve, via_ora]
theorem op_lower (o : Deal Γ.ρ) (K : Keys Γ) (i) (x : Op Γ) (s : Sim Γ) :
    ((midOp U Z j o K i x s).via (lower U Z)).Same (pretend U Z j o K i x s) := by
  cases x with
  | hash x => exact .of_eq (by simp only [midOp, pretend, via_map, via_low, lower])
  | ora z => exact .of_eq (via_ora ..)
  | join id S B =>
    refine .of_eq ?_
    simp only [midOp, pretend, via_bind, check_lower, via_ite, via_pure, via_map, via_forM_pure _ _ _ fun n => via_low U Z (.list id n S B i), pure_bind]
  | tag id | link id n => exact .of_eq (by simp only [midOp, pretend, via_map, check_lower])
  | commit id S B b =>
    have e (ω : Option (Party Γ.ρ → Spin Γ.R)) : (ω.elim (pure ()) fun _ => pure () : OnCore U Z Unit) = pure () := by cases ω <;> rfl
    simp only [midOp, pretend, via_bind, via_ite, via_low, lower, via_pure, pure_bind, ite_self, via_sample, check_lower, via_each, via_elim, e, bind_map_left]
    refine (Prog.Same.sample_comm _ _ _).trans (.right _ fun ⟨ω, s⟩ => (Prog.Same.right _ fun cm => .left (each_draws _ _) _).trans ?_)
    have u : Common.unif (Dig × (Fin B.K → Pad 11)) =
        (Common.unif Dig).bind fun cm => (each B.K fun _ => Common.unif (Pad 11)).map (cm, ·) := by
      rw [unif_prod, ← unif_pi]
    rw [u]
    generalize Common.unif Dig = l, (each B.K fun _ => Common.unif (Pad 11)) = l'
    exact Prog.Same.sample_pair l l' fun cm padded =>
      pure ((cm, padWith 0 padded), { s with made := update s.made (id, b, i) (some (cm, padWith 0 padded)) })
  | «open» id b m e =>
    refine .of_eq ?_
    simp only [midOp, pretend, via_bind, via_low, lower]
    refine congrArg _ (funext fun sd => ?_)
    rcases s.pools id with _ | p
    · rfl
    dsimp only
    rcases p.spins b with _ | ω
    · rfl
    rcases s.made (id, b, i) with _ | ⟨cm, padded⟩
    · rfl
    · simp only [via_bind, via_foldlM, opening_lower, via_pure]
  | score id S B n c => exact .of_eq (by simp only [midOp, pretend, via_bind, check_lower, via_low, lower, via_elim, via_pure, knownPart])
  | prove id n ct c x => exact .of_eq (by simp only [midOp, pretend, via_bind, check_lower, via_pure])
  | check id x => exact .of_eq (check_lower ..)
  | respond id S n ct lab c os ls =>
    exact .of_eq (by simp only [midOp, pretend, via_bind, via_map, via_elim, via_serve, via_ora, via_ite, via_low, lower, via_sample, via_pure]; rfl)
end Glaze.Game.Joined.Sess
