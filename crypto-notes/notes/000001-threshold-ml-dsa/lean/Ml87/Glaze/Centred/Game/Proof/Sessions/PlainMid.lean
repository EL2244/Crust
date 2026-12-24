import Ml87.Glaze.Centred.Game.Proof.Sessions.PlainCore
-- A copy of `Glaze.Centred.Game.Proof.Sessions.PlainMid` at the constants of ML-DSA-87.
/-! # Sessions: the middle layer, with its hooks removed, is the simulator of the statement -/
noncomputable section
namespace Glaze.Game.Sess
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
/-- Draws that follow each step may wait until all steps are done. -/
theorem draws_last {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (l : PMF α) {n : ℕ} {p : Fin n → Prog Q R α} {f : σ → Fin n → Prog Q' R' σ}
    (e : ∀ i s, (p i).serve k s = f s i >>= fun s => (·, s) <$> sample l) (s : σ) : ((each n p).serve k s).Same
      ((List.finRange n).foldlM f s >>= fun s => (·, s) <$> sample (each n fun _ => l)) := by
  induction n generalizing s with
  | zero => exact (Prog.Same.sample_pure (Fin.elim0 : Fin 0 → α) fun v => pure (v, s)).symm
  | succ n ih =>
    simp only [each_succ, serve_seq, e, serve_pure, List.finRange_succ, List.foldlM_cons, List.foldlM_map, LawfulMonad.bind_assoc, bind_map_left]
    refine .right _ fun s => ?_
    refine (Prog.Same.right _ fun a => .left (ih (f := fun s i => f s i.succ) (fun i => e i.succ) s) _).trans ?_
    simp only [LawfulMonad.bind_assoc, bind_map_left]
    refine (Prog.Same.sample_comm l _ _).trans (.right _ fun s τ g t => ?_)
    rw [lawWith_map, lawWith_sample]
    simp only [lawWith_sample_seq, lawWith_pure]
    show _ = PMF.map _ (PMF.map _ (PMF.bind l fun a => PMF.bind _ fun v => PMF.pure _))
    simp only [PMF.map_bind, PMF.pure_map]
end General

variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ)
theorem via_serve_pool {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (fresh tossing dealing)
    (p : Pool Γ) (c x) : (p.serve (M := Prog Q R) fresh tossing dealing c x).via h =
      p.serve (fresh.via h) (fun p n => (tossing p n).via h) (fun p => (dealing p).via h) c x := by
  cases c <;> cases x <;> simp only [Pool.serve, via_ite, via_map, via_bind, via_pure, via_cell]
theorem via_ora {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (z : Ora Γ) (s : Sim Γ) :
    (Sim.ora z s).via (α := no_index _) h = Sim.ora z s := by simp only [Sim.ora, via_elim, via_map, via_sample, via_pure]
theorem via_low (x : Low U Z) : (low x).via (α := no_index _) (lower U Z) = lower U Z x := via_call ..
theorem check_lower (s : Sim Γ) (c x) : (midCheck U Z j s c x).via (α := no_index _) (lower U Z) = s.check U Z j c x := by
  simp only [midCheck, Sim.check, via_elim, via_pure, via_map, via_serve_pool, via_sample, via_dite, via_bind, via_low, lower]
  cases x <;> rfl
theorem opening_lower (i id b p sd padded last) (s : Sim Γ) (n) :
    (midOpening U Z i id b p sd padded last s n).via (lower U Z) = opening U Z i id b p sd padded last s n := by
  unfold midOpening opening
  cases p.twists (p.order.number b n) with
  | none => rfl
  | some ω =>
    simp only [via_bind, via_elim, via_map, via_low, lower, via_pure, via_serve, via_ora]
    refine congrArg (· >>= _) (congrArg _ (funext fun ⟨v, seeds⟩ => congrArg (· >>= _) ?_))
    have e : (forMembers (M := Code Γ) (p.set.erase i) 0 fun l => op (.ora (.cellPad id l b (seeds l) n))) =
        (forMembers (M := Prog (Ora Γ) Ora.Ans) (p.set.erase i) 0 fun l => call (Ora.cellPad id l b (seeds l) n)).via
          fun z => op (.ora z) := by
      simp only [forMembers, via_each, via_ite, via_call, via_pure]
    rw [e, serve_via]; simp only [op, serve_call]
theorem op_lower (o : Deal Γ.ρ) (K : Keys Γ) (i) (x : Op Γ) (s : Sim Γ) :
    ((midOp U Z j o K i x s).via (lower U Z)).Same (pretend U Z j o K i x s) := by
  cases x with
  | hash x => exact .of_eq (by simp only [midOp, pretend, via_map, via_low, lower])
  | ora z => exact .of_eq (via_ora ..)
  | join id S B =>
    refine .of_eq ?_
    simp only [midOp, pretend, via_bind, check_lower, via_ite, via_pure, via_forM_pure _ _ _ fun n => via_low U Z (.list id n S B i), pure_bind]
  | tag id => exact .of_eq (check_lower ..)
  | commit id S B b =>
    have e (n : Fin B.K) (s : Sim Γ) : Prog.serve (fun x s => (both U Z j i x s).via (lower U Z)) (do
        let ω ← call (R := Two Ask.Ans Low.Ans) (.inl (.twist id (B.number b n)))
        ω.elim (pure ()) fun ω => call (R := Two Ask.Ans Low.Ans) (.inr (.grow id (B.number b n) S B i (ω i)))
        sample (Common.unif (Pad 11))) s =
        ((·.2) <$> s.check U Z j (some i) (.twist id (B.number b n))) >>= fun s => (·, s) <$> sample (Common.unif (Pad 11)) := by
      simp only [serve_seq, serve_call, both, check_lower, bind_map_left]
      exact congrArg _ (funext fun ⟨ω, s⟩ => by cases ω <;> rfl)
    simp only [midOp, pretend, via_bind, via_ite, via_low, lower, via_pure, pure_bind, ite_self, via_sample, via_serve]
    refine (Prog.Same.right _ fun cm => .left (draws_last _ e s) _).trans ?_
    simp only [LawfulMonad.bind_assoc, bind_map_left]
    refine (Prog.Same.sample_comm _ _ _).trans (.right _ fun s => ?_)
    have u : Common.unif (Dig × (Fin B.K → Pad 11)) =
        (Common.unif Dig).bind fun cm => (each B.K fun _ => Common.unif (Pad 11)).map (cm, ·) := by
      rw [unif_prod, ← unif_pi]
    rw [u]
    generalize Common.unif Dig = l, (each B.K fun _ => Common.unif (Pad 11)) = l'
    exact Prog.Same.sample_pair l l' fun cm padded =>
      pure ((cm, padWith 0 padded), { s with made := update s.made (id, b, i) (some (cm, padWith 0 padded)) })
  | «open» id b v =>
    refine .of_eq ?_
    simp only [midOp, pretend, via_bind, via_low, lower]
    refine congrArg _ (funext fun sd => ?_)
    cases s.pools id with
    | none => rfl
    | some p =>
      rcases s.made (id, b, i) with _ | ⟨cm, padded⟩
      · rfl
      · simp only [via_bind, via_foldlM, opening_lower, via_pure]; rfl
  | score id S B n c => exact .of_eq (by simp only [midOp, pretend, via_bind, check_lower, via_low, lower, via_elim, via_pure])
  | prove id n ct c x => exact .refl _
  | check id x => exact .of_eq (check_lower ..)
  | respond id S n ct c os =>
    exact .of_eq (by simp only [midOp, pretend, via_bind, via_serve, via_ora, via_ite, via_low, lower, via_sample, via_pure])
end Glaze.Game.Sess
