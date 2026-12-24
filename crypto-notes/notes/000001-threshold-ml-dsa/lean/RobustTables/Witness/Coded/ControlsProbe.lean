import RobustTables.Witness.Coded.Controls
import RobustTables.Witness.SwornWins

/-! # Accounts on finite data: the probe with two digests, played -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm Coded Coded.Sworn
open scoped ENNReal
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
/-- The adversary asks for the digests of two summaries, and compares them. -/
def probing (s s' : Brief Y C) : Player Y C Prop :=
  .ask (.inr (.ask (.summary s))) fun a => .ask (.inr (.ask (.summary s'))) fun b => .ret (a = b)
namespace Probing
theorem two_draws (D : Type) [Fintype D] [Nonempty D] : ((unif D).bind fun a => (unif D).bind fun b => PMF.pure (a = b)) True = (Fintype.card D : ℝ≥0∞)⁻¹ := by
  rw [← mean_ind_true, mean_bind, mean_congr (g' := fun _ => (Fintype.card D : ℝ≥0∞)⁻¹) _ fun a _ => ?_, mean_const]
  rw [mean_bind]
  simp only [mean_pure]
  rw [mean, tsum_eq_single a fun b hb => by simp [ind, Ne.symm hb]]
  simp [ind]
section General
variable {Q Z α : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z z' : Z} (ne : z' ≠ z) (k : V z → V z' → α)
include ne
theorem two_lazy : lazy ν (.ask z fun a => .ask z' fun b => .ret (k a b)) (fun _ => none) = (ν z).bind fun a => (ν z').bind fun b => PMF.pure (k a b) := by
  rw [lazy_ask_none _ rfl]
  exact congrArg _ (funext fun a => lazy_ask_none _ (update_of_ne ne ..))
theorem two_aside : aside (V := R) ν (.ask (.inr z) fun a => .ask (.inr z') fun b => .ret (k a b)) = .draw (ν z) fun a => .draw (ν z') fun b => .ret (k a b) := by
  refine congrArg (Prog.draw _) (funext fun a => ?_)
  have e : update (fun _ => none : (z : Z) → Option (V z)) z (some a) z' = none := update_of_ne ne ..
  show Prod.fst <$> Prog.bind (keeps ν (.inr z') (update (fun _ => none) z (some a))) _ = _
  rw [keeps, e]
  rfl
end General
omit [Y.Letters] in
theorem tested_eq (C' : Finset p.Party) (Q : ℕ) (key : Key) (s s' : Brief Y C) : tested C' Q key (probing s s') (fun r _ _ _ => pure r) =
    lift (.ask (.inr (.inl (.summary s))) fun a => .ask (.inr (.inl (.summary s'))) fun b => .ret (a = b) : Prog (Oracle Y C) Oracle.Val Prop) := rfl
omit [Y.Letters] in
theorem unsworn_eq (C' : Finset p.Party) {s s' : Brief Y C} (h : s ≠ s') : unsworn C' (probing s s') =
    .draw (Y.Γ.start p.N) fun _ => .draw (unif Y.Sm) fun a => .draw (unif Y.Sm) fun b => .ret (a = b) := by
  have ne : (.inl (.inl (.summary s')) : Extra Y C ⊕ Coded.Sworn.Label Y C) ≠ .inl (.inl (.summary s)) := fun e => h (by cases e; rfl)
  unfold unsworn
  generalize hν : (fun z : Extra Y C ⊕ Coded.Sworn.Label Y C => (_ : PMF (Two Extra.Val Coded.Spot.Val z))) = ν
  have a : ν (.inl (.inl (.summary s))) = unif Y.Sm := hν ▸ rfl
  have b : ν (.inl (.inl (.summary s'))) = unif Y.Sm := hν ▸ rfl
  have := two_aside (R := Two (fun _ : Bytes => Out) (Move.Reply (X := X))) ν ne fun a b : Y.Sm => a = b
  rw [a, b] at this
  exact congrArg (Prog.draw _) (funext fun _ => this)
end Probing
open Probing

omit [Y.Letters] in
/-- **The probe with two digests is blind.** An adversary with two calls asks for the digests of two different summaries. In the game on data under any key and random oracles, and in
the simulator on data under any host, the digests are equal with the chance of two uniform draws. This holds for a summary with any rule as its free wire against the same with no rule,
also if the rule has the value zero on all worlds. -/
theorem probe_blind (C' : Finset p.Party) (Q : ℕ) (key : Key) (η : Bytes → PMF Out) (ν : Shares → PMF Pair) :
    (∀ s s' : Brief Y C, s ≠ s' → (probing s s').Calls 0 2 0 ∧
      (Y.Γ.beside p.N False (oraclesBy Y C η ν)).Pr (tested C' Q key (probing s s') fun r _ _ _ => pure r) = 1 / Fintype.card Y.Sm ∧
      ∀ E : Env (Bytes ⊕ X.Move) (Two (fun _ => Out) Move.Reply), E.Pr (unsworn C' (probing s s')) = 1 / Fintype.card Y.Sm) ∧
    ∀ (s : Brief Y C) c r, ruled s c [r] ≠ ruled s c [] := by
  refine ⟨fun s s' h => ⟨⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    ?_, fun E => ?_⟩, ruled_ne⟩
  · have ne : (.inr (.inl (.summary s')) : Oracle Y C) ≠ .inr (.inl (.summary s)) := fun e => h (by cases e; rfl)
    rw [Env.Pr, tested_eq, Robbing.beside_lift, oraclesBy, Env.law_random, two_lazy _ ne]
    exact (congrArg ENNReal.toReal (two_draws Y.Sm)).trans (by simp)
  · rw [Env.Pr, unsworn_eq C' h]
    have : E.law (.draw (Y.Γ.start p.N) fun _ => .draw (unif Y.Sm) fun a => .draw (unif Y.Sm) fun b => .ret (a = b)) =
        (unif Y.Sm).bind fun a => (unif Y.Sm).bind fun b => PMF.pure (a = b) := by
      simp only [Env.law, lawWith, PMF.map_bind, PMF.pure_map, PMF.bind_const]
    rw [this, two_draws]; simp

end RobustTables.Witness
