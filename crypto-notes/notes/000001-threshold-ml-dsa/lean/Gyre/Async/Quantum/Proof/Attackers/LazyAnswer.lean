import Gyre.Async.Quantum.Proof.Attackers.LazyMove
open Gyre.Async.Game Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {ι : Type} {X : ι → Type} {p : Game.Setup L} {u : Public} {H : Bytes → Common.Out}
theorem ahead_late {a : Act ℕ (V L)} (h : ¬ Early a) (τ τ' υ ς π) (m : Rec L) : p.ahead u H τ τ' υ ς π m a = pure m := by
  unfold Setup.ahead
  split
  · rfl
  split
  · exact absurd ⟨_, _, .inl rfl⟩ h
  · exact absurd ⟨_, _, .inr ⟨_, .inr rfl⟩⟩ h
  · exact absurd ⟨_, _, .inr ⟨_, .inl rfl⟩⟩ h
  · rfl
theorem ahead_none {a : Act ℕ (V L)} {τ τ' υ ς π} {m : Rec L}
    (h : p.move τ (p.open ς) (p.play u H τ τ' υ π m) a m.σ = none) : p.ahead u H τ τ' υ ς π m a = pure m := by
  unfold Setup.ahead
  rw [h]; rfl
def after (y : Option (State ℕ (V L))) (m : Rec L) : Game.Sim (Option (Seen L) × Rec L) :=
  pure (y.map fun σ' => (p.hide σ', []), { m with σ := y.getD m.σ })
theorem answer_act (τ τ' υ ς π) (m : Rec L) (a) : p.answer u H τ τ' υ ς π (.old (.act a)) m =
    p.ahead u H τ τ' υ ς π m a >>= fun m' => after (p := p) (p.move τ (p.open ς) (p.play u H τ τ' υ π m') a m'.σ) m' := rfl
variable {τ τ' : ((i : ι) → X i) → Place (V L) → V L} {υ : ((i : ι) → X i) → MulCall (V L) → V L}
  {ς : ((i : ι) → X i) → SaltName (V L) → ℕ} {π : ((i : ι) → X i) → PadName L → V L}
  (P : Parts L) (hp : p.Ok) (F : Flats τ τ' υ ς π)
include P hp F
theorem before_rd (m : Rec L) (x s pub st) (hs : Ranged p s) :
    Rd (2 ^ 51) fun t => p.before u H (τ t) (τ' t) (υ t) (π t) m x s pub st := by
  refine ((mine_rd P hp F (u := u) (H := H) x s hs).mono (by omega)).factor fun t t' e => ?_
  have k (t) := own_tab P hp F (u := u) (H := H) (.inl rfl) t
  have a (t) := (congrArg Ctx.shapeOn (k t)).trans (tab_before _ _).1
  have b (t) := (congrArg Ctx.newChunk (k t)).trans (tab_before _ _).2.1
  have c (t) := (congrArg Ctx.newVal (k t)).trans (tab_before _ _).2.2
  cases st with
  | coms =>
    simp only [Setup.before]
    rw [e, a t, a t', b t, b t', c t, c t']
  | _ => simp only [Setup.before]
theorem ahead_rd (m : Rec L) (a ℓ) (hσ : ∀ x ∈ m.σ.procs, Held (Ranged p) x) (ha : short ℓ a) :
    Rd (2 ^ 52 + 2 * ℓ) fun t => p.ahead u H (τ t) (τ' t) (υ t) (ς t) (π t) m a := by
  have mv := move_rd P hp (F.open (p := p)) (u := u) (H := H) m a m.σ ℓ hσ ha
  have start (pid s st) (c : Calc ℕ (V L)) (hc : c.sid = s) (e : a = .loc pid (.arith c)) (he : Early a) :
      (∀ t, p.ahead u H (τ t) (τ' t) (υ t) (ς t) (π t) m a = pure m) ∨ Rd (2 ^ 51) fun t => ((m.σ.running pid).bind fun x =>
      ((p.own u (τ t) (τ' t) (υ t) (π t) (p.circuit u H)).gate .none x s st 1).map fun pub =>
        p.before u H (τ t) (τ' t) (υ t) (π t) m x s pub st).getD (pure m) := by
    cases hx : m.σ.running pid with
    | none => exact .inr (.const _)
    | some x =>
      cases j : x.joinedAt s with
      | none =>
        refine .inl fun t => ahead_none ?_
        rw [move_early he, e, (play_dead hx).2 c (hc ▸ j)]; rfl
      | some y =>
        have g (t) := (congrArg (Ctx.gate · .none x s st 1) (own_tab P hp F (u := u) (H := H) (.inl rfl) t)).trans (P.gate _ _ x s st)
        simp only [Option.bind_some, g]
        refine .inr ?_
        cases Ctx.gate (p.own u 0 0 0 0 (p.circuit u H)) .none x s st 1 with
        | none => exact .const _
        | some pub => exact before_rd P hp F m x s pub st ((hσ x (running_mem hx)).joined _ _ j)
  by_cases he : Early a
  · obtain ⟨pid, s, rfl | ⟨st, rfl | rfl⟩⟩ := id he
    · unfold Setup.ahead
      exact (Rd.cond (m := 0) (mv.comp Option.isNone) (.const _) (.const _)).mono (by omega)
    all_goals
      rcases start pid s st _ rfl rfl he with h | h
      · simp only [h]; exact .const _
      · unfold Setup.ahead
        exact (Rd.cond (mv.comp Option.isNone) (.const _) h).mono (by omega)
  · simp only [ahead_late he]; exact .const _
theorem answer_rd (m : Rec L) (a ℓ) (hσ : ∀ x ∈ m.σ.procs, Held (Ranged p) x) (ha : short ℓ a) :
    Rd (2 ^ 53 + 4 * ℓ) fun t => p.answer u H (τ t) (τ' t) (υ t) (ς t) (π t) (.old (.act a)) m := by
  simp only [answer_act]
  by_cases he : Early a
  · refine (((ahead_rd P hp F (u := u) (H := H) m a ℓ hσ ha).pair
      (early_rd P hp (F.open (p := p)) (u := u) (H := H) he m.σ ℓ hσ ha)).mono (m := 2 ^ 53 + 4 * ℓ) (by omega)).factor fun t t' e => ?_
    rw [← (Prod.mk.inj e).1]
    refine bind_leaves (cost_ahead p u H _ _ _ _ _ m a) fun m' k => ?_
    rw [k, congrFun (Prod.mk.inj e).2 m']
  · simp only [ahead_late he, pure_bind]
    exact ((move_rd P hp (F.open (p := p)) m a m.σ ℓ hσ ha).mono (m := 2 ^ 53 + 4 * ℓ) (by omega)).comp fun y => after (p := p) y m
end Gyre.Async.Quantum.Lazy
