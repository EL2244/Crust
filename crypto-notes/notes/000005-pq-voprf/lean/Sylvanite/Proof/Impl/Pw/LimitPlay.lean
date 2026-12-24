import Sylvanite.Spec.Code.Pw.LimitPlay
import Sylvanite.Proof.Impl.Pw.PlayApi
import Sylvanite.Proof.Impl.Pw.Limit
import Sylvanite.Proof.Math.Passwords.LimitKit
/-!
Lemmas for code games whose last steps go through code/pw/src/limit.rs: guarded steps (`Guarded`, `guard_eq`), and
`Setting.across` and `Setting.behind`.
-/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Sylvanite.Pw.Limit Final Code

variable {η ρ σ T : Type}

variable {J : limit.Ledger T} (S : LedgerSpec J) {K St SK β β' γ γ' δ : Type} {ans : ∀ q : Call K St SK, η → q.Ans × η}

/-- `y` is refused, or it is the plain step `x` with a new ledger. -/
def Guarded (l : limit.Limit T) (i : ℕ) (y : Run η (γ × T)) (no : Err → γ) (x : Run η β) (yes : β → γ) (b : β → Bool) : Prop :=
  ∀ h r h', x h = some (r, h') → ∃ t, match reserve (rateV l.rate) l.now.val (S.view l.ledger) i with
    | .error e => y h = some ((no e, t), h) ∧ S.view t = S.view l.ledger
    | .ok L => y h = some ((yes r, t), h') ∧ S.view t = settle (rateV l.rate) L i (b r)

namespace Guarded
variable {S} {l : limit.Limit T} {i} {y : Run η (γ × T)} {no} {x : Run η β} {yes b} (g : Guarded S l i y no x yes b)
include g

theorem map {f : γ → γ'} {k : β → β'} {no' yes' b'} (h₀ : ∀ e, f (no e) = no' e) (h₁ : ∀ r, f (yes r) = yes' (k r))
    (h₂ : ∀ r, b r = b' (k r)) : Guarded S l i (Prod.map f id <$> y) no' (k <$> x) yes' b' := fun h r h' e => by
  obtain ⟨⟨a, _⟩, e, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨t, g⟩ := g _ _ _ e
  refine ⟨t, ?_⟩
  split at g
  · exact ⟨by show (y h).bind _ = _; rw [g.1, ← h₀]; rfl, g.2⟩
  · exact ⟨by show (y h).bind _ = _; rw [g.1, ← h₁]; rfl, h₂ _ ▸ g.2⟩

variable {R : β → δ → Prop} {p : Hon K St SK δ} (a : Agrees ans R x p)
include a

theorem refused {e} (hr : reserve (rateV l.rate) l.now.val (S.view l.ledger) i = .error e) :
    Agrees ans (fun o (_ : Unit) => o.1 = no e ∧ S.view o.2 = S.view l.ledger) y (pure ()) := fun h => by
  obtain ⟨_, _, _, e, -⟩ := a h
  obtain ⟨t, g⟩ := g _ _ _ e
  rw [hr] at g
  exact ⟨_, _, _, g.1, rfl, rfl, g.2⟩

theorem done {L} (hr : reserve (rateV l.rate) l.now.val (S.view l.ledger) i = .ok L) :
    Agrees ans (fun o c => ∃ r, o.1 = yes r ∧ R r c ∧ S.view o.2 = settle (rateV l.rate) L i (b r)) y p := fun h => by
  obtain ⟨_, _, _, e, e', z⟩ := a h
  obtain ⟨t, g⟩ := g _ _ _ e
  rw [hr] at g
  exact ⟨_, _, _, g.1, e', _, rfl, z, g.2⟩
end Guarded

/-- The form of each guarded function of limit.rs. -/
theorem guard_eq (x : η → Result (Res ρ × η)) (l) (i : Usize) (s : σ) : Guarded S l i.val
    (Run.guard fun h => do
      let (r, l1) ← limit.reserve J l i
      match r with
      | .Ok _ =>
        let (r1, h1) ← x h
        let b ← limit.bad r1
        let l2 ← limit.settle J l1 i b
        .ok (.Done r1, h1, l2)
      | .Err e => .ok (.Refused e s, h, l1)) (fun e => .inl (e, s)) (Run.call x) .inr bad := fun h r h' hx => by
  obtain ⟨⟨a, l1⟩, e0, g⟩ := WP.spec_imp_exists (reserve_spec S l i)
  simp only [WP.uncurry'_pair] at g
  split at g <;> rename_i e <;> rw [e]
  · obtain ⟨rfl, a1, a2, a3⟩ := g
    obtain ⟨⟨r1, h1⟩, e1, g1⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨r', g2, ⟨⟩⟩ := Option.map_eq_some_iff.1 g1
    replace g1 : Run.res r1 = some r := g2
    have e1 : x h = .ok (r1, h1) := by revert e1; cases x h <;> simp [Code.value]
    have b : limit.bad r1 = .ok (bad r) := by
      rcases r1 with _ | x
      · cases g1; rfl
      · cases x <;> cases g1 <;> rfl
    obtain ⟨l2, e2, c1, c2, c3⟩ := WP.spec_imp_exists (settle_spec S l1 i (bad r))
    refine ⟨l2.ledger, ?_, by rw [c3, a1, a3]⟩
    simp only [Run.guard, e0, e1, b, e2, bind_tc_ok, uncurry_apply_pair, Code.value_ok, Option.bind_some, g1, Option.map_some]
  · obtain ⟨⟨y, rfl, g1⟩, a⟩ := g
    refine ⟨l1.ledger, ?_, a.2.2⟩
    simp only [Run.guard, e0, bind_tc_ok, uncurry_apply_pair, Code.value_ok, Option.bind_some, g1, Option.map_some]

namespace Setting
variable (X : Setting) {M : Model Bytes H} (N : M.Slices) {G G' α : Type} {RG : G → Type} {RG' : G' → Type}

theorem across {g : Game G RG α} (hg : g.Linear) {cg : _ → CodeGame _ G' RG' α} {f}
    (e : ∀ O (A : Adv M _ G' RG' α), CodeGame.play (M := N.slice O) (cg O) A =
      (g.play (M := N.slice O) (clip (X.code O)) X.hard (f O (M := N.slice O) A)).map some)
    (h : ∀ O O' (A : Adv M _ G' RG' α), f O (M := N.slice O) A = f O' (M := M) A) : X.Across N cg g f := fun A => by
  refine ⟨fun O₀ b => ?_, fun O => by rw [e, Game.play_refines X.hard hg (X.refines' O).some (N.fixed O)]⟩
  rw [← Game.mean_play X.hard hg N X.refines' _ b]
  refine mean_congr fun O => ?_
  rw [e, h O O₀]
  simp only [PMF.map_apply, Option.some.injEq, tsum_fintype, Fintype.sum_bool]
  cases b <;> simp

theorem behind {g : Game G RG α} (hg : g.Linear) {cg} {F : Front G RG G' RG'}
    (hf : ∀ O, ∃ R, Follows ((X.coins O).ans X.hard) (cg O) (g.through F) R)
    (h : ∀ O O', (cg O).small = (cg O').small ∧ (cg O).refuse = (cg O').refuse) : X.Behind N cg g F :=
  X.across N hg (fun O A => by rw [(hf O).choose_spec.play (X.coins O) X.hard (N.fixed O) A, play_through]) fun O O' A => by
    have : (cg O).clip (M := N.slice O) A = (cg O').clip (M := M) A := by
      unfold CodeGame.clip; rw [(h O O').1, (h O O').2]; congr 1; funext q; rcases q with _ | _ | _ <;> rfl
    rw [this]; unfold Front.adv; congr 2; funext q; rcases q with _ | _ | _ <;> rfl
end Setting

end Sylvanite.Impl.Pw
