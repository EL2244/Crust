import Seed.Proof.EpochKey
/-! # After the move, the gated game and the game with a planted key answer alike -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Epoch.Frame
open Classical Finset Common Seed.Keys Seed.Phase
open scoped ENNReal
variable {S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} {w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C} [Fintype Pr] [Fintype R]
  [Fintype Col'] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G'] [Fintype I] [Fintype C] [Fintype Lb]
  {N B B' : ℕ} {ε η η' : ℝ}

abbrev FreshTails (w : Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C) := w.seed.τ.Run → (v : V) → p.Tail v
abbrev refresh (z : w.seed.Draws Y) (ft : w.FreshTails) : w.seed.Draws Y := { z with freshTail := ft }
theorem onSeed_refresh (z : w.seed.Draws Y) (ft) (σ : w.State Lb) (x) : onSeed (refresh z ft) σ false x = onSeed z σ
    false x := by
  unfold onSeed
  split_ifs with h
  · rfl
  · cases x
    case testTail => exact absurd (.inl rfl) h
    all_goals rfl
theorem now_eq (z : w.seed.Draws Y) (ft s r u θ) :
    now true (refresh z ft) s r u θ = withTail s r u θ (Setup.tail205 p (ft r (w.row u))) := by
  simp only [now, withTail, true_and]
theorem secret_zero : secret 0 = none := secret_neg (by simp)
theorem taken_ne {r θ} {σ : w.State Lb} {x} (h : Taken r σ θ x) :
    x ≠ .secret ∧ ((∀ j, x ≠ .erase j) → σ.keys.secret ≠ some none) := by
  cases x <;> first
    | exact ⟨nofun, fun _ => h⟩ | exact ⟨nofun, fun _ => h.2.2⟩ | exact ⟨nofun, fun e => absurd rfl (e _)⟩ | exact h.elim
theorem off_zero (s : w.seed.State) (r u θ o o') : ∀ j ≠ 0, (withTail s r u θ o').2.1 j = (withTail s r u θ o).2.1 j :=
  fun j hj => funext fun q => by simp [withTail, hj]
theorem now_off (z : w.seed.Draws Y) (s r u θ o) : ∀ j ≠ 0, (now true z s r u θ).2.1 j = (withTail s r u θ o).2.1 j :=
  fun j hj => funext fun q => by simp [now, withTail, hj]
/-- With the secret set, or at a call that is not the move, the planted host is the simulator's. -/
theorem onKeys_eq {e : w.keys.Draws} {ω t o} {σ : w.State Lb} {r u θ x} (hn : σ.named = some (r, u, θ)) (ht : Taken r
    σ θ x)
    (h : ¬ Game.Trig (w := w.game (withTail σ.seed r u θ o)) e σ.keys x) : onKeys e ω t o σ x =
      (some (Game.reply (w := w.game (withTail σ.seed r u θ o)) e σ.keys false x),
        { σ with keys := Game.step (w := w.game (withTail σ.seed r u θ o)) e σ.keys false x }) := by
  simp only [onKeys, hn, if_pos ht]
  cases x <;> try rfl
  rename_i j y
  have : plant (withTail σ.seed r u θ o) e σ.keys u ω t o j y =
      Game.before (w := w.game (withTail σ.seed r u θ o)) e σ.keys false j y := by
    unfold plant
    split
    · rename_i m o' ho
      exact if_neg fun c => h ⟨j, y, m, o', rfl, ho, c.1, c.2.1, by convert c.2.2.1⟩
    · rename_i ho
      rw [Game.before, ho]
  simp only [this]
  rfl

variable (hw : w.Ok N B B' ε η η') (z : w.seed.Draws Y) (ft : w.FreshTails) (e : w.keys.Draws) (fl fr fl' fr') (s :
    Sealed Lb C)
  (y : Fin 2 → Keys.Vec) (ω : Fin 44 → Zp) (o : Fin 205 → Zp)
/-- σ' is the planted game's state after the move, and σ the gated game's, whose secret is t. -/
structure Post (t : KeyV R → Zp) (u : R) (σ σ' : w.State Lb) : Prop where
  same : σ = { σ' with keys := { σ'.keys with secret := some (some t) } }
  named : ∃ r θ, σ'.named = some (r, u, θ)
  tail : σ'.keys.shift.tail ≠ none
  key : ∃ a, σ'.keys.secret = some (some a) ∧ (secret (valsOf t u).1).isSome = (secret (valsOf a u).1).isSome
  right : σ'.keys.shift.m.squares.getD 0 = (w.game (∅, 0, ∅)).squaresOf (σ'.keys.shift.own 0) →
    ∀ y' ∈ secret (valsOf t u).1, y' = y ∧ (valsOf t u).2 = ω
include hw
theorem zero_off : 0 ∉ w.keys.base.committee := (hw.keys (∅, 0, ∅) (low_const 0)).sizes.2.2.2.1
theorem Post.step {t u} (x : w.Call Lb) (σ σ' : w.State Lb) (h : Post y ω t u σ σ') :
    (hostGate (refresh z ft, Game.redraw e fl fr, s) x σ).1 = (hostK z (Game.redraw e fl' fr') y ω o s x σ').1 ∧
    Post y ω t u (hostGate (refresh z ft, Game.redraw e fl fr, s) x σ).2 (hostK z (Game.redraw e fl' fr') y ω o s x
        σ').2 := by
  obtain ⟨rfl, ⟨r, θ, hn⟩, ht, ⟨a, ha, hk⟩, hr⟩ := h
  have v1 : values ({ σ' with keys := { σ'.keys with secret := some (some t) } } : w.State Lb) = some (valsOf t u) := by
    simp only [values, hn]; rfl
  have v2 : values σ' = some (valsOf a u) := by simp only [values, hn, ha]; rfl
  have sv : Served ({ σ' with keys := { σ'.keys with secret := some (some t) } } : w.State Lb) ↔ Served σ' := by
    simp only [Served, v1, v2, Option.getD_some, hk]
  have me : Post y ω t u { σ' with keys := { σ'.keys with secret := some (some t) } } σ' :=
    ⟨rfl, ⟨r, θ, hn⟩, ht, ⟨a, ha, hk⟩, hr⟩
  have served : ∀ x : Timelock.Call Lb C, x ≠ .start → Served σ' → secret (valsOf t u).1 = some y ∧
      Timelock.answer w.kem (valsOf t u).1 (valsOf t u).2 ((((secret (valsOf t u).1).map
        (w.kem.keyOf (rho (valsOf t u).2))).map Prod.fst).getD 0).2 (w.kem.encaps ((((secret (valsOf t u).1).map
        (w.kem.keyOf (rho (valsOf t u).2))).map Prod.fst).getD 0) s.1) s.2.1 s.2.2 σ'.held x =
        ansK w.kem y ω s σ'.held x := fun x hx c => by
    have c2 := c.2
    rw [v2, Option.getD_some, ← hk] at c2
    obtain ⟨y', hy⟩ := Option.isSome_iff_exists.1 c2
    obtain ⟨rfl, rfl⟩ := hr c.1 y' hy
    rw [hy]
    exact ⟨rfl, answer_eq w.kem hy _ _ s _ hx⟩
  cases x with
  | seed x =>
    have := onSeed_frame z σ' false x (τ := { σ'.keys with secret := some (some t) }) rfl σ'.held
    have k := onSeed_keys z σ' false x
    have n := onSeed_rest z σ' false x
    simp only [hostGate, hostNow, hostK, onSeed_refresh]
    rw [this]
    exact ⟨rfl, by rw [← n.2, ← k], ⟨r, θ, n.1.trans hn⟩, k ▸ ht, ⟨a, k ▸ ha, hk⟩, k ▸ hr⟩
  | start r' u' =>
    simp only [hostGate, hostNow, host, hostK, start, hn, reduceCtorEq, false_and, if_false]
    exact ⟨trivial, by rw [← hn]; exact me⟩
  | keys x =>
    have tk : Taken r ({ σ' with named := some (r, u, θ), keys := { σ'.keys with secret := some (some t) } } :
        w.State Lb) θ x ↔ Taken r σ' θ x := by
      cases x <;> simp [Taken, ha]
    by_cases c : Taken r σ' θ x
    · have nt : ∀ (θ : Left R) e, ¬ Game.Trig (w := w.game θ) e σ'.keys x := fun _ _ ⟨_, _, _, _, _, _, _, a, _⟩ => by
        rw [ha] at a; cases a
      have calm : Game.Calm σ'.keys := ⟨fun b => (by rw [ha] at b; cases b), fun _ _ => ht⟩
      have s0 : σ'.keys.secret ≠ none := by simp [ha]
      have s1 := Game.step_secret (w := w.game (now true (refresh z ft) σ'.seed r u θ))
        (e := Game.redraw e fl fr) s0 (s := some (some t)) nofun (taken_ne c).1
      have s2 := Game.still calm x (taken_ne c).2 (zero_off hw) (now_off (refresh z ft) σ'.seed r u θ 0) (nt _ e) fl fr
      have s3 := Game.still calm x (taken_ne c).2 (zero_off hw) (off_zero σ'.seed r u θ 0 o) (nt _ e) fl' fr'
      have kp := Game.shift_keeps (w := w.game (withTail σ'.seed r u θ o)) (e := Game.redraw e fl' fr') s0 x
      have se := Game.secret_step (w := w.game (withTail σ'.seed r u θ o)) (z := Game.redraw e fl' fr') false x s0
      have cs := Game.Calm.step' (w := w.game (withTail σ'.seed r u θ o)) (e := Game.redraw e fl' fr') calm x
      simp only [hostGate, hostNow, hostK, hn, if_pos (tk.2 c)]
      rw [onKeys_eq hn c (nt _ _)]
      refine ⟨congrArg some (s1.1.trans (s2.1.trans s3.1.symm)), ?_, ⟨r, θ, hn⟩, cs.2 a (se.trans ha),
        ⟨a, se.trans ha, hk⟩, by rw [kp.1, kp.2]; exact hr⟩
      exact congrArg₂ (fun n k => ({ σ' with named := n, keys := k } : w.State Lb)) hn.symm
        (s1.2.trans (congrArg (fun k : w.keys.State => { k with secret := some (some t) }) (s2.2.trans s3.2.symm)))
    · simp only [hostGate, hostNow, hostK, onKeys, hn, if_neg c, if_neg (mt tk.1 c)]
      exact ⟨trivial, by rw [← hn]; exact me⟩
  | «seal» x =>
    cases x with
    | start => exact ⟨rfl, me⟩
    | challenge l M₀ M₁ =>
      simp only [hostGate, hostK, sv]
      split_ifs with c
      · obtain ⟨b1, b2⟩ := served (.challenge l M₀ M₁) nofun c
        simp only [host, v1, Option.getD_some, b2]
        exact ⟨trivial, by rw [b1]; rfl, ⟨r, θ, hn⟩, ht, ⟨a, ha, hk⟩, hr⟩
      · exact ⟨rfl, me⟩
    | verdict l b =>
      simp only [hostGate, hostK, sv]
      split_ifs with c
      · obtain ⟨b1, b2⟩ := served (.verdict l b) nofun c
        simp only [host, v1, Option.getD_some, b2, step_verdict, ite_self]
        exact ⟨trivial, me⟩
      · exact ⟨rfl, me⟩
    | tag v | mask v | reject v =>
      refine ⟨rfl, ?_⟩
      simp only [hostGate, hostNow, host, hostK]
      rw [show ∀ c : Timelock.Call Lb C, c.step σ'.held = σ'.held → ite _ (c.step σ'.held) σ'.held = σ'.held from
        fun c b => by rw [b, ite_self]]
      · exact me
      · cases σ'.held <;> rfl
end Seed.Epoch.Frame
