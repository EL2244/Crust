import Seed.Proof.KeysSimGate
import Seed.Proof.EpochKey
/-! # The reduction's run as a game with a planted key, and the states after the move -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.KeysSim.Frame
open Classical Finset Common Seed.Keys Seed.Phase
open scoped ENNReal
variable {A : Kinds} {K G Col I Root R C Lb α : Type} {k f : ℕ} {w : Frame A K G Col I Root R k f C} [Fintype R]
  [Fintype Col] [Fintype K] [Fintype G] [Nonempty G] [Fintype I] [Fintype C] [Fintype Lb] {N B : ℕ} {η : ℝ}
open Seed.Epoch
open Seed.Epoch.Frame (ansK answer_eq sealHost step_verdict)

def onKeys (e : w.keys.Draws) (ω : Fin 44 → Zp) (t : Keys.Vec) (o : Fin 205 → Zp) (σ : w.State Lb) (T : Tails R)
    (x : w.keys.Call) : Option x.Reply × w.State Lb := match σ.named with
  | some (a, b, u) => let θ : Left R := (a, withTail T u o, b)
    if Taken σ x then match x with
      | .round j y => let τ := plant θ e σ.keys u ω t o j y
        (some ((Game.out (w := w.game θ) e τ j y).map (·.2)), { σ with keys := Game.record (w := w.game θ) e τ j y })
      | x => (some (Game.reply (w := w.game θ) e σ.keys false x),
          { σ with keys := Game.step (w := w.game θ) e σ.keys false x })
    else (none, σ)
  | none => (none, σ)
def hostK (e : w.keys.Draws) (y : Fin 2 → Keys.Vec) (ω : Fin 44 → Zp) (o : Fin 205 → Zp) (s : Sealed Lb C) :
    (x : w.Call Lb) → w.State Lb → x.Reply × w.State Lb
  | .begin a b u, σ => ((), begin σ a b u)
  | .keys T x, σ => onKeys e ω (w.kem.keyOf (rho ω) y).1.2 o σ T x
  | .seal (.challenge l M₀ M₁), σ => if Served σ then (ansK w.kem y ω s σ.held (.challenge l M₀ M₁),
      { σ with held := (Timelock.Call.challenge (C := C) l M₀ M₁).step σ.held }) else (none, σ)
  | .seal (.verdict l b), σ => (if Served σ then ansK w.kem y ω s σ.held (.verdict l b) else none, σ)
  | .seal x, σ => (ansK w.kem y ω s σ.held x, σ)
theorem toKey_val (𝒜 : w.Adversary Lb Bool) (d : Timelock.Draws Lb C) (g : Bool → ℝ≥0∞) :
    val (sealHost w.kem d) g (toKey 𝒜) none = avg (w.keys.Draws × (Fin 205 → Zp) × Bool) fun e =>
      (secret d.1).elim (g e.2.2) fun y => val (hostK e.1 y d.2.1 e.2.1 d.2.2) g 𝒜 {} := by
  unfold toKey
  rw [val_unif]
  refine avg_congr fun e => ?_
  rw [val_call]
  have h0 : sealHost (Lb := Lb) w.kem d .start none = ((fun i => d.1 i * d.1 i,
      (secret d.1).map fun _ => (d.2.1, ((Timelock.keyOf w.kem d).map (·.1.2)).getD 0)), none) := rfl
  rw [h0]
  dsimp only
  cases ha : secret d.1 with
  | none => rfl
  | some y =>
    have hk : Timelock.keyOf w.kem d = some (w.kem.keyOf (rho d.2.1) y) := by rw [Timelock.keyOf, ha]; rfl
    have an : ∀ h {x : Timelock.Call Lb C}, x ≠ .start → (sealHost w.kem d x h).1 = ansK w.kem y d.2.1 d.2.2 h x :=
      fun h x hx => by rw [sealHost, hk]; exact answer_eq w.kem ha _ _ d.2.2 h hx
    rw [hk]
    refine val_serve _ _ _ (fun s t s' => s' = { s with held := t }) (fun x s t s' r => ?_) g 𝒜 rfl
    subst r
    cases x with
    | begin a b u =>
      refine ⟨begin s a b u, t, ?_, fun g κ => rfl⟩
      simp only [hostK, begin]
      split_ifs <;> rfl
    | keys T x =>
      have : onKeys e.1 d.2.1 (w.kem.keyOf (rho d.2.1) y).1.2 e.2.1 { s with held := t } T x =
          ((onKeys e.1 d.2.1 (w.kem.keyOf (rho d.2.1) y).1.2 e.2.1 s T x).1,
            { (onKeys e.1 d.2.1 (w.kem.keyOf (rho d.2.1) y).1.2 e.2.1 s T x).2 with held := t }) := by
        unfold onKeys
        dsimp only
        split
        · rw [show Taken { s with held := t } x = Taken s x by cases x <;> rfl]
          split_ifs
          · cases x <;> rfl
          · rfl
        · rfl
      exact ⟨(onKeys e.1 d.2.1 (w.kem.keyOf (rho d.2.1) y).1.2 e.2.1 s T x).2, t, congrArg Prod.snd this,
        fun g κ => congrArg (fun r => val _ g (κ (r, _)) t) (congrArg Prod.fst this).symm⟩
    | «seal» x =>
      have sv : Served ({ s with held := t } : w.State Lb) = Served s := rfl
      cases x with
      | start => exact ⟨s, t, rfl, fun g κ => val_bind _ g _ κ t⟩
      | challenge l M₀ M₁ =>
        simp only [hostK, keyHost, sv]
        split_ifs
        · exact ⟨s, _, rfl, fun g κ => congrArg (fun r => val (sealHost w.kem d) g (κ (r, s))
            ((Timelock.Call.challenge (C := C) l M₀ M₁).step t)) (an t (x := .challenge l M₀ M₁) nofun)⟩
        · exact ⟨s, t, rfl, fun _ _ => rfl⟩
      | verdict l b =>
        simp only [hostK, keyHost, sv]
        split_ifs
        · exact ⟨s, t, rfl, fun g κ => congrArg₂ (fun r t => val _ g (κ (r, s)) t) (an t nofun) (step_verdict l b t)⟩
        · exact ⟨s, t, rfl, fun _ _ => rfl⟩
      | tag v => exact ⟨s, t, rfl, fun g κ => congrArg (val _ g _) (by cases t <;> rfl)⟩
      | mask v => exact ⟨s, t, rfl, fun g κ => congrArg (val _ g _) (by cases t <;> rfl)⟩
      | reject v => exact ⟨s, t, rfl, fun g κ => congrArg (val _ g _) (by cases t <;> rfl)⟩

theorem off_zero (T : Tails R) (u o o') : ∀ j ≠ 0, withTail T u o' j = withTail T u o j :=
  fun j hj => funext fun q => by simp [withTail, hj]
/-- With the secret set, or at a call that is not the move, the planted host is the simulator's. -/
theorem onKeys_eq {e : w.keys.Draws} {ω t o} {σ : w.State Lb} {a b u T x} (hn : σ.named = some (a, b, u))
    (ht : Taken σ x) (h : ¬ Game.Trig (w := w.game (a, withTail T u o, b)) e σ.keys x) : onKeys e ω t o σ T x =
      (some (Game.reply (w := w.game (a, withTail T u o, b)) e σ.keys false x),
        { σ with keys := Game.step (w := w.game (a, withTail T u o, b)) e σ.keys false x }) := by
  simp only [onKeys, hn, if_pos ht]
  cases x <;> try rfl
  rename_i j y
  have : plant (a, withTail T u o, b) e σ.keys u ω t o j y =
      Game.before (w := w.game (a, withTail T u o, b)) e σ.keys false j y := by
    unfold plant
    split
    · rename_i m o' ho
      exact if_neg fun c => h ⟨j, y, m, o', rfl, ho, c.1, c.2.1, by convert c.2.2.1⟩
    · rename_i ho
      rw [Game.before, ho]
  simp only [this]
  rfl
theorem onKeys_refused {e : w.keys.Draws} {ω t o} {σ : w.State Lb} {T x} (h : ¬ Taken σ x) :
    onKeys e ω t o σ T x = (none, σ) := by
  unfold onKeys
  split
  · exact if_neg h
  · rfl

variable (hw : w.Ok N B η) (e : w.keys.Draws) (fl fr fl' fr') (s : Sealed Lb C) (y : Fin 2 → Keys.Vec)
  (ω : Fin 44 → Zp) (o o' : Fin 205 → Zp)
/-- σ' is the planted game's state after the move, and σ the gated game's, whose secret is t. -/
structure Post (t : KeyV R → Zp) (u : R) (σ σ' : w.State Lb) : Prop where
  same : σ = { σ' with keys := { σ'.keys with secret := some (some t) } }
  named : ∃ a b, σ'.named = some (a, b, u)
  tail : σ'.keys.shift.tail ≠ none
  key : ∃ a, σ'.keys.secret = some (some a) ∧ (secret (valsOf t u).1).isSome = (secret (valsOf a u).1).isSome
  right : σ'.keys.shift.m.squares.getD 0 = (w.game (∅, 0, ∅)).squaresOf (σ'.keys.shift.own 0) →
    ∀ y' ∈ secret (valsOf t u).1, y' = y ∧ (valsOf t u).2 = ω
include hw
theorem zero_off : 0 ∉ w.keys.base.committee := (hw.keys (∅, 0, ∅) (low_const 0)).sizes.2.2.2.1
theorem Post.step {t u} (x : w.Call Lb) (σ σ' : w.State Lb) (h : Post y ω t u σ σ') :
    (hostGate (Game.redraw e fl fr, s, o') x σ).1 = (hostK (Game.redraw e fl' fr') y ω o s x σ').1 ∧
    Post y ω t u (hostGate (Game.redraw e fl fr, s, o') x σ).2 (hostK (Game.redraw e fl' fr') y ω o s x σ').2 := by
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
  | begin r' θ' u' =>
    simp only [hostGate, host, hostK, begin, hn, reduceCtorEq, if_false]
    exact ⟨trivial, by rw [← hn]; exact me⟩
  | keys T x =>
    have tk : Taken ({ σ' with keys := { σ'.keys with secret := some (some t) } } : w.State Lb) x ↔ Taken σ' x := by
      cases x <;> simp [Taken, ha]
    by_cases c : Taken σ' x
    · have nt : ∀ (θ : Left R) e, ¬ Game.Trig (w := w.game θ) e σ'.keys x := fun _ _ ⟨_, _, _, _, _, _, _, a, _⟩ => by
        rw [ha] at a; cases a
      have calm : Game.Calm σ'.keys := ⟨fun b => (by rw [ha] at b; cases b), fun _ _ => ht⟩
      have s0 : σ'.keys.secret ≠ none := by simp [ha]
      have s1 := Game.step_secret (w := w.game (r, withTail T u o', θ)) (e := Game.redraw e fl fr) s0
        (s := some (some t)) nofun (taken_ne c).1
      have s2 := Game.still' calm x (taken_ne c).2 (zero_off hw) (off_zero T u 0 o') (nt (r, _, θ) e) fl fr
      have s3 := Game.still' calm x (taken_ne c).2 (zero_off hw) (off_zero T u 0 o) (nt (r, _, θ) e) fl' fr'
      have kp := Game.shift_keeps (w := w.game (r, withTail T u o, θ)) (e := Game.redraw e fl' fr') s0 x
      have se := Game.secret_step (w := w.game (r, withTail T u o, θ)) (z := Game.redraw e fl' fr') false x s0
      have cs := Game.Calm.step' (w := w.game (r, withTail T u o, θ)) (e := Game.redraw e fl' fr') calm x
      rw [show hostGate (Game.redraw e fl fr, s, o') (.keys T x) _ = _ from host_keys _
          (σ := { σ' with keys := { σ'.keys with secret := some (some t) } }) hn T (tk.2 c),
        show hostK (Game.redraw e fl' fr') y ω o s (.keys T x) σ' = _ from onKeys_eq hn c (nt _ _)]
      refine ⟨congrArg some (s1.1.trans (s2.1.trans s3.1.symm)), ?_, ⟨r, θ, hn⟩, cs.2 a (se.trans ha),
        ⟨a, se.trans ha, hk⟩, by rw [kp.1, kp.2]; exact hr⟩
      exact congrArg (fun k => ({ σ' with keys := k } : w.State Lb))
        (s1.2.trans (congrArg (fun k : w.keys.State => { k with secret := some (some t) }) (s2.2.trans s3.2.symm)))
    · rw [show hostGate (Game.redraw e fl fr, s, o') (.keys T x) _ = _ from host_refused _ _ T (mt tk.1 c),
        show hostK (Game.redraw e fl' fr') y ω o s (.keys T x) σ' = _ from onKeys_refused c]
      exact ⟨rfl, me⟩
  | «seal» x =>
    cases x with
    | start => exact ⟨rfl, me⟩
    | challenge l M₀ M₁ =>
      simp only [hostGate, hostK, sv]
      split_ifs with c
      · obtain ⟨b1, b2⟩ := served (.challenge l M₀ M₁) nofun c
        simp only [host, sealAt, v1, Option.getD_some, b2]
        exact ⟨trivial, by rw [b1]; rfl, ⟨r, θ, hn⟩, ht, ⟨a, ha, hk⟩, hr⟩
      · exact ⟨rfl, me⟩
    | verdict l b =>
      simp only [hostGate, hostK, sv]
      split_ifs with c
      · obtain ⟨b1, b2⟩ := served (.verdict l b) nofun c
        simp only [host, sealAt, v1, Option.getD_some, b2, step_verdict, ite_self]
        exact ⟨trivial, me⟩
      · exact ⟨rfl, me⟩
    | tag v | mask v | reject v =>
      refine ⟨rfl, ?_⟩
      simp only [hostGate, host, sealAt, hostK]
      rw [show ∀ c : Timelock.Call Lb C, c.step σ'.held = σ'.held → ite _ (c.step σ'.held) σ'.held = σ'.held from
        fun c b => by rw [b, ite_self]]
      · exact me
      · cases σ'.held <;> rfl
end Seed.KeysSim.Frame
