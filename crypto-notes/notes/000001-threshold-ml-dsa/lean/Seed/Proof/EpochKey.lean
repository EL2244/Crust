import Seed.Proof.EpochBase
import Seed.Proof.EpochStill
import Seed.Proof.EpochTools
import Seed.Proof.PhaseKeys
/-! # The reduction's run, as a game with a planted key -/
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

abbrev Sealed (Lb C : Type) := Timelock.Word × Bool × Timelock.Tables Lb C
/-- The seal's answers under the key from ω and y. -/
def ansK (m : Timelock.Kem C) (y : Fin 2 → Keys.Vec) (ω : Fin 44 → Zp) (s : Sealed Lb C) (h : Timelock.Held Lb) :
    (x : Timelock.Call Lb C) → x.Reply
  | .start => (0, none)
  | .challenge l M₀ M₁ => if h = none then
      some (Timelock.sealMsg s.2.2 (m.encaps (m.keyOf (rho ω) y).1 s.1) l (if s.2.1 then M₁ else M₀)) else none
  | .verdict l b => if ∀ c ∈ h, (l, b) ≠ (c.1, Timelock.sealMsg s.2.2 (m.encaps (m.keyOf (rho ω) y).1 s.1) c.1
      (if s.2.1 then c.2.2 else c.2.1)) then Timelock.verdict m s.2.2 (m.keyOf (rho ω) y) l b else none
  | .tag v => s.2.2.1 v
  | .mask v => s.2.2.2.1 v
  | .reject v => s.2.2.2.2 v
theorem answer_eq (m : Timelock.Kem C) {a y} (ha : secret a = some y) (ω t) (s : Sealed Lb C) (h)
    {x : Timelock.Call Lb C} (hx : x ≠ .start) :
    Timelock.answer m a ω t (m.encaps (m.keyOf (rho ω) y).1 s.1) s.2.1 s.2.2 h x = ansK m y ω s h x := by
  cases x <;> first | exact absurd rfl hx | simp [Timelock.answer, ansK, ha]

def withTail (s : w.seed.State) (r : w.seed.τ.Run) (u : R) (θ : Left R) (o : Fin 205 → Zp) : Left R :=
  (θ.1, fun x q => if x = 0 ∧ q.1 = u then o q.2 else trueTails s r x q, θ.2.2)
def onKeys (e : w.keys.Draws) (ω : Fin 44 → Zp) (t : Keys.Vec) (o : Fin 205 → Zp) (σ : w.State Lb) (x : w.keys.Call) :
    Option x.Reply × w.State Lb := match σ.named with
  | some (r, u, θ) => if Taken r σ θ x then
      let θ : Left R := withTail σ.seed r u θ o
      match x with
      | .round j y => let τ := plant θ e σ.keys u ω t o j y
        (some ((Game.out (w := w.game θ) e τ j y).map (·.2)), { σ with keys := Game.record (w := w.game θ) e τ j y })
      | x => (some (Game.reply (w := w.game θ) e σ.keys false x),
          { σ with keys := Game.step (w := w.game θ) e σ.keys false x })
    else (none, σ)
  | none => (none, σ)
def hostK (z : w.seed.Draws Y) (e : w.keys.Draws) (y : Fin 2 → Keys.Vec) (ω : Fin 44 → Zp) (o : Fin 205 → Zp)
    (s : Sealed Lb C) : (x : w.Call Lb) → w.State Lb → x.Reply Y × w.State Lb
  | .seed x, σ => onSeed z σ false x
  | .start r u, σ => start z r σ u
  | .keys x, σ => onKeys e ω (w.kem.keyOf (rho ω) y).1.2 o σ x
  | .seal (.challenge l M₀ M₁), σ => if Served σ then (ansK w.kem y ω s σ.held (.challenge l M₀ M₁),
      { σ with held := (Timelock.Call.challenge (C := C) l M₀ M₁).step σ.held }) else (none, σ)
  | .seal (.verdict l b), σ => (if Served σ then ansK w.kem y ω s σ.held (.verdict l b) else none, σ)
  | .seal x, σ => (ansK w.kem y ω s σ.held x, σ)

theorem barred_frame (σ : w.State Lb) (x : w.seed.Call) {τ : w.keys.State} (hτ : τ.wiped = σ.keys.wiped)
    (t : Timelock.Held Lb) : Barred { σ with keys := τ, held := t } x ↔ Barred σ x := by
  simp only [Barred, hτ]
theorem onSeed_frame (z : w.seed.Draws Y) (σ : w.State Lb) (real x) {τ : w.keys.State} (hτ : τ.wiped = σ.keys.wiped)
    (t : Timelock.Held Lb) : onSeed z { σ with keys := τ, held := t } real x =
    ((onSeed z σ real x).1, { (onSeed z σ real x).2 with keys := τ, held := t }) := by
  simp only [onSeed, barred_frame σ x hτ t]; split_ifs <;> rfl
theorem onSeed_keys (z : w.seed.Draws Y) (σ : w.State Lb) (real x) : (onSeed z σ real x).2.keys = σ.keys := by
  simp only [onSeed]; split_ifs <;> rfl
theorem onSeed_rest (z : w.seed.Draws Y) (σ : w.State Lb) (real x) :
    (onSeed z σ real x).2.named = σ.named ∧ (onSeed z σ real x).2.held = σ.held := by
  simp only [onSeed]; split_ifs <;> exact ⟨rfl, rfl⟩
def sealHost (m : Timelock.Kem C) (d : Timelock.Draws Lb C) (u : Timelock.Call Lb C) (h : Timelock.Held Lb) :
    u.Reply × Timelock.Held Lb := (Timelock.answer m d.1 d.2.1 (((Timelock.keyOf m d).map (·.1.2)).getD 0)
      (m.encaps (((Timelock.keyOf m d).map (·.1)).getD 0) d.2.2.1) d.2.2.2.1 d.2.2.2.2 h u, u.step h)
theorem step_verdict (l : Lb) (b : Timelock.Sent C) (h) : (Timelock.Call.verdict l b).step h = h := by cases h <;> rfl
theorem toKey_val (𝒜 : w.Adversary Y Lb) (d : Timelock.Draws Lb C) (g : Bool → ℝ≥0∞) :
    val (sealHost w.kem d) g (toKey 𝒜) none = avg (w.seed.Draws Y × w.keys.Draws × (Fin 205 → Zp) × Bool) fun e =>
      (secret d.1).elim (g e.2.2.2) fun y => val (hostK e.1 e.2.1 y d.2.1 e.2.2.1 d.2.2) g 𝒜 {} := by
  unfold toKey
  rw [val_unif]
  refine avg_congr fun e => ?_
  rw [val_call]
  have h0 : sealHost (Lb := Lb) w.kem d .start none = ((fun i => d.1 i * d.1 i,
      (secret d.1).map fun _ => (d.2.1, ((Timelock.keyOf w.kem d).map (·.1.2)).getD 0)), none) := rfl
  rw [h0]
  dsimp only
  cases ha : secret d.1 with
  | none =>
    rfl
  | some y =>
    have hk : Timelock.keyOf w.kem d = some (w.kem.keyOf (rho d.2.1) y) := by rw [Timelock.keyOf, ha]; rfl
    have an : ∀ h {x : Timelock.Call Lb C}, x ≠ .start → (sealHost w.kem d x h).1 = ansK w.kem y d.2.1 d.2.2 h x :=
      fun h x hx => by rw [sealHost, hk]; exact answer_eq w.kem ha _ _ d.2.2 h hx
    rw [hk]
    refine val_serve _ _ _ (fun s t s' => s' = { s with held := t }) (fun x s t s' r => ?_) g 𝒜 rfl
    subst r
    cases x with
    | seed x =>
      have := onSeed_frame e.1 s false x (τ := s.keys) rfl t
      exact ⟨(onSeed e.1 s false x).2, t, (congrArg Prod.snd this).trans (by rw [← onSeed_keys e.1 s false x]),
        fun g κ => congrArg (fun r => val _ g (κ (r, _)) t) (congrArg Prod.fst this).symm⟩
    | start r u =>
      have : start e.1 r { s with held := t } u = ((start e.1 r s u).1, { (start e.1 r s u).2 with held := t }) := by
        simp only [start]; split_ifs <;> rfl
      exact ⟨(start e.1 r s u).2, t, congrArg Prod.snd this,
        fun g κ => congrArg (fun r => val _ g (κ (r, _)) t) (congrArg Prod.fst this).symm⟩
    | keys x =>
      have : onKeys e.2.1 d.2.1 (w.kem.keyOf (rho d.2.1) y).1.2 e.2.2.1 { s with held := t } x =
          ((onKeys e.2.1 d.2.1 (w.kem.keyOf (rho d.2.1) y).1.2 e.2.2.1 s x).1,
            { (onKeys e.2.1 d.2.1 (w.kem.keyOf (rho d.2.1) y).1.2 e.2.2.1 s x).2 with held := t }) := by
        unfold onKeys
        dsimp only
        split
        · rw [show ∀ r θ, Taken r { s with held := t } θ x = Taken r s θ x from fun _ _ => by cases x <;> rfl]
          split_ifs
          · cases x <;> rfl
          · rfl
        · rfl
      exact ⟨(onKeys e.2.1 d.2.1 (w.kem.keyOf (rho d.2.1) y).1.2 e.2.2.1 s x).2, t, congrArg Prod.snd this,
        fun g κ => congrArg (fun r => val _ g (κ (r, _)) t) (congrArg Prod.fst this).symm⟩
    | «seal» x =>
      have sv : Served ({ s with held := t } : w.State Lb) = Served s := rfl
      cases x with
      | start => exact ⟨s, t, rfl, fun g κ => val_bind _ g _ κ t⟩
      | challenge l M₀ M₁ =>
        simp only [hostK, sv]
        split_ifs
        · exact ⟨s, _, rfl, fun g κ => congrArg (fun r => val (sealHost w.kem d) g (κ (r, s))
            ((Timelock.Call.challenge (C := C) l M₀ M₁).step t)) (an t (x := .challenge l M₀ M₁) nofun)⟩
        · exact ⟨s, t, rfl, fun _ _ => rfl⟩
      | verdict l b =>
        simp only [hostK, sv]
        split_ifs
        · exact ⟨s, t, rfl, fun g κ => congrArg₂ (fun r t => val _ g (κ (r, s)) t) (an t nofun) (step_verdict l b t)⟩
        · exact ⟨s, t, rfl, fun _ _ => rfl⟩
      | tag v => exact ⟨s, t, rfl, fun g κ => congrArg (val _ g _) (by cases t <;> rfl)⟩
      | mask v => exact ⟨s, t, rfl, fun g κ => congrArg (val _ g _) (by cases t <;> rfl)⟩
      | reject v => exact ⟨s, t, rfl, fun g κ => congrArg (val _ g _) (by cases t <;> rfl)⟩
end Seed.Epoch.Frame
