import Seed.Proof.EpochBase
import Seed.Proof.EpochGo
import Seed.Proof.EpochGone
/-! # After the start, the epoch is an adversary of the phase's game -/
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
open Seed.Go Seed.Phase.Core

abbrev Sender (Lb C : Type) := Timelock.Word × Bool × Timelock.Tables Lb C
/-- The phase's host. -/
abbrev keyHost (θ : Left R) (real : Bool) (e : w.keys.Draws) (x : w.keys.Call) (τ : w.keys.State) :
    x.Reply × w.keys.State := (Game.reply (w := w.game θ) e τ real x, Game.step (w := w.game θ) e τ real x)
def wipe (x : w.keys.Call) (W : Finset Zp) : Finset Zp := match x with | .erase j => insert j W | _ => W

/-- The epoch after the start, with the phase behind calls. It keeps the phase's erasures and secret. -/
def outer (seeds : Bool) (d : w.Draws Y Lb) (r : w.seed.τ.Run) (θ : Left R) :
    (x : w.Call Lb) → w.State Lb → Prog w.keys.Call Core.Call.Reply (x.Reply Y × w.State Lb)
  | .keys x, σ => if Taken r σ θ x then .ask x fun a => .ask .secret fun s => .ret (some a, { σ with keys :=
      { wiped := wipe x σ.keys.wiped
        secret := if σ.keys.secret ≠ none ∨ Game.showsDigits x a then some s else none } }) else .ret (none, σ)
  | x, σ => .ret (host true seeds d x σ)
structure Mirror (r : w.seed.τ.Run) (u : R) (θ : Left R) (σ σ' : w.State Lb) (τ : w.keys.State) : Prop where
  keys : σ.keys = τ
  named : σ.named = some (r, u, θ)
  rest : σ' = { σ with keys := σ'.keys }
  wiped : σ'.keys.wiped = τ.wiped
  secret : σ'.keys.secret = τ.secret
  early : Game.Early τ
theorem taken_congr {r} {θ : Left R} {σ σ' : w.State Lb} (h1 : σ'.seed = σ.seed) (h2 : σ'.keys.wiped = σ.keys.wiped)
    (h3 : σ'.keys.secret = σ.keys.secret) (x) : Taken r σ' θ x ↔ Taken r σ θ x := by
  cases x <;> simp only [Taken, h1, h2, h3]
theorem host_other {real real' seeds : Bool} {z : w.seed.Draws Y} {e e' : w.keys.Draws} {c : Sender Lb C} {x : w.Call
    Lb}
    (hx : ∀ y, x ≠ .keys y) {σ : w.State Lb} {τ : w.keys.State} (hn : σ.named ≠ none) (hs : τ.secret = σ.keys.secret)
    (hw : τ.wiped = σ.keys.wiped) :
    host real' seeds (z, e', c) x { σ with keys := τ } = ((host real seeds (z, e, c) x σ).1,
      { (host real seeds (z, e, c) x σ).2 with keys := τ }) ∧ (host real seeds (z, e, c) x σ).2.keys = σ.keys ∧
      (host real seeds (z, e, c) x σ).2.named = σ.named := by
  have hv : values { σ with keys := τ } = values σ := by simp only [values, hs]
  cases x with
  | keys y => exact absurd rfl (hx y)
  | seed y =>
    have b : Barred { σ with keys := τ } y ↔ Barred σ y := by simp only [Barred, hw]
    simp only [host, onSeed, b]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | start r u =>
    simp only [host, start]
    rw [if_neg fun a => hn a.1, if_neg fun a => hn a.1]
    exact ⟨rfl, rfl, rfl⟩
  | «seal» y => cases y <;> simp only [host, hv, and_self]

theorem outer_step (real seeds : Bool) (z : w.seed.Draws Y) (e e₀ : w.keys.Draws) (c : Sender Lb C) {r u} {θ : Left R}
    (x : w.Call Lb) (σ σ' : w.State Lb) (τ) (h : Mirror r u θ σ σ' τ) : ∃ u' t',
    (∀ g, go (keyHost θ real e) g (outer seeds (z, e₀, c) r θ x σ') τ = g ((host real seeds (z, e, c) x σ).1, u') t') ∧
      Mirror r u θ (host real seeds (z, e, c) x σ).2 u' t' := by
  obtain ⟨rfl, hn, hr, hw, hs, he⟩ := h
  by_cases hx : ∀ y, x ≠ .keys y
  · obtain ⟨a, b, c'⟩ := host_other (real := real) (real' := true) (seeds := seeds) (z := z) (e := e) (e' := e₀) (c :=
        c)
      hx (σ := σ) (by simp [hn]) hs hw
    rw [← hr] at a
    refine ⟨{ (host real seeds (z, e, c) x σ).2 with keys := σ'.keys }, σ.keys, fun g => ?_, b, c'.trans hn, rfl, hw,
        hs, he⟩
    rw [show outer seeds (z, e₀, c) r θ x σ' = .ret (host true seeds (z, e₀, c) x σ') by
      cases x <;> first | rfl | exact absurd rfl (hx _), a]
    rfl
  push Not at hx
  obtain ⟨y, rfl⟩ := hx
  have t := taken_congr (r := r) (θ := θ) (σ := σ) (σ' := σ') (by rw [hr]) hw hs y
  simp only [host, outer, hn]
  by_cases c' : Taken r σ θ y
  · rw [if_pos c', if_pos (t.2 c')]
    obtain ⟨g1, g2⟩ := Game.gone_step (w := w.game θ) (z := e) real he y
    refine ⟨_, Game.step (w := w.game θ) e σ.keys real y, fun g => rfl, rfl, rfl, by rw [hr, hn], ?_, ?_, g1⟩
    · change wipe y σ'.keys.wiped = _
      rw [hw, Game.wiped_step (w := w.game θ)]
      cases y <;> first | rfl | (simp only [wipe]; congr; exact Subsingleton.elim _ _)
    · change (if _ then some (Game.step (w := w.game θ) e σ.keys real y).secret.join else none) = _
      rw [hs]
      split_ifs with a
      · obtain ⟨s, b⟩ := Option.ne_none_iff_exists'.1 (g2.2 a)
        rw [b]; rfl
      · exact (not_not.1 fun b => a (g2.1 b)).symm
  · rw [if_neg c', if_neg fun a => c' (t.1 a)]
    exact ⟨_, _, fun g => rfl, rfl, hn, hr, hw, hs, he⟩
theorem outer_go (real seeds : Bool) (z : w.seed.Draws Y) (e e₀ : w.keys.Draws) (c : Sender Lb C) {r u} {θ : Left R}
    (G : Bool → ℝ≥0∞) (𝒜 : w.Adversary Y Lb) {σ σ' : w.State Lb} {τ} (h : Mirror r u θ σ σ' τ) :
    go (keyHost θ real e) (fun a _ => G a.1) (𝒜.serve (outer seeds (z, e₀, c) r θ) σ') τ =
      go (host real seeds (z, e, c)) (fun a _ => G a) 𝒜 σ :=
  go_serve _ _ (Mirror r u θ) (outer_step real seeds z e e₀ c) G 𝒜 σ σ' τ h
theorem outer_calls {seeds : Bool} {d : w.Draws Y Lb} {r} {θ : Left R} (o : w.keys.Call → Bool) (ho : o .secret = false)
    (x σ) : (outer seeds d r θ x σ).Calls o (w.on (fun _ => false) o (fun _ => false) x).toNat := by
  cases x <;> try trivial
  simp only [outer]
  split_ifs
  · exact ⟨le_rfl, fun _ => ⟨by simp [ho], fun _ => trivial⟩⟩
  · trivial

/-- From an accepted start on tails of degree f, phase and simulator differ by the phase's Split. -/
theorem after_start (hw : w.Ok N B B' ε η η') (seeds : Bool) (z : w.seed.Draws Y) (c : Sender Lb C) (E : Bool → Prop)
    {r u} {θ : Left R} (lo : Low f θ.2.1) {σ : w.State Lb} (hn : σ.named = some (r, u, θ))
    (hk : σ.keys = (w.game θ).init) (𝒜 : w.Adversary Y Lb) {l' n' : ℕ}
    (hl' : 𝒜.Calls (w.on (fun _ => false) (· matches .hashWeigh ..) fun _ => false) l')
    (hn' : 𝒜.Calls (w.on (fun _ => false) (· matches .round ..) fun _ => false) n') (real : Bool) :
    mean _ (fun e => go (host real seeds (z, e, c)) (fun a _ => if E a then 1 else 0) 𝒜 σ) ≤
      mean _ (fun e => go (host (!real) seeds (z, e, c)) (fun a _ => if E a then 1 else 0) 𝒜 σ) +
        ENNReal.ofReal (Game.split N B' η' l' n') := by
  obtain ⟨e₀⟩ : Nonempty w.keys.Draws := inferInstance
  let ℰ : (w.game θ).Adversary Bool := (𝒜.serve (outer seeds (z, e₀, c) r θ) σ).bind fun a => .ret (decide (E a.1))
  have key : ∀ real, Game.play real ℰ (fun b _ _ => b = true) =
      (mean _ fun e => go (host real seeds (z, e, c)) (fun a _ => if E a then 1 else 0) 𝒜 σ).toReal := fun real => by
    rw [Game.play, chance_mean]
    refine congrArg (fun g => (mean _ g).toReal) (funext fun e => ?_)
    rw [← outer_go real seeds z e e₀ c (fun a => if E a then 1 else 0) 𝒜 (σ' := σ) (τ := (w.game θ).init)
      ⟨hk, hn, rfl, by rw [hk], by rw [hk], fun _ => ⟨rfl, fun _ => ⟨nofun, nofun⟩⟩⟩]
    refine (go_bind _ _ _ _).trans ?_
    simp only [go, decide_eq_true_eq]
  have := Game.simulated (hw.keys θ lo) ℰ l' n'
    (calls_congr (calls_bind (n := 0) (calls_serve (outer_calls _ rfl) hl' σ) fun _ => trivial) fun x => by
      cases x <;> rfl)
    (calls_congr (calls_bind (n := 0) (calls_serve (outer_calls _ rfl) hn' σ) fun _ => trivial) fun x => by
      cases x <;> rfl)
  rw [key, key] at this
  have one : ∀ real, mean _ (fun e => go (host real seeds (z, e, c)) (fun a _ => if E a then 1 else 0) 𝒜 σ) ≤ 1 :=
    fun _ => mean_le fun _ => go_ind_le (fun a _ => E a) _ _
  cases real
  · exact le_of_abs (one _) (one _) ((abs_sub_comm _ _).le.trans this)
  · exact le_of_abs (one _) (one _) this
end Seed.Epoch.Frame
