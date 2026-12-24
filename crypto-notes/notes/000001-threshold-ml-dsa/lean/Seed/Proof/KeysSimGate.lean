import Seed.Proof.KeysSimBase
import Seed.Proof.EpochGone
import Seed.Proof.EpochGo
/-! # False squares at the simulator's move -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.KeysSim.Frame
open Classical Finset Common Seed.Keys Seed.Phase
open scoped ENNReal
variable {A : Kinds} {K G Col I Root R C Lb α : Type} {k f : ℕ} {w : Frame A K G Col I Root R k f C} [Fintype R]
  [Fintype Col] [Fintype K] [Fintype G] [Nonempty G] [Fintype I] [Fintype C] [Fintype Lb] {N B : ℕ} {η : ℝ}
open Seed.Go Seed.Phase.Core
open Game (Askew)

/-- The game with the hidden tail, which serves a key only on true squares. -/
def hostGate (d : w.Draws Lb) : (x : w.Call Lb) → w.State Lb → x.Reply × w.State Lb
  | .seal (.challenge l M₀ M₁), σ => if Served σ then host true d (.seal (.challenge l M₀ M₁)) σ else (none, σ)
  | .seal (.verdict l b), σ => if Served σ then host true d (.seal (.verdict l b)) σ else (none, σ)
  | x, σ => host true d x σ
def winGate (𝒜 : w.Adversary Lb Bool) : ℝ := chance hostGate {} 𝒜 fun b d _ => b = d.2.1.2.1
theorem secret_zero : secret 0 = none := dif_neg (by simp)
theorem gate_key (d : w.Draws Lb) (x : w.Call Lb) (σ : w.State Lb)
    (key : ¬ Served σ → secret ((values σ).getD 0).1 = none) : hostGate d x σ = host true d x σ := by
  cases x with
  | «seal» y =>
    cases y
    case start => rfl
    case tag => rfl
    case mask => rfl
    case reject => rfl
    all_goals
      simp only [hostGate]
      split_ifs with a
      · rfl
      · simp [host, sealAt, Timelock.answer, key a]
  | _ => rfl
theorem gate_same (d : w.Draws Lb) (x : w.Call Lb) (σ : w.State Lb) (h : ¬ (σ.named ≠ none ∧ Askew σ.keys)) :
    hostGate d x σ = host true d x σ := gate_key d x σ fun a => by
  by_contra b
  refine h ⟨fun c => b ?_, fun c => b ?_, fun c => a ⟨c, Option.isSome_iff_ne_none.2 b⟩⟩
  · rw [show values σ = none by unfold values; rw [c]; rfl]
    exact secret_zero
  · rw [show values σ = none by unfold values; rw [c]; cases σ.named <;> rfl]
    exact secret_zero
theorem host_frozen (d : w.Draws Lb) (x : w.Call Lb) {σ : w.State Lb} (hn : σ.named ≠ none) (h : σ.keys.secret ≠ none) :
    (host true d x σ).2.named ≠ none ∧ (host true d x σ).2.keys.secret = σ.keys.secret ∧
      (host true d x σ).2.keys.shift.m = σ.keys.shift.m ∧ (host true d x σ).2.keys.shift.own = σ.keys.shift.own := by
  cases x with
  | keys T y =>
    simp only [host]
    split
    · split_ifs <;> first | exact ⟨hn, Game.frozen_step (w := w.game _) false h y⟩ | exact ⟨hn, rfl, rfl, rfl⟩
    · exact ⟨hn, rfl, rfl, rfl⟩
  | begin a b u =>
    simp only [host, begin, if_neg hn, and_self, and_true]
    exact hn
  | «seal» y => exact ⟨hn, rfl, rfl, rfl⟩
/-- Once the secret is set, the event is settled. -/
theorem go_frozen (d : w.Draws Lb) (𝒜 : w.Adversary Lb α) {σ : w.State Lb} (hn : σ.named ≠ none)
    (h : σ.keys.secret ≠ none) (a : ¬ Askew σ.keys) :
    go (host true d) (fun _ σ => ind (σ.named ≠ none ∧ Askew σ.keys)) 𝒜 σ = 0 :=
  go_zero (I := fun σ => σ.named ≠ none ∧ σ.keys.secret ≠ none ∧ ¬ Askew σ.keys) (fun x σ ⟨a, b, c⟩ => by
    obtain ⟨e0, e1, e2, e3⟩ := host_frozen d x a b
    exact ⟨e0, e1 ▸ b, by unfold Askew; rwa [e1, e2, e3]⟩) (fun _ _ a => if_neg fun b => a.2.2 b.2) 𝒜 σ ⟨hn, h, a⟩

/-- The adversary of the phase's game that plays on until digits are posted. -/
def upTo (s : Sealed Lb C) (h : Timelock.Held Lb) : w.Adversary Lb α → Prog w.keys.Call Core.Call.Reply Unit
  | .ret _ => .ret ()
  | .draw q k => .draw q fun b => upTo s h (k b)
  | .ask (.keys _ x) k => if x = .secret then upTo s h (k none) else
      .ask x fun a => if Game.showsDigits x a then .ret () else upTo s h (k (some a))
  | .ask (.begin ..) k => upTo s h (k ())
  | .ask (.seal x) k => upTo s h (k (sealAt w.kem s none h x).1)
theorem upTo_calls {s : Sealed Lb C} {h} (o : w.keys.Call → Bool) {o' : w.Call Lb → Bool}
    (ho : ∀ T x, o' (.keys T x) = o x) {𝒜 : w.Adversary Lb α} {n} (hc : 𝒜.Calls o' n) : (upTo s h 𝒜).Calls o n := by
  induction 𝒜 generalizing n with
  | ret => trivial
  | draw q k ih => exact fun b => ih b (hc b)
  | ask x k ih =>
    cases x with
    | keys T y =>
      simp only [upTo]
      split_ifs
      · exact calls_mono (ih _ (hc.2 _)) (Nat.sub_le _ _)
      · refine ⟨ho T y ▸ hc.1, fun a => ?_⟩
        dsimp only
        split_ifs
        · trivial
        · exact ho T y ▸ ih _ (hc.2 _)
    | _ => exact calls_mono (ih _ (hc.2 _)) (Nat.sub_le _ _)
theorem seal_none (s : Sealed Lb C) (h x) : (sealAt w.kem s none h x).2 = h := by
  cases x <;> simp [sealAt, secret_zero]
abbrev keyHost' (a b : Finset Zp) (e : w.keys.Draws) (x : w.keys.Call) (τ : w.keys.State) : x.Reply × w.keys.State :=
  (Game.reply (w := w.game (a, 0, b)) e τ true x, Game.step (w := w.game (a, 0, b)) e τ true x)

theorem upTo_le (d : w.Draws Lb) {a b u} (𝒜 : w.Adversary Lb α) {σ : w.State Lb} (hn : σ.named = some (a, b, u))
    (he : Game.Early σ.keys) (hs : σ.keys.secret = none) :
    go (host true d) (fun _ σ => ind (σ.named ≠ none ∧ Askew σ.keys)) 𝒜 σ ≤
      go (keyHost' a b d.1) (fun _ τ => ind (Game.FalseSquares (w := w.game (a, 0, b)) τ))
        (upTo d.2.1 σ.held 𝒜) σ.keys := by
  induction 𝒜 generalizing σ with
  | ret a => exact (if_neg fun b => b.2.1 (by rw [hs]; rfl)).trans_le zero_le
  | draw q k ih => exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b hn he hs) _
  | ask x k ih =>
    cases x with
    | begin a' b' u' =>
      simp only [go, upTo, host, begin, hn, reduceCtorEq, if_false]
      exact ih _ hn he hs
    | «seal» y =>
      have v : values σ = none := by unfold values; rw [hs, hn]; rfl
      simp only [go, upTo, host, v, seal_none]
      exact ih _ hn he hs
    | keys T y =>
      simp only [go, upTo]
      by_cases c : y = .secret
      · rw [if_pos c, host_refused _ _ _ fun t => (taken_ne t).1 c]
        exact ih _ hn he hs
      have t : Taken σ y := by cases y <;> first | trivial | exact absurd rfl c | (rw [Taken, hs]; nofun)
      rw [host_keys d hn T t, if_neg c, go]
      obtain ⟨g1, g2⟩ := Game.gone_step (w := w.game (a, 0, b)) (z := d.1) true he y
      split_ifs with e
      · by_cases s : Askew (Game.step (w := w.game (a, withTail T u d.2.2, b)) d.1 σ.keys false y)
        · exact (go_ind_le _ _ _).trans (if_pos (Game.askew_false (t := 0) he hs y s)).ge
        · by_cases n : (Game.step (w := w.game (a, withTail T u d.2.2, b)) d.1 σ.keys false y).secret = none
          · exact absurd (Game.early_back (t := 0) he hs y n) (g2.2 (.inr e))
          · exact (go_frozen _ _ (by simp [hn]) n s).trans_le zero_le
      · have n : (Game.step (w := w.game (a, 0, b)) d.1 σ.keys true y).secret = none :=
          not_not.1 fun s => (g2.1 s).elim (fun r => r hs) e
        have same := Game.early_same (t' := withTail T u d.2.2) he hs y n
        rw [show Game.reply (w := w.game (a, withTail T u d.2.2, b)) d.1 σ.keys false y = _ from same.1,
          show Game.step (w := w.game (a, withTail T u d.2.2, b)) d.1 σ.keys false y = _ from same.2]
        exact ih _ (σ := { σ with keys := Game.step (w := w.game (a, 0, b)) d.1 σ.keys true y }) hn g1 n

theorem split_nonneg (hw : w.Ok N B η) (l n : ℕ) : 0 ≤ Game.split N B η l n :=
  mul_nonneg (by positivity) (hw.keys (∅, 0, ∅) (low_const 0)).check.1
theorem askew_le (hw : w.Ok N B η) (c : Sealed Lb C × (Fin 205 → Zp)) {L M : ℕ} (𝒜 : w.Adversary Lb α) {l n : ℕ}
    (hL : l ≤ L) (hM : n ≤ M) (hl : 𝒜.Calls (· matches .keys _ (.hashWeigh ..)) l)
    (hn : 𝒜.Calls (· matches .keys _ (.round ..)) n) {σ : w.State Lb} (h : σ.named = none) :
    mean _ (fun e => go (host true (e, c)) (fun _ σ => ind (σ.named ≠ none ∧ Askew σ.keys)) 𝒜 σ) ≤
      ENNReal.ofReal (Game.split N B η L M) := by
  induction 𝒜 generalizing σ l n with
  | ret a => exact mean_le fun _ => (if_neg fun b => b.1 h).trans_le zero_le
  | draw q k ih =>
    simp only [go, mean_draw]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b hL hM (hl b) (hn b) h) _).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    have h1 : ∀ {a}, l - a ≤ L := (Nat.sub_le _ _).trans hL
    have h2 : ∀ {a}, n - a ≤ M := (Nat.sub_le _ _).trans hM
    cases x with
    | keys T y =>
      simp only [go, host, h]
      exact ih _ h1 h2 (hl.2 _) (hn.2 _) h
    | «seal» y =>
      simp only [go, host]
      exact ih _ h1 h2 (hl.2 _) (hn.2 _) h
    | begin a b u =>
      simp only [go, host, begin, if_pos h]
      refine (mean_mono fun e => upTo_le (e, c) _ (σ := ⟨some (a, b, u), (w.game (a, 0, b)).init, σ.held⟩) rfl
        (fun _ => ⟨rfl, fun _ => ⟨nofun, nofun⟩⟩) rfl).trans ?_
      have := Game.trueValues (hw.keys (a, 0, b) (low_const 0)) (upTo c.1 σ.held (k ())) L M
        (calls_mono (upTo_calls _ (fun _ x => by cases x <;> rfl) (hl.2 _)) h1)
        (calls_mono (upTo_calls _ (fun _ x => by cases x <;> rfl) (hn.2 _)) h2)
      rw [Game.play, chance_mean] at this
      refine le_trans (mean_mono fun e' => go_mono (fun _ τ => ?_) _ _) ((ENNReal.le_ofReal_iff_toReal_le
        (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le fun _ => go_ind_le _ _ _)) (split_nonneg hw _ _)).2 this)
      unfold ind
      split_ifs with a b
      exacts [le_rfl, absurd (.inl a) b, zero_le, le_rfl]

theorem gate_close (hw : w.Ok N B η) (𝒜 : w.Adversary Lb Bool) (l n : ℕ)
    (hl : 𝒜.Calls (· matches .keys _ (.hashWeigh ..)) l) (hn : 𝒜.Calls (· matches .keys _ (.round ..)) n) :
    |play true 𝒜 (· = ·) - winGate 𝒜| ≤ Game.split N B η l n := by
  have u := fun d : w.Draws Lb => go_until (h := host true d) (h' := hostGate d)
    (Bad := fun σ => σ.named ≠ none ∧ Askew σ.keys) (fun x σ ⟨a, b⟩ => by
      obtain ⟨e0, e1, e2, e3⟩ := host_frozen d x a fun c => b.1 (by rw [c]; rfl)
      exact ⟨e0, by unfold Askew; rwa [e1, e2, e3]⟩) (gate_same d)
    (g := fun a _ => ind (a = d.2.1.2.1)) (fun _ _ => by unfold ind; split_ifs <;> simp) 𝒜 {}
  rw [play, winGate, chance_mean, chance_mean]
  refine abs_le_of (mean_le fun _ => go_ind_le _ _ _) (mean_le fun _ => go_ind_le _ _ _) (split_nonneg hw _ _)
    (c := mean _ fun d : w.Draws Lb => go (host true d) (fun _ σ => ind (σ.named ≠ none ∧ Askew σ.keys)) 𝒜 {}) ?_
    ((mean_mono fun d => (u d).2).trans mean_add.le) ((mean_mono fun d => (u d).1).trans mean_add.le)
  rw [mean_equiv (Equiv.prodComm (Sealed Lb C × (Fin 205 → Zp)) w.keys.Draws), mean_prod]
  exact mean_le fun c => askew_le hw c 𝒜 le_rfl le_rfl hl hn rfl
end Seed.KeysSim.Frame
