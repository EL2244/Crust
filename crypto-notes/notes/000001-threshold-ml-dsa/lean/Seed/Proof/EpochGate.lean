import Seed.Proof.EpochLoose
/-! # False squares at the simulator's move -/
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

open Game (Askew)
theorem secret_zero : secret 0 = none := dif_neg (by simp)
theorem gate_same (d : w.Draws Y Lb) (x : w.Call Lb) (σ : w.State Lb) (h : ¬ Askew σ.keys) :
    hostGate d x σ = hostNow false true d x σ := by
  have key : ¬ Served σ → secret ((values σ).getD 0).1 = none := fun a => by
    by_contra b
    refine h ⟨fun c => b ?_, fun c => a ⟨c, Option.isSome_iff_ne_none.2 b⟩⟩
    rw [show values σ = none by unfold values; rw [c]; cases σ.named <;> rfl]
    exact secret_zero
  cases x with
  | «seal» y =>
    cases y
    case start => rfl
    case tag => rfl
    case mask => rfl
    case reject => rfl
    all_goals
      simp only [hostGate, hostNow]
      split_ifs with a
      · rfl
      · simp [host, Timelock.answer, key a]
  | _ => rfl
theorem gate_pre (d : w.Draws Y Lb) (x : w.Call Lb) (σ : w.State Lb) (h : σ.named = none) :
    hostGate d x σ = hostNow false true d x σ := by
  have key : secret ((values σ).getD 0).1 = none := by
    rw [show values σ = none by unfold values; rw [h]; rfl]
    exact secret_zero
  cases x with
  | «seal» y =>
    cases y
    case start => rfl
    case tag => rfl
    case mask => rfl
    case reject => rfl
    all_goals
      simp only [hostGate, hostNow]
      split_ifs with a
      · rfl
      · simp [host, Timelock.answer, key]
  | _ => rfl
theorem now_frozen (d : w.Draws Y Lb) (x : w.Call Lb) {σ : w.State Lb} (hn : σ.named ≠ none) (h : σ.keys.secret ≠
    none) :
    (hostNow false true d x σ).2.named ≠ none ∧ (hostNow false true d x σ).2.keys.secret = σ.keys.secret ∧
      (hostNow false true d x σ).2.keys.shift.m = σ.keys.shift.m ∧
      (hostNow false true d x σ).2.keys.shift.own = σ.keys.shift.own := by
  cases x with
  | keys y =>
    simp only [hostNow]
    split
    · split_ifs
      · exact ⟨hn, Game.frozen_step (w := w.game _) false h y⟩
      · exact ⟨hn, rfl, rfl, rfl⟩
    · exact ⟨hn, rfl, rfl, rfl⟩
  | seed y => simp only [hostNow, onSeed]; split_ifs <;> exact ⟨hn, rfl, rfl, rfl⟩
  | start r u =>
    simp only [hostNow, host, start]
    rw [if_neg fun a => hn a.1]
    exact ⟨hn, rfl, rfl, rfl⟩
  | «seal» y => cases y <;> simp only [hostNow, host, and_self, and_true] <;> exact hn
/-- Once the secret is set, the event is settled. -/
theorem go_frozen (d : w.Draws Y Lb) (𝒜 : w.Adversary Y Lb) {σ : w.State Lb} (hn : σ.named ≠ none)
    (h : σ.keys.secret ≠ none) (a : ¬ Askew σ.keys) :
    go (hostNow false true d) (fun _ σ => ind (σ.named ≠ none ∧ Askew σ.keys)) 𝒜 σ = 0 :=
  go_zero (I := fun σ => σ.named ≠ none ∧ σ.keys.secret ≠ none ∧ ¬ Askew σ.keys) (fun x σ ⟨a, b, c⟩ => by
    obtain ⟨e0, e1, e2, e3⟩ := now_frozen d x a b
    exact ⟨e0, e1 ▸ b, by unfold Askew; rwa [e1, e2, e3]⟩) (fun _ _ a => if_neg fun b => a.2.2 b.2) 𝒜 σ ⟨hn, h, a⟩

/-- The adversary of the phase's game that plays the epoch until digits are posted. -/
def upTo (d : w.Draws Y Lb) (r : w.seed.τ.Run) (θ : Left R) : w.Adversary Y Lb → w.State Lb →
    Prog w.keys.Call Core.Call.Reply Unit
  | .ret _, _ => .ret ()
  | .draw q k, σ => .draw q fun b => upTo d r θ (k b) σ
  | .ask (.keys x) k, σ => if Taken r σ θ x then .ask x fun a => if Game.showsDigits x a then .ret () else
      upTo d r θ (k (some a)) { σ with keys := { wiped := wipe x σ.keys.wiped } } else upTo d r θ (k none) σ
  | .ask x k, σ => upTo d r θ (k (host true false d x σ).1) (host true false d x σ).2
theorem upTo_calls {d : w.Draws Y Lb} {r} {θ : Left R} (o : w.keys.Call → Bool) {𝒜 : w.Adversary Y Lb} {n}
    (h : 𝒜.Calls (w.on (fun _ => false) o fun _ => false) n) (σ) : (upTo d r θ 𝒜 σ).Calls o n := by
  induction 𝒜 generalizing σ n with
  | ret => trivial
  | draw q k ih => exact fun b => ih b (h b) σ
  | ask x k ih =>
    cases x with
    | keys y =>
      simp only [upTo]
      split_ifs
      · refine ⟨h.1, fun a => ?_⟩
        dsimp only
        split_ifs
        · trivial
        · exact ih _ (h.2 _) _
      · exact calls_mono (ih _ (h.2 _) _) (Nat.sub_le _ _)
    | _ => exact calls_mono (ih _ (h.2 _) _) (Nat.sub_le _ _)

theorem upTo_le (z : w.seed.Draws Y) (e e₀ : w.keys.Draws) (c : Sender Lb C) {r u} {θ : Left R} (𝒜 : w.Adversary Y Lb)
    {σ σ' : w.State Lb} {τ} (h : Mirror r u θ σ σ' τ) (hs : τ.secret = none) :
    go (hostNow false true (z, e, c)) (fun _ σ => ind (σ.named ≠ none ∧ Askew σ.keys)) 𝒜 σ ≤
      go (keyHost (θ.1, 0, θ.2.2) true e) (fun _ τ => ind (Game.FalseSquares (w := w.game (θ.1, 0, θ.2.2)) τ))
        (upTo (z, e₀, c) r θ 𝒜 σ') τ := by
  induction 𝒜 generalizing σ σ' τ with
  | ret a => exact (if_neg fun b => b.2.1 (by rw [h.keys, hs]; rfl)).trans_le zero_le
  | draw q k ih => exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b h hs) _
  | ask x k ih =>
    obtain ⟨rfl, hn, hr, hw, hs', he⟩ := h
    by_cases hx : ∀ y, x ≠ .keys y
    · obtain ⟨a, b, c'⟩ := host_other (real := false) (real' := true) (seeds := false) (z := z) (e := e) (e' := e₀)
        (c := c) hx (σ := σ) (by simp [hn]) hs' hw
      rw [← hr] at a
      rw [show upTo (z, e₀, c) r θ (.ask x k) σ' = upTo (z, e₀, c) r θ (k (host true false (z, e₀, c) x σ').1)
          (host true false (z, e₀, c) x σ').2 by cases x <;> first | rfl | exact absurd rfl (hx _), a, go,
        show hostNow false true (z, e, c) x σ = host false false (z, e, c) x σ by
          cases x
          case keys => exact absurd rfl (hx _)
          all_goals rfl]
      exact ih _ ⟨b, c'.trans hn, rfl, hw, hs', he⟩ hs
    push Not at hx
    obtain ⟨y, rfl⟩ := hx
    have t := taken_congr (r := r) (θ := θ) (σ := σ) (σ' := σ') (by rw [hr]) hw hs' y
    simp only [go, upTo, hostNow, hn]
    by_cases c' : Taken r σ θ y
    swap
    · rw [if_neg c', if_neg fun a => c' (t.1 a)]
      exact ih _ ⟨rfl, hn, hr, hw, hs', he⟩ hs
    rw [if_pos c', if_pos (t.2 c'), go]
    obtain ⟨g1, g2⟩ := Game.gone_step (w := w.game (θ.1, 0, θ.2.2)) (z := e) true he y
    split_ifs with d
    · by_cases a : Askew (Game.step (w := w.game (now true z σ.seed r u θ)) e σ.keys false y)
      · exact (go_ind_le _ _ _).trans (if_pos (Game.askew_false (t := 0) he hs y a)).ge
      · by_cases n : (Game.step (w := w.game (now true z σ.seed r u θ)) e σ.keys false y).secret = none
        · exfalso
          have := Game.early_back (t := 0) he hs y n
          exact g2.2 (.inr d) this
        · exact (go_frozen _ _ (by simp) n a).trans_le zero_le
    · have n : (Game.step (w := w.game (θ.1, 0, θ.2.2)) e σ.keys true y).secret = none :=
        not_not.1 fun a => (g2.1 a).elim (fun b => b hs) d
      have same := Game.early_same (t' := (now true z σ.seed r u θ).2.1) he hs y n
      rw [show Game.reply (w := w.game (now true z σ.seed r u θ)) e σ.keys false y = _ from same.1,
        show Game.step (w := w.game (now true z σ.seed r u θ)) e σ.keys false y = _ from same.2]
      refine ih _ ⟨rfl, rfl, by rw [hr, hn], ?_, n.symm, g1⟩ n
      change wipe y σ'.keys.wiped = (Game.step (w := w.game (θ.1, 0, θ.2.2)) e σ.keys true y).wiped
      rw [hw, Game.wiped_step (w := w.game (θ.1, 0, θ.2.2))]
      cases y <;> first | rfl | (simp only [wipe]; congr; exact Subsingleton.elim _ _)

theorem askew_le (hw : w.Ok N B B' ε η η') (z : w.seed.Draws Y) (c : Sender Lb C) {L M : ℕ} (𝒜 : w.Adversary Y Lb)
    {l' n' : ℕ} (hL : l' ≤ L) (hM : n' ≤ M)
    (hl' : 𝒜.Calls (w.on (fun _ => false) (· matches .hashWeigh ..) fun _ => false) l')
    (hn' : 𝒜.Calls (w.on (fun _ => false) (· matches .round ..) fun _ => false) n') {σ : w.State Lb}
    (hn : σ.named = none) : mean _ (fun e => go (hostNow false true (z, e, c))
      (fun _ σ => ind (σ.named ≠ none ∧ Askew σ.keys)) 𝒜 σ) ≤ ENNReal.ofReal (Game.split N B' η' L M) := by
  obtain ⟨e₀⟩ : Nonempty w.keys.Draws := inferInstance
  induction 𝒜 generalizing σ l' n' with
  | ret a => exact mean_le fun _ => (if_neg fun b => b.1 hn).trans_le zero_le
  | draw q k ih =>
    simp only [go, mean_draw]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b hL hM (hl' b) (hn' b) hn) _).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    have pre : ∀ e, hostNow false true (z, e, c) x σ = host true false (z, e₀, c) x σ := fun e => by
      rw [← host_pre (real := false) (e := e) x hn]
      cases x
      case keys => simp only [hostNow, host, hn]
      all_goals rfl
    simp only [go, pre]
    have hl : ∀ {a}, l' - a ≤ L := (Nat.sub_le _ _).trans hL
    have hm : ∀ {a}, n' - a ≤ M := (Nat.sub_le _ _).trans hM
    cases e : (host true false (z, e₀, c) x σ).2.named with
    | none => exact ih _ hl hm (hl'.2 _) (hn'.2 _) e
    | some n =>
      obtain ⟨-, -, a, -⟩ := host_named hn e
      refine (mean_mono fun e' => upTo_le z e' e₀ c _ (σ' := (host true false (z, e₀, c) x σ).2) ⟨a, e, rfl, by rw [a],
        by rw [a], fun _ => ⟨rfl, fun _ => ⟨nofun, nofun⟩⟩⟩ rfl).trans ?_
      have := Game.trueValues (hw.keys (n.2.2.1, 0, n.2.2.2.2) (low_const 0))
        (upTo (z, e₀, c) n.1 n.2.2 (k (host true false (z, e₀, c) x σ).1) (host true false (z, e₀, c) x σ).2) L M
        (calls_congr (calls_mono (upTo_calls _ (hl'.2 _) _) hl) fun x => by cases x <;> rfl)
        (calls_congr (calls_mono (upTo_calls _ (hn'.2 _) _) hm) fun x => by cases x <;> rfl)
      rw [Game.play, chance_mean] at this
      refine le_trans (mean_mono fun e' => go_mono (fun _ τ => ?_) _ _) ((ENNReal.le_ofReal_iff_toReal_le
        (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le fun _ => go_ind_le _ _ _)) (split_nonneg hw _ _)).2 this)
      unfold ind
      split_ifs with a b
      exacts [le_rfl, absurd (.inl a) b, zero_le, le_rfl]

theorem gate_close (hw : w.Ok N B B' ε η η') (𝒜 : w.Adversary Y Lb) (l' n' : ℕ)
    (hl' : 𝒜.Calls (w.on (fun _ => false) (· matches .hashWeigh ..) fun _ => false) l')
    (hn' : 𝒜.Calls (w.on (fun _ => false) (· matches .round ..) fun _ => false) n') :
    |playNow false true 𝒜 (· = ·) - winGate 𝒜| ≤ Game.split N B' η' l' n' := by
  have u := fun d : w.Draws Y Lb => go_until (h := hostNow false true d) (h' := hostGate d)
    (Bad := fun σ => σ.named ≠ none ∧ Askew σ.keys) (fun x σ ⟨a, b⟩ => by
      obtain ⟨e0, e1, e2, e3⟩ := now_frozen d x a fun c => b.1 (by rw [c]; rfl)
      exact ⟨e0, by unfold Askew; rwa [e1, e2, e3]⟩)
    (fun x σ a => by
      by_cases b : σ.named = none
      · exact gate_pre d x σ b
      · exact gate_same d x σ fun c => a ⟨b, c⟩)
    (g := fun a _ => ind (a = d.2.2.2.1)) (fun _ _ => by unfold ind; split_ifs <;> simp) 𝒜 {}
  rw [playNow, winGate, chance_mean, chance_mean]
  refine abs_le_of (mean_le fun _ => go_ind_le _ _ _) (mean_le fun _ => go_ind_le _ _ _) (split_nonneg hw _ _)
    (c := mean _ fun d : w.Draws Y Lb => go (hostNow false true d)
      (fun _ σ => ind (σ.named ≠ none ∧ Askew σ.keys)) 𝒜 {}) ?_
    ((mean_mono fun d => (u d).2).trans mean_add.le) ((mean_mono fun d => (u d).1).trans mean_add.le)
  rw [mean_three (Z := Sender Lb C)]
  exact mean_le fun c => mean_le fun z => askew_le hw z c 𝒜 le_rfl le_rfl hl' hn' rfl
end Seed.Epoch.Frame
