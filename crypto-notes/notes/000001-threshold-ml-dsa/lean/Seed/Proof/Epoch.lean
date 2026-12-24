import Seed.Proof.EpochPlant
import Seed.Proof.EpochPhase
import Seed.Proof.EpochRoot
import Seed.Proof.EpochDrift
import Seed.Proof.Timelock
import Seed.Proof.Keys.All
/-! # An epoch from end to end -/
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

theorem val_le_one {Q St α : Type} {R' : Q → Type} (h : (x : Q) → St → R' x × St) (E : α → Prop) (q : Prog Q R' α) (s) :
    val h (fun a => ind (E a)) q s ≤ 1 := law_val h E q s ▸ PMF.coe_le_one _ _
theorem avg_le_one {T : Type} [Fintype T] [Nonempty T] {g : T → ℝ≥0∞} (h : ∀ t, g t ≤ 1) : avg T g ≤ 1 :=
  (ENNReal.div_le_div_right (sum_le_sum fun t _ => h t) _).trans_eq (avg_const 1)
/-- The chance of a right guess under the planted key y. -/
def planted (𝒜 : w.Adversary Y Lb) (y : Fin 2 → Keys.Vec) : ℝ≥0∞ :=
  avg (w.seed.Draws Y) fun z => avg w.keys.Draws fun e => avg (Sealed Lb C) fun s => avg (Fin 44 → Zp) fun ω =>
    avg (Fin 205 → Zp) fun o => val (hostK z e y ω o s) (fun b => ind (b = s.2.1)) 𝒜 {}
theorem redraw_avg (g : w.keys.Draws → ℝ≥0∞) : avg _ g = avg _ fun e => avg (KeyV R → Bool) fun fl =>
    avg (KeyV R → Zp) fun fr => g (Game.redraw e fl fr) := by
  rw [← avg_put (fun e : w.keys.Draws => (e.flip, e.fresh)) (fun e c => Game.redraw e c.1 c.2) (fun _ _ => rfl)
    fun _ _ => rfl]
  simp only [avg_prod]
theorem winGate_eq (hw : w.Ok N B B' ε η η') (𝒜 : w.Adversary Y Lb) :
    winGate 𝒜 = (avg (Fin 8192 → Bool) fun b => planted 𝒜 (cbd b)).toReal := by
  rw [winGate, chance_val (E := fun b (d : w.Draws Y Lb) => b = d.2.2.2.1), avg_prod]
  refine congrArg ENNReal.toReal ?_
  rw [← avg_put (fun z : w.seed.Draws Y => z.freshTail) refresh (fun _ _ => rfl) fun _ _ => rfl]
  simp only [planted]
  rw [avg_comm (T := Fin 8192 → Bool)]
  refine avg_congr fun z => ?_
  simp only [avg_prod (T := w.keys.Draws)]
  rw [avg_comm (T := w.FreshTails), avg_comm (T := Fin 8192 → Bool), redraw_avg, redraw_avg fun e => avg (Fin 8192 →
      Bool) _]
  refine avg_congr fun e => ?_
  have := fun s : Sealed Lb C => gate_avg (z := z) (e := e) (s := s) hw (fun b => ind (b = s.2.1)) 𝒜
  simp only [avg_prod] at this
  simp only [avg_comm (T := w.FreshTails) (T' := Sealed Lb C), avg_comm (T := Fin 8192 → Bool) (T' := Sealed Lb C),
    avg_comm (T := KeyV R → Zp) (T' := Sealed Lb C), avg_comm (T := KeyV R → Bool) (T' := Sealed Lb C)]
  exact avg_congr this
theorem avg_redraw {T X Z : Type} [Fintype T] [Fintype Z] [Nonempty Z] (φ : T → Option X) (ψ : Z → X) (e : T × Z → T ×
    Z)
    (he : e.Involutive) (h : ∀ y, φ (e y).1 = (φ y.1).map fun _ => ψ y.2) (c : ℝ≥0∞) (g : X → ℝ≥0∞) :
    (avg T fun a => (φ a).elim c g) = avg T fun a => if (φ a).isSome then avg Z fun b => g (ψ b) else c := by
  rw [avg_invol e he]
  refine avg_congr fun a => ?_
  simp only [h]
  cases φ a with
  | none => exact avg_const _
  | some y => rfl
theorem win_toKey (𝒜 : w.Adversary Y Lb) : Timelock.win w.kem (toKey 𝒜) = (avg (Fin 8224 → Zp) fun a =>
    if (secret a).isSome then avg (Fin 8192 → Bool) fun b => planted 𝒜 (cbd b) else 1 / 2).toReal := by
  refine (chance_val (sealHost w.kem) none (toKey 𝒜) fun b d => b = d.2.2.2.1).trans ?_
  refine congrArg ENNReal.toReal ?_
  rw [avg_prod]
  have : ∀ a : Fin 8224 → Zp, (avg ((Fin 44 → Zp) × Sealed Lb C) fun d => val (sealHost w.kem (a, d))
      (fun b => ind (b = d.2.2.1)) (toKey 𝒜) none) = (secret a).elim (1 / 2) (planted 𝒜) := fun a => by
    simp only [toKey_val]
    cases secret a with
    | none =>
      refine (avg_congr fun d => ?_).trans (avg_const _)
      simp only [Option.elim, avg_prod, avg_const]
      cases d.2.2.1 <;> simp [avg, ind]
    | some y =>
      simp only [Option.elim, avg_prod (T := Fin 44 → Zp), avg_prod (T := w.seed.Draws Y), avg_prod (T := w.keys.Draws),
        avg_prod (T := Fin 205 → Zp), avg_const, planted, avg_comm (T := Fin 44 → Zp) (T' := Sealed Lb C),
        avg_comm (T := Fin 44 → Zp) (T' := w.seed.Draws Y), avg_comm (T := Fin 44 → Zp) (T' := w.keys.Draws),
        avg_comm (T := Sealed Lb C) (T' := w.seed.Draws Y), avg_comm (T := Sealed Lb C) (T' := w.keys.Draws)]
  exact (avg_congr this).trans (avg_redraw secret cbd resign resign_resign secret_resign _ _)
theorem mix_close {T X : Type} [Fintype T] [Nonempty T] (φ : T → Option X) {δ : ℝ} (hδ : δ < 1)
    (k : share (fun a => φ a = none) ≤ δ) {c : ℝ≥0∞} (hX : c ≠ ⊤) :
    |c.toReal - 1 / 2| ≤ |(avg T fun a => if (φ a).isSome then c else 1 / 2).toReal - 1 / 2| / (1 - δ) := by
  rw [avg_fibre (fun a => (φ a).isSome) fun b : Bool => if b then c else 1 / 2, Fintype.sum_bool]
  have e1 : share (fun a => (φ a).isSome = false) = share fun a => φ a = none := by simp
  have e2 : share (fun a => (φ a).isSome = true) = 1 - share fun a => φ a = none := by
    simp only [share, Option.isSome_iff_ne_none]
    rw [eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, add_comm, card_filter_add_card_filter_not, card_univ,
      div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  have q0 : 0 ≤ share fun a => φ a = none := by unfold share; positivity
  rw [e1, e2]
  generalize (share fun a => φ a = none) = q at k q0
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hX ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal q0, le_div_iff₀ (by linarith),
    show c.toReal * (1 - q) + (1 / 2 : ℝ≥0∞).toReal * q - 1 / 2 = (c.toReal - 1 / 2) * (1 - q) by simp; ring, abs_mul,
    abs_of_nonneg (show 0 ≤ 1 - q by linarith)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
theorem key_close (hw : w.Ok N B B' ε η η') (𝒜 : w.Adversary Y Lb) :
    |winGate 𝒜 - 1 / 2| ≤ |Timelock.win w.kem (toKey 𝒜) - 1 / 2| / (1 - 0.9 / 2 ^ 83) := by
  rw [winGate_eq hw, win_toKey]
  exact mix_close secret (by norm_num) keyLikely (ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one fun _ =>
    avg_le_one fun _ => avg_le_one fun _ => avg_le_one fun _ => avg_le_one fun _ => avg_le_one fun _ =>
      val_le_one _ _ _ _))
theorem toKey_calls {o : Timelock.Call Lb C → Bool} (h0 : o .start = false) {𝒜 : w.Adversary Y Lb} {n : ℕ}
    (h : 𝒜.Calls (w.on (fun _ => false) (fun _ => false) o) n) : (toKey 𝒜).Calls o n := by
  refine Prog.Calls.sample_bind fun e => Prog.Calls.bind_le (a := 0) (b := n) (.call_zero h0 0) (fun y => ?_) (by simp)
  split
  · trivial
  · refine .map (one_mul n ▸ Prog.Calls.serve (k := 1) (fun x s => ?_) h _)
    rw [one_mul]
    cases x with
    | «seal» x =>
      refine .map ?_
      cases x <;> dsimp only <;> (try split_ifs) <;> first | exact .call _ | trivial
    | _ => trivial

variable (w Y Lb) in
theorem claim : w.Claim Y Lb := fun N B B' ε η η' hw 𝒜 n l m l' n' h v hn hl hm hl' hn' hh hv => by
  have a := fun s E => abs_le.1 (phase_close hw 𝒜 s E l l' n' hl hl' hn')
  have b := fun s E => abs_le.1 (drift_close hw 𝒜 s E l hl)
  have c := fun s E => abs_le.1 (seed_close hw 𝒜 s E n l m hn hl hm)
  have d := abs_le.1 (gate_close hw 𝒜 l' n' hl' hn')
  have e := abs_le.1 ((key_close hw 𝒜).trans (div_le_div_of_nonneg_right
    (Timelock.hidden w.kem (toKey 𝒜) h v (toKey_calls rfl hh) (toKey_calls rfl hv)) (by norm_num)))
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, root_le hw 𝒜 true l l' n' hl hl' hn'⟩
  · linarith [(a true (· = ·)).1, (b true (· = ·)).1, (c true (· = ·)).1, d.1, e.1]
  · linarith [(a true (· = ·)).2, (b true (· = ·)).2, (c true (· = ·)).2, d.2, e.2]
  · linarith [(a true fun b _ => b).1, (b true fun b _ => b).1, (c true fun b _ => b).1, (a false fun b _ => b).2,
      (b false fun b _ => b).2, (c false fun b _ => b).2]
  · linarith [(a true fun b _ => b).2, (b true fun b _ => b).2, (c true fun b _ => b).2, (a false fun b _ => b).1,
      (b false fun b _ => b).1, (c false fun b _ => b).1]
end Seed.Epoch.Frame
