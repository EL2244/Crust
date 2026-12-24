import MoulinMajority.Strong.Proof.Plan
import MoulinMajority.Strong.Proof.Defer
import Moulin.IdealSigner.Proof.Released.Spread
/-! # The commitment is nearly uniform, its points are rare, and the two simulators at a commitment -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Spare
open Classical Function Shared.Games MoulinMajority.Reduction
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.Box (Caps Attempts Attempt Stage)
open Moulin.Proof.Chain (Cover rate centre width eCell swapped)
open Moulin.Proof.Chain.Dither (rd muOf pickAt pickOf one_le_swapped)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (gaussAt coin)
open scoped ENNReal
attribute [local irreducible] least Moulin.Proof.moved Moulin.Proof.first
abbrev W := Vec 6 Fq
/-- The response with the commitment, for a challenge that is known ahead or for none. -/
def spread (r : Row) (A : Mat) (T : W) (τ : Attempt) (c : Option Chal) : PMF (Pair × W) :=
  (gaussAt (width r.d1) (width r.d2) (centre r τ)).bind fun Z =>
    (c.elim (unif W) fun c => .pure (Common.image A Z - scale c T)).map (Z, ·)
theorem one_le : 1 ≤ ENNReal.ofReal swapped := ENNReal.one_le_ofReal.2 one_le_swapped
variable {k : Moulin.Proof.Class} {A : Mat} (G : Chain.Good k A) (T : W) (τ : Attempt) (c : Option Chal) (ψ : W → ℝ≥0∞)
include G in
theorem spread_le : mean (spread k.row A T τ c) (fun z => ψ z.2) ≤ .ofReal swapped * mean (unif W) ψ := by
  cases c with
  | none => simp only [spread, Option.elim, mean_bind, mean_map, mean_const]; exact le_mul_of_one_le_left' one_le
  | some c =>
    simp only [spread, Option.elim, mean_bind, mean_map, mean_pure]
    rw [← mean_unif_equiv (Equiv.subRight (scale c T)) ψ]
    exact Moulin.IdealSigner.Released.image_mass G _ fun w => ψ (w - scale c T)
include G in
theorem le_spread : mean (unif W) ψ ≤ .ofReal swapped * mean (spread k.row A T τ c) fun z => ψ z.2 := by
  cases c with
  | none => simp only [spread, Option.elim, mean_bind, mean_map, mean_const]; exact le_mul_of_one_le_left' one_le
  | some c =>
    simp only [spread, Option.elim, mean_bind, mean_map, mean_pure]
    simpa only [mean_const] using Chain.Dither.swap_le (i := 0) (μ := centre k.row τ) G (scale c T) fun w _ => ψ w
theorem point_rare (r A mu Wq y) : mean (unif W) (fun w => ind (∃ j, points r A mu (enc' 14 (w + Wq)) j = y)) ≤ .ofReal eCell := by
  rw [mean_ind]; exact Reduction.Cell.cells r A mu Wq y
theorem points_rare (r A mu Wq) (T : Cover) (n : ℕ) (few : {x | T x ≠ none}.encard ≤ n) :
    mean (unif W) (fun w => ind (∃ j, T (points r A mu (enc' 14 (w + Wq)) j) ≠ none)) ≤ n * .ofReal eCell := by
  have fin := Set.finite_of_encard_le_coe few
  refine (mean_ind_mono _ (E' := fun w => ∃ y ∈ fin.toFinset, ∃ j, points r A mu (enc' 14 (w + Wq)) j = y)
    fun w _ ⟨j, h⟩ => ⟨_, fin.mem_toFinset.2 h, j, rfl⟩).trans ((mean_ind_exists_le ..).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun y _ => point_rare r A mu Wq y).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_left ?_ _
  rw [fin.encard_eq_coe_toFinset_card] at few; exact_mod_cast few
theorem put_at {T : Cover} {x : Fin 16 → Bytes} (inj : Injective x) (o j) : T.put x o (x j) = some (o j) :=
  Chain.Dither.writes_at o inj _ (List.mem_finRange j) T
theorem put_off {T : Cover} {x : Fin 16 → Bytes} {y} (h : ∀ j, x j ≠ y) (o) : T.put x o y = T y :=
  Chain.Dither.writes_off o _ (fun j _ => h j) T
theorem get_put (t : Attempts) (no no' : ℕ) (i i' : Fin 4) (τ : Attempt) : (t.put no i τ).get no' i' =
    (t.get no' i').map fun x => if (no', i') = (no, i) then τ else x := by
  obtain ⟨bl, mus⟩ := t
  simp only [Attempts.get, Attempts.put]
  induction bl with
  | nil => simp
  | cons x bl ih =>
    obtain ⟨n, f⟩ := x
    by_cases h : n = no
    · subst h
      by_cases h' : no' = n
      · subst h'; by_cases e : i' = i <;> simp [e]
      · simpa [List.lookup_cons, h', beq_false_of_ne h'] using ih
    · by_cases h' : no' = n
      · subst h'; simp [h]
      · simpa [List.lookup_cons, h, beq_false_of_ne h', beq_false_of_ne (Ne.symm h)] using ih

/-! ## The search for a passing value -/
variable (g : Bytes → Out)
def Passes' (o : Out) : Prop := Filter (sampleInBall (g (take 48 o)))
/-- A uniform value among those that pass. -/
def passing : PMF Out := given (unif Out) (Passes' g)
def miss : ℝ≥0∞ := fixed g ((fun o => decide (o = none)) <$> seek (fun _ => none) 4096) true
theorem fixed_read' (set : Cover) (y) : fixed g (Chain.read set y) = .pure (rd g set y) := Chain.Dither.fixed_read g set y
theorem mean_seek (set : Cover) (n : ℕ) (F) : mean (fixed g (seek set (n + 1))) F = mean (unif Out) fun o =>
    if Passes' (rd g set) o then F (some (o, sampleInBall (rd g set (take 48 o)))) else mean (fixed g (seek set n)) F := by
  simp only [seek, fixed_bind, Shared.Gauss.Core.Anew.fixed_sample, fixed_map, fixed_read', PMF.pure_map, PMF.pure_bind, mean_bind]
  refine congrArg _ (funext fun o => ?_)
  unfold Passes'
  split_ifs
  exacts [mean_pure .., rfl]
theorem seek_congr {g g' : Bytes → Out} {set set' : Cover} (h : ∀ o : Out, rd g set (take 48 o) = rd g' set' (take 48 o)) (n : ℕ) (F) :
    mean (fixed g (seek set n)) F = mean (fixed g' (seek set' n)) F := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mean_seek, Passes', h, ih]; congr!
theorem passing_le (F : Option (Out × Chal) → ℝ≥0∞) (one : ∀ o, F o ≤ 1) (n : ℕ) :
    mean (passing g) (fun o => F (some (o, sampleInBall (g (take 48 o))))) ≤
      mean (fixed g (seek (fun _ => none) n)) F + mean (fixed g (seek (fun _ => none) n)) fun o => ind (o = none) := by
  induction n with
  | zero => exact le_add_left ((mean_le_one _ fun _ => one _).trans ((mean_pure none fun o => ind (o = none)).trans (ind_pos rfl)).ge)
  | succ n ih =>
    rw [passing, given_split, mean_seek, mean_seek, ← mean_add]
    refine mean_mono _ fun o _ => ?_
    change (if Passes' g o then _ else _) ≤ (if Passes' g o then _ else _) + if Passes' g o then _ else _
    split_ifs
    exacts [le_self_add, ih]
theorem miss_eq : miss g = mean (fixed g (seek (fun _ => none) 4096)) fun o => ind (o = none) := by
  rw [miss, fixed_map, ← mean_ind_eq, mean_map]
  exact congrArg _ (funext fun o => ind_congr decide_eq_true_iff)

/-! ## Commitments -/
variable (C : Caps)
/-- The attempt, if the commitment is allowed. -/
def opening (t : Attempts) (no : ℕ) (i : Fin 4) : Option Attempt := match t.get no i with
  | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then some τ else none
  | _ => none
theorem opening_some {C t no i τ} (h : opening C t no i = some τ) : t.get no i = some τ ∧ τ.stage = .made ∧ t.mus.length < C.opens := by
  unfold opening at h
  split at h
  · split_ifs at h with c
    cases h; exact ⟨‹_›, rfl, c⟩
  · cases h
theorem opening_of {C : Caps} {t : Attempts} {no i τ} (b : t.get no i = some τ) (c : τ.stage = .made)
    (d : t.mus.length < C.opens) : opening C t no i = some τ := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := τ
  cases c
  simp only [opening, b, if_pos d]
def opened (t : Attempts) (no : ℕ) (i : Fin 4) (τ : Attempt) (mu : Bytes) : Attempts := { t.put no i τ with mus := mu :: t.mus }
def balls (H : Bytes → Out) (o : Fin 16 → Out) (j : Fin 16) : Chal := sampleInBall (H (take 48 (o j)))
theorem old_commit (r pk T no i m Wq t set F) : mean (fixed g (simulate C r pk T (.commit no i m Wq) (t, set))) F =
    (opening C t no i).elim (F none) fun τ => let mu := muOf g pk m set
      mean (unif (Fin 16 → Out)) fun o => mean (spread r pk.A T τ ((first (balls (rd g set) o)).map (balls (rd g set) o))) fun z =>
        F (some (z.2, opened t no i { τ with y := z.1, stage := .opened mu z.2 (pickAt g r pk.A set (enc' 14 (z.2 + Wq)) o) } mu,
          set.put (points r pk.A mu (enc' 14 (z.2 + Wq))) o)) := by
  simp only [simulate, opening]
  rcases t.get no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> try exact mean_pure ..
  dsimp only; split_ifs
  swap; · exact mean_pure ..
  simp only [fixed_bind, Shared.Gauss.Core.Anew.fixed_sample, fixed_pure, Chain.Dither.fixed_digest, Chain.Dither.fixed_balls,
    Chain.Dither.fixed_elim, mean_map, mean_bind, mean_pure, Option.elim_some, spread]
  refine congrArg _ (funext fun o => congrArg _ (funext fun Z => ?_))
  simp only [pickAt]
  unfold balls
  cases first fun j => sampleInBall (rd g set (take 48 (o j))) <;> simp only [Option.elim, Option.map, mean_pure, opened]
/-- What the second simulator draws before the commitment: μ, v, b and a passing value. -/
abbrev Ahead := Bytes × Moulin.Fp × Bool × Option (Out × Chal)
def ahead (r : Row) (pk : PK) (m : Bytes) (set : Cover) : P Ahead := do
  let mu ← digest (Chain.read set) pk m; let v ← sample (unif Moulin.Fp); let b ← sample (coin (rate r v))
  let o ← if b then seek set 4096 else pure none
  pure (mu, v, b, o)
def settle (A : Mat) (mu : Bytes) (wt : Digits) (set : Cover) (Z : Pair) : Option (Out × Chal) → Option Pick → Option Pick × Cover × Pair
  | some o, some p => (some ⟨p.k, take 48 o.1, o.2⟩, update set (point A mu wt p.k) (some o.1), Z)
  | _, p => (p, set, 0)
def closed (A : Mat) (t : Attempts) (no : ℕ) (i : Fin 4) (τ : Attempt) (Wq : W) (set : Cover) (h : Ahead) (z : Pair × W) (p : Option Pick) :
    W × Attempts × Cover := let y := settle A h.1 (enc' 14 (z.2 + Wq)) set z.1 h.2.2.2 p
  (z.2, opened t no i { τ with gn := h.2.2.1.toNat, gr := h.2.1, y := y.2.2, stage := .opened h.1 z.2 y.1 } h.1, y.2.1)
theorem new_commit (r pk T no i m Wq t set F) : mean (fixed g (sparse C r pk T (.commit no i m Wq) (t, set))) F =
    (opening C t no i).elim (F none) fun τ => mean (fixed g (ahead r pk m set)) fun h =>
      mean (spread r pk.A T τ (h.2.2.2.map (·.2))) fun z =>
        F (some (closed pk.A t no i τ Wq set h z (pickOf g r pk.A set h.1 (enc' 14 (z.2 + Wq))))) := by
  simp only [sparse, opening]
  rcases t.get no i with _ | ⟨x, gn, gr, a, e, y, _ | _ | _ | _⟩ <;> try exact mean_pure ..
  dsimp only; split_ifs
  swap; · exact mean_pure ..
  simp only [ahead, fixed_bind, Shared.Gauss.Core.Anew.fixed_sample, Chain.Dither.fixed_digest, mean_map, mean_bind, mean_pure, Option.elim_some, spread]
  refine congrArg _ (funext fun v => congrArg _ (funext fun b => ?_))
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, fixed_bind, Shared.Gauss.Core.Anew.fixed_sample, fixed_pure,
    Chain.Dither.fixed_steer, Chain.Dither.fixed_elim, mean_bind, mean_pure]
  · rfl
  · refine congrArg _ (funext fun o => congrArg _ (funext fun Z => ?_))
    cases o
    · rfl
    · simp only [Option.elim, Option.map, mean_pure]
      generalize hp : pickOf .. = p
      simp only [closed]
      cases p <;> rfl
theorem mean_ahead (r pk m set F) : mean (fixed g (ahead r pk m set)) F = mean (unif Moulin.Fp) fun v => mean (coin (rate r v)) fun b =>
    if b then mean (fixed g (seek set 4096)) fun o => F (muOf g pk m set, v, b, o) else F (muOf g pk m set, v, b, none) := by
  simp only [ahead, fixed_bind, Shared.Gauss.Core.Anew.fixed_sample, Chain.Dither.fixed_digest, mean_bind, mean_pure]
  refine congrArg _ (funext fun v => congrArg _ (funext fun b => ?_))
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, fixed_bind, fixed_pure, mean_bind, mean_pure]
end MoulinMajority.Strong.Spare
