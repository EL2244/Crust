import Ml87.Glaze.Game.Statement.Honest
import Ml87.Glaze.Game.Proof.Premises.Rows
import Ml87.Glaze.Common.Tools.Law
-- A copy of `Glaze.Game.Proof.Honest.Choices` at the constants of ML-DSA-87.
/-! # Glaze, the honest run: a table of answers, a challenge and a coin under which an attempt passes -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest Real

/-! ## Fixed tables and random oracles -/
section AllTables
variable {Z α β : Type} {V : Z → Type}
/-- A result that can come under a fixed table can come under random oracles whose table agrees with it. -/
theorem pos_of_agrees {ν : (z : Z) → PMF (V z)} {g : (z : Z) → V z} (hg : ∀ z, g z ∈ (ν z).support) (p : Prog Z V α) {a : α}
    (T : (z : Z) → Option (V z)) (hT : ∀ z v, T z = some v → v = g z) (h : a ∈ (fixed g p).support) : a ∈ (lazy ν p T).support := by
  induction p generalizing T with
  | ret b => exact h
  | draw p k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b T hT h⟩
  | ask z k ih =>
    rw [lazy]
    split
    · next v e => obtain rfl := hT z v e; exact ih _ T hT h
    · refine (PMF.mem_support_bind_iff _ _ _).2 ⟨g z, hg z, ih _ _ (fun y v e => ?_) h⟩
      by_cases c : y = z
      · subst c; rw [update_self] at e; exact (Option.some.inj e).symm
      · rw [update_of_ne c] at e; exact hT y v e
theorem pos_of_fixed {ν : (z : Z) → PMF (V z)} {g : (z : Z) → V z} (hg : ∀ z, g z ∈ (ν z).support) (p : Prog Z V α) (a : α) :
    a ∈ (fixed g p).support → a ∈ (lazy ν p fun _ => none).support :=
  pos_of_agrees hg p _ nofun
theorem pos_of_fixed_random {ν : (z : Z) → PMF (V z)} {g : (z : Z) → V z} (hg : ∀ z, g z ∈ (ν z).support) (p : Prog Z V α) (a : α) :
    a ∈ (fixed g p).support → a ∈ ((Env.random ν).law p).support :=
  Env.law_random ν p ▸ pos_of_fixed hg p a
theorem pos_of_fixed_world {Γ : Setting} (g : (z : Bytes ⊕ Ora Γ) → Hashes Γ z) (p : (world Γ).Prog α) (a : α) :
    a ∈ (fixed g p).support → a ∈ ((world Γ).env.law p).support :=
  pos_of_fixed_random (g := g) (by
    rintro (_ | _ | _ | _ | _)
    exacts [PMF.mem_support_uniformOfFintype (α := Out) _, PMF.mem_support_uniformOfFintype (α := Dig) _,
      PMF.mem_support_uniformOfFintype (α := Pad 11) _, PMF.mem_support_uniformOfFintype (α := Dig) _,
      PMF.mem_support_uniformOfFintype (α := Response) _]) p a

theorem fixed_seq (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg _ (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_each_pure (g : (z : Z) → V z) : ∀ {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α},
    (∀ j, fixed g (f j) = .pure (a j)) → fixed g (each n f) = .pure a
  | 0, _, _, _ => congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, f, a, h => by
    rw [each, fixed_seq, h 0, PMF.pure_bind, fixed_seq, fixed_each_pure g fun j => h j.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail a)

/-! ## Steering under a constant hash -/
theorem steered_of_const (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out} {o : Out} (hg : ∀ x, fixed g (hash x) = .pure o)
    (f : Fit (sampleInBall o)) (R : Rules) (k : Public) (mu : Bytes) {x : Pad 11} (hx : (x 0).val % 16 = 0) :
    fixed g (steered R hash k mu x) =
      PMF.pure (some ⟨offsetVec (R.offset k x), highBits (R.point k x), take 64 o, sampleInBall o⟩) := by
  have pick : R.pick k x (fun _ => sampleInBall o) = some 0 := by
    simp only [Rules.pick, hx, f, if_true, decide_true, List.filter_true]
    rfl
  have high : R.high k x 0 = highBits (R.point k x) := funext fun i => by simp [Rules.high, Rules.move]
  rw [steered, fixed_seq, fixed_each_pure g (a := fun _ => o) fun _ => hg _, PMF.pure_bind, fixed_seq, challenges,
    fixed_each_pure g (a := fun _ => sampleInBall o) fun _ => ?_, PMF.pure_bind, pick, ← high]
  · rfl
  · exact (fixed_seq g _ _).trans (by rw [hg, PMF.pure_bind]; rfl)
end AllTables
theorem steered_const {Γ : Setting} (g : (z : Bytes ⊕ Ora Γ) → Hashes Γ z) {o : Out} (hg : ∀ x, g (.inl x) = o)
    (f : Fit (sampleInBall o)) (R : Rules) (k : Public) (mu : Bytes) {x : Pad 11} (hx : (x 0).val % 16 = 0) :
    fixed g (steered R (world Γ).hash k mu x) =
      PMF.pure (some ⟨offsetVec (R.offset k x), highBits (R.point k x), take 64 o, sampleInBall o⟩) :=
  steered_of_const g (hash := (world Γ).hash) (fun x => congrArg PMF.pure (hg x)) f R k mu hx

/-! ## An admissible challenge -/
theorem exists_fit_out : ∃ o : Out, Fit (sampleInBall o) := by
  have e : ∀ k, sampleInBall (fun i => if i.val < 8 then ([0, 142, 73, 82, 149, 146, 25, 15] : Bytes).getD i 0 else i - 8) k =
      if k.val < 60 then (if k.val * k.val % 131 < 75 then 1 else -1) else 0 := by decide +kernel
  exact ⟨_, by rw [funext e]; unfold Fit; decide +kernel⟩

/-! ## A coin that meets the window -/
theorem exists_leading : ∀ {n K : ℕ}, K ≤ n → ∃ bits : Fin n → Bool, ((List.ofFn bits).takeWhile id).length = K
  | 0, _, h => ⟨Fin.elim0, (Nat.le_zero.1 h).symm⟩
  | _ + 1, 0, _ => ⟨fun _ => false, by simp [List.ofFn_succ]⟩
  | _ + 1, _ + 1, h => (exists_leading (Nat.le_of_succ_le_succ h)).elim fun b e =>
    ⟨Fin.cons true b, by simpa [List.ofFn_succ] using e⟩
theorem coin_mem (ρ : Row) {K : ℕ} (h : K < ρ.chain) : ((K : ℤ) * (3 * 2 ^ 37) + 1360315996, true) ∈ ρ.coin.support := by
  obtain ⟨b, e⟩ := exists_leading h.le
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨b, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 ?_⟩⟩
  simp only [e, h, if_true, decide_true]
  rfl
theorem units_mem {x : ℝ} (h : 0 ≤ x) :
    x * (3 * 2 ^ 37) - 1 ≤ 0.7 * units x ∧ 0.6931 * units x ≤ x * (3 * 2 ^ 37) + 1 := by
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have e : x / unit * log 2 = x * (3 * 2 ^ 37) := by unfold unit; field_simp
  have p : 0 ≤ x / unit := div_nonneg h (by unfold unit; positivity)
  have r := abs_le.1 (abs_sub_round (x / unit))
  unfold units
  constructor <;> nlinarith [r.1, r.2]
theorem rows_coin : ∀ ρ ∈ rows, 10 ^ 5 * ρ.level + ρ.T' * (25000 * ρ.bt + ρ.bt ^ 2) + 69310001 ≤ 69310000 * ρ.chain ∧
    700 * (ρ.T' * (25000 * ρ.bt + ρ.bt ^ 2)) ≤ 69310000 * (ρ.level + 3430) ∧ 1 ≤ ρ.level ∧ ρ.level ≤ 6000 := by decide +kernel
/-- The least count that reaches the start of the window. -/
theorem pick_count {st w s a : ℤ} {l X n : ℕ} (r1 : 10 ^ 5 * l + X + 69310001 ≤ 69310000 * n) (r2 : 700 * X ≤ 69310000 * (l + 3430))
    (s1 : 69310000 * a ≤ (3 * 2 ^ 37) * X) (a1 : (l : ℤ) * (3 * 2 ^ 37) - 1000 ≤ 700 * st) (a2 : 6931 * st ≤ 10 * (l : ℤ) * (3 * 2 ^ 37) + 10000)
    (w1 : 35 * (3 * 2 ^ 37) - 10 ≤ 7 * w) (s2 : s ≤ a) (s3 : -a ≤ s) :
    ∃ K : ℕ, K < n ∧ st ≤ K * (3 * 2 ^ 37) + 1360315996 + s ∧ K * (3 * 2 ^ 37) + 1360315996 + s < st + w := by
  have r1 : 10 ^ 5 * (l : ℤ) + X + 69310001 ≤ 69310000 * n := by exact_mod_cast r1
  have r2 : 700 * (X : ℤ) ≤ 69310000 * (l + 3430) := by exact_mod_cast r2
  have up : st - s - 1360315996 ≤ (n - 1) * (3 * 2 ^ 37) := by linarith
  have lo : s + 1360315996 < st + w := by linarith
  have w2 : 3 * 2 ^ 37 ≤ w := by omega
  have n1 : 1 ≤ n := by omega
  clear r1 r2 s1 a1 a2 w1 s2 s3
  exact ⟨((st - s - 1360315996 + (3 * 2 ^ 37 - 1)) / (3 * 2 ^ 37)).toNat, by omega⟩
theorem window_of {ρ : Row} {v : ℤ} (h0 : 0 ≤ ρ.start) (h1 : ρ.start + Row.window ≤ prime) (a : ρ.start ≤ v) (b : v < ρ.start + Row.window) :
    ρ.InWindow v := by
  rw [Row.InWindow, ZMod.val_intCast, Int.emod_eq_of_lt (h0.trans a) (b.trans_le h1)]
  exact ⟨a, b⟩
theorem exists_coin {ρ : Row} (h : ρ ∈ rows) (s : ℤ) (hs : (|s| : ℝ) * unit ≤ ρ.T' * (2.5 * ρ.B + ρ.B ^ 2)) :
    ∃ E ∈ ρ.coin.support, ρ.InWindow (E.1 + s : ℤ) := by
  obtain ⟨r1, r2, r3, r4⟩ := rows_coin ρ h
  have F := Prem.rowFacts h
  have B0 : 0 ≤ ρ.B := by linarith [F.B.1]
  have B1 : ρ.B ≤ ρ.bt / 10000 := by
    rw [Row.B, Row.b, div_le_iff₀ F.scale]
    exact (Int.floor_le _).trans_eq (by ring)
  have s1 : 69310000 * |s| ≤ (3 * 2 ^ 37) * (ρ.T' * (25000 * ρ.bt + ρ.bt ^ 2) : ℕ) := by
    have l1 := log_two_gt_d9
    have a : (ρ.T' : ℝ) * (2.5 * ρ.B + ρ.B ^ 2) ≤ ρ.T' * (2.5 * (ρ.bt / 10000) + (ρ.bt / 10000) ^ 2) := by gcongr
    have b : (|s| : ℝ) * (0.6931 / (3 * 2 ^ 37)) ≤ |(s : ℝ)| * unit := by unfold unit; gcongr; linarith
    have c : (69310000 * |(s : ℝ)|) ≤ (3 * 2 ^ 37) * (ρ.T' * (25000 * ρ.bt + ρ.bt ^ 2)) := by linarith
    exact_mod_cast c
  obtain ⟨a1, a2⟩ := units_mem (x := ρ.level / 1000) (by positivity)
  obtain ⟨w1, w2⟩ := units_mem (x := 3.5) (by norm_num)
  have a1 : (ρ.level : ℤ) * (3 * 2 ^ 37) - 1000 ≤ 700 * ρ.start := (Int.cast_le (R := ℝ)).1 (by push_cast [Row.start]; linarith)
  have a2 : 6931 * ρ.start ≤ 10 * (ρ.level : ℤ) * (3 * 2 ^ 37) + 10000 :=
    (Int.cast_le (R := ℝ)).1 (by push_cast [Row.start]; linarith)
  have w1 : 35 * (3 * 2 ^ 37) - 10 ≤ 7 * Row.window := (Int.cast_le (R := ℝ)).1 (by push_cast [Row.window]; linarith)
  have w2 : Row.window ≤ 6 * (3 * 2 ^ 37) := (Int.cast_le (R := ℝ)).1 (by push_cast [Row.window]; linarith)
  obtain ⟨K, k1, k2, k3⟩ := pick_count r1 r2 s1 a1 a2 w1 (le_abs_self s) (neg_abs_le s)
  have r3 : (1 : ℤ) ≤ ρ.level := by exact_mod_cast r3
  have r4 : (ρ.level : ℤ) ≤ 6000 := by exact_mod_cast r4
  have P : ((prime : ℕ) : ℤ) = 16476570255361 := by norm_num [prime]
  exact ⟨_, coin_mem ρ k1, window_of (by linarith) (by linarith) k2 k3⟩

end Glaze.Game
