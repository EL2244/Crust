import Ml87.Glaze.Centred.Game.Statement.Seeded
import Ml87.Glaze.Common.Tools.OracleTable
-- A copy of `Glaze.Centred.Game.Proof.Seeded.Blind` at the constants of ML-DSA-87.
/-! # Values of a table that change little when hidden points change -/
noncomputable section
namespace Glaze.Game.Seeding
open Common hiding Vec
open Common.Threshold Classical Function
open scoped ENNReal
variable {Z α β u : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {ε : ℝ≥0∞} {n m : ℕ}

/-- `F` is a chance that reads the table at `n` points: changing the table on a random set that holds each point with a chance of at most
`ε` adds at most `n ε`. -/
structure Blind (ε : ℝ≥0∞) (n : ℕ) (F : Tab V → ℝ≥0∞) : Prop where
  one : ∀ T, F T ≤ 1
  near : ∀ {Ω : Type} (μ : PMF Ω) (B : Ω → Z → Prop) (T : Ω → Tab V) (T' : Tab V), (∀ ω z, ¬ B ω z → T ω z = T' z) →
    (∀ z, mean μ (fun ω => ind (B ω z)) ≤ ε) → mean μ (fun ω => F (T ω)) ≤ F T' + n * ε
namespace Blind
theorem mono {F : Tab V → ℝ≥0∞} (h : Blind ε n F) (l : n ≤ m) : Blind ε m F :=
  ⟨h.one, fun μ B T T' a s => (h.near μ B T T' a s).trans (by gcongr)⟩
theorem const {c : ℝ≥0∞} (h : c ≤ 1) : Blind ε n fun _ : Tab V => c := ⟨fun _ => h, fun _ _ _ _ _ _ => by simp⟩
theorem draw (l : PMF α) {F : α → Tab V → ℝ≥0∞} (h : ∀ a ∈ l.support, Blind ε n (F a)) : Blind ε n fun T => mean l fun a => F a T :=
  ⟨fun T => mean_le _ fun a ha => (h a ha).one T, fun μ B T T' a s => by
    rw [mean_comm, ← mean_add_const]; exact mean_mono _ fun b hb => (h b hb).near μ B T T' a s⟩
theorem read (z : Z) {F : V z → Tab V → ℝ≥0∞} (h : ∀ v, Blind ε n (F v)) : Blind ε (n + 1) fun T => mean (ro ν z T) fun r => F r.1 r.2 := by
  refine ⟨fun T => mean_le_one _ fun r => (h r.1).one _, fun μ B T T' a s => ?_⟩
  have step (ω) : mean (ro ν z (T ω)) (fun r => F r.1 r.2) ≤
      mean (ro ν z T') (fun r => F r.1 (update (T ω) z (some r.1))) + ind (B ω z) := by
    by_cases b : B ω z
    · rw [ind_pos b]; exact (mean_le_one _ fun r : V z × Tab V => (h r.1).one _).trans le_add_self
    · refine le_trans (le_of_eq ?_) le_self_add
      rcases e : T' z with _ | v
      · rw [ro_none ν e, ro_none ν ((a ω z b).trans e), mean_map, mean_map]
      · rw [ro_some ν e, ro_some ν ((a ω z b).trans e), mean_pure, mean_pure, ← (a ω z b).trans e, update_eq_self]
  refine (mean_mono _ fun ω _ => step ω).trans ?_
  rw [mean_add, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
  refine add_le_add ?_ (s z)
  rw [mean_comm, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  rw [(mem_ro ν hr).1]
  refine (h r.1).near μ B _ _ (fun ω y b => ?_) s
  by_cases e : y = z
  · subst e; simp
  · simp [update_of_ne e, a ω y b]
/-- A run with at most `m` calls before a value that reads `n` points. -/
theorem run {p : Prog Z V α} (hp : Law.Calls (fun _ => true) p m) {F : α → Tab V → ℝ≥0∞} (h : ∀ a, Blind ε n (F a)) :
    Blind ε (m + n) fun T => mean (lawWith (ro ν) p T) fun r => F r.1 r.2 := by
  induction p generalizing m with
  | ret a => simpa only [lawWith, mean_pure] using (h a).mono (Nat.le_add_left ..)
  | draw l k ih => simpa only [lawWith, mean_bind] using draw l fun b hb => ih b (hp b hb)
  | ask x k ih =>
    have l : 1 ≤ m := hp.1
    simpa only [lawWith, mean_bind] using (read (ν := ν) x fun v => ih v (hp.2 v)).mono (by simp only [Bool.toNat_true]; omega)
end Blind

variable {τ : Types} {O σ : Type} {RO : O → Type} {S : Scheme τ O RO} {setup : Prog Z V (τ.Pub × (τ.Id → S.State × σ) × S.Shared)}
/-- Reading a point of a table, as a program under any host. -/
theorem mean_cell {Q : Type} {R : Q → Type} (H : (x : Q) → u → PMF (R x × u)) (z : Z) (T : Tab V) (s : u) (φ : (V z × Tab V) × u → ℝ≥0∞) :
    mean (lawWith H ((T z).elim ((fun v => (v, update T z (some v))) <$> sample (ν z)) fun v => pure (v, T)) s) φ =
      mean (ro ν z T) fun r => φ (r, s) := by
  rcases e : T z with _ | v
  · rw [ro_none ν e, mean_map, Option.elim_none, mean_lawWith_map, mean_lawWith_sample]
  · rw [ro_some ν e, mean_pure, Option.elim_some, mean_lawWith_pure]
/-- The run of an adversary reads the table at its oracle calls alone. -/
theorem blind_passing (H : (x : Move S) → u → PMF (x.Reply × u)) {p : Prog (Move (reseeded S setup)) Move.Reply α}
    (hp : Law.Calls Move.isOracle p m) {φ : α → u → ℝ≥0∞} (h : ∀ a s, φ a s ≤ 1) (s : u) :
    Blind ε m fun T => mean (lawWith H (p.serve (passing ν) T) s) fun r => φ r.1.1 r.2 := by
  induction p generalizing m s with
  | ret a => simpa only [Prog.serve, lawWith, mean_pure] using Blind.const (h a s)
  | draw l k ih => simpa only [Prog.serve, lawWith, mean_bind] using Blind.draw l fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    have e (T) : (Prog.ask x k).serve (passing ν) T = passing ν x T >>= fun r => (k r.1).serve (passing ν) r.2 := rfl
    simp only [e, mean_lawWith_seq]
    have next (r s) := (ih r (hp.2 r) s).mono (Nat.sub_le ..)
    rcases x with (y | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
    · simpa only [passing, mean_lawWith_map, lawWith_call] using Blind.draw (H (.oracle y) s) fun r _ => next r.1 r.2
    · have l : 1 ≤ m := hp.1
      simpa only [passing, mean_cell] using (Blind.read (ν := ν) z fun v => ih v (hp.2 v) s).mono (m := m) (by
        simp only [Move.isOracle, Bool.toNat_true]; omega)
    · simpa only [passing, mean_lawWith_map, lawWith_call] using Blind.draw (H (.step i run x) s) fun r _ => next r.1 r.2
    · simpa only [passing, mean_lawWith_pure] using next none s
    · simpa only [passing, mean_lawWith_map, lawWith_call] using Blind.draw (H (.ideal c x) s) fun r _ => next r.1 r.2

end Glaze.Game.Seeding
