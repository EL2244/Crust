import MoulinMajority.Sealed.Keys.Proof.NodesKeep
import Common.Hops.Proof.HiddenLate
/-! # No ciphertext is taken before it is made -/
noncomputable section
namespace MoulinMajority.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Linking.Guess
open scoped ENNReal
variable {G : Setup} {α β : Type}
namespace Log

/-- Code that reads no ciphertext of an honest party leaves these cells as they are. -/
theorem quiet {q : Low G α} {P : α → Prop} (off : Law.Calls posted q 0) (l : Leaves P q) (W : α → Low G Bool) (c : ℝ≥0∞) (T : Tab (Below G))
    (h : ∀ r T', P r → (∀ z, posted z → T' z = T z) → lazy (belowLaw G) (W r) T' true ≤ c) : lazy (belowLaw G) (q >>= W) T true ≤ c := by
  induction q generalizing T with
  | ret a => exact h a T l fun _ _ => rfl
  | draw p k ih => exact (lazy_drawn p _ T).trans_le ((avg_le_avg fun b m => ih b (off b m) (l b) T h).trans (avg_const ..).le)
  | ask z k ih =>
    have o : posted z = false := by simpa using off.1
    have off' (v) : Law.Calls posted (k v) 0 := by simpa [o] using off.2 v
    rcases e : T z with _ | v
    · refine (lazy_new (fun v => k v >>= W) e).trans_le ((avg_le_avg fun v _ => ih v (off' v) (l v) _ fun r T' u w => h r T' u fun y m => ?_).trans (avg_const ..).le)
      rw [w y m, put_ne _ _ fun x => by rw [x, o] at m; cases m]
    · exact (congrArg (fun u : PMF Bool => u true) (lazy_ask_some (ν := belowLaw G) (fun v => k v >>= W) e)).trans_le (ih v (off' v) (l v) T h)
theorem avg_mem {N : Type} [Fintype N] [Nonempty N] (l : List N) : avg (unif N) (fun c => indB (decide (c ∈ l))) ≤ l.length * (Fintype.card N : ℝ≥0∞)⁻¹ := by
  induction l with
  | nil => simp [indB, avg]
  | cons a l ih =>
    refine (avg_le_avg (F' := fun c => indB (decide (c = a)) + indB (decide (c ∈ l))) fun c _ => ?_).trans ?_
    · by_cases u : c = a <;> by_cases w : c ∈ l <;> simp [indB, u, w]
    · rw [avg_sum, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact add_le_add ih (le_of_eq (by convert Key.avg_point a))
def Fresh (s : Mid G) (T : Tab (Below G)) : Prop := ∀ i u t j, s.sends.lookup (i, u, t, j) = none → T (.inl (.inr (.sent i u t j))) = none
def sends : Svc G → Bool := (· matches .wish _ (.send ..))
def takes : Svc G → Bool := (· matches .wish _ (.cts _))
theorem early_le {ε : ℝ≥0∞} (hε : ∀ l : List Ct, avg (unif Ct) (fun c => indB (decide (c ∈ l))) ≤ l.length * ε) (K : ℕ) (p : Served G α) : ∀ (n m : ℕ) s T, Law.Calls sends p n → Law.Calls takes p m → Fresh s T → s.early = false →
    s.took.length + G.n * m ≤ K → lazy (belowLaw G) (p.serve (mid false false false) s >>= fun r => pure r.2.early) T true ≤
      n * (K * ε) := by
  induction p with
  | ret a => intro n m s T _ _ _ e _; show (PMF.pure s.early : PMF Bool) true ≤ _; simp [e]
  | draw q k ih =>
    exact fun n m s T c c' f e u => (lazy_drawn q _ T).trans_le ((avg_le_avg fun b x => ih b n m s T (c b x) (c' b x) f e u).trans (avg_const ..).le)
  | ask x k ih =>
    intro n m s T c c' f e u
    refine (congrArg (fun u => lazy (belowLaw G) u T true) (Law.bind_assoc (mid false false false x s) _ _)).trans_le ?_
    have go {P : x.Ans × Mid G → Prop} (o : Law.Calls posted (mid false false false x s) 0) (l : Leaves P (mid false false false x s))
        (h : ∀ r, P r → r.2.sends = s.sends ∧ r.2.early = s.early ∧ r.2.took.length ≤ s.took.length + G.n * (takes x).toNat) :
        lazy (belowLaw G) ((mid false false false x s).bind fun r => ((k r.1).serve (mid false false false) r.2).bind fun r => pure r.2.early) T true ≤
          n * (K * ε) :=
      quiet o l _ _ T fun r T' w a => ih r.1 n _ r.2 T' (Law.calls_mono (c.2 _) (Nat.sub_le ..)) (c'.2 _)
        (fun i u t j x => (a _ rfl).trans (f i u t j ((h r w).1 ▸ x))) ((h r w).2.1.trans e) (by
          have := (h r w).2.2; have := c'.1
          have : G.n * m = G.n * (m - (takes x).toNat) + G.n * (takes x).toNat := by rw [← Nat.mul_add, Nat.sub_add_cancel c'.1]
          omega)
    obtain ⟨i, κ, y, rfl⟩ | ⟨i, κ, y, rfl⟩ | ⟨i, y, rfl⟩ | ⟨i, y, t, j, rfl⟩ | w := mid_keeps s x
    · exact go (P := fun r => r.2.sends = s.sends ∧ r.2.early = s.early ∧ r.2.took = s.took) ⟨le_rfl, fun _ => trivial⟩ (fun _ => ⟨rfl, rfl, rfl⟩)
        fun r w => ⟨w.1, w.2.1, by rw [w.2.2]; omega⟩
    · exact go (P := fun r => r.2.sends = s.sends ∧ r.2.early = s.early ∧ r.2.took = s.took) ⟨le_rfl, fun _ => trivial⟩ (fun _ => ⟨rfl, rfl, rfl⟩)
        fun r w => ⟨w.1, w.2.1, by rw [w.2.2]; omega⟩
    · exact go (P := fun r => r.2.sends = s.sends ∧ r.2.early = s.early ∧ r.2.took = List.ofFn y ++ s.took) ⟨le_rfl, fun _ => trivial⟩ (fun _ => ⟨rfl, rfl, rfl⟩)
        fun r w => ⟨w.1, w.2.1, by rw [w.2.2]; simp [takes, add_comm]⟩
    swap
    · exact go w.off w.same fun r w => ⟨w.2.1, w.2.2.2, by rw [w.2.2.1]; omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have : 1 ≤ n := c.1; omega⟩
    let z : Spot G := .inl (.inr (.sent i y t j))
    let next (v : Ct) : Mid G := { s with sends := ((i, y, t, j), v) :: s.sends, early := s.early || decide ((s.sends.lookup (i, y, t, j)).isNone ∧ v ∈ s.took) }
    have rest (v : Ct) (T' : Tab (Below G)) (a : ∀ z', z' ≠ z → T' z' = T z') (w : (next v).early = false) :
        lazy (belowLaw G) ((k v).serve (mid false false false) (next v) >>= fun r => pure r.2.early) T' true ≤ n * (K * ε) := by
      refine ih v n m _ T' (c.2 v) (c'.2 v) (fun i' u' t' j' x => ?_) w u
      have ne : (i', u', t', j') ≠ (i, y, t, j) := fun e => by simp [next, e] at x
      rw [a _ fun e => ne (by simp only [z] at e; cases e; rfl)]
      exact f _ _ _ _ (by simpa [next, List.lookup_cons, beq_false_of_ne ne] using x)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rcases d : T z with _ | v
    · refine (lazy_new (z := z) (fun v => (k v).serve (mid false false false) (next v) >>= fun r => pure r.2.early) d).trans_le ?_
      refine (avg_le_avg (F' := fun v : Ct => indB (decide (v ∈ s.took)) + n * (K * ε)) fun v _ => ?_).trans ?_
      · by_cases w : v ∈ s.took
        · exact (PMF.coe_le_one _ _).trans (by simp [indB, w])
        · exact (rest v _ (fun _ x => put_ne _ _ x) (by simp [next, e, w])).trans le_add_self
      · rw [avg_plus, add_comm]
        exact add_le_add le_rfl ((hε s.took).trans (mul_le_mul_left (Nat.cast_le.2 (by omega)) _))
    · refine (congrArg (fun u : PMF Bool => u true) (lazy_ask_some (ν := belowLaw G) (z := z) (fun v => (k v).serve (mid false false false) (next v) >>= fun r => pure r.2.early) d)).trans_le
        ((rest v T (fun _ _ => rfl) ?_).trans le_self_add)
      have : s.sends.lookup (i, y, t, j) ≠ none := fun x => by rw [f _ _ _ _ x] at d; cases d
      simp [next, e, this]
theorem early_chance (B : Caller (Svc.Ans (G := G))) (M : ℕ) (tame : Tame B M) :
    (Game.on (belowLaw G) ((fun K => ((), { keys := K })) <$> sample (unif (Keys G))) (mid false false false) fun _ s => pure s.early).chance B ≤
      2 ^ 8 * M ^ 2 * G.n / 2 ^ 512 := by
  rw [chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((lazy_drawn _ _ _).trans_le ((avg_le_avg fun K _ =>
    early_le (fun l => by convert avg_mem l) (G.n * M) (B ()) (256 * M) M { keys := K } (fun _ => none) tame.sends tame.cts (fun _ _ _ _ _ => rfl) rfl (by simp)).trans ((avg_const ..).trans_le ?_)))
  have : (Fintype.card Ct : ℝ≥0∞)⁻¹ ≤ (2 ^ 512)⁻¹ := by
    refine ENNReal.inv_le_inv.2 ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (2 : ℝ≥0∞) ^ 512 = ((256 ^ 64 : ℕ) : ℝ≥0∞) by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow]; rfl]
    exact Nat.cast_le.2 (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  refine (mul_le_mul_right (mul_le_mul_right this _) _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, show (2 : ℝ) ^ 8 * M ^ 2 * G.n = ((256 * M * (G.n * M) : ℕ) : ℝ) by push_cast; ring,
    ENNReal.ofReal_natCast, Nat.cast_mul (256 * M), ← mul_assoc, div_eq_mul_inv]
end Log
end MoulinMajority.Sealed.Keys
