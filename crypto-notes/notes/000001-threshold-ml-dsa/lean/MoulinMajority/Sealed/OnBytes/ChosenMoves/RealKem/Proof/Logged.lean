import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.NodesLog
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Data
/-! # No collision of hashes and nonces, and no early ciphertext, for other laws of ciphertexts -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Log.Wider
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Linking.Guess
open scoped ENNReal
variable {G : Setup} {α β : Type}
set_option linter.unusedSectionVars false
variable [RealKem.Data]
/-- Code that reads no ciphertext of an honest party leaves these cells as they are. -/
theorem quiet {q : Low G α} {P : α → Prop} (off : Law.Calls posted q 0) (l : Leaves P q) (W : α → Low G Bool) (c : ℝ≥0∞) (T : Tab (Below G))
    (h : ∀ r T', P r → (∀ z, posted z → T' z = T z) → lazy (RealKem.belowLaw G) (W r) T' true ≤ c) : lazy (RealKem.belowLaw G) (q >>= W) T true ≤ c := by
  induction q generalizing T with
  | ret a => exact h a T l fun _ _ => rfl
  | draw p k ih => exact (lazy_drawn p _ T).trans_le ((avg_le_avg fun b m => ih b (off b m) (l b) T h).trans (avg_const ..).le)
  | ask z k ih =>
    have o : posted z = false := by simpa using off.1
    have off' (v) : Law.Calls posted (k v) 0 := by simpa [o] using off.2 v
    rcases e : T z with _ | v
    · refine (lazy_new (fun v => k v >>= W) e).trans_le ((avg_le_avg fun v _ => ih v (off' v) (l v) _ fun r T' u w => h r T' u fun y m => ?_).trans (avg_const ..).le)
      rw [w y m, put_ne _ _ fun x => by rw [x, o] at m; cases m]
    · exact (congrArg (fun u : PMF Bool => u true) (lazy_ask_some (ν := RealKem.belowLaw G) (fun v => k v >>= W) e)).trans_le (ih v (off' v) (l v) T h)
theorem avg_mem {N : Type} {p : PMF N} {ε : ℝ≥0∞} (h : ∀ c, p c ≤ ε) (l : List N) : avg p (fun c => indB (decide (c ∈ l))) ≤ l.length * ε := by
  induction l with
  | nil => simp [indB, avg]
  | cons a l ih =>
    refine (avg_le_avg (F' := fun c => indB (decide (c = a)) + indB (decide (c ∈ l))) fun c _ => ?_).trans ?_
    · by_cases u : c = a <;> by_cases w : c ∈ l <;> simp [indB, u, w]
    · rw [avg_sum, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      refine add_le_add ih (le_trans (le_of_eq ?_) (h a))
      rw [avg, tsum_eq_single a fun c n => by simp [indB, n]]; simp [indB]
theorem early_le {ε : ℝ≥0∞} (hε : ∀ j ∉ G.corrupt, ∀ l : List Ct, avg (RealKem.Data.sent (j : Party G)) (fun c => indB (decide (c ∈ l))) ≤ l.length * ε) (K : ℕ) (p : Served G α) : ∀ (n m : ℕ) s T, Law.Calls sends p n → Law.Calls takes p m → Fresh s T → s.early = false →
    s.took.length + G.n * m ≤ K → lazy (RealKem.belowLaw G) (p.serve (mid false false false) s >>= fun r => pure r.2.early) T true ≤
      n * (K * ε) := by
  induction p with
  | ret a => intro n m s T _ _ _ e _; show (PMF.pure s.early : PMF Bool) true ≤ _; simp [e]
  | draw q k ih =>
    exact fun n m s T c c' f e u => (lazy_drawn q _ T).trans_le ((avg_le_avg fun b x => ih b n m s T (c b x) (c' b x) f e u).trans (avg_const ..).le)
  | ask x k ih =>
    intro n m s T c c' f e u
    refine (congrArg (fun u => lazy (RealKem.belowLaw G) u T true) (Law.bind_assoc (mid false false false x s) _ _)).trans_le ?_
    have go {P : x.Ans × Mid G → Prop} (o : Law.Calls posted (mid false false false x s) 0) (l : Leaves P (mid false false false x s))
        (h : ∀ r, P r → r.2.sends = s.sends ∧ r.2.early = s.early ∧ r.2.took.length ≤ s.took.length + G.n * (takes x).toNat) :
        lazy (RealKem.belowLaw G) ((mid false false false x s).bind fun r => ((k r.1).serve (mid false false false) r.2).bind fun r => pure r.2.early) T true ≤
          n * (K * ε) :=
      quiet o l _ _ T fun r T' w a => ih r.1 n _ r.2 T' (Law.calls_mono (c.2 _) (Nat.sub_le ..)) (c'.2 _)
        (fun i u t j x => (a _ rfl).trans (f i u t j ((h r w).1 ▸ x))) ((h r w).2.1.trans e) (by
          have := (h r w).2.2; have := c'.1
          have : G.n * m = G.n * (m - (takes x).toNat) + G.n * (takes x).toNat := by rw [← Nat.mul_add, Nat.sub_add_cancel c'.1]
          omega)
    obtain ⟨i, κ, y, rfl⟩ | ⟨i, κ, y, rfl⟩ | ⟨i, y, rfl⟩ | ⟨i, y, t, j, rfl⟩ | ⟨i, y, ρ, rfl⟩ | w := mid_keeps s x
    · exact go (P := fun r => r.2.sends = s.sends ∧ r.2.early = s.early ∧ r.2.took = s.took) ⟨le_rfl, fun _ => trivial⟩ (fun _ => ⟨rfl, rfl, rfl⟩)
        fun r w => ⟨w.1, w.2.1, by rw [w.2.2]; omega⟩
    · exact go (P := fun r => r.2.sends = s.sends ∧ r.2.early = s.early ∧ r.2.took = s.took) ⟨le_rfl, fun _ => trivial⟩ (fun _ => ⟨rfl, rfl, rfl⟩)
        fun r w => ⟨w.1, w.2.1, by rw [w.2.2]; omega⟩
    · exact go (P := fun r => r.2.sends = s.sends ∧ r.2.early = s.early ∧ r.2.took = List.ofFn y.of ++ s.took) ⟨le_rfl, fun _ => trivial⟩ (fun _ => ⟨rfl, rfl, rfl⟩)
        fun r w => ⟨w.1, w.2.1, by rw [w.2.2]; simp [takes, add_comm]⟩
    rotate_left
    · exact go (P := fun r => r.2.sends = s.sends ∧ r.2.early = s.early ∧ r.2.took = s.took) ⟨le_rfl, fun _ => trivial⟩ (fun _ => ⟨rfl, rfl, rfl⟩)
        fun r w => ⟨w.1, w.2.1, by rw [w.2.2]; omega⟩
    · exact go w.off w.same fun r w => ⟨w.2.1, w.2.2.2, by rw [w.2.2.1]; omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have : 1 ≤ n := c.1; omega⟩
    let z : Spot G := .inl (.inr (.sent i y t j))
    let next (v : Ct) : Mid G := { s with sends := ((i, y, t, j), v) :: s.sends, early := s.early || decide (j ∉ G.corrupt ∧ (s.sends.lookup (i, y, t, j)).isNone ∧ v ∈ s.took) }
    have rest (v : Ct) (T' : Tab (Below G)) (a : ∀ z', z' ≠ z → T' z' = T z') (w : (next v).early = false) :
        lazy (RealKem.belowLaw G) ((k v).serve (mid false false false) (next v) >>= fun r => pure r.2.early) T' true ≤ n * (K * ε) := by
      refine ih v n m _ T' (c.2 v) (c'.2 v) (fun i' u' t' j' x => ?_) w u
      have ne : (i', u', t', j') ≠ (i, y, t, j) := fun e => by simp [next, e] at x
      rw [a _ fun e => ne (by simp only [z] at e; cases e; rfl)]
      exact f _ _ _ _ (by simpa [next, List.lookup_cons, beq_false_of_ne ne] using x)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rcases d : T z with _ | v
    · refine (lazy_new (z := z) (fun v => (k v).serve (mid false false false) (next v) >>= fun r => pure r.2.early) d).trans_le ?_
      by_cases bad : j ∈ G.corrupt
      · exact (avg_le_avg fun v _ => rest v _ (fun _ x => put_ne _ _ x) (by simp [next, e, bad])).trans ((avg_const ..).le.trans le_self_add)
      refine (avg_le_avg (F' := fun v : Ct => indB (decide (v ∈ s.took)) + n * (K * ε)) fun v _ => ?_).trans ?_
      · by_cases w : v ∈ s.took
        · exact (PMF.coe_le_one _ _).trans (by simp [indB, w])
        · exact (rest v _ (fun _ x => put_ne _ _ x) (by simp [next, e, w])).trans le_add_self
      · rw [avg_plus, add_comm]
        exact add_le_add le_rfl ((hε j bad s.took).trans (mul_le_mul_left (Nat.cast_le.2 (by omega)) _))
    · refine (congrArg (fun u : PMF Bool => u true) (lazy_ask_some (ν := RealKem.belowLaw G) (z := z) (fun v => (k v).serve (mid false false false) (next v) >>= fun r => pure r.2.early) d)).trans_le
        ((rest v T (fun _ _ => rfl) ?_).trans le_self_add)
      have : s.sends.lookup (i, y, t, j) ≠ none := fun x => by rw [f _ _ _ _ x] at d; cases d
      simp [next, e, this]
theorem early_chance (B : Caller (Svc.Ans (G := G))) (M m : ℕ) {ε : ℝ} (tame : Tame B M) (few : Law.Calls (· matches .wish _ (.send ..)) (B ()) m) (e0 : 0 ≤ ε)
    (hε : ∀ j ∉ G.corrupt, ∀ c, RealKem.Data.sent (j : Party G) c ≤ .ofReal ε) :
    (Game.on (RealKem.belowLaw G) ((fun K => ((), { keys := K, learnt := RealKem.known G })) <$> sample (unif (Keys G))) (mid false false false)
      fun _ s => pure s.early).chance B ≤ m * (M * G.n) * ε := by
  rw [chance_on]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((lazy_drawn _ _ _).trans_le ((avg_le_avg fun K _ =>
    early_le (fun j hj l => by convert avg_mem (hε j hj) l) (G.n * M) (B ()) m M { keys := K, learnt := RealKem.known G } (fun _ => none) few tame.cts (fun _ _ _ _ _ => rfl) rfl
      (by simp)).trans ((avg_const ..).trans_le (le_of_eq ?_))))
  rw [show (m : ℝ) * (M * G.n) * ε = m * (((G.n * M : ℕ) : ℝ) * ε) by push_cast; ring, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
theorem collide_chance (B : Caller (Svc.Ans (G := G))) (v : Gains) (M : ℕ) (mono : Mono v) (hv : v.Bounds Svc.marked B) (tame : Tame B M) :
    (Game.on (RealKem.belowLaw G) ((fun K => ((), { keys := K, learnt := RealKem.known G })) <$> sample (unif (Keys G))) (mid false false false)
      fun _ s => pure (!decide (RawApart s.seen))).chance B ≤ v.collide 1 (own G M) (1 / 2 ^ 496) := by
  let f : Low G (Unit × Mid G) := (fun K => ((), { keys := K, learnt := RealKem.known G })) <$> sample (unif (Keys G))
  refine (collide_le (RealKem.belowLaw G) f (mid false false false) B watched Svc.marked (fun _ s => pure (!decide (RawApart s.seen))) valueAt Noted
    (fun _ _ m => nomatch m) (fun x s L o u => ?_) (fun x s L o u => ?_) (fun b s L u e A => ?_) v 1 _ (1 / 2 ^ 496) (by positivity)
    (fun x s o => ?_) hv (fun z z' y w _ _ => ?_) (fun _ K _ => ?_)).trans (mono.collide ((6 * G.n + 2 ^ 10) * M) _ _ ?_ (by positivity))
  · cases x with
    | ora z => exact fun _ => u
    | ask x | more x => exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => u
    | _ => cases o
  · obtain ⟨i, κ, y, rfl⟩ | ⟨i, κ, y, rfl⟩ | ⟨i, y, rfl⟩ | ⟨i, y, t, j, rfl⟩ | ⟨i, y, ρ, rfl⟩ | k := mid_keeps s x
    · exact fun w a m => (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, by rw [e]; exact ⟨rfl, rfl⟩⟩) fun m =>
        let ⟨b, mb, v⟩ := u a m; ⟨b, .tail _ mb, v⟩
    · exact fun w a m => (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, by rw [e]; exact ⟨rfl, rfl⟩⟩) fun m =>
        let ⟨b, mb, v⟩ := u a m; ⟨b, .tail _ mb, v⟩
    · exact fun w a m => (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, by rw [e]; exact ⟨rfl, rfl⟩⟩) fun m =>
        let ⟨b, mb, v⟩ := u a m; ⟨b, .tail _ mb, v⟩
    · exact fun w => u
    · exact fun w a m => (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, by rw [e]; exact ⟨rfl, rfl⟩⟩) fun m =>
        let ⟨b, mb, v⟩ := u a m; ⟨b, .tail _ mb, v⟩
    · exact noted (leaves_imp k.same fun _ e => e.1) u
  · refine (show ¬ RawApart s.seen from by simpa using e) fun a ma b mb ab => ?_
    obtain ⟨y, my, e₁, e₂⟩ := u a ma; obtain ⟨y', my', e₃, e₄⟩ := u b mb
    exact spot_inj (e₁.symm.trans ((A y my y' my' (e₂.trans (ab.trans e₄.symm))).trans e₃))
  · cases x with
    | ora z => exact ⟨.ask (.inr (.inr z)) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | ask x => exact ⟨.ask (.inr (.inl (.inl (.base x)))) .ret, congrArg (fun p => lower ((·, s) <$> p)) (ask_plain s x), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | more x =>
      obtain ⟨c, e, -, u⟩ := more_one s x
      exact ⟨.ask (.inr (.inl (.inr c))) fun y => .ret (cast e y), congrArg (fun p => lower ((·, s) <$> p)) u, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases o
  · have mass (d : Dig) : (unif Dig).toOuterMeasure {y | y = d} ≤ .ofReal (1 / 2 ^ 496) := by
      rw [show {y | y = d} = {d} from rfl, PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]
      exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have rear (d : Dig) : (unif Rear).toOuterMeasure {y | widened y = d} ≤ .ofReal (1 / 2 ^ 496) := by
      refine (MeasureTheory.measure_mono (t := {fun k : Fin 62 => d ⟨k + 2, by omega⟩}) fun y e => funext fun k => ?_).trans ?_
      · rw [← show widened y = d from e]; exact (show widened y ⟨k + 2, _⟩ = y k from (dif_pos (Nat.le_add_left 2 k)).trans (congrArg y (Fin.ext (Nat.add_sub_cancel ..)))).symm
      rw [PMF.toOuterMeasure_apply_singleton, unif, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      refine le_of_eq (congrArg _ ?_)
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.cast_pow, ENNReal.ofReal_ofNat]; rfl
    rcases z with (c | c) | z
    · cases c with
      | nonce => exact mass _
      | base x =>
        cases x with
        | hash => exact mass _
        | _ => cases w
      | _ => cases w
    · cases c with
      | base x =>
        cases x with
        | cohort => exact rear _
        | _ => cases w
      | _ => cases w
    · cases w
  · have (p : Served G Bool) : ∀ s n, Law.Calls costly p n → Layer.Mine (Game.on (RealKem.belowLaw G) f (mid false false false) fun _ s => pure (!decide (RawApart s.seen)))
        Svc.marked (onSide watched) p s n := by
      induction p with
      | ret a => exact fun _ _ _ => trivial
      | draw q k ih => exact fun s n c b m => ih b s n (c b m)
      | ask x k ih =>
        intro s n c
        unfold Layer.Mine
        split
        · rename_i o
          exact fun r => ih r s n (by have := c.2 r; rwa [show costly x = false by cases x <;> first | rfl | cases o] at this)
        · rename_i o
          exact Law.spends_of_calls (side_calls (mid_few s x o)) c.1 fun r m l => ih r.1 r.2 m (Law.calls_mono (c.2 r.1) l)
    exact this _ _ _ tame.wishes
  · unfold own; nlinarith [Nat.zero_le G.n, Nat.zero_le M, Nat.zero_le (G.n * M)]
theorem toLogged : RealKem.ToLogged := fun G B v M m ε mono hv tame few e0 hε => by
  have split := tools.splits _ _ _ _ (RealKem.tables G) B _ (fun b s => pure (b, decide (RawApart s.seen), s.early)) (·.1) (fun r => r.1 && (r.2.1 && !r.2.2)) (fun r => !r.2.1 || r.2.2)
    fun r e => by rcases r with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all
  have split' := tools.splits _ _ _ _ (RealKem.tables G) B _ (fun b s => pure (b, decide (RawApart s.seen), s.early)) (fun r => !r.2.1 || r.2.2) (fun r => !r.2.1) (fun r => r.2.2)
    fun r e => by rcases r with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all
  have e₀ : RealKem.tables G = { RealKem.tables G with last := fun b s => (·.1) <$> pure (b, decide (RawApart s.seen), s.early) } := by
    simp only [RealKem.staged, Game.on, Bool.false_eq_true, false_imp_iff, decide_true, Bool.and_true]; rfl
  have e₁ : RealKem.logged G = { RealKem.tables G with last := fun b s => (fun r => r.1 && (r.2.1 && !r.2.2)) <$> pure (b, decide (RawApart s.seen), s.early) } := by
    have (s : Mid G) : decide s.Apart = (decide (RawApart s.seen) && !s.early) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true']; rfl
    simp only [RealKem.staged, Game.on, true_imp_iff, this]; rfl
  rw [e₀, e₁, add_assoc]
  exact split.trans (add_le_add le_rfl (split'.trans (add_le_add (collide_chance B v M mono hv tame) (early_chance B M m tame few e0 hε))))
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Log.Wider
