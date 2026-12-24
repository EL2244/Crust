import Rime.Proof.OpenSessions.StreamLaw
import Rime.Proof.OpenSessions.StreamVia
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Sess
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} {ℓ : Line} {W : World ℓ.n}
theorem fixed_each (g : (z : Z) → V z) {n : ℕ} (f : Fin n → Prog Z V α) : fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, fixed_bind, ih]; rfl
theorem fixed_sample (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
theorem fixed_leaves (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
theorem mean_twice (g : (z : Z) → V z) (μ : PMF β) (φ : β → Strings) (P : Place) (F : Option (Fin ℓ.K → Pair) → ℝ≥0∞) :
    mean (fixed g (twice (φ <$> sample μ) P)) F =
      mean (each ℓ.K fun _ => again μ fun b => gaussianSample (32 * P.V, 1) (P.V, 1) (φ b)) fun x => F (gather x) := by
  rw [twice, fixed_map, mean_map, fixed_each]
  generalize gaussianSample (32 * P.V, 1) (P.V, 1) = n
  refine congrArg₂ _ (congrArg _ (funext fun _ => ?_)) rfl
  rw [fixed_bind, fixed_map, fixed_sample, PMF.bind_map, again]
  refine congrArg _ (funext fun b => ?_)
  simp only [comp]
  cases n (φ b) with
  | none => simp only [Option.elim, fixed_map, fixed_sample, PMF.map_comp]; rfl
  | some x => rfl
theorem mean_le_add {p : PMF α} {F F' : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, F a ≤ F' a + c) :
    mean p F ≤ mean p F' + c := (mean_mono p h).trans ((mean_add ..).trans (congrArg _ (mean_const ..))).le
theorem toReal_le_one (p : PMF α) (a : α) : (p a).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
theorem cond_samp (v v' : ℕ × ℕ) : cond ((unif Strings).map fun b => gaussianSample v v' (id b)) id = sampLaw v v' := rfl
theorem again_map {γ : Type} (q : PMF β) (n : β → Option γ) : again q n = again (q.map n) id := by
  simp only [again, PMF.bind_map, PMF.map_id]; rfl
def after (s : Tries.State ℓ) (t : Vec 6 Fq) (P : Place) (N : Pair) (mu : Dig) (pick : Key) (off : Fin ℓ.K → Wrap ℓ.t)
    (x : Fin ℓ.K → Pair) : Common.P (Option (Fin ℓ.K → High) × Tries.State ℓ) := do
  let hv := fun k => encodeHigh (image s.A (x k))
  let p ← each ℓ.K fun k => steer call s.A t ℓ.hidden mu.bytes (dec ℓ.t (off k + (hv k).wrap))
  pure (some hv, { s with bound := s.bound ++ [⟨P, N, mu, pick, x, p, false⟩] })
variable (g : Bytes → Out)
theorem bind_cases (r mu pick off) (s : Tries.State ℓ) :
    ((∀ draw won, boxAnswer W call draw (.bind r mu pick off) (s, won) = pure (none, s, won)) ∧
      Tries.answer W (.bind r mu pick off) s = pure (none, s)) ∨
    ∃ t P N, (P, N) ∈ s.rows ∧ s.bound.length < W.qS ∧ (∀ draw won F, mean (fixed g (boxAnswer W call draw (.bind r mu pick off) (s, won))) F =
      mean (fixed g (draw P)) fun o => o.elim (F (none, s, true)) fun x =>
        mean (fixed g (after s t P N mu pick off x)) fun y => F (y.1, y.2, won)) ∧
      ∀ F, mean (fixed g (Tries.answer W (.bind r mu pick off) s)) F =
        mean (each ℓ.K fun _ => sampLaw (32 * P.V, 1) (P.V, 1)) fun x => mean (fixed g (after s t P N mu pick off x)) F := by
  simp only [boxAnswer, Tries.answer]
  split
  next t P N ht hr =>
    by_cases h : s.bound.length < W.qS
    · refine .inr ⟨t, P, N, List.mem_of_getElem? hr, h, fun draw won F => ?_, fun F => ?_⟩
      · simp only [h, if_true, fixed_bind, mean_bind]
        refine congrArg _ (funext fun o => ?_)
        cases o with
        | none => exact mean_pure ..
        | some x => simp only [after, fixed_bind, mean_bind, fixed_pure, mean_pure, Option.elim]
      · simp only [ht, hr, h, if_true, fixed_bind, mean_bind, fixed_sample, after]
    · exact .inl ⟨fun _ _ => by simp only [h, if_false], by simp only [ht, hr, h, if_false]⟩
  next h =>
    refine .inl ⟨fun _ _ => rfl, ?_⟩
    split
    next t P N ht hr => exact (h t P N ht hr).elim
    next => rfl
abbrev law (W : World ℓ.n) (draw : Place → Common.P (Option (Fin ℓ.K → Pair))) := fun x s => fixed g (boxAnswer W call draw x s)
abbrev fin (weak : Bool) := fun o (s : Tries.State ℓ × Bool) => fixed g (boxLast call weak o s) true
theorem other_eq (draw) {x : Tries.Call ℓ} (h : ∀ r mu pick off, x ≠ .bind r mu pick off) (s won) :
    boxAnswer W call draw x (s, won) = (fun r => (r.1, r.2, won)) <$> Tries.answer W x s := by
  cases x
  case bind => exact (h _ _ _ _ rfl).elim
  all_goals simp only [boxAnswer, call_via]
theorem val_one {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {fin : α → σ → ℝ≥0∞} (hf : ∀ a s, fin a s ≤ 1)
    (p : Prog Q R α) (s : σ) : val h fin p s ≤ 1 := mean_le _ fun _ _ => hf ..
theorem val_won (draw weak) (p : Prog (Tries.Call ℓ) Tries.Call.Reply _) (s) : val (law g W draw) (fin g weak) p (s, true) = 1 := by
  induction p generalizing s with
  | ret a => rw [val_ret]; simp [fin, boxLast, fixed_pure]
  | draw q k ih => rw [val_draw]; simp only [ih]; exact avg_const ..
  | ask x k ih =>
    rw [val_ask]
    by_cases h : ∃ r mu pick off, x = .bind r mu pick off
    · obtain ⟨r, mu, pick, off, rfl⟩ := h
      rcases bind_cases (W := W) g r mu pick off s with ⟨e, -⟩ | ⟨t, P, N, -, -, e, -⟩
      · simp only [law, e, fixed_pure, avg_pure, ih]
      · refine (e ..).trans ((mean_congr _ fun o _ => ?_).trans (mean_const _ 1))
        cases o <;> simp only [Option.elim, ih, mean_const]
    · simp only [law, other_eq draw (by simpa using h), fixed_map, avg_map]
      exact (mean_congr _ fun r _ => ih ..).trans (mean_const _ 1)
theorem exact_le (weak) (p : Prog (Tries.Call ℓ) Tries.Call.Reply _) (s) :
    val (law g W fun P => some <$> sample (each ℓ.K fun _ => nonceLaw W P)) (fin g weak) p s ≤
      val (law g W (twice ((fun x : Key × Dig => W.prf.use x.1 (.nonce x.2)) <$> sample (unif _)))) (fin g weak) p s := by
  induction p generalizing s with
  | ret a => rw [val_ret, val_ret]
  | draw q k ih => rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s
  | ask x k ih =>
    obtain ⟨s, won⟩ := s
    rw [val_ask, val_ask]
    by_cases h : ∃ r mu pick off, x = .bind r mu pick off
    · obtain ⟨r, mu, pick, off, rfl⟩ := h
      rcases bind_cases (W := W) g r mu pick off s with ⟨e, -⟩ | ⟨t, P, N, -, -, e, -⟩
      · simp only [law, e, fixed_pure, avg_pure, ih]
      · refine (e ..).trans_le (le_trans ?_ (e ..).ge)
        rw [mean_twice, fixed_map, mean_map, fixed_sample]
        refine (each_cond_le _ _ ℓ.K fun x => mean_le _ fun _ _ => val_one _ (fun _ _ => PMF.coe_le_one ..) ..).trans
          (mean_mono _ fun x _ => ?_)
        cases gather x with
        | none => exact (val_won ..).ge
        | some x => exact mean_mono _ fun y _ => ih ..
    · simp only [law, other_eq _ (by simpa using h), fixed_map, avg_map]
      exact avg_le_avg fun r _ => ih ..
def Placed (s : Tries.State ℓ) : Prop := ∀ r ∈ s.rows, ∃ j, r.1 = ℓ.place j
theorem other_keeps {x : Tries.Call ℓ} (h : ∀ r mu pick off, x ≠ .bind r mu pick off) {s : Tries.State ℓ} (hs : Placed s) :
    Leaves (fun r => Placed r.2 ∧ r.2.bound.length = s.bound.length) (Tries.answer W x s) := by
  cases x <;> simp only [Tries.answer]
  case bind => exact (h _ _ _ _ rfl).elim
  case f => exact leaves_map _ fun _ => ⟨hs, rfl⟩
  case tries => split; exact leaves_map _ fun _ => ⟨hs, rfl⟩; exact ⟨hs, rfl⟩
  case deal => show Placed _ ∧ _; split <;> exact ⟨hs, rfl⟩
  case load j e =>
    show Placed _ ∧ _; split; split
    · exact ⟨fun r hr => (List.mem_append.1 hr).elim (hs r) fun h => ⟨j, by rw [List.mem_singleton.1 h]⟩, rfl⟩
    all_goals exact ⟨hs, rfl⟩
  case sign =>
    split; split; exact ⟨hs, rfl⟩
    · exact fun _ _ => ⟨hs, List.length_set⟩
    · exact ⟨hs, rfl⟩
theorem after_keeps {s : Tries.State ℓ} (hs : Placed s) (t P N mu pick off x) :
    Leaves (fun y => Placed y.2 ∧ y.2.bound.length = s.bound.length + 1) (after s t P N mu pick off x) := by
  unfold after
  exact leaves_bind (leaves_true _) fun _ _ => And.intro hs List.length_append
theorem miss_le (j : ℕ) : (unif Strings).map (gaussianSample (32 * (ℓ.place j).V, 1) ((ℓ.place j).V, 1)) none ≤ .ofReal (void ℓ) :=
  (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal (le_ciSup (f := fun j =>
    ((unif Strings).map (gaussianSample (32 * (ℓ.place j).V, 1) ((ℓ.place j).V, 1)) none).toReal)
    ⟨1, by rintro _ ⟨j, rfl⟩; exact toReal_le_one ..⟩ j))
theorem twice_le (weak) (p : Prog (Tries.Call ℓ) Tries.Call.Reply _) {s : Tries.State ℓ} (hs : Placed s) :
    val (law g W (twice (id <$> sample (unif Strings)))) (fin g weak) p (s, false) ≤
      val (fun x s => fixed g (Tries.answer W x s)) (fun o s => fin g weak o (s, false)) p s +
        (W.qS - s.bound.length : ℕ) * (ℓ.K * .ofReal (void ℓ) ^ 2) := by
  induction p generalizing s with
  | ret a => rw [val_ret, val_ret]; exact le_self_add
  | draw q k ih =>
    rw [val_draw, val_draw]
    exact mean_le_add fun b _ => ih b hs
  | ask x k ih =>
    rw [val_ask, val_ask]
    by_cases h : ∃ r mu pick off, x = .bind r mu pick off
    · obtain ⟨r, mu, pick, off, rfl⟩ := h
      rcases bind_cases (W := W) g r mu pick off s with ⟨e, e'⟩ | ⟨t, P, N, hP, hl, e, e'⟩
      · simp only [law, e, e', fixed_pure, avg_pure, ih _ hs]
      · obtain ⟨j, hj⟩ := hs _ hP
        refine (e ..).trans_le (le_trans ?_ (add_le_add_left (e' _).ge _))
        rw [mean_twice, again_map, val_won]
        refine (each_again_le _ _ ℓ.K _).trans ?_
        rw [show W.qS - s.bound.length = W.qS - (s.bound.length + 1) + 1 by omega, Nat.cast_add, add_mul, Nat.cast_one, one_mul,
          ← add_assoc, PMF.map_id]
        refine add_le_add ?_ (by simp only at hj; subst hj; gcongr; exact miss_le j)
        rw [cond_samp]
        refine mean_le_add fun x _ => mean_le_add fun y hy => ?_
        have : Placed y.2 ∧ y.2.bound.length = s.bound.length + 1 := fixed_leaves g (P := fun y => Placed y.2 ∧
          y.2.bound.length = s.bound.length + 1) (after_keeps hs ..) y hy
        exact this.2 ▸ ih _ this.1
    · have h : ∀ r mu pick off, x ≠ .bind r mu pick off := by simpa using h
      simp only [law, other_eq _ h, fixed_map, avg_map]
      refine mean_le_add fun r hr => ?_
      have := fixed_leaves g (other_keeps h hs) r hr
      exact this.2 ▸ ih _ this.1
theorem streaming_step : Streams := fun ℓ W weak B => by
  have a : (streamed ℓ W weak).chance B ≤
      (boxBy W weak (twice ((fun x : Key × Dig => W.prf.use x.1 (.nonce x.2)) <$> sample (unif _)))).chance B := by
    rw [streamed, boxBy, chance_on, chance_on]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    simpa [lazy_pure] using lazy_le fipsLaw _ _ (pure false) 1 0 fun g => by
      rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
      simp only [fixed_run, one_mul, add_zero]
      exact (avg_le_avg fun y _ => exact_le g weak _ _).trans le_self_add
  have c : (boxBy W weak (twice (id <$> sample (unif Strings)))).chance B ≤
      (triesOpen ℓ W weak).chance B + W.qS * ℓ.K * void ℓ ^ 2 := by
    have e : (triesOpen ℓ W weak).chance B = (Game.on (V := fun _ => Out) fipsLaw ((fun y => (y.1, y.2.1)) <$> boxFirst)
      (Tries.answer W) fun o s => boxLast call weak o (s, false)).chance B := rfl
    have v : 0 ≤ void ℓ := Real.iSup_nonneg fun _ => ENNReal.toReal_nonneg
    have := (fixes _ _ _ _ _ _ _ fipsLaw boxFirst (boxAnswer W call fun _ => pure none) (boxLast call weak) B).2.2
      (play boxFirst (boxAnswer W call (twice (id <$> sample (unif Strings)))) (boxLast call weak) B)
      (play ((fun y => (y.1, y.2.1)) <$> boxFirst) (Tries.answer W) (fun o s => boxLast call weak o (s, false)) B) (pure false) 1
      (W.qS * (ℓ.K * .ofReal (void ℓ) ^ 2)) ENNReal.one_ne_top (by finiteness) fun g => by
        rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
        simp only [fixed_run, one_mul, boxFirst, fixed_map, fixed_sample, avg_map]
        refine le_trans ?_ (add_le_add_left le_self_add _)
        rw [avg_eq_mean, avg_eq_mean]
        refine mean_le_add fun y _ => ?_
        simp only [comp]
        rw [fixed_run g (Tries.answer W) fun o s => boxLast call weak o (s, false)]
        exact twice_le g weak (B y) (s := ⟨y.1, y.2, none, none, [], false, []⟩) fun _ h => by cases h
    rw [e, boxBy, chance_on, chance_on]
    simpa [lazy_pure, ENNReal.toReal_ofReal v, mul_assoc] using this
  have b : streams W.prf ((toStreams ℓ W weak).run B ()) = |_ - _| :=
    congrArg₂ (fun x y => |x - y|) (odds_streams W weak B _ _) (odds_streams W weak B (unif Strings) id)
  have := le_abs_self ((boxBy W weak (twice ((fun x : Key × Dig => W.prf.use x.1 (.nonce x.2)) <$> sample (unif _)))).chance B -
    (boxBy W weak (twice (id <$> sample (unif Strings)))).chance B)
  linarith
end Rime.Sess
