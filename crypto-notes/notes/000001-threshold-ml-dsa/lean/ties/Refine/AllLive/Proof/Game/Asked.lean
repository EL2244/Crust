import Refine.AllLive.Proof.Game
import Refine.AllLive.Statement.Asked
/-! # Calls of the hash of a dealing meet the dealer's bytes with a small chance -/
noncomputable section
namespace AllLive.Tie
open Classical Function MeasureTheory
open Common hiding fixed
open AllLive (State Req Ora rows shown)
open scoped ENNReal
variable {Y : Setup} {α : Type} (g : Y.Tables) (seeds : Y.r.Party → Dig) (F : α → State Y.G → PMF Bool) (ek) (d : Y.Dealings) (e : Coins Y)

abbrev Asking (Y : Setup) (α : Type) :=
  Prog ((Dig × (Y.r.Party → Rime.B 1568)) ⊕ (Ora Y.r Y.φ.kem ⊕ Move Y)) (Two (fun _ => Dig) (Replies Y)) α
/-- The chance of a win from the notes t and the state m on, if the calls read d and the dealer reads e. -/
def rest (p : Asking Y α) (d : Y.Dealings) (t : Notes Y.r) (m : State Y.G) : ℝ≥0∞ :=
  ending g seeds (fun z : α × Notes Y.r => F z.1) ((p.via fun | .inl z => pure (d z.1 z.2) | .inr y => call y).serve (front ek) t) e m true
theorem ending_bind {β γ : Type} (G : γ → State Y.G → PMF Bool) (p : Below Y β) (f : β → Below Y γ) (m) :
    ending g seeds G (p.bind f) e m = ending g seeds (fun b m' => ending g seeds G (f b) e m') p e m := by
  induction p generalizing m with
  | ret a => exact (ending_ret g seeds (fun b m' => ending g seeds G (f b) e m') a e m).symm
  | draw l k ih => rw [Prog.bind, ending_draw, ending_draw]; exact congrArg _ (funext fun b => ih b m)
  | ask x k ih =>
    rcases x with z | x
    · exact ih _ m
    · rw [Prog.bind, ending_ask, ending_ask]; exact congrArg _ (funext fun y => ih _ _)
theorem mean_sum {β : Type} (l : PMF β) (u : Dig → β → ℝ≥0∞) (v : β → ℝ≥0∞) (c n : ℝ≥0∞) (h : ∀ b ∈ l.support, ∑ s, u s b ≤ c * v b + n) :
    ∑ s, ∑' b, l b * u s b ≤ c * ∑' b, l b * v b + n := by
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  calc ∑' b, ∑ s, l b * u s b ≤ ∑' b, (c * (l b * v b) + l b * n) := ENNReal.tsum_le_tsum fun b => by
        by_cases hb : b ∈ l.support
        · rw [← Finset.mul_sum, mul_left_comm, ← mul_add]; exact mul_le_mul_right (h b hb) _
        · simp [show l b = 0 from by simpa using hb]
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, l.tsum_coe, one_mul]
theorem met (p : Asking Y α) : ∀ n t m, Law.Calls Sum.isLeft p n →
    ∑ s, rest g seeds F ek e p (update d s e) t m ≤ Fintype.card Dig * rest g seeds F ek e p d t m + n := by
  induction p with
  | ret a => exact fun n t m _ => (Finset.sum_const (rest g seeds F ek e (.ret a) d t m)).trans_le (by simp)
  | draw l k ih =>
    intro n t m c
    simp only [rest, Prog.via, Prog.serve, ending_draw, PMF.bind_apply]
    exact mean_sum l _ _ _ _ fun b hb => ih b n t m (c b hb)
  | ask x k ih =>
    intro n t m c
    rcases x with z | y
    · obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := c.1; simp at this; omega⟩
      calc ∑ s, rest g seeds F ek e (k (update d s e z.1 z.2)) (update d s e) t m
          ≤ ∑ s, (rest g seeds F ek e (k (d z.1 z.2)) (update d s e) t m + if s = z.1 then 1 else 0) := Finset.sum_le_sum fun s _ => by
            split
            · exact (PMF.coe_le_one _ _).trans le_add_self
            · rw [update_of_ne (Ne.symm ‹_›), add_zero]
        _ ≤ _ := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Nat.cast_succ, ← add_assoc]
            exact add_le_add_left (ih _ n t m (c.2 _)) _
    · have step (d : Y.Dealings) : rest g seeds F ek e (.ask (.inr y) k) d t m = ∑' r, (below g (front ek y t) (seeds, e, m)) r *
          rest g seeds F ek e (k r.1.1) d r.1.2 r.2.2.2 :=
        (congrFun (congrArg DFunLike.coe (ending_bind g seeds e _ (front ek y t) _ m)) true).trans (PMF.bind_apply ..)
      simp only [step]
      exact mean_sum _ _ _ _ _ fun r _ => ih _ n _ _ (c.2 _)

abbrev Cell (Y : Setup) := Dig × (Y.r.Party → Rime.B 1568)
/-- The table that agrees with the cells drawn so far, and else with d. -/
def laid (d : Y.Dealings) (T : Tab fun _ : Cell Y => Dig) : Y.Dealings := fun s ek => (T (s, ek)).getD (d s ek)
def turned : (x : Cell Y ⊕ (Ora Y.r Y.φ.kem ⊕ Move Y)) → Prog ((Ora Y.r Y.φ.kem ⊕ Move Y) ⊕ Cell Y) (Two (Replies Y) fun _ => Dig)
    (Two (fun _ => Dig) (Replies Y) x)
  | .inl z => call (Sum.inr z) | .inr y => call (Sum.inl y)
def kept (p : Asking Y α) (T : Tab fun _ : Cell Y => Dig) : Prog (Ora Y.r Y.φ.kem ⊕ Move Y) (Replies Y) α :=
  Prod.fst <$> (p.via turned).serve (keeps fun _ => unif Dig) T
def put (T : Tab fun _ : Cell Y => Dig) (z : Cell Y) (v : Dig) : Tab fun _ : Cell Y => Dig :=
  @update _ _ (fun a b => Classical.propDecidable (a = b)) T z (some v)
theorem laid_update (d : Y.Dealings) (T : Tab fun _ : Cell Y => Dig) (z : Cell Y) (v) (h : T z = none) :
    laid d (put T z v) = laid (update d z.1 (update (d z.1) z.2 v)) T := funext₂ fun s ek => by
  by_cases c : (s, ek) = z
  · subst c; simp [laid, put, h]
  · rw [laid, laid, show put T z v (s, ek) = T (s, ek) from dif_neg c]
    by_cases c1 : s = z.1
    · subst c1; rw [update_self, update_of_ne fun e => c (Prod.ext rfl e)]
    · rw [update_of_ne c1]
theorem redraw {β : Type} (z : Cell Y) (G : Y.Dealings → PMF β) : ((unif Dig).bind fun v => (unif Y.Dealings).bind fun d =>
    G (update d z.1 (update (d z.1) z.2 v))) = (unif Y.Dealings).bind G := by
  simp only [fun v => (Reprogram.unif_update z.1 fun d : Y.Dealings => G (update d z.1 (update (d z.1) z.2 v))).symm, update_self, update_idem]
  rw [← Reprogram.unif_update z.1 G, ← Reprogram.unif_update z.2 fun e : Coins Y => (unif Y.Dealings).bind fun d => G (update d z.1 e)]
theorem kept_ending (p : Asking Y α) : ∀ T t m, ending g seeds (fun z : α × Notes Y.r => F z.1) ((kept p T).serve (front ek) t) e m =
    (unif Y.Dealings).bind fun d => ending g seeds (fun z : α × Notes Y.r => F z.1)
      ((p.via fun | .inl z => pure (laid d T z.1 z.2) | .inr y => call y).serve (front ek) t) e m := by
  induction p with
  | ret a => exact fun T t m => (PMF.bind_const _ _).symm
  | draw l k ih =>
    intro T t m
    refine (ending_draw ..).trans ((congrArg l.bind (funext fun b => ih b T t m)).trans ((PMF.bind_comm ..).trans ?_))
    exact congrArg _ (funext fun d => (ending_draw ..).symm)
  | ask x k ih =>
    intro T t m
    rcases x with z | y
    · cases h : T z with
      | some v =>
        rw [show kept (.ask (.inl z) k) T = kept (k v) T by simp only [kept, Prog.via, turned, call, Prog.bind, Prog.serve, keeps, h]; rfl, ih]
        exact congrArg _ (funext fun d => by rw [show v = laid d T z.1 z.2 by simp [laid, h]]; rfl)
      | none =>
        rw [show kept (.ask (.inl z) k) T = .draw (unif Dig) fun v => kept (k v) (put T z v) by
          simp only [kept, Prog.via, turned, call, Prog.bind, Prog.serve, keeps, h]; rfl]
        refine (ending_draw ..).trans ?_
        rw [← redraw z]
        refine congrArg _ (funext fun v => (ih v _ t m).trans (congrArg _ (funext fun d => ?_)))
        rw [laid_update d T z v h]
        have : laid (update d z.1 (update (d z.1) z.2 v)) T z.1 z.2 = v := by simp [laid, h]
        exact congrArg (fun u => ending g seeds _ (((k u).via _).serve (front ek) t) e m) this.symm
    · have step (f : Replies Y y → Prog (Ora Y.r Y.φ.kem ⊕ Move Y) (Replies Y) α) :
          ending g seeds (fun z : α × Notes Y.r => F z.1) ((Prog.ask y f).serve (front ek) t) e m = (below g (front ek y t) (seeds, e, m)).bind
            fun r => ending g seeds (fun z : α × Notes Y.r => F z.1) ((f r.1.1).serve (front ek) r.1.2) e r.2.2.2 :=
        ending_bind g seeds e _ (front ek y t) _ m
      refine (step fun r => kept (k r) T).trans ?_
      simp only [ih]
      rw [PMF.bind_comm]
      refine congrArg (unif Y.Dealings).bind (funext fun d => ?_)
      exact (step fun r => (k r).via fun | .inl z => pure (laid d T z.1 z.2) | .inr y => call y).symm
theorem kept_calls (o : Ora Y.r Y.φ.kem ⊕ Move Y → Bool) (p : Asking Y α) : ∀ T n,
    (∀ d, Law.Calls o (p.via fun | .inl z => pure (laid d T z.1 z.2) | .inr y => call y) n) → Law.Calls o (kept p T) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw l k ih => exact fun T n c b hb => ih b T n fun d => c d b hb
  | ask x k ih =>
    intro T n c
    rcases x with z | y
    · cases h : T z with
      | some v =>
        rw [show kept (.ask (.inl z) k) T = kept (k v) T by simp only [kept, Prog.via, turned, call, Prog.bind, Prog.serve, keeps, h]; rfl]
        exact ih v T n fun d => by have := c d; rwa [show v = laid d T z.1 z.2 by simp [laid, h]]
      | none =>
        rw [show kept (.ask (.inl z) k) T = .draw (unif Dig) fun v => kept (k v) (put T z v) by
          simp only [kept, Prog.via, turned, call, Prog.bind, Prog.serve, keeps, h]; rfl]
        refine fun v _ => ih v _ n fun d => ?_
        have := c (update d z.1 (update (d z.1) z.2 v))
        rw [laid_update d T z v h]
        have e : laid (update d z.1 (update (d z.1) z.2 v)) T z.1 z.2 = v := by simp [laid, h]
        exact (congrArg (fun u => Law.Calls o ((k u).via _) n) e).mp this
    · exact ⟨(c 0).1, fun r => ih r T _ fun d => (c d).2 r⟩
theorem alone_eq (B : Asker Y) (i) : B.alone i = kept (B i) fun _ => none :=
  congrArg (fun h => aside (fun _ : Cell Y => unif Dig) ((B i).via h)) (funext fun x => by cases x <;> rfl)
theorem alone_ending (B : Asker Y) : ending g seeds (judged g) (toModel B.alone ek) e State.start =
    (unif Y.Dealings).bind fun d => ending g seeds (judged g) (toModel (B.on d) ek) e State.start := by
  have tail (A : Player Y) : ending g seeds (judged g) (toModel A ek) e State.start =
      ending g seeds (fun z : (Bytes × Bytes × Bytes) × Notes Y.r => judged g (z.1.1, z.1.2.1, Fips204.decodeSig z.1.2.2))
        ((A fun i => (ek i).map bs).serve (front ek) ⟨false, none, fun _ => false, [], []⟩) e State.start :=
    (ending_bind g seeds e _ _ _ _).trans (congrArg (ending g seeds · _ e _) (funext₂ fun z m => ending_ret ..))
  rw [tail, alone_eq, kept_ending g seeds (fun o : Bytes × Bytes × Bytes => judged g (o.1, o.2.1, Fips204.decodeSig o.2.2)) ek e]
  refine congrArg (unif Y.Dealings).bind (funext fun d => ?_)
  rw [tail, show laid d (fun _ => none) = d from rfl]
  rfl

theorem asked_of (h : Refines) : Asked := fun Y K B n hr hB => by
  have card : (Fintype.card Dig : ℝ≥0∞) = 2 ^ 512 := by
    rw [show Fintype.card Dig = 256 ^ 64 by simp, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  have each (g) : played K B.on g ≤ wins K B.alone g + n / 2 ^ 512 := by
    have M := fun d => (let ⟨R, _, M, _⟩ := @h Y.φ (K.O g d) (K.X g d) (K.runs g d); ⟨R, M⟩ : ∃ R, Claims (X := K.X g d) Y.φ (K.O g d) R)
    have lift {β : Type} (l : PMF β) {u v : β → PMF Bool} (k : ∀ b, u b true ≤ v b true + n / 2 ^ 512) :
        l.bind u true ≤ l.bind v true + n / 2 ^ 512 := by
      rw [PMF.bind_apply, PMF.bind_apply]
      refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (k b) _).trans_eq ?_
      simp only [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [wins, played_eq K g M hr, played_eq K g M hr]
    refine lift _ fun seeds => ?_
    let ek := shown (G := Y.G) (ekOf seeds)
    let W (d : Y.Dealings) (e : Coins Y) := ending g seeds (judged g) (toModel (B.on d) ek) e State.start
    have w (d e) : W d e true = rest g seeds (fun o => judged g (o.1, o.2.1, Fips204.decodeSig o.2.2)) ek e (B fun i => (ek i).map bs) d
        ⟨false, none, fun _ => false, [], []⟩ State.start :=
      congrArg (fun p : PMF Bool => p true) ((ending_bind g seeds e _ _ _ _).trans (congrArg (ending g seeds · _ e _)
        (funext₂ fun z m => ending_ret ..)))
    have left : ((unif Dig).bind fun raw => (unif Y.Dealings).bind fun d => W d (d raw)) =
        (unif (Coins Y)).bind fun e => (unif Y.Dealings).bind fun d => (unif Dig).bind fun raw => W (update d raw e) e := by
      simp only [fun raw => (Reprogram.unif_update raw fun d : Y.Dealings => W d (d raw)).symm, update_self]
      rw [PMF.bind_comm]
      exact congrArg _ (funext fun e => PMF.bind_comm ..)
    have right : ((unif Dig).bind fun raw => (unif Y.Dealings).bind fun d =>
        ending g seeds (judged g) (toModel B.alone ek) (d raw) State.start) =
        (unif (Coins Y)).bind fun e => (unif Y.Dealings).bind fun d => W d e := by
      simp only [fun raw => unif_at raw fun e : Coins Y => ending g seeds (judged g) (toModel B.alone ek) e State.start, PMF.bind_const]
      exact congrArg (unif (Coins Y)).bind (funext fun e => alone_ending g seeds ek e B)
    show (PMF.bind _ fun raw => PMF.bind _ fun d => W d (d raw)) true ≤ _
    rw [left, right]
    refine lift _ fun e => lift _ fun d => ?_
    rw [PMF.bind_apply, tsum_fintype]
    simp only [unif_apply, ← Finset.mul_sum, w]
    refine (mul_le_mul_right (met g seeds _ ek d e _ n _ _ (hB _)) _).trans_eq ?_
    rw [mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul, card, ENNReal.div_eq_inv_mul]
  refine ⟨each, ?_, fun q M c => ⟨fun i => alone_eq B i ▸ kept_calls _ (B i) _ _ fun d => (c d).1 i,
    fun i => alone_eq B i ▸ kept_calls _ (B i) _ _ fun d => (c d).2 i⟩⟩
  let μ : Measure Y.Tables := Measure.infinitePi fun z => (Ora.law z).toMeasure
  have fin : (n / 2 ^ 512 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have one : (⨅ (u : Y.Tables → ℝ≥0∞) (_ : Measurable u) (_ : wins K B.alone ≤ u), ∫⁻ g, u g ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [μ]) (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le _ fun g => PMF.coe_le_one _ _)))
  rw [chance, above, above, show (n / 2 ^ 512 : ℝ) = (n / 2 ^ 512 : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add one fin]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨one, fin⟩) ?_
  simp only [ENNReal.iInf_add]
  refine le_iInf fun u => le_iInf fun mu => le_iInf fun le => iInf_le_of_le (fun g => u g + n / 2 ^ 512)
    (iInf_le_of_le (mu.add_const _) (iInf_le_of_le (fun g => (each g).trans (add_le_add_left (le g) _)) ?_))
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
theorem askedNumbers_of (asked : Asked) (numbers : WithNumbers) : AskedNumbers :=
  fun φ C qc qs K B S n q M hn n96 h1 h2 h3 h4 h5 h6 h7 h8 h9 a1 a2 a3 a4 => by
  obtain ⟨-, h, c⟩ := asked _ K B n (by simp [rows]) hn
  have w := numbers φ C qc qs K B.alone S q M h1 h2 h3 h4 h5 h6 (c q M h7) h8 h9 a1 a2 a3 a4
  have : (n : ℝ) / 2 ^ 512 ≤ 1 / 2 ^ 416 := by
    have : (n : ℝ) ≤ 2 ^ 96 := by exact_mod_cast n96
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (n : ℝ) * 2 ^ 416 ≤ 2 ^ 96 * 2 ^ 416 := by gcongr
      _ = 1 * 2 ^ 512 := by rw [← pow_add, one_mul]
  linarith
end AllLive.Tie
