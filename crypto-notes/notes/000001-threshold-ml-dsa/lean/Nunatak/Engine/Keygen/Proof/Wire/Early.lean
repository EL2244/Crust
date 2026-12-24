import Nunatak.Engine.Keygen.Proof.Hybrids.Tie
import Common.OracleGames.Proof.WholeTop
/-! # Entries drawn early, and tables drawn whole

A *move* draws an entry of a table before it is read. Tests that moves do not change are kept by runs under a host that
commutes with the moves. Random oracles under a host may also be drawn whole at the start. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Common.Channels Hybrids MeasureTheory
open scoped ENNReal
variable {Q Z X α σ ω τ N Y J : Type} {R : Q → Type} {V : Z → Type} {RX : X → Type}

/-- The move and an answer of the host may be taken in either order. -/
def Commutes (h : (x : Q) → σ → PMF (R x × σ)) (m : σ → PMF σ) : Prop := ∀ x s (ψ : R x × σ → ℝ≥0∞),
  mean (m s) (fun s' => mean (h x s') ψ) = mean (h x s) fun r => mean (m r.2) fun s' => ψ (r.1, s')
theorem Commutes.run {h : (x : Q) → σ → PMF (R x × σ)} {m : σ → PMF σ} (c : Commutes h m) (p : Prog Q R α)
    (φ : α × σ → ℝ≥0∞) (hφ : ∀ a s, φ (a, s) = mean (m s) fun s' => φ (a, s')) (s : σ) :
    mean (lawWith h p s) φ = mean (m s) fun s' => mean (lawWith h p s') φ := by
  induction p using Prog.induction_do generalizing s with
  | hp a => simpa only [mean_lawWith_pure] using hφ a s
  | hs β l k ih =>
    simp only [mean_lawWith_sample_seq]
    rw [mean_comm]; exact mean_congr _ fun b _ => ih b s
  | hc x k ih =>
    simp only [mean_lawWith_call_seq]
    rw [c]; exact mean_congr _ fun r _ => ih r.1 r.2
variable {o : (x : Z) → ω → PMF (V x × ω)} {g : (y : X) → τ → PMF (RX y × τ)}
theorem Commutes.left {m : ω → PMF ω} (c : Commutes o m) : Commutes (both o g) fun u => (m u.1).map (·, u.2) := by
  rintro (x | y) u ψ <;> simp only [both, mean_map]
  · exact c x u.1 fun r => ψ (r.1, r.2, u.2)
  · exact mean_comm ..
theorem Commutes.right {m : τ → PMF τ} (c : Commutes g m) : Commutes (both o g) fun u => (m u.2).map (u.1, ·) := by
  rintro (x | y) u ψ <;> simp only [both, mean_map]
  · exact mean_comm ..
  · exact c y u.2 fun r => ψ (r.1, u.1, r.2)
/-- The table with the value `v` at `x`. -/
def put (T : N → Option Y) (x : N) (v : Y) : N → Option Y := update T x (some v)
theorem put_self (T : N → Option Y) (x : N) (v : Y) : put T x v x = some v := update_self ..
theorem put_ne {T : N → Option Y} {x z : N} {v : Y} (h : z ≠ x) : put T x v z = T z := update_of_ne h ..
theorem upd_self {β : α → Type} {_ : DecidableEq α} (f : (a : α) → β a) (a : α) (b : β a) : update f a b a = b := update_self ..
theorem upd_ne {β : α → Type} {_ : DecidableEq α} {f : (a : α) → β a} {a a' : α} {b : β a'} (h : a ≠ a') :
    update f a' b a = f a := update_of_ne h ..
variable [Fintype Y] [Nonempty Y]
theorem peek_new {T : N → Option Y} {x : N} (e : T x = none) : peek T x = (unif Y).map fun y => (y, put T x y) := peek_none e
/-- Draws the entry at `x` if the table lacks it. -/
def draws (x : N) (T : N → Option Y) : PMF (N → Option Y) := (peek T x).map (·.2)
theorem commutes_peek {A : Q → Type} (ix : Q → N) (f : (y : Q) → Y → A y) (x : N) :
    Commutes (R := A) (fun y T => (peek T (ix y)).map fun r => (f y r.1, r.2)) (draws x) := by
  intro y T ψ
  simp only [draws, mean_map]
  by_cases e : x = ix y
  · subst e
    refine mean_congr _ fun r hr => ?_
    rw [peek_some (show r.2 (ix y) = some r.1 by rw [(mem_peek hr).1, update_self]), mean_pure, mean_pure]
  · exact peek_comm T e fun _ k T => ψ (f y k, T)
theorem commutes_tabled (x : N) : Commutes (R := fun _ => Y) tabled (draws x) := by
  intro y T ψ
  have := commutes_peek (A := fun _ => Y) id (fun _ v => v) x y T ψ
  simpa only [id, mean_map, tabled] using this
theorem commutes_keyed {A W : Type} (F : Y → A → W) (x : N) : Commutes (R := fun _ => W) (keyed F) (draws x) :=
  commutes_peek (A := fun _ : N × A => W) Prod.fst (fun y k => F k y.2) x
/-- The table with the values `a` at the points `ix j`. -/
def putAll (T : N → Option Y) (ix : J → N) (S : Finset J) (a : J → Y) : N → Option Y :=
  fun x => if h : ∃ j ∈ S, ix j = x then some (a h.choose) else T x
omit [Fintype Y] [Nonempty Y] in
theorem putAll_at (T : N → Option Y) {ix : J → N} (inj : Injective ix) {S : Finset J} (a : J → Y) {j : J} (hj : j ∈ S) :
    putAll T ix S a (ix j) = some (a j) := by
  have h : ∃ j' ∈ S, ix j' = ix j := ⟨j, hj, rfl⟩
  rw [putAll, dif_pos h, inj h.choose_spec.2]
omit [Fintype Y] [Nonempty Y] in
theorem putAll_off (T : N → Option Y) {ix : J → N} {S : Finset J} (a : J → Y) {x : N} (h : ∀ j ∈ S, ix j ≠ x) :
    putAll T ix S a x = T x := dif_neg fun ⟨j, hj, e⟩ => h j hj e
/-- **Many entries drawn at once.** -/
theorem early_many [Fintype (J → Y)] {ψ : (N → Option Y) → ℝ≥0∞} (hψ : ∀ x T, ψ T = mean (draws x T) ψ) {ix : J → N}
    (inj : Injective ix) {T : N → Option Y} (hT : ∀ j, T (ix j) = none) (S : Finset J) :
    ψ T = mean (unif (J → Y)) fun a => ψ (putAll T ix S a) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [← mean_const (unif (J → Y)) (ψ T)]
    exact mean_congr _ fun a _ => congrArg ψ (funext fun x => (putAll_off T a fun _ h => absurd h (Finset.notMem_empty _)).symm)
  | insert j S hj ih =>
    have swap : Involutive fun y : Y × (J → Y) => (y.2 j, update y.2 j y.1) := fun y => by simp
    have e := mean_unif_equiv swap.toPerm fun y => ψ (putAll T ix (insert j S) y.2)
    rw [mean_unif_prod, mean_unif_prod] at e
    simp only [mean_const] at e
    rw [ih, ← e, mean_comm]
    refine mean_congr _ fun a _ => ?_
    have off : ∀ j' ∈ S, ix j' ≠ ix j := fun j' h e => hj (inj e ▸ h)
    rw [hψ (ix j), draws, peek_none ((putAll_off T a off).trans (hT j)), mean_map, mean_map]
    refine mean_congr _ fun v _ => congrArg ψ (funext fun x => ?_)
    show update (putAll T ix S a) (ix j) (some v) x = putAll T ix (insert j S) (update a j v) x
    by_cases h : ∃ j' ∈ insert j S, ix j' = x
    · obtain ⟨j', h, rfl⟩ := h
      rw [putAll_at T inj _ h]
      rcases Finset.mem_insert.1 h with rfl | h'
      · rw [update_self, update_self]
      · rw [update_of_ne (off j' h'), putAll_at T inj _ h', update_of_ne fun e : j' = j => hj (e ▸ h')]
    · push Not at h
      rw [putAll_off T _ h, update_of_ne (h j (by simp)).symm, putAll_off T _ fun j' h' => h j' (by simp [h'])]

/-! ## Tables drawn whole -/

theorem mean_abs {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ)
    (e : ∀ x s, (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (p : Prog Q R α) (s : σ) (φ : α → ℝ≥0∞) :
    mean (lawWith h p s) (fun r => φ r.1) = mean (lawWith h' p (abs s)) fun r => φ r.1 := by
  rw [← lawWith_abs abs e, mean_map]

/-- The mean over tables drawn whole. -/
def whole' (ν : (z : Z) → PMF (V z)) (f : ((z : Z) → V z) → ℝ≥0∞) : ℝ≥0∞ :=
  letI : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  ∫⁻ T, f T ∂Measure.infinitePi fun z => (ν z).toMeasure
theorem whole_le (ν : (z : Z) → PMF (V z)) {f f' : ((z : Z) → V z) → ℝ≥0∞} {ε : ℝ≥0∞} (h : ∀ T, f T ≤ f' T + ε) :
    whole' ν f ≤ whole' ν f' + ε := by
  letI : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]; rfl
/-- The oracles as fixed functions. -/
def fixedAt (T : (z : Z) → V z) (z : Z) (u : Unit) : PMF (V z × Unit) := .pure (T z, u)
theorem wins_whole₀ [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (q : Prog Z V Prop) :
    wins (ro ν) q (fun _ => none) = whole' ν fun T => wins (fixedAt T) q () := by
  letI : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have fix (T : (z : Z) → V z) (q : Prog Z V Prop) : wins (fixedAt T) q () = mean (fixed T q) ind := by
    induction q with
    | ret a => rw [wins_ret]; exact (mean_pure _ _).symm
    | draw l k ih => rw [wins_draw]; exact (mean_congr _ fun b _ => ih b).trans (mean_bind _ _ _).symm
    | ask x k ih => rw [wins_ask, fixedAt, mean_pure]; exact ih _
  simp only [fix]
  refine Eq.trans ?_ (drawn Z Prop V ν q ind)
  show _ = mean (lazy ν _ _) ind
  rw [lazy_eq_lawWith, mean_map]; rfl
theorem wins_whole [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (g : (y : X) → τ → PMF (RX y × τ))
    (p : Prog (Z ⊕ X) (Two V RX) Prop) (t : τ) :
    wins (both (ro ν) g) p (fun _ => none, t) = whole' ν fun T => wins (both (fixedAt T) g) p ((), t) := by
  let k : (x : Z ⊕ X) → τ → Prog Z V (Two V RX x × τ) := fun
    | .inl z, t => (·, t) <$> call z
    | .inr y, t => sample (g y t)
  have side {ω : Type} (o : (z : Z) → ω → PMF (V z × ω)) (w : ω) :
      wins (both o g) p (w, t) = wins o (Prod.fst <$> p.serve k t) w := by
    rw [wins_serve, wins, wins, show (w, t) = Prod.swap (t, w) from rfl,
      ← lawWith_abs (h := under o k) (h' := both o g) Prod.swap ?_ p (t, w), mean_map]
    rintro (z | y) u <;> simp only [under, k, both, lawWith_map, lawWith_call, lawWith_sample, PMF.map_comp] <;> rfl
  simp only [side, wins_whole₀]
theorem wins_fold (T : (z : Z) → V z) (p : Prog (Z ⊕ X) (Two V RX) Prop) : ∃ q : Prog X RX Prop,
    ∀ (τ : Type) (g : (y : X) → τ → PMF (RX y × τ)) (t : τ), wins (both (fixedAt T) g) p ((), t) = wins g q t := by
  refine ⟨p.via fun | .inl z => pure (T z) | .inr y => call y, fun τ g t => ?_⟩
  unfold wins
  rw [lawWith_via]
  refine mean_abs Prod.snd ?_ p ((), t) ind
  rintro (z | y) u <;> simp only [both, fixedAt, PMF.pure_map, lawWith_pure, lawWith_call, PMF.map_comp]
  exact PMF.map_id _
theorem tabled_eq : tabled (N := N) (Y := Y) = ro fun _ => unif Y := by
  funext x T
  cases e : T x with
  | some v => rw [ro_some _ e, tabled, peek_some e]
  | none => rw [ro_none _ e, tabled, peek_none e]
/-- The oracles and a random function beside a third host, drawn whole. -/
theorem whole_three [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (g : (y : X) → τ → PMF (RX y × τ))
    (p : Prog (Z ⊕ N ⊕ X) (Two V (Two (fun _ => Y) RX)) Prop) (t : τ) :
    wins (both (ro ν) (both (V := fun _ => Y) tabled g)) p (fun _ => none, fun _ => none, t) =
      whole' ν fun T => whole' (fun _ : N => unif Y) fun U => wins (both (fixedAt T) (both (fixedAt U) g)) p ((), (), t) := by
  rw [wins_whole]
  refine congrArg _ (funext fun T => ?_)
  obtain ⟨q, e⟩ := wins_fold T p
  simp only [e, tabled_eq, wins_whole]
theorem whole_two [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog (Z ⊕ N) (Two V fun _ => Y) Prop) :
    wins (both (ro ν) (tabled (Y := Y))) p (fun _ => none, fun _ => none) =
      whole' ν fun T => whole' (fun _ : N => unif Y) fun U => wins (both (fixedAt T) (fixedAt U)) p ((), ()) := by
  rw [wins_whole]
  refine congrArg _ (funext fun T => ?_)
  obtain ⟨q, e⟩ := wins_fold T p
  simp only [e, tabled_eq, wins_whole₀]

end Nunatak.Engine.Keygen.Wire
