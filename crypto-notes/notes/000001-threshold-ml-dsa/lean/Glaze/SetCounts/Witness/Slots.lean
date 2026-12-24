import Glaze.SetCounts.Proof.Slots
/-! # Runs on both hosts, and three premises dropped -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts.Witness
open Common Finset Function Classical Matrix MeasureTheory
open JointTest (Chal)
open Glaze.Game.Joined.Counted (power)
open scoped ENNReal
variable {n : ℕ} {W : Type} [AddCommGroup W] [Fintype W] {F : Frame n W}

/-- An attempt on `c` whose first round stops. -/
def free (c : Chal) : Attempt n W Unit := ⟨c, 0, 0, .pure (), fun _ _ => True⟩
/-- Starts a block, arms one attempt, asks for its release, and goes on with both replies. -/
def once {α : Type} (l : F.Lane) (t : ℕ) (v : Vec n ℝ) (c : Chal) (f : Option (W × Unit) → Option (Vec n ℤ) → Player F Unit α) : Player F Unit α :=
  .ask (.start l t v) fun _ => .ask (.arm l (free c)) fun r => .ask (.release l 0) (f r)
/-- The same `k` times, and then one more start. -/
def again (l : F.Lane) (t : ℕ) (v : Vec n ℝ) (c : Chal) : ℕ → Player F Unit Unit
  | 0 => .ask (.start l t v) fun _ => .ret ()
  | k + 1 => once l t v c fun _ _ => again l t v c k
/-- Starts a block at each place of a list. -/
def opens (t : ℕ) (v : Vec n ℝ) : List F.Lane → Player F Unit Unit
  | [] => .ret ()
  | l :: L => .ask (.start l t v) fun _ => opens t v L
/-- The chance of a true value in the first half, and the bound of Lemma 4 (a) on it from the account `P`. -/
def early (s : Vec n ℤ) (p : Player F Unit Prop) : ℝ≥0∞ := mean (lawWith (firstHalf s) p .empty) fun r => ind r.1
def bounded (s : Vec n ℤ) (p : Player F Unit Prop) : ℝ≥0∞ := ∫⁻ V, fromCopy (fun c => F.image (scale c s)) (fun a b => .ofReal (F.smooth ^ b.paid) * ind a) p V ∂F.copy s

variable {b : Book F Unit} {l : F.Lane} {t : ℕ} {v : Vec n ℝ} {c : Chal}
theorem free_one : (free c : Attempt n W Unit).plain.toOuterMeasure {r | (free c : Attempt n W Unit).stop r.1 r.2} = 1 := by rw [← mean_ind]; simp [free, ind, mean_const]
theorem arms_eq (low : F.chance ≤ 1) {B} (e : b.held l = some B) (hc : ∀ j, power c j ≤ F.peak) : b.arms l (free c) = some B :=
  Option.filter_eq_some_iff.2 ⟨e, @decide_eq_true _ (_) ⟨hc, low.trans free_one.ge⟩⟩
theorem releases_eq (B w) (h : F.tests → ∀ k, l = .inl k → ∀ r, b.spent k.1 r + power c r ≤ F.bound) :
    (b.armed l B (free c) w).releases l 0 = some ({ B with armed := (free c, w) :: B.armed }, free c, w) := by
  simp only [Book.releases, Book.armed, update_self, Option.bind_eq_bind, Option.bind_some, List.getElem?_cons_zero]
  exact if_pos h
/-- **A run through a release.** If the block may start and the challenge lies under the peak and under `U`, both hosts arm the attempt and release it for certain. -/
theorem through (fit : F.Fits) (low : F.chance ≤ 1) (tests : F.tests) (st : (Book.empty : Book F Unit).Starts l t v) (hc : ∀ j, power c j ≤ F.peak ∧ power c j ≤ F.bound) (s ct V) :
    let p : Player F Unit Prop := once l t v c fun r z => .ret (r ≠ none ∧ z ≠ none)
    early s p = 1 ∧ fromCopy ct (fun a _ => ind a) p V = 1 := by
  intro p
  obtain ⟨B, e⟩ := started_some (Book.empty : Book F Unit) l t v
  have a := arms_eq low e fun j => (hc j).1
  have r (w) := releases_eq (b := Book.empty.started l t v) (l := l) (c := c) B w fun _ _ _ j => (zero_add _).trans_le (hc j).2
  have psd := ((within_empty fit).started fit st e).2.psd fit
  constructor
  · simp only [early, p, once, lawWith, firstHalf, mean_bind, mean_pure', if_pos st, a, r, Option.elim_some, mean_map', mean_pure]
    simp [ind, mean_const]
  · simp only [fromCopy, p, once, slots, if_pos st, e, a, r, Option.elim_some, if_pos psd]
    simp [ind, mean_const]
/-- **Control on the floor.** A test that names one image passes with chance `1/|W|`. A floor above this refuses it in each state, so the hosts give no vector for a named image. -/
theorem named_refused (h : (Fintype.card W : ℝ≥0∞)⁻¹ < F.chance) (b : Book F Unit) (l c) (w₀ : W) : let x : Attempt n W Unit := ⟨c, 0, 0, .pure (), fun w _ => w = w₀⟩
    x.plain.toOuterMeasure {r | x.stop r.1 r.2} = (Fintype.card W : ℝ≥0∞)⁻¹ ∧ b.arms l x = none := by
  intro x
  have rare : x.plain.toOuterMeasure {r | x.stop r.1 r.2} = (Fintype.card W : ℝ≥0∞)⁻¹ := by
    rw [← mean_ind, mean_plain]
    simp only [x, ind, many]
    simp
    all_goals (rw [Finset.sum_eq_single w₀] <;> simp_all)
  refine ⟨rare, ?_⟩
  rw [Book.arms, Option.filter_eq_none_iff]
  exact fun B _ k => h.not_ge (rare ▸ (@of_decide_eq_true _ (_) k).2)
/-- **Control on smoothing.** If the map to images is zero, a player wins with a positive chance in the first half, and the bound of Lemma 4 (a) is zero. -/
theorem smooth_needed [Nontrivial W] (fit : F.Fits) (low : F.chance ≤ 1) (zero : F.image = 0) (s) : ∃ p, 0 < early (F := F) s p ∧ bounded s p = 0 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have st : (Book.empty : Book F Unit).Starts (.inr 0) 1 ((1 - F.η)⁻¹ • F.floor) :=
    ⟨rfl, le_rfl, by rw [smul_inv_smul₀ (sub_pos.2 fit.2.2.2.2.2.2.2.2.2.2.1).ne'], fun _ h => by cases h⟩
  obtain ⟨B, e⟩ := started_some (Book.empty : Book F Unit) (.inr 0) 1 ((1 - F.η)⁻¹ • F.floor)
  have a := arms_eq (c := 0) low e fun j => by simpa [power] using fit.2.2.2.2.2.2.2.2.1.le
  refine ⟨.ask (.start (.inr 0) 1 ((1 - F.η)⁻¹ • F.floor)) fun _ => .ask (.arm (.inr 0) (free 0)) fun r => .ret (r = some (w, ())), ?_, ?_⟩
  · simp only [early, lawWith, firstHalf, mean_bind, mean_pure', if_pos st, a, Option.elim_some, mean_map', mean_pure, Option.some.injEq, mean_ind_eq]
    rw [given_apply (by rw [free_one]; exact one_ne_zero), free_one, if_pos (by trivial), inv_one, mul_one, PMF.apply_pos_iff]
    exact (PMF.mem_support_bind_iff ..).2 ⟨w, by simp, (PMF.mem_support_bind_iff ..).2 ⟨(), (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  · simp only [bounded, fromCopy, slots, if_pos st, a, Option.elim_some, Block.last, zero]
    simp [free, ind, hw.symm, mean_const]
theorem again_zero (low : F.chance ≤ 1) (tests : F.tests = false) (hc : ∀ j, power c j ≤ F.peak) (ct g) {B₀ : Block n W Unit} (k : ℕ) : ∀ (b : Book F Unit) P V u, b.Starts l t v → (b.started l t v).held l = some B₀ →
    ¬ (P - k • (B₀.back (free c) * (B₀.e • times c)) - diagonal (B₀.slot F)).PosSemidef → slots ct g (again l t v c k) b P V u = 0 := by
  induction k with
  | zero => intro b P V u st e h; simp only [again, slots, if_pos st, e, Option.elim_some]; exact if_neg (by simpa using h)
  | succ k ih =>
    intro b P V u st e h
    have r (w) := releases_eq (b := b.started l t v) (l := l) (c := c) B₀ w (by simp [tests])
    simp only [again, once, slots, if_pos st, e, arms_eq low e hc, r, Option.elim_some]
    split_ifs
    swap; · rfl
    refine (lintegral_congr fun u => (mean_congr _ fun r _ => ih _ _ _ _ ⟨update_self .., st.2⟩ (by simpa only [Book.started, update_self] using e) ?_).trans (mean_const ..)).trans lintegral_zero
    have q (P a G H : Square n) : P - (H + G) - a = P - a + (a - G) - H - a := by abel
    exact fun p => h (by rw [succ_nsmul, q]; exact p)
theorem unbounded {P G : Square n} {y : Vec n ℝ} (h : 0 < y ⬝ᵥ G *ᵥ y) : ∃ k : ℕ, ¬ (P - k • G).PosSemidef := by
  obtain ⟨k, hk⟩ := exists_lt_nsmul h (y ⬝ᵥ P *ᵥ y)
  refine ⟨k, fun p => ?_⟩
  have := p.dotProduct_mulVec_nonneg y
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul] at this
  linarith
/-- **Control on the ledger.** With no test of the ledger, releases on one lane of a set with `e_t ≠ 0` use up the account, and the form on slots aborts for certain from each copy. -/
theorem ledger_needed (fit : F.Fits) (low : F.chance ≤ 1) (tests : F.tests = false) {k} (st : (Book.empty : Book F Unit).Starts (.inl k) t v) (e : 1 - t * F.p t ≠ 0) (hc : ∀ j, power c j ≤ F.peak)
    {y : Vec n ℝ} (hy : scale c y ≠ 0) : ∃ p : Player F Unit Unit, ∀ ct g V, fromCopy ct g p V = 0 := by
  obtain ⟨B, h⟩ := started_some (Book.empty : Book F Unit) (.inl k) t v
  have fine := (((within_empty fit).started fit st h).2.fine _ B h).1
  have he : B.e ≠ 0 := by simp only [Book.started, update_self, Option.some.injEq] at h; subst h; exact e
  obtain ⟨i, hi⟩ := ne_iff.1 hy
  have cov (i) : 0 < (B.t • B.cov)⁻¹ i := inv_pos.2 (pos_of fit (wide_le fit fine.floor fine.one) i)
  obtain ⟨m, hm⟩ := unbounded (P := diagonal F.first - diagonal (B.slot F)) (G := B.back (free c) * (B.e • times c)) (y := y) (by
    rw [Block.back, show (free c : Attempt n W Unit).c = c from rfl, quad_diag, smul_mulVec, times_mulVec]
    exact sum_pos' (fun i _ => mul_nonneg (cov i).le (sq_nonneg _)) ⟨i, mem_univ _, mul_pos (cov i) (pow_pos_of_ne (mul_ne_zero he hi))⟩)
  exact ⟨again (.inl k) t v c m, fun ct g V => again_zero low tests hc ct g m _ _ _ _ st h (by rwa [sub_right_comm])⟩
where pow_pos_of_ne {x : ℝ} (h : x ≠ 0) : 0 < x ^ 2 := by positivity
theorem opens_zero (ct g) {a : Vec n ℝ} : ∀ (L : List F.Lane) (b : Book F Unit) P V u, L.Nodup → (∀ l ∈ L, b.Starts l t v ∧ ((b.started l t v).held l).elim 0 (·.slot F) = a) → P.PosSemidef →
    ¬ (P - L.length • diagonal a).PosSemidef → slots ct g (opens t v L) b P V u = 0
  | [], _, _, _, _, _, _, p, h => absurd (by simpa using p) h
  | l :: L, b, P, V, u, nd, st, _, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    simp only [opens, slots, if_pos (st l (.head _)).1, (st l (.head _)).2]
    split_ifs with p
    swap; · rfl
    refine (lintegral_congr fun u => opens_zero ct g L _ _ _ _ n2 (fun k m => ?_) p (by rwa [List.length_cons, succ_nsmul', ← sub_sub] at h)).trans lintegral_zero
    obtain ⟨s, e⟩ := st k (.tail _ m)
    exact ⟨⟨(update_of_ne (ne_of_mem_of_not_mem m n1) _ _).trans s.1, s.2⟩, by simpa only [Book.started, update_self] using e⟩
/-- **Control on lanes.** If more blocks of one pool may wait than `Π₀` counts, the form on slots aborts for certain from each copy. -/
theorem lanes_needed (fit : F.Fits) (hn : 0 < n) {k : F.Pool} (floor : F.floor ≤ (1 - F.η) • v) (least : ∀ i, F.least i.divNat ≤ v i) (ht : t = #(k.1.1 ∩ F.H)) (one : 1 ≤ t) (e : 1 - t * F.p t ≠ 0) :
    ∃ (L : ℕ) (p : Player { F with lanes := L } Unit Unit), ∀ ct g V u, slots ct g p .empty (diagonal F.first) V u = 0 := by
  let B : Block n W Unit := ⟨t, F.p t, v, []⟩
  have fine : Fine F B := ⟨one, floor, .inr least, by simp [B]⟩
  let i : Fin (n * 256) := ⟨0, by omega⟩
  obtain ⟨L, hL⟩ := unbounded (P := diagonal F.first) (G := diagonal (B.slot F)) (y := Pi.single i 1) (by simpa using fine.slot_pos fit e i)
  refine ⟨L, opens t v ((List.finRange L).map fun j => .inl (k, j)), fun ct g V u => opens_zero (a := B.slot F) ct g _ _ _ _ _
    ((List.nodup_finRange L).map fun _ _ h => by simpa using h) (fun l m => ?_) ((within_empty (Y := Unit) fit).psd fit) (by simpa using hL)⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
  exact ⟨⟨rfl, one, floor, fun _ h => by cases h; exact ⟨ht, least⟩⟩, by simp only [Book.started, update_self]; rfl⟩
end SetCounts.Witness
