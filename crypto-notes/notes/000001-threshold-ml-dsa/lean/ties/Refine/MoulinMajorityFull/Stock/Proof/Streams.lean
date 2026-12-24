import Common.Hops.Proof.ExpandA.Rare
import Common.Tools.Same
import Refine.MoulinMajorityFull.Stock.Proof.Mean
import Refine.MoulinMajorityFull.Stock.Proof.Same
/-! # From tables with fixed streams to uniform streams

If no stream runs out, uniform streams are a uniform matrix entry written into a stream u that is independent of it. So the
chance on uniform streams is a mean over u of chances of the game on code, for the attacker that answers its own calls of
SHAKE128 from the matrix and u. Behind the relay this mean is the game's chance for the attacker that draws u first, which
has the distribution of the attacker with a private oracle. A count over all inputs of ExpandA bounds the chance that some
stream runs out. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority MeasureTheory
open Common.ExpandA (Full Poly rej intt)
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem fill_over (a b : Poly) (u : ExpandA.Stream) : ExpandA.fill a (ExpandA.fill b u) = ExpandA.fill a u := by
  refine ExpandA.stream_ext fun j e => ?_
  rw [ExpandA.byte_fill a u, ExpandA.byte_fill a]
  by_cases h : (ExpandA.taken u).idxOf j < 256 ∧ ExpandA.triple u j < q
  · have h' : (ExpandA.taken (ExpandA.fill b u)).idxOf j < 256 ∧ ExpandA.triple (ExpandA.fill b u) j < q :=
      ⟨by rw [ExpandA.taken_fill]; exact h.1,
        ExpandA.mem_taken.1 (by rw [ExpandA.taken_fill]; exact ExpandA.mem_taken.2 h.2)⟩
    have e1 : (a ⟨_, h'.1⟩).val = (a ⟨_, h.1⟩).val :=
      congrArg (fun k => (a k).val) (Fin.ext (by simp only [ExpandA.taken_fill]))
    rw [dif_pos h', dif_pos h, e1, ExpandA.byte_fill, dif_pos h]
    have hv : (b ⟨_, h.1⟩).val < 2 ^ 23 := (ZMod.val_lt _).trans (by decide)
    have b2 := ExpandA.byte_lt u j e
    generalize (b ⟨_, h.1⟩).val = v at hv
    unfold ExpandA.put
    split_ifs with c
    · rw [c]; omega
    · rfl
  · have h' : ¬ ((ExpandA.taken (ExpandA.fill b u)).idxOf j < 256 ∧ ExpandA.triple (ExpandA.fill b u) j < q) := fun h' =>
      h ⟨by rw [← ExpandA.taken_fill b]; exact h'.1,
        ExpandA.mem_taken.1 (by rw [← ExpandA.taken_fill b]; exact ExpandA.mem_taken.2 h'.2)⟩
    rw [dif_neg h', dif_neg h, ExpandA.byte_fill, dif_neg h]

/-- The streams u with the values a written into them. -/
def put (a : ExpandA.Spot → Poly) (u : ExpandA.Spot → Full) : ExpandA.Spot → Full :=
  fun p => ⟨ExpandA.fill (a p) (u p).1, by rw [ExpandA.taken_fill]; exact (u p).2⟩
/-- The values at all inputs of ExpandA, as one matrix for each seed. -/
def matrices : (ExpandA.Spot → Poly) ≃ (Shared.Gauss.Key → Mat) where
  toFun a rho row column := intt (a (rho, row, column))
  invFun m p := ExpandA.ntt (m p.1 p.2.1 p.2.2)
  left_inv a := funext fun p => ExpandA.rightInverse (a p)
  right_inv m := funext fun rho => funext fun row => funext fun column => ExpandA.leftInverse (m rho row column)
/-- The points of the oracle for matrices. -/
def IsMatrix (z : Point) : Prop := ∃ rho, z = .inl (.a rho)
/-- A table that holds the matrices m. -/
def holding (m : Shared.Gauss.Key → Mat) : Drawn
  | .inl (.a rho) => m rho
  | z => (Point.dist z).support_nonempty.some
/-- The table d with the matrices m. -/
def anew (m : Shared.Gauss.Key → Mat) (d : Drawn) : Drawn := fun z => if IsMatrix z then holding m z else d z
theorem anew_a (m : Shared.Gauss.Key → Mat) (d : Drawn) (rho : Shared.Gauss.Key) : anew m d (.inl (.a rho)) = m rho := if_pos ⟨rho, rfl⟩

theorem onStreams_put (k : Kit G) (r : Rest) (d : Drawn) (a : ExpandA.Spot → Poly) (u : ExpandA.Spot → Full) :
    onStreams k r d (put a u) = Tables.of k { r with ux := put 0 u } (anew (matrices a) d) := by
  unfold onStreams
  congr 2
  · exact funext fun p => Subtype.ext (fill_over _ _ _)
  · funext z
    rcases z with (y | rho | ⟨x, y⟩) | f
    · exact (if_neg (by rintro ⟨_, h⟩; cases h)).symm
    · rw [anew_a]
      funext row column
      exact congrArg intt (ExpandA.rej_fill _ _)
    · exact (if_neg (by rintro ⟨_, h⟩; cases h)).symm
    · exact (if_neg (by rintro ⟨_, h⟩; cases h)).symm

/-- The move that answers a call of a reader. -/
def moveOf : Ask G → Move G | .x p => .ora (.a p.1) | .send y _ => y
/-- The reply to a call of a reader, from the reply to its move and the streams u. -/
def replyOf (u : ExpandA.Spot → Full) : (x : Ask G) → (moveOf x).Reply → ExpandA.Ask.Reply Move.Reply x
  | .x p, a => ExpandA.fill (ExpandA.ntt (a p.2.1 p.2.2)) (u p).1
  | .send .., r => r
/-- The attacker that answers its calls of SHAKE128 from the matrix and the streams u. -/
def filled (u : ExpandA.Spot → Full) (A : Reader G α) : Attacker G α :=
  fun i => (A i).via fun x => .ask (moveOf x) fun r => .ret (replyOf u x r)
theorem moveOf_ora (x : Ask G) : (moveOf x).isOra = ExpandA.Ask.isOra Move.isOra x := by cases x <;> rfl
theorem filled_eq (u : ExpandA.Spot → Full) (A : Reader G α) : filled u A = fun i => renamed moveOf (replyOf u) id (A i) :=
  funext fun _ => (bind_ret' _).symm
theorem filled_put (u : ExpandA.Spot → Full) (A : Reader G α) : filled (put 0 u) A = filled u A := by
  have e : replyOf (G := G) (put 0 u) = replyOf u := by
    funext x r
    cases x
    · exact fill_over _ _ _
    · rfl
  unfold filled; rw [e]

/-- The chance of a win at one table. -/
def winAt (k : Kit G) (N : ℕ) (P : Program G) (win : (g : Tables) → α → World P g → Prop) (g : Tables) (A : Attacker G α) :
    ℝ≥0∞ := (play k N P g A).toOuterMeasure {e | e.2.broke ∨ win g e.1 e.2}
/-- Where the table's matrices written into u give the streams x, the two ways to answer SHAKE128 play alike. -/
theorem play_filled (k : Kit G) (N : ℕ) (P : Program G) (g : Tables) (x : ExpandA.Spot → ExpandA.Stream)
    (u : ExpandA.Spot → Full) (h : ∀ p, ExpandA.fill (ExpandA.ntt (g.ora (.a p.1) p.2.1 p.2.2)) (u p).1 = x p)
    (A : Reader G α) : play k N P g (given x A) = play k N P g (filled u A) := by
  unfold play given filled
  refine congrArg _ (funext fun s => ?_)
  generalize A _ = p
  generalize ({ pk := fun j => (k.K.gen (s j)).1, seeds := s } : World P g) = w
  induction p generalizing w with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b w)
  | ask y f ih =>
    rcases y with p | ⟨y, _⟩
    · refine (ih (x p) w).trans ?_
      rw [← h p]
      refine Eq.symm (Eq.trans (congrArg (PMF.bind · _) (PMF.map_const _ (g.ora (.a p.1), w))) ?_)
      exact PMF.pure_bind _ _
    · exact congrArg (PMF.bind _) (funext fun r : y.Reply × World P g => ih r.1 r.2)

theorem upperE_mean {C : Type} [Countable C] (p : PMF C) (f : C → Drawn → ℝ≥0∞) (B : C → ℝ≥0∞) (hB : ∀ c, B c ≠ ⊤)
    (h : ∀ c, upperE (f c) ≤ B c) : upperE (fun d => ∑' c, p c * f c d) ≤ ∑' c, p c * B c := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have ex (c : C) : ∃ U, Measurable U ∧ f c ≤ U ∧ ∫⁻ d, U d ∂Drawn.dist < B c + ε := by
    have := (h c).trans_lt (ENNReal.lt_add_right (hB c) (ENNReal.coe_ne_zero.2 hε.ne'))
    simp only [upperE, iInf_lt_iff] at this
    obtain ⟨U, h1, h2, h3⟩ := this
    exact ⟨U, h1, h2, h3⟩
  choose U hm hf hi using ex
  have hm' (c : C) : Measurable fun d => p c * U c d := (hm c).const_mul _
  refine (upperE_le (u := fun d => ∑' c, p c * U c d) (Measurable.tsum hm')
    fun d => ENNReal.tsum_le_tsum fun c => mul_le_mul_right (hf c d) _).trans ?_
  rw [lintegral_tsum fun c => (hm' c).aemeasurable]
  simp only [fun c => lintegral_const_mul (μ := Drawn.dist) (p c) (hm c)]
  refine (ENNReal.tsum_le_tsum fun c => mul_le_mul_right (hi c).le _).trans_eq ?_
  simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem law_outer (z : Point) (t : Set z.Ans) : (Point.dist z).toMeasure t = (Point.dist z).toOuterMeasure t :=
  PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSpace.measurableSet_top
theorem upperE_anew (f : Drawn → ℝ≥0∞) :
    upperE (fun d => ∑' m, PMF.uniformOfFintype (Shared.Gauss.Key → Mat) m * f (anew m d)) ≤ upperE f := by
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun hf => ?_
  obtain ⟨h1, h2⟩ := mean_anew (fun z => (Point.dist z).toMeasure) (PMF.uniformOfFintype (Shared.Gauss.Key → Mat)) IsMatrix holding
    (fun s hs t _ => by
      have inj : Injective fun rho : Shared.Gauss.Key => (.inl (.a rho) : Point) := fun _ _ e => by cases e; rfl
      have es : s = (Finset.univ.filter fun rho => (.inl (.a rho) : Point) ∈ s).image fun rho => .inl (.a rho) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hz => let ⟨rho, e⟩ := hs z hz; ⟨rho, e ▸ hz, e.symm⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
      have e : {m : Shared.Gauss.Key → Mat | ∀ i ∈ s, holding m i ∈ t i} =
          {m | ∀ rho, m rho ∈ (if (.inl (.a rho) : Point) ∈ s then t (.inl (.a rho)) else Set.univ : Set Mat)} := by
        ext m
        refine ⟨fun h rho => ?_, fun h i hi => ?_⟩
        · split_ifs with c
          exacts [h _ c, trivial]
        · obtain ⟨rho, rfl⟩ := hs i hi
          have := h rho
          rwa [if_pos hi] at this
      rw [e, unif_box]
      conv_rhs => rw [es, Finset.prod_image fun _ _ _ _ e => inj e, Finset.prod_filter]
      refine Finset.prod_congr rfl fun rho _ => ?_
      split_ifs
      · exact (law_outer (.inl (.a rho)) _).symm
      · exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)) U hU
  exact (upperE_le h1 fun d => ENNReal.tsum_le_tsum fun m => mul_le_mul_right (hf (anew m d)) _).trans_eq h2

theorem card_spot : Fintype.card ExpandA.Spot = 256 ^ 32 * (6 * 5) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
set_option exponentiation.threshold 1500 in
theorem spot_count : ((256 ^ 32 * (6 * 5) : ℕ) : ℝ) * (1 / 2 ^ 1400) = 30 / 2 ^ 1144 := by norm_num
/-- Some stream among the 30 * 2^256 runs out with chance at most 30 / 2^1144. -/
theorem some_short : (PMF.uniformOfFintype (ExpandA.Spot → ExpandA.Stream)).toOuterMeasure
    {x | ∃ p, ¬ 256 ≤ (ExpandA.taken (x p)).length} ≤ ENNReal.ofReal (30 / 2 ^ 1144) := by
  rw [← spot_count]
  refine unif_some_le (fun s => 256 ≤ (ExpandA.taken s).length) card_spot ?_
  simp only [not_le]
  exact ExpandA.rare

theorem win_put (k : Kit G) (N : ℕ) (P : Program G) (r : Rest) (win : (g : Tables) → α → World P g → Prop) (A : Reader G α)
    (d : Drawn) (a : ExpandA.Spot → Poly) (u : ExpandA.Spot → Full) :
    winAt k N P win (onStreams k r d (put a u)) (given (fun p => (put a u p).1) A) =
      winAt k N P win (Tables.of k { r with ux := put 0 u } (anew (matrices a) d)) (filled (put 0 u) A) := by
  rw [onStreams_put, winAt, winAt, play_filled k N P _ _ (put 0 u) fun p => ?_]
  show ExpandA.fill (ExpandA.ntt (anew (matrices a) d (.inl (.a p.1)) p.2.1 p.2.2)) (ExpandA.fill 0 (u p).1) =
    ExpandA.fill (a p) (u p).1
  rw [anew_a, fill_over]
  exact congrArg (ExpandA.fill · _) (ExpandA.rightInverse (a p))
theorem mean_streams (F : (ExpandA.Spot → Full) → ℝ≥0∞) (H : (ExpandA.Spot → Full) → (Shared.Gauss.Key → Mat) → ℝ≥0∞)
    (h : ∀ a u, F (put a u) = H u (matrices a)) :
    ∑' y, PMF.uniformOfFintype (ExpandA.Spot → Full) y * F y =
      ∑' u, PMF.uniformOfFintype (ExpandA.Spot → Full) u * ∑' m, PMF.uniformOfFintype (Shared.Gauss.Key → Mat) m * H u m := by
  rw [mean_put (fun (u : ExpandA.Spot → Full) p => rej (u p).1) put (fun a u => funext fun p => ExpandA.rej_fill (a p) (u p))
    (fun a u => funext fun p => Subtype.ext (ExpandA.fill_fill (a p) (u p).1))]
  refine tsum_congr fun u => congrArg _ ?_
  rw [← mean_equiv matrices]
  simp only [h]
theorem at_table (F : (ExpandA.Spot → Full) → ℝ≥0∞) (H : (ExpandA.Spot → Full) → (Shared.Gauss.Key → Mat) → ℝ≥0∞)
    (h : ∀ a u, F (put a u) = H u (matrices a)) :
    ∑' x, PMF.uniformOfFintype (ExpandA.Spot → ExpandA.Stream) x *
      (if full : ∀ p, 256 ≤ (ExpandA.taken (x p)).length then F fun p => ⟨x p, full p⟩ else 1) ≤
    ENNReal.ofReal (30 / 2 ^ 1144) +
      ∑' u, PMF.uniformOfFintype (ExpandA.Spot → Full) u * ∑' m, PMF.uniformOfFintype (Shared.Gauss.Key → Mat) m * H u m :=
  (mean_passing (fun s => 256 ≤ (ExpandA.taken s).length) F).trans (add_le_add some_short (mean_streams F H h).le)

/-- Bounds on the chance on code, one for each way u to fill the streams, bound the chance on uniform streams by their mean. -/
theorem streams_le (k : Kit G) (N : ℕ) (P : Program G) (r : Rest) (win : (g : Tables) → α → World P g → Prop) (A : Reader G α)
    (B : (ExpandA.Spot → Full) → ℝ) (B0 : ∀ u, 0 ≤ B u) (h : ∀ u u', filled u' A = filled u A →
      chance k N P { r with ux := u' } win (filled u' A) ≤ B u) (x : ℝ) (x0 : 0 ≤ x)
    (hx : ∑' u, PMF.uniformOfFintype (ExpandA.Spot → Full) u * ENNReal.ofReal (B u) ≤ ENNReal.ofReal x) :
    streamChance k N P r win A ≤ x + 30 / 2 ^ 1144 := by
  obtain ⟨f, ef⟩ : ∃ f : (ExpandA.Spot → Full) → Drawn → ℝ≥0∞,
      ∀ u d, winAt k N P win (Tables.of k { r with ux := u } d) (filled u A) = f u d := ⟨_, fun _ _ => rfl⟩
  have hf (u) : upperE (f (put 0 u)) ≤ ENNReal.ofReal (B u) := by
    rw [← funext (ef (put 0 u))]
    exact (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top (upperE_le_one fun d => outer_le_one _ _))
      (B0 u)).2 (h u _ (filled_put u A))
  have : IsProbabilityMeasure Drawn.dist := by unfold Drawn.dist; infer_instance
  have one : ∫⁻ _, ENNReal.ofReal (30 / 2 ^ 1144) ∂Drawn.dist ≤ ENNReal.ofReal (30 / 2 ^ 1144) := by
    rw [lintegral_const, measure_univ, mul_one]
  have two := (upperE_mean (PMF.uniformOfFintype (ExpandA.Spot → Full))
    (fun u d => ∑' m, PMF.uniformOfFintype (Shared.Gauss.Key → Mat) m * f (put 0 u) (anew m d)) _ (fun _ => ENNReal.ofReal_ne_top)
    fun u => (upperE_anew (f (put 0 u))).trans (hf u)).trans hx
  have three (d : Drawn) := at_table (fun y => winAt k N P win (onStreams k r d y) (given (fun p => (y p).1) A))
    (fun u m => f (put 0 u) (anew m d)) fun a u => (win_put k N P r win A d a u).trans (ef _ _)
  have all := (upperE_mono three).trans ((upperE_add measurable_const).trans (add_le_add one two))
  rw [← ENNReal.ofReal_add (by positivity) x0, add_comm] at all
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) all

/-! ## The attacker that draws its streams first -/
/-- The attacker that draws all streams u at its start. -/
def eager (A : Reader G α) : Attacker G α :=
  fun i => .draw (PMF.uniformOfFintype (ExpandA.Spot → Full)) fun u => filled u A i
theorem calls_eager {A : Reader G α} {c : Ask G → Bool} {c' : Move G → Bool} (h : ∀ x, c' (moveOf x) = c x) {n : ℕ}
    (hA : ∀ i, Law.Calls c (A i) n) (i : Party G → Bytes) : Law.Calls c' (eager A i) n := fun u _ => by
  show Law.Calls c' (filled u A i) n
  rw [filled_eq]; exact calls_renamed moveOf (replyOf u) id h _ n (hA i)
theorem eager_eq (A : Reader G α) :
    eager A = (drawing (PMF.uniformOfFintype (ExpandA.Spot → Full)) moveOf replyOf).run A :=
  (drawing_run _ moveOf replyOf A).symm
theorem narrowed_same (A : Reader G α) (i : Party G → Bytes) : (narrowed A i).Same (eager A i) := by
  refine (aside_same (Z := ExpandA.Spot) (S := Full) _).trans (.of_eq (congrArg _ (funext fun u => ?_)))
  show Prog.via _ (Prog.bind (Prog.serve _ (A i) ()) fun r => Prog.ret r.1) = (A i).via _
  generalize A i = p
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => cases x <;> exact congrArg _ (funext fun r => ih _)

section
variable {N M : ℕ} {P : (G : Setup) → Program G} (t : Transfers N P) {k : Kit G} (ok : k.Ok) (tk : k.Takes) (reach : Reach k M)
  (r : Rest) {A : Reader G (Forgery G)} {v : Gains}
include t ok tk reach
/-- On uniform streams, the chance of a loss is at most the game's chance for the attacker that draws its streams first, plus
the stops and the chance of a short stream. -/
theorem transfer_streams (hv : v.Bounds (ExpandA.Ask.isOra Move.isOra) A) (hs : Sends (ExpandA.Ask.isOra Move.isOra) A M) :
    streamChance k N (P G) r (Defeated k) A ≤ behind k N (reading (eager A)) +
      (stops v M + clashes k + longBall v M) + 30 / 2 ^ 1144 := by
  have s0 : 0 ≤ stops v M + clashes k + longBall v M :=
    add_nonneg (add_nonneg (stops_nonneg v M) (clashes_nonneg k)) (le_max_left _ _)
  have b0 (B : Attacker G (Named G)) : 0 ≤ behind k N B := ENNReal.toReal_nonneg
  refine streams_le k N _ r _ A (fun u => behind k N (reading (filled u A)) + (stops v M + clashes k + longBall v M))
    (fun u => add_nonneg (b0 _) s0) (fun u u' e => ?_) _ (add_nonneg (b0 _) s0) (le_of_eq ?_)
  · rw [e]
    refine t G k ok tk _ _ v M reach ?_ ?_
    · rw [filled_eq]; exact bounds_renamed _ _ _ moveOf_ora hv hs
    · rw [filled_eq]
      exact fun i => calls_renamed moveOf (replyOf u) id (c' := fun x => !x.isOra) (fun x => congrArg not (moveOf_ora x)) _ M (hs i)
  · simp only [ENNReal.ofReal_add (b0 _) s0, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [← behind_draw]
    rfl
end

theorem onStreams_of {N : ℕ} {P : (G : Setup) → Program G} (tr : Transfers N P) : OnStreams N P := by
  intro G k M ok tk caps reach r Y Z o
  have same (A : Reader G (Forgery G)) (i) : (reading (narrowed A) i).Same (reading (eager A) i) := (narrowed_same A i).map _
  have sends {A : Reader G (Forgery G)} (hs : Sends o A M) : Sends Move.isOra (eager A) M :=
    calls_eager (c' := fun x => !x.isOra) (fun x => congrArg not (moveOf_ora x)) hs
  refine ⟨fun A q d h hA hq hd hh hs hS => ?_, fun A h hA hh hs hS => ?_⟩
  · have hv := Mix.claim _ _ _ _ _ A q d h hA
    have t := transfer_streams tr ok tk reach r hv hs
    have e : (Mix.mixed q d h).Bounds Move.isOra (eager A.shadow) := by
      rw [eager_eq]; exact bounds_drawing _ _ _ moveOf_ora hv hs
    have w := behind_mixed ok caps (bounds_reading e (sends hs)) hq hd hh (calls_reading (sends hs)) (solved_same (same _) hS)
    exact t.trans (add_le_add_left (add_le_add_left w _) _)
  · have t := transfer_streams tr ok tk reach r ((Hop.tools.meets _ _ _ _ _).1 A h hA) hs
    have w := behind_counted ok caps (calls_reading (calls_eager moveOf_ora hA)) hh (calls_reading (sends hs))
      (solved_same (same _) hS)
    exact t.trans (add_le_add_left (add_le_add_left w _) _)
theorem onStreams_holds (hw : System.Platform.numBits = 64) (E : Tables → MoulinMajority.Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (N : ℕ) : OnStreams N fun G => signerProgram (G := G) E :=
  onStreams_of fun _ k ok tk => transfer_stock hw E hE laws k ok tk N

theorem streamsRead : StreamsRead := fun _ k r d x => ⟨fun p i => by
    have e : (onStreams k r d x).entryStream p = (x p).1 := by
      show ExpandA.fill (ExpandA.ntt (intt (rej (x p).1))) (ExpandA.fill 0 (x p).1) = (x p).1
      rw [ExpandA.rightInverse, ExpandA.fill_fill]
    rw [← e, ← Tables.shake128_spot, ← input_eq, Fips204.Streams.input],
  fun rho b hb => expandA_tables _ rho b hb⟩
end Refine.MoulinMajorityFull.Stock
