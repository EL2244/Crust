import Refine.MoulinMajorityFull.Proof.ClaimStopsSharp
/-! # The chance that the attacker names a point with a rare value

The relay toNamed is the relay of the bound on stops with one more look, at the point that the attacker's output names. So
the chance that this point has a rare value in the fed play is at most the chance of the game Search, which the gains of the
attacker bound. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority MeasureTheory
open scoped ENNReal
variable {G : Setup} {α : Type}

/-- The relay to Search, which looks at the point pt a when the attacker ends with a. -/
def toNamed (k : Kit G) (P : ProgFed G α) (pt : α → Point) (s : Party G → Dig) :
    Common.Relay (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) (α := α)) (Search.Call.Reply Common.Nothing Point.Ans) :=
  { toSearch k P s with
    answer := fun
      | .finish a, st => .ask (.inl (.look (pt a))) fun _ => .ret (false, st)
      | .start, st => (toSearch k P s).answer .start st
      | .call x, st => (toSearch k P s).answer (.call x) st }

theorem pointwise_toNamed (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (pt : α → Point) (s : Party G → Dig) :
    Law.Pointwise (Frame.mark Move.isOra) (Sum.elim (fun c : Search.Call Empty Point => !c matches .look _) fun _ => true) 2
      (toNamed k P pt s).answer := by
  intro x st hx
  rcases x with _ | y | a
  · exact absurd hx (by simp [Frame.mark])
  · exact pointwise_toSearch k P hP s (.call y) st hx
  · exact absurd hx (by simp [Frame.mark])

theorem own_named (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (hP : P.CountedBy Inv) (pt : α → Point) (s : Party G → Dig) :
    ∀ (p : Prog (Move G) Move.Reply α) (M' : ℕ), Law.Calls (fun x => !x.isOra) p M' → ∀ t m, Inv t → 2 ^ 43 * M' + 1 ≤ m →
      Law.Own (Frame.mark Move.isOra) notOther (toNamed k P pt s).answer (served p) (some t) m := by
  intro p
  induction p with
  | ret a => intro _ _ t m _ hm; exact ⟨by show 1 ≤ m; omega, fun _ => trivial⟩
  | draw q f ih => intro M' hM t m ht hm b hb; exact ih b M' (hM b hb) t m ht hm
  | ask y f ih =>
    intro M' hM t m ht hm
    obtain ⟨h0, hk⟩ := hM
    cases hy : y.isOra with
    | true =>
      have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) M' := fun r => by simpa [hy] using hk r
      simp only [served, Prog.serve, Prog.bind, Law.Own, Frame.mark, hy, if_true]
      exact fun r => ih r M' (hk' r) t m ht hm
    | false =>
      have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) (M' - 1) := fun r => by simpa [hy] using hk r
      have h1 : 1 ≤ M' := by simpa [hy] using h0
      simp only [served, Prog.serve, Prog.bind, Law.Own, Frame.mark, hy, Bool.false_eq_true, if_false]
      rw [show (toNamed k P pt s).answer (.call y) (some t) = _ from answer_msg k P s hy]
      intro u _
      refine Law.spends_map.2 (spends_readAs_of true (P.step y u t) (2 ^ 43) m (hP.step y u t hy ht) (by nlinarith) ?_)
      intro r m' hr hm'
      exact ih r.1 (M' - 1) (hk' r.1) r.2 m' hr (by
        have : 2 ^ 43 * M' = 2 ^ 43 * (M' - 1) + 2 ^ 43 := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega)

theorem fits_toNamed (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (pt : α → Point) (s : Party G → Dig) (A : Attacker G α)
    (M : ℕ) (hM : Common.Sends Move.isOra A M) :
    (toNamed k P pt s).Fits (Frame.mark Move.isOra) (fun c => !c matches .look _) (fun c => !c matches .other _) (framed A) 2
      (calls (sent M)) := by
  obtain ⟨Inv, hI⟩ := id hP
  refine fits_of_own _ (pointwise_toNamed k P hP pt s) ?_
  show Law.Spends notOther ((fun t => (fun j => (k.K.gen (s j)).1, some t)) <$> readAs false (P.first s)) (calls (sent M)) _
  have hn : 2 ^ 43 * M + 2 ^ 43 + 1 ≤ calls (sent M) := by unfold calls sent; omega
  refine Law.spends_map.2 (spends_readAs_of false (P.first s) (2 ^ 43) _ (hI.first s) (by omega) ?_)
  intro t m ht hm
  exact own_named k P Inv hI pt s _ M (hM _) t m ht (by omega)

/-- The relay's answer to a move at the whole table d. -/
def hostN (d : Drawn) (k : Kit G) (P : ProgFed G α) (pt : α → Point) (w : Party G → Dig) (x : Frame (Move G) α)
    (s : Option P.σ × Side Common.Nothing × Looks) :
    PMF (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) x × Option P.σ × Side Common.Nothing × Looks) :=
  (Common.lawWith (hostS d) (Common.down (toNamed k P pt w).ν ((toNamed k P pt w).answer x s.1) s.2.1) s.2.2).map
    fun (r : ((Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) x × Option P.σ) × Side Common.Nothing) × Looks) =>
      (r.1.1.1, (r.1.1.2, r.1.2, r.2))
theorem hostN_finish (d : Drawn) (k : Kit G) (P : ProgFed G α) (pt : α → Point) (w : Party G → Dig) (a : α)
    (s : Option P.σ × Side Common.Nothing × Looks) :
    hostN d k P pt w (.finish a) s = PMF.pure (false, s.1, s.2.1, ⟨pt a, d (pt a)⟩ :: s.2.2) := by
  show PMF.map _ ((PMF.pure (d (pt a), (⟨pt a, d (pt a)⟩ :: s.2.2 : Looks))).bind _) = _
  exact (congrArg (PMF.map _) (PMF.pure_bind _ _)).trans (PMF.pure_map _ _)

/-- The chance that the output meets E, from a state of the fed play. -/
def ends (B : Fed G α) (g : Tables) (E : α → Prop) (p : Prog (Move G) Move.Reply α) (t : B.σ) (b : Bool) (hist : List Point) :
    ℝ≥0∞ := (distOn (B.host g) p (t, b, hist)).toOuterMeasure {e | E e.1}
theorem ends_ask (B : Fed G α) (g : Tables) (E : α → Prop) (y : Move G) (f : y.Reply → Prog (Move G) Move.Reply α) (t : B.σ)
    (b : Bool) (hist : List Point) : ends B g E (.ask y f) t b hist = ∑' u, PMF.uniformOfFintype (Fin 3 → Sixty) u *
      ∑' r, B.step g y u t r * ends B g E (f r.1) r.2.1 (b || decide (Stop g y u hist r.2.2)) (y.keep hist r.2.2) := by
  simp only [ends, distOn, Fed.host, PMF.bind_bind, map_bind', PMF.toOuterMeasure_bind_apply, Function.comp_def]
theorem ends_ask_prog (P : ProgFed G α) (g : Tables) (E : α → Prop) (y : Move G) (f : y.Reply → Prog (Move G) Move.Reply α)
    (t : P.σ) (b : Bool) (hist : List Point) :
    ends P.toFed g E (.ask y f) t b hist = ∑' u, PMF.uniformOfFintype (Fin 3 → Sixty) u *
      ∑' x, tracedAt g.pt (P.step y u t) x *
        ends P.toFed g E (f x.1.1) x.1.2 (b || decide (Stop g y u hist x.2)) (y.keep hist x.2) :=
  (ends_ask P.toFed g E y f t b hist).trans (tsum_congr fun u =>
    congrArg (PMF.uniformOfFintype (Fin 3 → Sixty) u * ·) (tsum_map_mul _ _ _))

theorem tsum_le_of {X : Type} (p : PMF X) (f : X → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ x, f x ≤ c) : ∑' x, p x * f x ≤ c :=
  (ENNReal.tsum_le_tsum fun x => mul_le_mul_right (h x) (p x)).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])

/-- After the first step, the named point is rare in the fed play no more often than the relay's run has a rare look. -/
theorem served_named (d : Drawn) (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (pt : α → Point) (w : Party G → Dig) (g : Tables)
    (hg : g.pt = d) (R : (x : Point) → Set x.Ans) :
    ∀ (A' : Prog (Move G) Move.Reply α) (t : P.σ) (T : Side Common.Nothing) (l : Looks) (b : Bool) (hist : List Point),
      ends P.toFed g (fun a => d (pt a) ∈ R (pt a)) A' t b hist ≤
        (Common.lawWith (hostN d k P pt w) (served A') (some t, T, l)).toOuterMeasure {r | anyRare R r.2.2.2 = true} := by
  intro A'
  induction A' with
  | ret a =>
    intro t T l b hist
    simp only [served, Prog.serve, Prog.bind, Common.lawWith, hostN_finish, PMF.pure_bind, ends, distOn,
      PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    by_cases h : d (pt a) ∈ R (pt a)
    · rw [if_pos h, if_pos (by simp [anyRare, h])]
    · rw [if_neg h]; exact zero_le
  | draw q f ih =>
    intro t T l b hist
    simp only [served, Prog.serve, Prog.bind, Common.lawWith, ends, distOn, PMF.toOuterMeasure_bind_apply] at ih ⊢
    exact ENNReal.tsum_le_tsum fun c => by gcongr; exact ih c t T l b hist
  | ask y f ih =>
    intro t T l b hist
    refine (ends_ask_prog P g _ y f t b hist).trans_le ?_
    simp only [hg]
    simp only [served, Prog.serve, Prog.bind, Common.lawWith, PMF.toOuterMeasure_bind_apply] at ih ⊢
    rw [show hostN d k P pt w (.call y) (some t, T, l) = hostF d k P w (.call y) (some t, T, l) from rfl]
    cases hy : y.isOra with
    | true =>
      rw [hostF_ora d k P w hy, tsum_map_mul]
      obtain ⟨f0, -, e⟩ := hP.ora y t hy
      have e' : ∀ u, P.step y u t = P.step y 0 t := fun u => by rw [e u, e 0]
      simp only [e']
      refine tsum_le_of _ _ _ fun u => ENNReal.tsum_le_tsum fun x => ?_
      gcongr
      exact ih x.1.1 x.1.2 T l _ _
    | false =>
      rw [hostF_msg d k P w hy, tsum_bind_mul]
      refine ENNReal.tsum_le_tsum fun u => ?_
      gcongr
      rw [tsum_map_mul]
      refine ENNReal.tsum_le_tsum fun x => ?_
      gcongr
      exact ih x.1.1 x.1.2 T _ _ _

/-- The program of Search for the relay toNamed, as Search.chance reads it. -/
def namedProg (k : Kit G) (P : ProgFed G α) (pt : α → Point) (A : Attacker G α) (R : (x : Point) → Set x.Ans) :
    Prog (Empty ⊕ Point) (Search.Both Common.Nothing Point.Ans) Bool := do
  let w ← sample (searchOn (G := G) R).ω
  let r ← ((fun _ => ()) <$> (toNamed k P pt w).run (framed A)).serve Search.answer []
  r.2.anyM fun y => (fun A => decide (y.2 ∈ A)) <$> Search.others ((searchOn (G := G) R).rare w y.1)

theorem law_named (d : Drawn) (k : Kit G) (P : ProgFed G α) (pt : α → Point) (w : Party G → Dig) (A : Attacker G α) :
    Common.lawWith (hostS d) ((toNamed k P pt w).run (framed A)) [] =
      (Common.lawWith (hostN d k P pt w) (framed A) (none, fun _ => none, [])).map fun r => (r.1, r.2.2.2) := by
  rw [Relay.run_eq]
  exact dist_go (toNamed k P pt w) (hostS d) (framed A) none (fun _ => none) []

theorem named_at (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (pt : α → Point) (r : Rest) (d : Drawn) (A : Attacker G α)
    (R : (x : Point) → Set x.Ans) :
    (P.toFed.play k (Tables.of k r d) A).toOuterMeasure {e | d (pt e.1) ∈ R (pt e.1)} ≤
      Common.fixed (gS d) (namedProg k P pt A R) true := by
  have hg := pt_of k r d
  simp only [Fed.play, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  simp only [namedProg, fixed_bindM, fixed_sampleM, PMF.bind_apply, fixed_test]
  refine ENNReal.tsum_le_tsum fun w => mul_le_mul_right ?_ _
  rw [fixed_serve]
  simp only [fixed_answer, distWith_map, law_named, PMF.map_comp]
  simp only [PMF.pure_apply]
  rw [tsum_map_mul, show Common.lawWith (hostN d k P pt w) (framed A) (none, fun _ => none, []) =
    (hostF d k P w .start (none, fun _ => none, [])).bind fun r => Common.lawWith (hostN d k P pt w) (served (A r.1)) r.2 from rfl,
    hostF_start, map_bind', tsum_bind_mul]
  show ∑' t, (tracedAt (Tables.of k r d).pt (P.first w)) t * _ ≤ _
  rw [hg]
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul_right ?_ _
  refine (served_named d k P hP pt w (Tables.of k r d) hg R (A _) x.1 (fun _ => none) [] _ x.2).trans (le_of_eq ?_)
  rw [outer_eq_tsum]
  simp only [Function.comp_apply]
  refine tsum_congr fun y => congrArg _ ?_
  by_cases h : anyRare R y.2.2.2 = true <;> simp [h]

theorem named_mean (k : Kit G) (P : ProgFed G α) (pt : α → Point) (A : Attacker G α) (R : (x : Point) → Set x.Ans) :
    Search.chance (searchOn (G := G) R) (fun w => (fun _ => ()) <$> (toNamed k P pt w).run (framed A)) =
      ∫⁻ d, Common.fixed (gS d) (namedProg k P pt A R) true ∂Drawn.dist := by
  have e2 := Common.drawn (Empty ⊕ Point) Bool (Search.Both Common.Nothing Point.Ans) (distOf (G := G) R) (namedProg k P pt A R)
    fun b => if b then 1 else 0
  simp only [tsum_bool, Bool.false_eq_true, if_false, mul_zero, zero_add, if_true, mul_one] at e2
  unfold Search.chance
  have key : ∀ (ν : (c : Empty ⊕ Point) → PMF (Search.Both Common.Nothing Point.Ans c)), (∀ c, ν c = distOf (G := G) R c) →
      ∀ p, Common.lazy ν p (fun _ => none) true = Common.lazy (distOf (G := G) R) p (fun _ => none) true := by
    intro ν h p; rw [show ν = distOf (G := G) R from funext h]
  rw [key _ fun c => by rcases c with e | x; exact e.elim; rfl]
  refine e2.trans ?_
  have hm := Measure.infinitePi_map_piCongrLeft (fun c => (distOf (G := G) R c).toMeasure) toS
  rw [← hm, lintegral_map (fixed_true_measurable _) (MeasurableEquiv.measurable _)]
  refine (lintegral_congr (g := fun d => Common.fixed (gS d) (namedProg k P pt A R) true) fun d => ?_).trans rfl
  show Common.fixed (MeasurableEquiv.piCongrLeft (fun c => Search.Both Common.Nothing Point.Ans c) toS d) _ true = _
  rw [gS_eq]

/-- The chance at each table that the named point has a rare value has a measurable bound, whose mean is at most the
attacker's gain in Search. -/
theorem named_le (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (pt : α → Point) (r : Rest) (A : Attacker G α) (v : Common.Gains)
    (M : ℕ) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) (R : (x : Point) → Set x.Ans) (μ : ℝ) (hμ : 0 ≤ μ)
    (hok : (searchOn (G := G) R).Ok fun _ => ENNReal.ofReal μ) :
    ∃ F : Drawn → ℝ≥0∞, Measurable F ∧
      (∀ d, (P.toFed.play k (Tables.of k r d) A).toOuterMeasure {e | d (pt e.1) ∈ R (pt e.1)} ≤ F d) ∧
      ∫⁻ d, F d ∂Drawn.dist ≤ ENNReal.ofReal (v.search 2 (calls (sent M)) μ) := by
  refine ⟨fun d => Common.fixed (gS d) (namedProg k P pt A R) true, ?_, fun d => named_at k P hP pt r d A R, ?_⟩
  · have e : (fun d => Common.fixed (gS d) (namedProg k P pt A R) true) = (fun g => Common.fixed g (namedProg k P pt A R) true) ∘
        MeasurableEquiv.piCongrLeft (fun c => Search.Both Common.Nothing Point.Ans c) toS := by
      funext d
      show Common.fixed (gS d) _ true = Common.fixed (MeasurableEquiv.piCongrLeft (fun c => Search.Both Common.Nothing Point.Ans c) toS
        (d : (i : Point) → Search.Both Common.Nothing Point.Ans (toS i))) _ true
      rw [gS_eq]
    rw [e]; exact (fixed_true_measurable _).comp (MeasurableEquiv.measurable _)
  · rw [← named_mean]
    have hs := ((hv 2 (calls (sent M))).1 μ hμ).2.1
    refine hs (Party G → Dig) Point Empty Point.Ans Common.Nothing (searchOn R) (fun _ => ENNReal.ofReal μ) (toNamed k P pt) hok ?_
      fun w => ?_
    · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · convert fits_toNamed k P hP pt w A M hM using 2 <;> rename_i c <;> cases c <;> rfl
end Refine.MoulinMajorityFull.Stock
