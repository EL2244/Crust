import Refine.MoulinMajorityFull.Proof.ClaimStopsClashMatch
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common MeasureTheory
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem fixed_bindM {Z β γ : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V β) (f : β → Prog Z V γ) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := fixed_bind' g p f
theorem fixed_sampleM {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF β) :
    fixed g (sample p : Prog Z V β) = p := PMF.bind_pure p
theorem outer_eq_tsum {β : Type} (p : PMF β) (E : β → Prop) :
    p.toOuterMeasure {y | E y} = ∑' y, p y * if E y then 1 else 0 := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun y => ?_
  by_cases h : E y
  · rw [Set.indicator_of_mem (show y ∈ {y | E y} from h), if_pos h, mul_one]
  · rw [Set.indicator_of_notMem (show y ∉ {y | E y} from h), if_neg h, mul_zero]

def searchProg (k : Kit G) (P : ProgFed G α) (A : Attacker G α) (R : (x : Point) → Set x.Ans) :
    Prog (Empty ⊕ Point) (Search.Both Nothing Point.Ans) Bool := do
  let w ← sample (searchOn (G := G) R).ω
  let r ← ((fun _ => ()) <$> (toSearch k P w).run (framed A)).serve Search.answer []
  r.2.anyM fun y => (fun A => decide (y.2 ∈ A)) <$> Search.others ((searchOn (G := G) R).rare w y.1)

theorem dist_search (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) (A : Attacker G α) :
    lawWith (hostS d) ((toSearch k P w).run (framed A)) [] =
      (lawWith (hostF d k P w) (framed A) (none, fun _ => none, [])).map fun r => (r.1, r.2.2.2) := by
  rw [Relay.run_eq]
  exact dist_go (toSearch k P w) (hostS d) (framed A) none (fun _ => none) []
theorem dist_framed (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) (A : Attacker G α)
    (s : Option P.σ × Side Nothing × Looks) :
    lawWith (hostF d k P w) (framed A) s =
      (hostF d k P w .start s).bind fun r => lawWith (hostF d k P w) (served (A r.1)) r.2 := rfl

theorem rare_at (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (r : Rest) (d : Drawn) (A : Attacker G α)
    (R : (x : Point) → Set x.Ans) :
    ∑' s, PMF.uniformOfFintype (Party G → Dig) s * ∑' t, (P.toFed.first (Tables.of k r d) s) t *
      P.toFed.marked (Tables.of k r d) (TR d R) (A fun j => (k.K.gen (s j)).1) t.1 false t.2 =
      fixed (gS d) (searchProg k P A R) true := by
  have hg := pt_of k r d
  simp only [searchProg, fixed_bindM, fixed_sampleM, PMF.bind_apply, fixed_test]
  refine tsum_congr fun w => congrArg _ ?_
  rw [fixed_serve]
  simp only [fixed_answer, distWith_map, dist_search, PMF.map_comp]
  simp only [PMF.pure_apply]
  rw [tsum_map_mul, dist_framed, hostF_start, map_bind', tsum_bind_mul]
  have lhs : ∑' t, (P.toFed.first (Tables.of k r d) w) t *
      P.toFed.marked (Tables.of k r d) (TR d R) (A fun j => (k.K.gen (w j)).1) t.1 false t.2 =
      ∑' x, tracedAt d (P.first w) x *
        P.toFed.marked (Tables.of k r d) (TR d R) (A fun j => (k.K.gen (w j)).1) x.1 false x.2 := by
    show ∑' t, (tracedAt (Tables.of k r d).pt (P.first w)) t * _ = _
    rw [hg]
  rw [lhs]
  refine tsum_congr fun x => congrArg _ ?_
  refine Eq.trans (served_match d k P hP w (Tables.of k r d) hg R (A _) x.1 (fun _ => none) [] x.2).symm ?_
  rw [outer_eq_tsum]
  simp only [Function.comp_apply]
  refine tsum_congr fun y => congrArg _ ?_
  by_cases h : anyRare R y.2.2.2 = true <;> simp [h]

instance countAns : ∀ z : Point, Countable z.Ans := fun z => by
  rcases z with (_ | _ | _) | (_ | _ | _) <;> infer_instance
instance measS : ∀ c : Empty ⊕ Point, MeasurableSpace (Search.Both Nothing Point.Ans c) := fun _ => ⊤
instance discS : ∀ c : Empty ⊕ Point, DiscreteMeasurableSpace (Search.Both Nothing Point.Ans c) :=
  fun _ => ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance countS : ∀ c : Empty ⊕ Point, Countable (Search.Both Nothing Point.Ans c) := fun c => by
  rcases c with e | x
  · exact e.elim
  · exact countAns x
def distOf (R : (x : Point) → Set x.Ans) : (c : Empty ⊕ Point) → PMF (Search.Both Nothing Point.Ans c)
  | .inl z => (searchOn (G := G) R).ν z
  | .inr x => (searchOn (G := G) R).μ x
def toS : Point ≃ Empty ⊕ Point := (Equiv.emptySum Empty Point).symm
theorem gS_eq (d : Drawn) : MeasurableEquiv.piCongrLeft (fun c => Search.Both Nothing Point.Ans c) toS d = gS d := by
  funext c
  rcases c with e | x
  · exact e.elim
  · exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun c => Search.Both Nothing Point.Ans c) toS
      (d : (i : Point) → Search.Both Nothing Point.Ans (toS i)) x
theorem fixed_true_measurable (p : Prog (Empty ⊕ Point) (Search.Both Nothing Point.Ans) Bool) :
    Measurable fun g : ((c : Empty ⊕ Point) → Search.Both Nothing Point.Ans c) => fixed g p true := by
  have m := measurable_fixed p fun b => if b then (1 : ℝ≥0∞) else 0
  have e : (fun g : ((c : Empty ⊕ Point) → Search.Both Nothing Point.Ans c) => fixed g p true) =
      fun g => avg (fixed g p) fun b => if b then (1 : ℝ≥0∞) else 0 := by
    funext g; simp [avg]
  rw [e]; exact m

theorem search_mean (k : Kit G) (P : ProgFed G α) (A : Attacker G α) (R : (x : Point) → Set x.Ans) :
    Search.chance (searchOn (G := G) R) (fun w => (fun _ => ()) <$> (toSearch k P w).run (framed A)) =
      ∫⁻ d, fixed (gS d) (searchProg k P A R) true ∂Drawn.dist := by
  have e2 := drawn (Empty ⊕ Point) Bool (Search.Both Nothing Point.Ans) (distOf (G := G) R) (searchProg k P A R)
    fun b => if b then 1 else 0
  simp only [tsum_bool, Bool.false_eq_true, if_false, mul_zero, zero_add, if_true, mul_one] at e2
  unfold Search.chance
  have key : ∀ (ν : (c : Empty ⊕ Point) → PMF (Search.Both Nothing Point.Ans c)), (∀ c, ν c = distOf (G := G) R c) →
      ∀ p, lazy ν p (fun _ => none) true = lazy (distOf (G := G) R) p (fun _ => none) true := by
    intro ν h p; rw [show ν = distOf (G := G) R from funext h]
  rw [key _ fun c => by rcases c with e | x; exact e.elim; rfl]
  refine e2.trans ?_
  have hm := Measure.infinitePi_map_piCongrLeft (fun c => (distOf (G := G) R c).toMeasure) toS
  rw [← hm, lintegral_map (fixed_true_measurable _) (MeasurableEquiv.measurable _)]
  refine (lintegral_congr (g := fun d => fixed (gS d) (searchProg k P A R) true) fun d => ?_).trans rfl
  show fixed (MeasurableEquiv.piCongrLeft (fun c => Search.Both Nothing Point.Ans c) toS d) _ true = _
  rw [gS_eq]

theorem play_mark (k : Kit G) (B : Fed G α) (g : Tables) (A : Attacker G α) :
    (B.play k g A).toOuterMeasure {e | e.2.2 = true} = ∑' s, PMF.uniformOfFintype (Party G → Dig) s *
      ∑' t, (B.first g s) t * B.marked g (Stop g) (A fun j => (k.K.gen (s j)).1) t.1 (decide (Clash k s)) t.2 := by
  simp only [Fed.play, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply, Fed.marked, host_eq]
  rfl
theorem marked_true (B : Fed G α) (g : Tables) (p : Prog (Move G) Move.Reply α) (t : B.σ) (hist : List Point) :
    B.marked g (Stop g) p t true hist = 1 := by
  simp only [Fed.marked, ← host_eq]; exact fed_flag B g p t hist
theorem pair_le {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] (i j : X) (hij : i ≠ j) (φ : Y → Y → Prop) :
    (PMF.uniformOfFintype (X → Y)).toOuterMeasure {s | φ (s i) (s j)} ≤
      (PMF.uniformOfFintype (Y × Y)).toOuterMeasure {p | φ p.1 p.2} := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, PMF.toOuterMeasure_uniformOfFintype_apply]
  let f : {s : X → Y // s ∈ {s | φ (s i) (s j)}} × (Y × Y) → {p : Y × Y // p ∈ {p | φ p.1 p.2}} × (X → Y) :=
    fun q => (⟨(q.1.1 i, q.1.1 j), q.1.2⟩, update (update q.1.1 i q.2.1) j q.2.2)
  have hf : Injective f := by
    rintro ⟨⟨s, hs⟩, a, b⟩ ⟨⟨s', hs'⟩, a', b'⟩ e
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at e
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
    have ha : a = a' := by
      have := congrFun e3 i; rwa [update_of_ne hij, update_of_ne hij, update_self, update_self] at this
    have hb : b = b' := by have := congrFun e3 j; rwa [update_self, update_self] at this
    have hs_eq : s = s' := by
      funext x
      by_cases hx : x = i
      · subst hx; exact e1
      · by_cases hx' : x = j
        · subst hx'; exact e2
        · have := congrFun e3 x; rwa [update_of_ne hx', update_of_ne hx', update_of_ne hx, update_of_ne hx] at this
    subst ha hb hs_eq; rfl
  have c := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod] at c
  generalize Fintype.card {s : X → Y // s ∈ {s | φ (s i) (s j)}} = a at c ⊢
  generalize Fintype.card {p : Y × Y // p ∈ {p | φ p.1 p.2}} = b at c ⊢
  have hA : Fintype.card (X → Y) ≠ 0 := Fintype.card_ne_zero
  have hB : Fintype.card (Y × Y) ≠ 0 := Fintype.card_ne_zero
  rw [Fintype.card_prod] at hB
  rw [Fintype.card_prod]
  generalize Fintype.card (X → Y) = A at c hA ⊢
  generalize Fintype.card Y * Fintype.card Y = B at c hB ⊢
  have hA0 : (A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hA
  have hB0 : (B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hB
  have hAt : (A : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hBt : (B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (a : ℝ≥0∞) / A = (a * B) / (A * B) := (ENNReal.mul_div_mul_right _ _ hB0 hBt).symm
    _ ≤ (b * A) / (A * B) := ENNReal.div_le_div_right (by exact_mod_cast c) _
    _ = (b * A) / (B * A) := by rw [mul_comm (A : ℝ≥0∞) B]
    _ = b / B := ENNReal.mul_div_mul_right _ _ hA0 hAt
theorem clash_le (k : Kit G) :
    (PMF.uniformOfFintype (Party G → Dig)).toOuterMeasure {s | Clash k s} ≤ ENNReal.ofReal (clashes k) := by
  set S := Finset.univ.filter fun p : Party G × Party G => k.host p.1 = p.1 ∧ k.host p.2 = p.2 ∧ p.1 ≠ p.2
  have sub : {s | Clash k s} ⊆ ⋃ p ∈ S, {s : Party G → Dig | (k.K.gen (s p.1)).1 = (k.K.gen (s p.2)).1} := by
    rintro s ⟨i, j, hi, hj, hij, he⟩
    exact Set.mem_biUnion (x := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hj, hij⟩) he
  refine (MeasureTheory.measure_mono sub).trans ((MeasureTheory.measure_biUnion_finset_le S _).trans ?_)
  calc ∑ p ∈ S, (PMF.uniformOfFintype (Party G → Dig)).toOuterMeasure {s | (k.K.gen (s p.1)).1 = (k.K.gen (s p.2)).1}
      ≤ ∑ _p ∈ S, ENNReal.ofReal (keyClash k) := Finset.sum_le_sum fun p hp => by
        have hij : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.2.2
        refine (pair_le p.1 p.2 hij (fun a b => (k.K.gen a).1 = (k.K.gen b).1)).trans (le_of_eq ?_)
        rw [keyClash, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _))]
    _ = ENNReal.ofReal (clashes k) := by
        rw [Finset.sum_const, nsmul_eq_mul, clashes, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
theorem search_le (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (A : Attacker G α) (v : Gains) (M : ℕ)
    (hv : v.Bounds Move.isOra A) (hM : Sends Move.isOra A M) (R : (x : Point) → Set x.Ans) (μ : ℝ) (hμ : 0 ≤ μ)
    (hok : (searchOn (G := G) R).Ok fun _ => ENNReal.ofReal μ) :
    Search.chance (searchOn (G := G) R) (fun w => (fun _ => ()) <$> (toSearch k P w).run (framed A)) ≤
      ENNReal.ofReal (v.search 2 (calls (sent M)) μ) := by
  have hs := ((hv 2 (calls (sent M))).1 μ hμ).2.1
  refine hs (Party G → Dig) Point Empty Point.Ans Nothing (searchOn R) (fun _ => ENNReal.ofReal μ) (toSearch k P) hok ?_
    fun w => ?_
  · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · convert fits_toSearch k P hP w A M hM using 2 <;> rename_i c <;> cases c <;> rfl

theorem fixed_pureP {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (a : β) : fixed g (pure a : Prog Z V β) = PMF.pure a := rfl
def collideProg (k : Kit G) (P : ProgFed G α) (A : Attacker G α) : Prog Point Point.Ans Bool := do
  let w ← sample (PMF.uniformOfFintype (Party G → Dig))
  let r ← ((fun _ => ()) <$> (toCollide k P w).run (framed A)).serve Collide.answer []
  pure (decide (∃ a ∈ r.2, ∃ b ∈ r.2, a.1 ≠ b.1 ∧ (fun _ => mark) w a.1 a.2 = (fun _ => mark) w b.1 b.2))
theorem dist_collide (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) (A : Attacker G α) :
    lawWith (hostC d) ((toCollide k P w).run (framed A)) [] =
      (lawWith (hostFC d k P w) (framed A) (none, fun _ => none, [])).map fun r => (r.1, r.2.2.2) := by
  rw [Relay.run_eq]
  exact dist_go (toCollide k P w) (hostC d) (framed A) none (fun _ => none) []
theorem dist_framedC (d : Drawn) (k : Kit G) (P : ProgFed G α) (w : Party G → Dig) (A : Attacker G α)
    (s : Option P.σ × Side Nothing × Looks) :
    lawWith (hostFC d k P w) (framed A) s =
      (hostFC d k P w .start s).bind fun r => lawWith (hostFC d k P w) (served (A r.1)) r.2 := rfl

theorem collide_at (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (r : Rest) (d : Drawn) (A : Attacker G α) :
    ∑' s, PMF.uniformOfFintype (Party G → Dig) s * ∑' t, (P.toFed.first (Tables.of k r d) s) t *
      P.toFed.marked (Tables.of k r d) (CT (Tables.of k r d)) (A fun j => (k.K.gen (s j)).1) t.1 false t.2 ≤
      fixed d (collideProg k P A) true := by
  have hg := pt_of k r d
  simp only [collideProg, fixed_bindM, fixed_sampleM, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun w => ?_
  gcongr
  rw [fixed_serve]
  simp only [fixed_answerC, distWith_map, dist_collide, PMF.map_comp, fixed_pureP]
  simp only [PMF.pure_apply]
  rw [tsum_map_mul, dist_framedC, hostFC_start, map_bind', tsum_bind_mul]
  show ∑' t, (tracedAt (Tables.of k r d).pt (P.first w)) t * _ ≤ _
  rw [hg]
  refine ENNReal.tsum_le_tsum fun x => ?_
  gcongr
  refine (servedC_le d k P hP w r (A _) x.1 (fun _ => none) x.2 false (fun h => absurd h (by simp))).trans (le_of_eq ?_)
  rw [outer_eq_tsum]
  simp only [Function.comp_apply, List.append_nil]
  refine tsum_congr fun y => congrArg _ ?_
  by_cases h : EC y.2.2.2
  · rw [if_pos h, if_pos (decide_eq_true (p := ∃ a ∈ y.2.2.2, ∃ b ∈ y.2.2.2, a.1 ≠ b.1 ∧ mark a.1 a.2 = mark b.1 b.2) h).symm]
  · rw [if_neg h, if_neg (by
      rw [decide_eq_false (p := ∃ a ∈ y.2.2.2, ∃ b ∈ y.2.2.2, a.1 ≠ b.1 ∧ mark a.1 a.2 = mark b.1 b.2) h]
      exact fun e => Bool.noConfusion e)]

instance discAns : ∀ z : Point, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => MeasurableSpace.measurableSet_top⟩
theorem fixedP_true_measurable (p : Prog Point Point.Ans Bool) : Measurable fun d : Drawn => fixed d p true := by
  have m := measurable_fixed p fun b => if b then (1 : ℝ≥0∞) else 0
  have e : (fun d : Drawn => fixed d p true) = fun d => avg (fixed d p) fun b => if b then (1 : ℝ≥0∞) else 0 := by
    funext d; simp [avg]
  rw [e]; exact m

theorem collide_le (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (r : Rest) (A : Attacker G α) (v : Gains) (M : ℕ)
    (hv : v.Bounds Move.isOra A) (hM : Sends Move.isOra A M) :
    ∃ C : Drawn → ℝ≥0∞, Measurable C ∧ (∀ d, ∑' s, PMF.uniformOfFintype (Party G → Dig) s *
      ∑' t, (P.toFed.first (Tables.of k r d) s) t *
        P.toFed.marked (Tables.of k r d) (CT (Tables.of k r d)) (A fun j => (k.K.gen (s j)).1) t.1 false t.2 ≤ C d) ∧
      ∫⁻ d, C d ∂Drawn.dist ≤ ENNReal.ofReal (max 0 (v.collide 2 (calls (sent M)) (1 / 2 ^ 512))) := by
  refine ⟨fun d => fixed d (collideProg k P A) true, fixedP_true_measurable _, fun d => collide_at k P hP r d A, ?_⟩
  have hc := ((hv 2 (calls (sent M))).1 (1 / 2 ^ 512) (by positivity)).2.2.1 (Party G → Dig) Point (Dig ⊕ Point) Point.Ans
    (PMF.uniformOfFintype (Party G → Dig)) Point.dist (fun _ => mark) (toCollide k P) spread fun w => by
      convert fits_toCollide k P hP w A M hM using 2
      all_goals (rename_i c; cases c <;> rfl)
  have e2 := drawn Point Bool Point.Ans Point.dist (collideProg k P A) fun b => if b then 1 else 0
  simp only [tsum_bool, Bool.false_eq_true, if_false, mul_zero, zero_add, if_true, mul_one] at e2
  have hlaw : Measure.infinitePi (fun z => (Point.dist z).toMeasure) = Drawn.dist := rfl
  rw [hlaw] at e2
  rw [← e2]
  have hle : lazy Point.dist (collideProg k P A) (fun _ => none) true ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  calc lazy Point.dist (collideProg k P A) (fun _ => none) true
      = ENNReal.ofReal (Collide.chance (PMF.uniformOfFintype (Party G → Dig)) Point.dist (fun _ => mark)
          (fun w => (fun _ => ()) <$> (toCollide k P w).run (framed A))) := by
        rw [Collide.chance]; convert (ENNReal.ofReal_toReal hle).symm
        unfold collideProg; congr!
    _ ≤ ENNReal.ofReal (v.collide 2 (calls (sent M)) (1 / 2 ^ 512)) := ENNReal.ofReal_le_ofReal hc
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)

end Refine.MoulinMajorityFull
