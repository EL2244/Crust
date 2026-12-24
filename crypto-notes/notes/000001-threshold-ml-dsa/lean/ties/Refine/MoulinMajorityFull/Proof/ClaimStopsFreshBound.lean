import Common.OracleGames.Proof.Chains
import Refine.MoulinMajorityFull.Proof.ClaimStopsFreshCouple
import Refine.MoulinMajorityFull.Proof.ClaimStopsFreshTop
open Common.ReprogramMany MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common MeasureTheory
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

theorem noSide_bind (p : Prog FAll FAns β) (f : β → Prog FAll FAns γ) (hp : NoSide p) (hf : ∀ b, NoSide (f b)) :
    NoSide (p.bind f) := by
  induction p with
  | ret b => exact hf b
  | draw q k ih => exact fun c => ih c (hp c)
  | ask c k ih =>
    rcases c with (y | p) | z
    · exact fun r => ih r (hp r)
    · exact fun r => ih r (hp r)
    · exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem noSide_map (f : β → γ) (p : Prog FAll FAns β) (hp : NoSide p) : NoSide (f <$> p) :=
  noSide_bind p _ hp fun _ => trivial
theorem noSide_readF : ∀ q : Prog Point Point.Ans β, NoSide (readF q) := by
  intro q
  induction q with
  | ret b => trivial
  | draw p f ih => exact ih
  | ask z f ih =>
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    · exact ⟨rfl, ih⟩
    · exact ⟨rfl, ih⟩
    · simp only [readF]; split
      · exact ih
      · rename_i hl; exact ⟨by simp [isSource, hl], ih⟩
    · exact ⟨rfl, ih⟩
theorem noSide_readFlag : ∀ q : Prog Point Point.Ans β, NoSide (readFlag q) := by
  intro q
  induction q with
  | ret b => trivial
  | draw p f ih => exact ih
  | ask z f ih =>
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    · exact ⟨rfl, ih⟩
    · exact ⟨rfl, ih⟩
    · simp only [readFlag]; split
      · exact fun v => noSide_map _ _ (ih v)
      · rename_i hl; exact ⟨by simp [isSource, hl], ih⟩
    · exact ⟨rfl, ih⟩
theorem noSide_answer (k : Kit G) (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point)
    (x : Frame (Move G) α) (st : Option P.σ × Bool) : NoSide ((toFresh k P src).answer x st) := by
  rcases x with _ | y | a
  · exact fun s => noSide_map _ _ (noSide_readF _)
  · rcases st with ⟨_ | t, b⟩
    · show NoSide ((·, (none, b)) <$> idleF y)
      refine noSide_map _ _ ?_
      rcases y with z | f | _ | _ | _
      · exact noSide_readF _
      · exact noSide_readF _
      all_goals trivial
    · show NoSide (if y.isOra = true then _ else _)
      cases hy : y.isOra
      · simp only [Bool.false_eq_true]; exact fun z => noSide_map _ _ (noSide_readFlag _)
      · simp only; exact noSide_map _ _ (noSide_readF _)
  · trivial
theorem noSide_serve {σ : Type}
    (h : (x : Frame (Move G) α) → σ → Prog FAll FAns (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) x × σ))
    (hh : ∀ x s, NoSide (h x s)) : ∀ (p : Prog (Frame (Move G) α) (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes)) β) s,
      NoSide (p.serve h s) := by
  intro p
  induction p with
  | ret b => intro _; trivial
  | draw q k ih => intro s c; exact ih c s
  | ask x k ih => intro s; exact noSide_bind _ _ (hh x s) fun r => ih r.1 r.2

theorem fixed_toP_serve {σ : Type} (d : Drawn)
    (h : (x : Frame (Move G) α) → σ → Prog FAll FAns (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) x × σ)) :
    ∀ (p : Prog (Frame (Move G) α) (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes)) β) s,
      fixed d (toP (p.serve h s)) = lawWith (fun x s => fixed d (toP (h x s))) p s := by
  intro p
  induction p with
  | ret b => intro s; rfl
  | draw q k ih => intro s; exact congrArg q.bind (funext fun c => ih c s)
  | ask x k ih =>
    intro s
    simp only [Prog.serve, toP_bind, lawWith]
    rw [fixed_bind']
    exact congrArg _ (funext fun r => ih r.1 r.2)

theorem hostFP_start (d : Drawn) (k : Kit G) (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point)
    (st : Option P.σ × Bool) : hostFP d k P src .start st = (PMF.uniformOfFintype (Party G → Dig)).bind fun w =>
      (tracedAt d (P.first w)).map fun r => (fun j => (k.K.gen (w j)).1, (some r.1, st.2)) := by
  unfold hostFP
  show fixed d (toP (Prog.draw (PMF.uniformOfFintype (Party G → Dig)) fun w =>
    (fun t => (fun j => (k.K.gen (w j)).1, (some t, st.2))) <$> readF (P.first w))) = _
  simp only [toP, fixed]
  congr 1
  funext w
  rw [toP_map, fixed_mapM, fixed_toP_readF, PMF.map_comp]
  rfl

def blankProg (k : Kit G) (P : ProgFed G α) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) (A : Attacker G α) :
    Prog Point Point.Ans Bool :=
  toP (Prod.fst <$> (framed A).serve (toFresh k P src).answer (toFresh k P src).start)

theorem blank_at (k : Kit G) (P : ProgFed G α) (hP : P.Counted) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point)
    (r : Rest) (d : Drawn) (A : Attacker G α) :
    ∑' s, PMF.uniformOfFintype (Party G → Dig) s * ∑' t, (P.toFed.first (Tables.of k r d) s) t *
      P.toFed.marked (Tables.of k r d) (TB (Tables.of k r d)) (A fun j => (k.K.gen (s j)).1) t.1 false t.2 ≤
      fixed d (blankProg k P src A) true := by
  have hg := pt_of k r d
  unfold blankProg
  rw [toP_map, fixed_mapM]
  erw [fixed_toP_serve]
  change _ ≤ ((((hostFP d k P src .start (none, false)).bind fun r =>
    lawWith (hostFP d k P src) (servedQ (A r.1)) r.2)).map Prod.fst) true
  rw [hostFP_start, PMF.bind_bind, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_bind_apply]
  refine ENNReal.tsum_le_tsum fun w => ?_
  gcongr
  rw [PMF.toOuterMeasure_bind_apply]
  show ∑' t, (tracedAt (Tables.of k r d).pt (P.first w)) t * _ ≤ _
  rw [hg, tsum_map_mul]
  refine ENNReal.tsum_le_tsum fun x => ?_
  gcongr
  exact (servedB_le d k P hP src r _ x.1 x.2 false).trans (le_of_eq (by congr 1))

theorem merge_none : merge (fun _ => none) (fun _ => none) = fun _ => none := by
  funext z
  rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
  all_goals simp [merge]

theorem blankB_le (k : Kit G) (P : ProgFed G α) (Inv : P.σ → Prop) (hP : P.CountedBy Inv)
    (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) (hS : P.Sourced Inv src) (r : Rest) (A : Attacker G α)
    (v : Gains) (M : ℕ) (hv : v.Bounds Move.isOra A) (hM : Sends Move.isOra A M) :
    ∃ C : Drawn → ℝ≥0∞, Measurable C ∧ (∀ d, ∑' s, PMF.uniformOfFintype (Party G → Dig) s *
      ∑' t, (P.toFed.first (Tables.of k r d) s) t *
        P.toFed.marked (Tables.of k r d) (TB (Tables.of k r d)) (A fun j => (k.K.gen (s j)).1) t.1 false t.2 ≤ C d) ∧
      ∫⁻ d, C d ∂Drawn.dist ≤ ENNReal.ofReal (blankB v M) := by
  have hPc : P.Counted := ⟨Inv, hP⟩
  refine ⟨fun d => fixed d (blankProg k P src A) true, fixedP_true_measurable _, fun d => blank_at k P hPc src r d A, ?_⟩
  have e2 := drawn Point Bool Point.Ans Point.dist (blankProg k P src A) fun b => if b then 1 else 0
  simp only [tsum_bool, Bool.false_eq_true, if_false, mul_zero, zero_add, if_true, mul_one] at e2
  have hlaw : Measure.infinitePi (fun z => (Point.dist z).toMeasure) = Drawn.dist := rfl
  rw [hlaw] at e2
  rw [← e2]
  have hold : lazy Point.dist (blankProg k P src A) (fun _ => none) =
      ReprogramMany.law false ((toFresh k P src).run (framed A)) (fun _ => none) := by
    let D0 : Prog FAll FAns Bool := Prod.fst <$> (framed A).serve (toFresh k P src).answer (toFresh k P src).start
    have h1 := old_eq D0 (fun _ => none) (fun _ => none) (noSide_map _ _ (noSide_serve _ (noSide_answer k P src) _ _))
    rw [merge_none] at h1
    exact h1.symm
  rw [hold]
  set n := calls (sent M)
  set μ : ℝ := 3 / 2 ^ 512
  have hres := ((hv 2 n).1 μ (by positivity)).2.2.2 M Bytes (Fin 3 → Sixty) MoulinMajority.Stream (toFresh k P src)
    (by convert fits_toFresh k P hPc src A M hM using 2 <;> rename_i c <;> cases c <;> rfl) (sets_toFresh k P Inv src hS A M hM)
  have hnew := fresh_new_le k P Inv hP src hS A M hM
  set W := (toFresh k P src).run (framed A)
  have hfin : ∀ b, ReprogramMany.law b W (fun _ => none) true ≠ ⊤ := fun b =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  set B : ℝ := M * (2 ^ 43 * (2 / 2 ^ 255))
  have hct : ReprogramMany.chance true W ≤ B := by
    unfold ReprogramMany.chance
    have h2 : ((M : ℝ≥0∞) * ((2 ^ 43 : ℕ) * ρB)) = ENNReal.ofReal B := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [← ENNReal.ofReal_natCast]; norm_num
    rw [h2] at hnew
    exact (ENNReal.toReal_le_toReal (hfin true) ENNReal.ofReal_ne_top).2 hnew |>.trans (ENNReal.toReal_ofReal (by positivity)).le
  have hcf0 : 0 ≤ ReprogramMany.chance false W := ENNReal.toReal_nonneg
  have hnear := hres.1
  have hsq := chains.2.2.2 _ _ _ _ hcf0 hnear
  have hbase : 0 ≤ √(ReprogramMany.chance true W + v.freshE 2 n M μ) + v.freshX 2 n M μ :=
    (Real.sqrt_nonneg _).trans hnear
  have hmono : (√(ReprogramMany.chance true W + v.freshE 2 n M μ) + v.freshX 2 n M μ) ^ 2 ≤ blankB v M := by
    unfold blankB
    refine pow_le_pow_left₀ hbase ?_ 2
    gcongr
  rw [← ENNReal.ofReal_toReal (hfin false)]
  exact ENNReal.ofReal_le_ofReal (hsq.trans hmono)
end Refine.MoulinMajorityFull
