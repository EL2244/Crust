import SeedEngine.Proof.PagesWorld
import Common.Tools.StatDistBind
/-! Theorem 1 with the first coin through pages. -/
noncomputable section
namespace SeedEngine.Proof.Pages
open Common Finset Function Classical Setting
open Setting.Paging (layer layered)
open scoped ENNReal
variable {G : Setting} [G.Chosen] {Y : G.Paging} {α σ : Type}

attribute [-instance] instDecidableEqSum instDecidableEqProd

theorem same_plain (X : G.Profile) (M : G.Program → G.Matching) (A : Prog G.Call (Call.Ans G) α) :
    (direct (realStart X) (engine X)).law A = (real X).law A ∧ (direct (idealStart X M) (joint X M)).law A = (ideal X M).law A := by
  constructor
  · refine congrArg (Env.law · A) (congrArg (fun s => Env.mk _ s _) ?_)
    simp only [realStart, real, oracle, Env.random, PMF.pure_map, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  · refine ext_mean fun φ => ?_
    simp only [Env.mean_law]
    have run (s : G.Sim) (F : G.Func) (T : G.oracle.σ) :
        mean (lawWith (direct (idealStart X M) (joint X M)).answer A ((s, F), T)) (fun r => φ r.1) =
          mean (lawWith (ideal X M).answer A (s, F, T)) fun r => φ r.1 := by
      have := lawWith_abs (h := (direct (idealStart X M) (joint X M)).answer)
        (fun u : (G.Sim × G.Func) × G.oracle.σ => (u.1.1, u.1.2, u.2)) (h' := (ideal X M).answer) (fun c u => ext_mean fun ψ => by
          refine (mean_map ..).trans ((mean_map ..).trans ((mean_lawWith_map ..).trans (Eq.trans ?_ (mean_map ..).symm)))
          exact mean_lawWith_serve G.oracle.answer _ (front X M c u.1.1) u.1.2 u.2 fun r => ψ (r.1.1.1, r.1.1.2, r.1.2, r.2))
        A ((s, F), T)
      exact (mean_map _ _ fun r : α × (ideal X M).σ => φ r.1).symm.trans (congrArg (mean · fun r => φ r.1) this)
    refine (mean_bind ..).trans ((mean_map ..).trans (mean_congr _ fun u hu => ?_))
    refine (mean_map ..).trans ((mean_pure ..).trans ((run ..).trans ?_))
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    obtain ⟨t, -, ht⟩ := (PMF.mem_support_bind_iff ..).1 hw
    obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hT
    rfl

/-- Code behind a layer is the world of the code behind this layer. -/
theorem direct_served {τ : Type} (start : PMF σ) (k : (c : G.Call) → σ → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ))
    (h : (c : G.Call) → τ → Prog G.Call (Call.Ans G) (Call.Ans G c × τ)) (d : τ) (A : Prog G.Call (Call.Ans G) α) :
    (direct (start.map (d, ·)) fun c s => (fun r => (r.1.1, r.1.2, r.2)) <$> (h c s.1).serve k s.2).law A =
      ((direct start k).served h d).law A := by
  refine ext_mean fun φ => ?_
  simp only [Env.mean_law]
  have run (s : σ) (T : G.oracle.σ) :
      mean (lawWith (direct (start.map (d, ·)) fun c s => (fun r => (r.1.1, r.1.2, r.2)) <$> (h c s.1).serve k s.2).answer A ((d, s), T))
        (fun r => φ r.1) = mean (lawWith ((direct start k).served h d).answer A (d, s, T)) fun r => φ r.1 := by
    have := lawWith_abs (h := (direct (start.map (d, ·)) fun c s => (fun r => (r.1.1, r.1.2, r.2)) <$> (h c s.1).serve k s.2).answer)
      (fun u : (τ × σ) × G.oracle.σ => (u.1.1, u.1.2, u.2)) (h' := ((direct start k).served h d).answer) (fun c u => ext_mean fun ψ => by
        refine (mean_map ..).trans ((mean_map ..).trans ((mean_lawWith_map ..).trans (Eq.trans ?_ (mean_map ..).symm)))
        exact mean_lawWith_serve G.oracle.answer _ (h c u.1.1) u.1.2 u.2 fun r => ψ (r.1.1.1, r.1.1.2, r.1.2, r.2))
      A ((d, s), T)
    exact (mean_map _ _ fun r : α × ((direct start k).served h d).σ => φ r.1).symm.trans (congrArg (mean · fun r => φ r.1) this)
  refine (mean_bind ..).trans ((mean_map ..).trans (Eq.trans ?_ ((mean_map ..).trans (mean_bind ..)).symm))
  exact mean_congr _ fun s _ => (mean_map ..).trans ((mean_congr _ fun T _ => run s T).trans (mean_map _ (s, ·)
    fun a => mean (lawWith ((direct start k).served h d).answer A (d, a)) fun r => φ r.1).symm)

theorem sameCode : SameCode := fun G _ X M α A => by
  refine ⟨(same_plain X M A).1, (same_plain X M A).2, fun fill => ⟨?_, ?_⟩⟩
  · refine congrArg (Env.law · A) (congrArg (fun s => Env.mk _ s _) ?_)
    simp only [realStart, real, oracle, Env.random, PMF.pure_map, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  · refine (direct_served (idealStart X M) (joint X M) (desk X fill) _ A).trans ?_
    rw [idealFilled, ← Env.law_serve, ← Env.law_serve, (same_plain X M _).2]

omit [G.Chosen] in
theorem few_layer (τ : Y.Draws) {m : ℕ} {A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α} {S : Finset G.Name}
    (h : Few Y.taken m A S) (T : Pt G → Option G.Dg) : Few Call.taken m (Prod.fst <$> A.serve (layer τ) T) S := by
  induction A generalizing S T with
  | ret a => exact h
  | draw p f ih => exact fun b => ih b (h b) T
  | ask c f ih =>
    rcases c with c | i | ⟨κ, p⟩
    · exact fun r => ih r (h r) T
    · exact ih _ (by simpa [Paging.taken] using h (τ.1 i)) _
    · simp only [Prog.serve, layer]
      split_ifs with e
      · exact fun r => ih _ (h _) T
      · exact ih _ (by simpa [Paging.taken] using h (τ.2.1 κ p)) _

omit [G.Chosen] in
theorem bound_layer (τ : Y.Draws) {N : Counts} {m : ℕ} {A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α} (h : N.Paged m A) :
    Counts.Bound { N with hashes := N.hashes + m } (layered τ A) :=
  ⟨layer_calls A τ (fun c => by cases c <;> simp) (fun _ _ => by simp) (h.1.or h.2.2.2.2.2),
    layer_calls A τ (fun c => by cases c <;> simp) (by simp) h.2.1, layer_calls A τ (fun c => by cases c <;> simp) (by simp) h.2.2.1,
    layer_calls A τ (fun c => by cases c <;> simp) (by simp) h.2.2.2.1, few_layer τ h.2.2.2.2.1 _⟩

omit [G.Chosen] in
theorem world_near {k : (c : G.Call) → σ → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ)} (hk : ∀ z s, k (.hash z) s = (·, s) <$> call z)
    (hc : ∀ c s, (k c s).Calls first (active c).toNat) (start : PMF σ) {δ : ℝ} (near : Y.Near δ) {N : Counts} {m : ℕ}
    {A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α} (h : N.Paged m A) :
    statDist ((Y.world start k).law A) ((unif Y.Draws).bind fun τ => (direct start k).law (layered τ A)) ≤ G.pageCost N m δ := by
  have pos : 0 ≤ δ := (statDist_nonneg _ _).trans near
  have d : (0 : ℝ) < Fintype.card G.Dg := by exact_mod_cast Fintype.card_pos
  have hn : A.Calls touches (N.hashes + N.steps + m) :=
    ((h.1.or h.2.1).or h.2.2.2.2.2).of_le fun c => by rcases c with c | r; exacts [by cases c <;> simp [touches, Call.active], by simp]
  refine (statDist_le_iff (by unfold pageCost; positivity)).2 (excess_le_of_means fun φ hφ => ?_)
  refine (world_le hk hc start near hn hφ).trans (le_of_eq ?_)
  rw [pageCost, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos d, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ← Nat.cast_add, ← Nat.cast_add, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, sq,
    mul_div_assoc]

theorem pagedStep : PagedStep := fun G σ start k hk Y δ near α A N m h =>
  ⟨by convert world_near hk.1 hk.2 start near h using 4, fun τ => bound_layer τ h⟩

/-- Two sparing codes whose plain worlds are near have near worlds with pages. -/
theorem paged_of {σ' : Type} {k : (c : G.Call) → σ → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ)}
    {k' : (c : G.Call) → σ' → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ')} (hk : Sparing k) (hk' : Sparing k') {start : PMF σ}
    {start' : PMF σ'} {δ ε : ℝ} (near : Y.Near δ) {N : Counts} {m : ℕ} {A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α}
    (h : N.Paged m A) (main : ∀ τ, statDist ((direct start k).law (layered τ A)) ((direct start' k').law (layered τ A)) ≤ ε) :
    statDist ((Y.world start k).law A) ((Y.world start' k').law A) ≤ ε + 2 * G.pageCost N m δ := by
  have a := world_near hk.1 hk.2 start near h
  have b := world_near hk'.1 hk'.2 start' near h
  have c := statDist_bind_right (unif Y.Draws) (f := fun τ => (direct start k).law (layered τ A))
    (f' := fun τ => (direct start' k').law (layered τ A)) fun τ _ => main τ
  rw [statDist_comm] at b
  linarith [statDist_triangle ((Y.world start k).law A) _ _ |>.trans (add_le_add a ((statDist_triangle _ _ _).trans (add_le_add c b)))]

theorem realizesPaged_of (main : Realizes) : RealizesPaged := fun G _ ok X M hX k link hk hk' hl _ _ near α _ _ _ h =>
  paged_of (sparingCode G X M).1 (sparingCode G X M).2.1 near h fun τ => by
    rw [(sameCode G X M α _).1, (sameCode G X M α _).2.1]
    exact main G ok X M hX k link hk hk' hl α _ _ (bound_layer τ h)

theorem realizesPagedFilled_of (main : RealizesFilled) : RealizesPagedFilled :=
  fun G _ ok X M hX k link hk hk' hl fill _ _ near α _ _ _ h =>
  paged_of ((sparingCode G X M).2.2 fill).1 ((sparingCode G X M).2.2 fill).2 near h fun τ => by
    rw [((sameCode G X M α _).2.2 fill).1, ((sameCode G X M α _).2.2 fill).2]
    exact main G ok X M hX k link hk hk' hl fill α _ _ (bound_layer τ h)

end SeedEngine.Proof.Pages
