import ExactSeeds.SlotBatch.Proof.Joined.WholeBackShared
import ExactSeeds.SlotBatch.Proof.Joined.WholeBackSalts
import ExactSeeds.SlotBatch.Proof.Joined.KeysEndsGuess
/-! # The whole protocol: the game for one key against the written forger -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call KCall Hash real)
open SeedEngine.Setup.Setting (Serves Wire Draw wiredSimulator onNames)
open Keys (Single Upper Desk lowOn upper upper₀ desk₀ memory₀ single namedOn layers base)
open Keys.Ends (late counted)
open scoped ENNReal

namespace Back
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P)
  (F : P.Dg → Y.keying.Fn) {W : P.Wiring} (H : Bytes → Out)
  (C : Finset G.H) (cap : ℕ) (strong : Bool) (rho : Rho) (t : Vec 6 Fq) (k : ℕ)

abbrev Sim (S : Suite Γ G) := Upper S × Desk S × Keys.Tape S
/-- The simulated engine with the single game beside it. -/
def stand (O : Single S rho) : Stand S (Sim S × O.τ) where
  engine c e := (simEngine (some (rho, standIn t)) k c e.1).map fun r => (r.1, r.2, e.2)
  Takes kid e := kid.2.1 = rho ∧ kid.2.2 = t ∧ e.1.2.1.2[k]? = some kid.1
  takes kid _ x e := if h : kid.2.1 = rho then (O.cast h ((namedOn e.1.2.1 kid.1).getD 0) x e.2).map fun r => (r.1, e.1, r.2)
    else (Setup.World.start.bind (Setup.World.answer H C kid.pk 0 x)).map fun r => (r.1, e)
theorem stand_salts (O : Single S rho) : (stand H C rho t k O).Salts fun e j => e.1.2.1.1.1.salt j ≠ none :=
  salts _ k _ (fun _ _ => rfl) fun kid key x e r hr => by
    simp only [stand] at hr
    split at hr <;> obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr <;> rfl
theorem apart_on (O : Single S rho) (c : S.Down) (y : Upper S × Keys.Field (cells Y H C cap strong) O) :
    (under (lowOn (cells Y H C cap strong) O t k) upper c y).map (fun r => (r.1, ((r.2.1, r.2.2.1), r.2.2.2.2), r.2.2.2.1)) =
      (stand H C rho t k O).apart Y H C cap strong c (((y.1, y.2.1), y.2.2.2), y.2.2.1) := by
  obtain ⟨u, d, w, o⟩ := y
  rcases c with c | ⟨kid, key, x⟩
  · have e := Keys.Ends.upper_engine (lowOn (cells Y H C cap strong) O t k) (·.1) (·.2) _ k
      (fun z u => by simp only [lowOn, PMF.map_comp]; rfl) c u (d, w, o)
    have e' := congrArg (PMF.map fun r => (r.1, ((((r.2.1, r.2.2.1), r.2.2.2.2), r.2.2.2.1) : (Sim S × O.τ) × Cells Y))) e
    rw [PMF.map_comp, PMF.map_comp] at e'
    refine e'.trans ?_
    simp only [Stand.apart, stand, simEngine, PMF.map_comp]
    rfl
  · rw [Keys.under_upper_key]
    simp only [lowOn, Stand.apart, stand]
    by_cases e : kid.2.1 = rho ∧ kid.2.2 = t ∧ d.1.2[k]? = some kid.1
    · erw [dif_pos e, if_pos e, dif_pos e.1]
      simp only [PMF.map_comp]; rfl
    · erw [dif_neg e, if_neg e]
      simp only [PMF.map_comp]; rfl

variable (s : Pair)
/-- The state of the reduction below the parties. -/
def groundOf (u : Front Y W × Hid Y) (e : Sim S) : Ground Y W :=
  ⟨u.1.gate, u.1.step, u.1.draws, ⟨e.1.1, e.1.2, (counted k e.2).1, e.2.2⟩, u.2⟩
theorem bench_sim {σ : Type} {Q : Type} {R : Q → Type} (g : (x : Q) → σ → PMF (R x × σ)) (c : S.E.Call) (e : Sim S) (o : σ) :
    lawWith g (Bench.answer rho t k c ⟨e.1.1, e.1.2, (counted k e.2).1, e.2.2⟩) o =
      (simEngine (some (rho, standIn t)) k c e).map fun r => ((r.1, ⟨r.2.1.1, r.2.1.2, (counted k r.2.2).1, r.2.2.2⟩), o) := by
  have a := lawWith_abs (h := base (some (rho, standIn t)) k) (counted k) (Keys.Ends.base_plants rho t k) (layers c e.1) e.2
  have b := (Keys.Ends.lawWith_keeps g (Hash.law S.E) ((layers c e.1).serve (plants rho t k) (counted k e.2).1) e.2.2 o).trans
    (congrArg (PMF.map _) ((lawWith_serve _ _ _ _).trans (congrArg (PMF.map _) a.symm)))
  refine (lawWith_map _ _ _).trans ((congrArg (PMF.map _) b).trans ?_)
  simp only [simEngine, PMF.map_comp]
  rfl
section Over
variable {σ : Type} {Q : Type} {R : Q → Type} (g : (x : Q) → σ → PMF (R x × σ))
/-- The simulated engine beside a state that it does not read. -/
def beside (c : S.E.Call) (e : Sim S × σ) : PMF (Call.Ans S.E c × Sim S × σ) :=
  (simEngine (some (rho, standIn t)) k c e.1).map fun r => (r.1, r.2, e.2)
theorem bottom_soil (f : Front Y W) (c : KCall Y.keying ⊕ P.Draw) (u : (Draws P × Hid Y) × Sim S × σ) :
    (under (beside rho t k) (soil Y) c u).map (fun r => (r.1, groundOf k (⟨f.gate, f.step, r.2.1.1⟩, r.2.1.2) r.2.2.1, r.2.2.2)) =
      under g (bottom Y W rho t k) c (groundOf k (⟨f.gate, f.step, u.1.1⟩, u.1.2) u.2.1, u.2.2) := by
  obtain ⟨⟨d, h⟩, e, o⟩ := u
  have run (c : S.E.Call) : ((beside rho t k c (e, o)).map fun r => (r.1, groundOf (W := W) k (⟨f.gate, f.step, d⟩, h) r.2.1, r.2.2)) =
      (lawWith g (Bench.answer rho t k c ⟨e.1.1, e.1.2, (counted k e.2).1, e.2.2⟩) o).map fun r =>
        (r.1.1, { groundOf (W := W) k (⟨f.gate, f.step, d⟩, h) e with bench := r.1.2 }, r.2) := by
    simp only [bench_sim, beside, PMF.map_comp]; rfl
  rcases c with (c | known | ⟨a, x⟩) | z
  · cases c
    case fix => simp only [under, soil, floor, bottom, map_pure, lawWith_pure, PMF.pure_map]
    all_goals
      simp only [under, soil, floor, bottom, lawWith_map, lawWith_call, PMF.map_comp]
      exact run _
  · simp only [under, soil, floor, bottom, map_bind, lawWith_sample_seq, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_bind]
    exact congrArg _ (funext fun _ => run _)
  · simp only [under, soil, bottom, groundOf, SeedEngine.Keyed.fetch]
    split <;> simp only [map_pure, lawWith_pure, PMF.pure_map, lawWith_map, lawWith_sample, PMF.map_comp] <;> rfl
  · simp only [under, soil, floor, bottom, groundOf, SeedEngine.Keyed.fetch]
    split <;> simp only [map_pure, lawWith_pure, PMF.pure_map, lawWith_map, lawWith_sample, PMF.map_comp] <;> rfl
theorem grounded_rooted (c : Above Y W) (u : (Front Y W × Hid Y) × Sim S × σ) :
    (under (beside rho t k) (rooted Y T F W) c u).map (fun r => (r.1, groundOf k r.2.1 r.2.2.1, r.2.2.2)) =
      under g (grounded Y T F W rho t k) c (groundOf k u.1 u.2.1, u.2.2) := by
  obtain ⟨⟨f, h⟩, e, o⟩ := u
  have a := lawWith_abs (h := under (beside rho t k) (soil Y)) (h' := under g (bottom Y W rho t k))
    (fun u : (Draws P × Hid Y) × Sim S × σ => (groundOf k (⟨f.gate, f.step, u.1.1⟩, u.1.2) u.2.1, u.2.2)) (bottom_soil rho t k g f)
    ((gated T c f.gate).serve (onNames T F Wire.opens (wiredSimulator W) {S.E.plus}) f.step) ((f.draws, h), e, o)
  refine ext_mean fun φ => ?_
  have b := congrArg (mean · fun r => φ (r.1.1.1, { r.2.1 with gate := r.1.1.2, step := r.1.2 }, r.2.2)) a
  refine (mean_map _ _ _).trans ((mean_map _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans
    (Eq.symm ?_))))
  refine (mean_map _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_))
  exact b.symm.trans (mean_map _ _ _)
end Over

theorem shared_routes (c : Below Y W) (u : ((Front Y W × Hid Y) × S.Stores) × Sim S × (single S H C cap strong rho s).τ) :
    ((stand H C rho t k (single S H C cap strong rho s)).shared Y H C T F W c u).map
        (fun r => (r.1, (groundOf k r.2.1.1 r.2.2.1, r.2.1.2), r.2.2.2)) =
      under (late rho H C s) (routes Y T F W rho t k H C) c ((groundOf k u.1.1 u.2.1, u.1.2), u.2.2) := by
  obtain ⟨⟨u, w⟩, e, o⟩ := u
  rcases c with c | ⟨kid, key, x⟩
  · refine ext_mean fun φ => ?_
    have b := congrArg (mean · fun r => φ (r.1, (r.2.1, w), r.2.2)) (grounded_rooted T F rho t k (late rho H C s) c (u, e, o))
    refine (mean_map _ _ _).trans ((mean_map _ _ _).trans (Eq.symm ?_))
    refine (mean_map _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans ?_)
    have b₁ := (mean_map _ _ _).symm.trans b.symm
    exact b₁.trans ((mean_map _ _ _).trans (mean_map _ _ _))
  · simp only [Stand.shared, under, routes]
    by_cases q : kid.2.1 = rho ∧ kid.2.2 = t ∧ e.2.1.2[k]? = some kid.1
    · have n : Bench.named (groundOf k u e).bench = (namedOn e.2.1 kid.1).getD 0 := by
        funext l
        simp only [groundOf, counted, Bench.named, namedOn, q.2.2, Option.bind_some]
        cases (e.2.1.1.1.records kid.1).bind (·.first) <;> rfl
      erw [if_pos q, dif_pos q, n]
      obtain ⟨rid, rho', t'⟩ := kid
      obtain rfl : rho' = rho := q.1
      refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ ((congrArg (PMF.map _) (lawWith_map _ _ _)).trans (PMF.map_comp _ _ _)).symm)
      have one (x : Kid.J (rid, rho', t') |>.Calls) : lawWith (stand H C rho' t k (single S H C cap strong rho' s)).alone
          (call (R := Down.Ans) (.inr ⟨(rid, rho', t'), key, x⟩)) (e, o) =
          (lawWith (late rho' H C s) (handOn rho' rfl ((namedOn e.2.1 rid).getD 0) x) o).map fun r => (r.1, e, r.2) := by
        simp only [lawWith_call, Stand.alone, stand, dif_pos, Keys.Ends.cast_eq]
        rfl
      rcases x with z | y
      · exact (congrArg (PMF.map _) (one _)).trans (PMF.map_comp _ _ _)
      · cases y <;> exact (congrArg (PMF.map _) (one _)).trans (PMF.map_comp _ _ _)
    · erw [if_neg q, dif_neg q]
      have a := lawWith_abs (h := under (beside rho t k) (rooted Y T F W))
        (h' := under (late rho H C s) (grounded Y T F W rho t k))
        (fun u : (Front Y W × Hid Y) × Sim S × _ => (groundOf k u.1 u.2.1, u.2.2))
        (grounded_rooted T F rho t k (late rho H C s)) (onStore Y H C kid (streamed Y W kid) key x w) (u, e, o)
      refine ext_mean fun φ => ?_
      have b := congrArg (mean · fun r => φ (r.1.1, (r.2.1, r.1.2), r.2.2)) a
      refine (mean_map _ _ _).trans ((mean_map _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans (Eq.symm ?_)))
      refine (mean_map _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_))
      exact b.symm.trans (mean_map _ _ _)

theorem mean_toOne (hG : Grounded) {k' δ apart} (g : Given Y C k' δ apart) (r : ℕ) (B : S.Attacker W)
    (φ : Bytes × Sig → (S.J (S.K.expandA rho)).State → ℝ≥0∞) :
    mean ((real (S.J (S.K.expandA rho)).X).law (Setup.play H C (rho, S.K.expandA rho) s
        (toOne Y T F W H C r B ((rho, S.K.expandA rho), t)))) (fun z => φ z.1 z.2) =
      mean (unif (Fin (r + 1))) fun k => mean (lawWith (under (lowOn (cells Y H C cap strong) (single S H C cap strong rho s) t k) upper)
        (outer Y C T F W B) (upper₀ S, desk₀ S, fun _ => none, none))
        fun z => φ z.1.1.2 (Option.elim z.2.2.2.2 (.start _) (·.1.1)) := by
  rw [Keys.Ends.mean_play, Keys.Ends.mean_lazily _ _ _ _ Keys.Ends.start_state _ φ, toOne, dif_pos rfl]
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans (congrArg _ (funext fun k => ?_))
  have a := lawWith_abs (h := under (lowOn (cells Y H C cap strong) (single S H C cap strong rho s) t k) upper)
    (h' := (stand H C rho t k (single S H C cap strong rho s)).apart Y H C cap strong)
    (fun y : Upper S × Keys.Field (cells Y H C cap strong) (single S H C cap strong rho s) => (((y.1, y.2.1), y.2.2.2), y.2.2.1))
    (apart_on H C cap strong rho t k (single S H C cap strong rho s)) (outer Y C T F W B) (upper₀ S, desk₀ S, fun _ => none, none)
  have b := hG Γ G S Y H C P T F W k' δ apart cap strong B _ (stand H C rho t k (single S H C cap strong rho s))
    ((upper₀ S, desk₀ S), none) g _ (stand_salts H C rho t k _) fun _ h => h rfl
  have c := congrArg (mean · fun z => φ z.1.1.2 (Option.elim z.2.2.2 (.start _) (·.1.1))) b
  have a' := congrArg (mean · fun z => φ z.1.1.2 (Option.elim z.2.1.2 (.start _) (·.1.1))) a
  refine Eq.trans ?_ (((mean_map _ _ _).symm.trans a').trans ((mean_map _ _ _).symm.trans
    (c.trans ((mean_bind _ _ _).trans (mean_map _ _ _))))).symm
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans (congrArg _ (funext fun z => ?_))
  refine (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_)
  have d := lawWith_abs (h := (stand H C rho t k (single S H C cap strong rho s)).shared Y H C T F W)
    (h' := under (late rho H C s) (routes Y T F W rho t k H C)) (fun u => ((groundOf k u.1.1 u.2.1, u.1.2), u.2.2))
    (shared_routes T F H C cap strong rho t k s) (B.serve (atop Y C W) (memory₀ S))
    (((⟨⟨none, fun _ => none, fun _ => False⟩, ((z, ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩),
      Classical.arbitrary _), fun _ => none⟩, fun _ => none), Stores.start), (upper₀ S, desk₀ S), none)
  refine (congrArg (mean · _) d.symm).trans ((mean_map _ _ _).trans (Eq.symm ?_))
  exact mean_map _ _ _
end Back
open Back

theorem backIs_of (hS : StoreStep) : BackIs := by
  intro Γ G S Y H C P T F W k δ apart cap strong r B g
  refine le_of_eq (Eq.symm ?_)
  choose ok eq using fun pk m σ => show ∃ P : Prop, accepts (World.plain H S.K.expandA).hash 55 pk m σ = pure P from ⟨_, rfl⟩
  have e (k : Rho × Mat → (World.plain H S.K.expandA).Prog Prop) :
      (World.plain H S.K.expandA).matrix >>= k = sample (unif Rho) >>= fun rho => k (rho, S.K.expandA rho) := rfl
  have iff (pk m σ) : accepts (LowerBounds.Exact.fixedHash H) 55 pk m σ = pure True ↔ ok pk m σ := by
    rw [show accepts (LowerBounds.Exact.fixedHash H) 55 pk m σ = pure (ok pk m σ) from eq pk m σ]
    exact ⟨fun h => (Prog.ret.inj h) ▸ trivial, fun h => congrArg _ (eq_true h)⟩
  simp only [game, e, eq, map_pure, bind_pure_comp, Env.law_sample_seq, Env.law_map, Env.law_sample, ← mean_ind_true, mean_bind,
    mean_map]
  rw [← mean_sum, ← mean_mul]
  refine congrArg _ (funext fun rho => ?_)
  rw [← mean_sum, ← mean_mul]
  refine congrArg _ (funext fun s => ?_)
  refine (congrArg _ (mean_toOne T F H C cap strong rho _ s (grounded_of hS) g r B fun y st =>
    ind (ok (.of (rho, S.K.expandA rho) (image (S.K.expandA rho) s)) y.1 y.2 ∧ st.attempts C ≤ cap ∧
      if strong then ¬ st.Given H C (rho, S.K.expandA rho) s y.1 y.2 else ¬ st.Signed C y.1))).trans ?_
  rw [mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by simp) (by simp), ← Fin.sum_univ_eq_sum_range]
  simp only [single, iff]
end ExactSeeds.SlotBatch.Joined.Proof.Whole
