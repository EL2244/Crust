import ExactSeeds.SlotSpecified.Proof.Plan
import ExactSeeds.SlotBatch.Proof.Joined.WholeBack
/-! # The game for one key against the written forger -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call real)
open SeedEngine.Specified (Lots)
open SeedEngine.Setup.Setting (Serves)
open Joined.Proof.Keys (Upper Desk Tape base layers namedOn memory₀ upper₀ desk₀ single)
open Joined.Proof.Keys.Ends (late counted lawWith_still)
open Joined.Proof.Whole.Back (simEngine bench_sim)
open scoped ENNReal

namespace Back
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}

/-- A program with no call has its own law under any host. -/
theorem lawWith_closed {Q σ α : Type} {R : Q → Type} (g : (x : Q) → σ → PMF (R x × σ)) {p : Prog Q R α} {p' : Prog Empty (fun _ => Unit) α}
    (e : p = p'.via fun x => x.elim) (s : σ) : lawWith g p s = (LowerBounds.Exact.law p').map (·, s) := by
  subst e
  induction p' using Prog.induction_do with
  | hp a => simp only [via_pure, lawWith_pure, LowerBounds.Exact.law, Env.law_pure, PMF.pure_map]
  | hs β l k ih =>
    simp only [via_bind, via_sample, lawWith_sample_seq, ih, LowerBounds.Exact.law, Env.law_sample_seq, PMF.map_bind]
  | hc x k ih => exact x.elim

theorem engine_on (F : Family Z) {rho : Rho} (O : Single Z rho) (t : Vec 6 Fq) (k : ℕ) (c : S.E.Call) (y : Upper S × Field F O) :
    under (lowOn F O t k) upper (.inl c) y =
      (simEngine (some (rho, standIn t)) k c (y.1, y.2.1)).map fun r => (r.1, r.2.1, r.2.2, y.2.2) := by
  obtain ⟨u, d, w⟩ := y
  have e : (fun z s => lawWith (lowOn F O t k) (call (R := Low.Ans Z) (.inl z)) s) =
      fun z (s : Field F O) => (base (some (rho, standIn t)) k z s.1).map fun r => (r.1, r.2, s.2) :=
    funext fun z => funext fun s => lawWith_call _ _ _
  simp only [under, upper, lawWith_map, lawWith_via, e, lawWith_still, simEngine, PMF.map_comp]
  rfl

theorem key_on {φ : Type} (Φ : Filter Z P RB φ) (F : Family Z) {rho : Rho} (O : Single Z rho) (t : Vec 6 Fq) (k : ℕ) (kid key x)
    (f : φ) (u : Upper S) (z : Field F O) : under (under (lowOn F O t k) upper) (routed Φ) (.inr ⟨kid, key, x⟩) (f, u, z) =
      (lowOn F O t k (.inr ⟨kid, Φ.told f kid, key, x⟩) z).map fun r => (r.1, f, u, r.2) := by
  simp only [under, routed, upper, lawWith_map, lawWith_call, PMF.map_comp]
  rfl

variable (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) (V : P.Simulator B RB)
  (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool) (rho : Rho) (s : Pair) (t : Vec 6 Fq) (k : ℕ)
  (ω : Lots (Z.Y (S.K.expandA rho))) (g : (Z.low (S.K.expandA rho)).long.Streams)

/-- The simulated engine of key generation, from the states of the two simulators and the ideal step. -/
abbrev benchOf (u : Upper S) (d : Desk S × Tape S) : S.Bench := ⟨u.1, u.2, (counted k d).1, d.2⟩
/-- The state of the reduction and of the game for one key. -/
def sight (y : Front Z V × Upper S × Field (cells Z C H cap strong) (seated Z C rho H cap strong s ω g)) :
    Specified.Ground Z V rho × Option (S.J (S.K.expandA rho)).World :=
  (⟨y.1, benchOf k y.2.1 y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩, y.2.2.2.2.2)

section Natural
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (j : (x : Q) → Prog Q' R' (R x)) (kid : S.Kid)
  (hash : (z : (Z.Y (mat kid)).Raw) → Prog Q R ((Z.Y _).Ans z)) (un : kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l))
theorem fetch_via {L : Type} {Y : L → Type} (ν : (l : L) → PMF (Y l)) (l T) :
    (SeedEngine.Keyed.fetch (Q := Q) (R := R) ν l T).via j = SeedEngine.Keyed.fetch ν l T := by
  unfold SeedEngine.Keyed.fetch
  split <;> simp only [via_pure, via_map, via_sample]
theorem stream_via (i l) : (SeedEngine.Specified.stream (Z.low _) hash un i l).via j =
    SeedEngine.Specified.stream (Z.low _) (fun z => (hash z).via j) (fun i l => (un i l).via j) i l := by
  simp only [SeedEngine.Specified.stream, via_bind, via_via]
theorem step_via (c s) : (SeedEngine.Specified.step kid.J.X (filling (Z.fill _)) (Z.low _) hash un c s).via j =
    SeedEngine.Specified.step kid.J.X (filling (Z.fill _)) (Z.low _) (fun z => (hash z).via j) (fun i l => (un i l).via j) c s := by
  unfold SeedEngine.Specified.step
  rw [via_via]
  refine congrArg (fun k => Prog.via k _) (funext fun c => ?_)
  rcases c with z | ⟨i, p, u⟩
  · exact via_via ..
  · exact (via_map ..).trans (congrArg _ (stream_via j kid hash un i _))
theorem supplies_via (salt c w) : (supplies Z kid hash un salt c w).via j =
    supplies Z kid (fun z => (hash z).via j) (fun i l => (un i l).via j) salt c w := by
  obtain ⟨s, T⟩ := w
  rcases c with (c | z) | ⟨i, u⟩
  · cases c
    case fix => rfl
    case draw =>
      cases salt
      · rfl
      · simp only [supplies, Option.elim, via_map, SeedEngine.Specified.salted]
        split <;> simp only [via_pure, via_bind, via_sample]
    all_goals exact (via_map ..).trans (congrArg _ (step_via j kid hash un _ s))
  · exact (via_map ..).trans (congrArg _ (fetch_via j ..))
  · exact (via_map ..).trans (congrArg _ (stream_via j kid hash un _ _))
theorem tenant_via (key x w) : (tenant Z H C kid hash un key x w).via j =
    tenant Z H C kid (fun z => (hash z).via j) (fun i l => (un i l).via j) key x w := by
  cases x with
  | hash z => exact via_map ..
  | oracle z => exact (via_map ..).trans (congrArg _ (fetch_via j ..))
  | draw i z => simp only [tenant, via_map, via_serve, supplies_via]
  | ask y => simp only [tenant, via_map, via_serve, supplies_via]
  | clock i b u =>
    refine (via_map ..).trans (congrArg _ ?_)
    cases (w.1.party i).books[b]? with
    | none => rfl
    | some K =>
      simp only [Option.elim, SeedEngine.Specified.clocked]
      split
      · split
        exacts [(via_map ..).trans (congrArg _ (stream_via j kid hash un _ _)), rfl]
      · rfl
end Natural

theorem answer_closed {Q : Type} {R : Q → Type} (kid : S.Kid) (told key) (x : Under Z (mat kid)) (w : Cell Z kid) :
    Cell.answer (Q := Q) (R := R) H C kid told key x w =
      (Cell.answer (Q := Empty) (R := fun _ => Unit) H C kid told key x w).via fun x => x.elim := by
  let j : (c : Empty ⊕ (Z.Y (mat kid)).Raw) → Prog (Q ⊕ (Z.Y (mat kid)).Raw) (Two R (Z.Y _).Ans) (Two (fun _ => Unit) (Z.Y _).Ans c) := fun
    | .inl x => x.elim
    | .inr z => call (R := Two R (Z.Y _).Ans) (.inr z)
  have e (v : (l : Z.Label (mat kid)) → Z.Short _ l) := tenant_via H C j kid (fun z => call (R := Two (fun _ => Unit) (Z.Y _).Ans) (.inr z))
    (fun _ l => pure (v l)) key x w.1.1
  simp only [via_call, via_pure, j] at e
  simp only [Cell.answer, onStore, via_map, via_pure, via_serve, ← e, serve_via]
  congr 3
  funext c T
  rcases c with x | z
  · exact x.elim
  · simp only [serve_call, keeps]
    split <;> simp only [via_pure, via_map, via_sample]

theorem down_right (Φ : Filter Z P RB (Front Z V)) (ω₀ g₀) (go : Φ.go = through T F opens V ω₀ g₀) (told : Φ.told = Front.told)
    (c : Below Z P B) (y : Front Z V × Upper S × Field (cells Z C H cap strong) (seated Z C rho H cap strong s ω g)) :
    (under (under (lowOn (cells Z C H cap strong) (seated Z C rho H cap strong s ω g) t k) upper) (routed Φ) c y).map
        (fun r => (r.1, sight V H C cap strong rho s k ω g r.2)) =
      under (late rho H C s) (routes T F opens V H C rho t k ω₀ g₀ ω g) c (sight V H C cap strong rho s k ω g y) := by
  obtain ⟨f, u, d, w, seat, o⟩ := y
  rcases c with c | ⟨⟨rid, rho', t'⟩, key, x⟩
  · have a := lawWith_abs (h := fun c (e : Upper S × Desk S × Tape S) => simEngine (some (rho, standIn t)) k c e)
      (h' := fun c y => under (lowOn (cells Z C H cap strong) (seated Z C rho H cap strong s ω g) t k) upper (.inl c) y)
      (fun e => (e.1, e.2, w, seat, o)) (fun c e => (engine_on _ (seated Z C rho H cap strong s ω g) t k c (e.1, e.2, w, (seat, o))).symm) (through T F opens V ω₀ g₀ c f) (u, d)
    have b := lawWith_abs (h := fun c (e : Upper S × Desk S × Tape S) => simEngine (some (rho, standIn t)) k c e)
      (h' := under (late rho H C s) fun c (b : S.Bench) => b.answer rho t k c) (fun e => (benchOf k e.1 e.2, o))
      (fun c e => by simp only [under, bench_sim, PMF.map_comp]; rfl) (through T F opens V ω₀ g₀ c f) (u, d)
    refine ext_mean fun φ => ?_
    have a' := congrArg (mean · fun r => φ (r.1.1, sight V H C cap strong rho s k ω g (r.1.2, r.2))) a
    have b' := congrArg (mean · fun r => φ (r.1.1, (⟨r.1.2, r.2.1, w, seat⟩ : Specified.Ground Z V rho), r.2.2)) b
    simp only [mean_map] at a' b'
    refine (mean_map _ _ _).trans ((mean_map _ _ _).trans (Eq.trans ?_ (a'.symm.trans (b'.trans ?_)).symm.symm))
    · simp only [routed, lawWith_via, lawWith_call, go]
      rfl
    · refine Eq.symm ((mean_map _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans (mean_lawWith_serve _ _ _ _ _ _)))
  · rw [key_on, told]
    refine ext_mean fun φ => (mean_map _ _ _).trans ((mean_map _ _ _).trans (Eq.symm ((mean_map _ _ _).trans ?_)))
    by_cases e : rho' = rho ∧ t' = t ∧ d.1.2[k]? = some rid
    · have n : Bench.named (benchOf k u d) = (namedOn d.1 rid).getD 0 := by
        funext l
        simp only [counted, Bench.named, namedOn, e.2.2, Option.bind_some]
        cases (d.1.1.1.records rid).bind (·.first) <;> rfl
      refine (congrArg (fun p => mean (lawWith _ p _) _) (dif_pos e)).trans (Eq.trans ?_ (congrArg (mean · _) (dif_pos e)).symm)
      obtain ⟨rfl, rfl, e⟩ := e
      refine (mean_lawWith_map _ _ _ _ _).trans (Eq.symm ((mean_map _ _ _).trans ((mean_map _ _ _).trans ?_)))
      rw [← n]
      rfl
    · refine (congrArg (fun p => mean (lawWith _ p _) _) (dif_neg e)).trans (Eq.trans ?_ (congrArg (mean · _) (dif_neg e)).symm)
      refine Eq.symm ((mean_map _ _ _).trans ((mean_map _ _ _).trans ((mean_bind _ _ _).trans (Eq.symm ?_))))
      have one (a : Cell Z (rid, rho', t')) (ψ : _ → ℝ≥0∞) := congrArg (mean · ψ)
        (lawWith_closed (late rho H C s) (answer_closed H C (rid, rho', t') (f.told (rid, rho', t')) key x a) o)
      show mean (lawWith _ ((w (rid, rho', t')).elim _ _ >>= _) _) _ = mean ((w (rid, rho', t')).elim _ _) _
      cases w (rid, rho', t') with
      | none =>
        refine (mean_lawWith_sample_seq _ _ _ _ _).trans (congrArg _ (funext fun a => ?_))
        exact (mean_lawWith_map _ _ _ _ _).trans ((one a _).trans (mean_map _ _ _))
      | some a =>
        refine Eq.trans ?_ (mean_pure a _).symm
        exact (mean_lawWith_map _ _ _ _ _).trans ((one a _).trans (mean_map _ _ _))

theorem mean_toOne (Φ : Filtered T F opens V) (r : ℕ) (A : Attacker Z P RB) (ψ : Bytes × Sig → (S.J (S.K.expandA rho)).State → ℝ≥0∞) :
    mean ((real (S.J (S.K.expandA rho)).X).law (Setup.play H C (rho, S.K.expandA rho) s
        (toOne T F opens V H C r A ((rho, S.K.expandA rho), t)))) (fun z => ψ z.1 z.2) =
      mean (unif (Fin (r + 1))) fun k => mean (unif (Lots Z.Y₀ × Z.top.long.Streams)) fun x => mean V.first fun v =>
        mean (unif (Lots (Z.Y (S.K.expandA rho)) × (Z.low (S.K.expandA rho)).long.Streams)) fun y =>
          mean (lawWith (right (Φ.at' x) C (cells Z C H cap strong) (seated Z C rho H cap strong s y.1 y.2) t k) A
            (Right.start _ _ (front₀ V v x.1.2))) fun z => ψ z.1.2 (Option.elim z.2.2.2.2.2.2.2 (.start _) (·.1.1)) := by
  rw [Joined.Proof.Keys.Ends.mean_play, Joined.Proof.Keys.Ends.mean_lazily _ _ _ _ Joined.Proof.Keys.Ends.start_state _ ψ, toOne,
    dif_pos rfl]
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans (congrArg _ (funext fun k => ?_))
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans (congrArg _ (funext fun x => ?_))
  rw [mean_comm]
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans (congrArg _ (funext fun y => ?_))
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans (congrArg _ (funext fun v => ?_))
  refine (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_)
  have a := lawWith_abs (sight V H C cap strong rho s k y.1 y.2)
    (down_right T F opens V H C cap strong rho s t k y.1 y.2 (Φ.at' x) x.1 x.2 (Φ.go x) (Φ.told x)) (A.serve (atop RB C) (memory₀ S))
    (Right.start (cells Z C H cap strong) (seated Z C rho H cap strong s y.1 y.2) (front₀ V v x.1.2)).2
  refine (congrArg (mean · _) a.symm).trans ((mean_map _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_))
  rfl
end Back
open Back

theorem backIs : BackIs := by
  intro Γ G S Z P B RB T F opens V Φ H C cap strong r A
  refine Eq.symm ?_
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
  refine (congrArg _ (mean_toOne T F opens V H C cap strong rho s _ Φ r A fun y st =>
    ind (ok (.of (rho, S.K.expandA rho) (image (S.K.expandA rho) s)) y.1 y.2 ∧ st.attempts C ≤ cap ∧
      if strong then ¬ st.Given H C (rho, S.K.expandA rho) s y.1 y.2 else ¬ st.Signed C y.1))).trans ?_
  rw [mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by simp) (by simp), ← Fin.sum_univ_eq_sum_range]
  simp only [inside, seated, single, iff]
end ExactSeeds.SlotBatch.Joined.Specified.Proof
