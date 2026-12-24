import ExactSeeds.SlotSpecified.Proof.CellsRun
/-! # From the plain ideal world behind the layer to worlds apart -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof
open Classical Finset Function Common Suite
open Joined.Proof.Label
open SlotRuns (Engine)
open SeedEngine.Setting (Call)
open SeedEngine.Specified (Joint Lots Sizes beneath layered gated gate layer)
open SeedEngine.Setup.Setting (Serves Draw)
open SeedEngine.Setup.Proof (fill fill_update mean_update lawWith_fetch)
open Joined.Proof.Keys (Upper layers base upper₀ desk₀ memory₀)
open Joined.Proof.Whole.Cells (Sim engine opening ideal_eq)
open Joined.Proof.Whole.Back (only_abs simEngine)
open scoped ENNReal

namespace Cells
section Lazy
variable {Q I σ α : Type} {R : Q → Type} {U : I → Type} [Fintype I] [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
/-- The host that draws the value at the point of a call when it is first needed, and keeps it. -/
def lazily (pt : Q → Option I) (h : ((i : I) → U i) → (c : Q) → σ → PMF (R c × σ)) (c : Q) (u : σ × Tab U) : PMF (R c × σ × Tab U) :=
  match pt c with
  | none => (h (Classical.arbitrary _) c u.1).map fun r => (r.1, r.2, u.2)
  | some i => (ro (fun i => unif (U i)) i u.2).bind fun y =>
      (h (fill y.2 (Classical.arbitrary _)) c u.1).map fun r => (r.1, r.2, y.2)
theorem lazily_eq {pt : Q → Option I} {h : ((i : I) → U i) → (c : Q) → σ → PMF (R c × σ)}
    (loc : ∀ c s d d', (∀ i, pt c = some i → d i = d' i) → h d c s = h d' c s) (φ : α → σ → ℝ≥0∞) (D : Prog Q R α) (s : σ) (T : Tab U) :
    mean (unif ((i : I) → U i)) (fun d => mean (lawWith (h (fill T d)) D s) fun r => φ r.1 r.2) =
      mean (lawWith (lazily pt h) D (s, T)) fun r => φ r.1 r.2.1 := by
  induction D using Prog.induction_do generalizing s T with
  | hp a => simp only [mean_lawWith_pure, mean_const]
  | hs β l f ih =>
    simp only [mean_lawWith_sample_seq, ← ih]
    exact mean_comm _ _ _
  | hc c f ih =>
    simp only [mean_lawWith_call_seq, ← ih]
    have fixed (T : Tab U) (d₀ : (i : I) → U i) (e : ∀ d i, pt c = some i → fill T d i = d₀ i) :
        mean (unif ((i : I) → U i)) (fun d => mean (h (fill T d) c s) fun r =>
          mean (lawWith (h (fill T d)) (f r.1) r.2) fun r => φ r.1 r.2) =
        mean (h d₀ c s) fun r => mean (unif ((i : I) → U i)) fun d =>
          mean (lawWith (h (fill T d)) (f r.1) r.2) fun r => φ r.1 r.2 := by
      rw [mean_comm (h d₀ c s)]
      exact mean_congr _ fun d _ => by rw [loc c s _ d₀ (e d)]
    unfold lazily
    cases e : pt c with
    | none =>
      simp only [mean_map]
      exact fixed T _ fun _ i k => by rw [e] at k; cases k
    | some i =>
      simp only [mean_bind, mean_map]
      cases e' : T i with
      | some v =>
        rw [ro_some _ e', mean_pure]
        exact fixed T _ fun d j k => by rw [e] at k; cases k; simp [SeedEngine.Setup.Proof.fill, e']
      | none =>
        rw [ro_none _ e', mean_map, mean_update i]
        refine mean_congr _ fun v _ => ?_
        simp only [← fill_update e']
        exact fixed _ _ fun d j k => by rw [e] at k; cases k; simp [SeedEngine.Setup.Proof.fill]
theorem lazily_eq' {pt : Q → Option I} {h : ((i : I) → U i) → (c : Q) → σ → PMF (R c × σ)} (all : Fintype ((i : I) → U i))
    (loc : ∀ c s d d', (∀ i, pt c = some i → d i = d' i) → h d c s = h d' c s) (φ : α → σ → ℝ≥0∞) (D : Prog Q R α) (s : σ) :
    mean (unif ((i : I) → U i)) (fun d => mean (lawWith (h d) D s) fun r => φ r.1 r.2) =
      mean (lawWith (lazily pt h) D (s, fun _ => none)) fun r => φ r.1 r.2.1 := by
  obtain rfl := Subsingleton.elim all Pi.instFintype
  exact lazily_eq loc φ D s fun _ => none
end Lazy

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms)) (V : P.Simulator B RB)
  (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool) (ω : Lots Z.Y₀) (g : Z.top.long.Streams)

/-! ## The game over set-up and layer -/

theorem serve_through {α : Type} (A : Joint Z.top P B RB α) (f : Front Z V) :
    (fun y => (y.1.1.1, (⟨y.1.1.2, y.1.2, y.2.1, y.2.2⟩ : Front Z V))) <$>
      ((A.serve (gate T) f.gate).serve (lower T F opens V) f.step).serve (bottom ω g) (f.draws, f.notes) =
      A.serve (through T F opens V ω g) f := by
  induction A using Prog.induction_do generalizing f with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ← ih]
  | hc x k ih =>
    simp only [serve_seq, serve_call, through_eq, bind_map_left, _root_.map_bind, ← ih]
theorem beneath_eq {α : Type} (A : Joint Z.top P B RB α) : beneath T F opens V A = sample V.first >>= fun z =>
    aside (Draw.law P) (Prod.fst <$> (gated T A).serve (lower T F opens V) (z, SeedEngine.Specified.blank P)) := by
  refine congrArg (sample V.first >>= ·) (funext fun z => congrArg (fun k => aside _ (Prod.fst <$> (gated T A).serve k
    (z, SeedEngine.Specified.blank P))) (funext fun c => funext fun s => ?_))
  rcases c with c | c
  · rfl
  · cases c <;> rfl
theorem layered_eq {α : Type} (A : Joint Z.top P B RB α) :
    layered S.X (filling Z.fill₀) {S.E.plus} (Classical.arbitrary _) ω g (beneath T F opens V A) =
      sample V.first >>= fun v => Prod.fst <$> A.serve (through T F opens V ω g) (front₀ V v ω.2) := by
  have two {β : Type} (p : Prog (Z.top.Act ⊕ P.Draw) (Two SeedEngine.Specified.Streaming.Act.Ans (Draw.Ans P)) β) (d n) :
      (p.serve (keeps (Draw.law P)) d).serve (layer S.X (filling Z.fill₀) {S.E.plus} (Classical.arbitrary _) ω.1 g) n =
        (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (bottom ω g) (d, n) := by
    rw [serve_serve_pair]
    refine congrArg (fun k => _ <$> Prog.serve k p (d, n)) (funext fun c => funext fun u => ?_)
    rcases c with c | y
    · simp only [keeps, serve_map, serve_call, Functor.map_map, bottom]
    · simp only [keeps, bottom, SeedEngine.Keyed.fetch]
      cases u.1 y <;> simp only [serve_pure, serve_map, serve_sample, map_pure, Functor.map_map]
  simp only [layered, beneath_eq, serve_seq, serve_sample, bind_map_left, _root_.map_bind, aside, serve_map, gated, ← serve_through,
    Functor.map_map]
  refine congrArg _ (funext fun v => ?_)
  exact (congrArg _ (two _ _ _)).trans ((Functor.map_map ..).trans rfl)

/-- Set-up and engine, and what runs under keys, as one host. -/
def both : (c : Below Z P B) → Stores Z → Joint Z.top P B RB (c.Ans RB × Stores Z)
  | .inl c, w => (·, w) <$> call c
  | .inr ⟨kid, key, x⟩, w => (fun y => (y.1, update w kid y.2)) <$> onStore Z H C kid (streamed kid) key x (w kid)
theorem atop_serve (x : Act Z P B) (m : S.Memory) (w : Stores Z) :
    (fun r => (r.1.1, r.1.2.1, r.2)) <$> (atop RB C x (m, ())).serve (both H C) w =
      parties call C (fun kid key x (w : Stores Z) => (fun y => (y.1, update w kid y.2)) <$>
        onStore Z H C kid (streamed kid) key x (w kid)) x (m, w) := by
  cases x with
  | setup | admit | hash => simp [atop, parties, both]
  | draw i z =>
    simp only [atop, parties, host, both, serve_map, serve_call, Functor.map_map]
    exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
  | start i y =>
    simp only [atop, parties, host, both, serve_map, serve_call, Functor.map_map]
    exact congrArg (· <$> _) (funext fun a => by rcases a with _ | ⟨_, _⟩ <;> rfl)
  | join i n y =>
    simp only [atop, parties, host]
    split
    · simp only [both, serve_map, serve_call, Functor.map_map]
      exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
    · rfl
  | round i n y =>
    simp only [atop, parties, host]
    split
    · simp only [both, serve_map, serve_call, Functor.map_map]
      exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)
    · rfl
  | verdict i n y =>
    simp only [atop, parties, host]
    split
    · simp only [both, serve_seq, serve_call, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun a => by cases a <;> rfl))
    · rfl
  | clock i n u =>
    simp only [atop, parties]
    cases (m.runs i)[n]?
    · rfl
    · rfl
  | under kid y =>
    simp only [atop, parties]
    split
    · simp [both]
    · rfl
theorem whole_eq (A : Attacker Z P RB) : whole H C cap strong A =
    (fun r => Wins H C cap strong r.1.2.1 r.1.1.1 (r.2 r.1.1.1).1.1 r.1.1.2.1 r.1.1.2.2) <$>
      (A.serve (atop RB C) (memory₀ S)).serve (both H C) (Store.start Z) := by
  have e := serve_abs (fun u : (S.Memory × Unit) × Stores Z => (u.1.1, u.2))
    (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (atop RB C x u.1).serve (both H C) u.2)
    (fun x u => (Functor.map_map ..).trans (atop_serve H C x u.1.1 u.2)) A (memory₀ S, Store.start Z)
  rw [serve_serve_pair, Functor.map_map, whole]
  refine (congrArg (· >>= _) e.symm).trans ?_
  rw [bind_map_left, ← bind_pure_comp]
theorem shared_eq (c : Below Z P B) (u : Stores Z × Front Z V × Sim S) :
    (under (under engine (through T F opens V ω g)) (both H C) c u).map (fun r => (r.1, (r.2.1, r.2.2.1), r.2.2.2)) =
      shared T F opens H C ω g c ((u.1, u.2.1), u.2.2) := by
  obtain ⟨w, f, e⟩ := u
  rcases c with c | ⟨kid, key, x⟩
  · simp only [under, both, shared, lawWith_map, lawWith_call, PMF.map_comp]
    rfl
  · simp only [shared, lawWith_serve, under.eq_1 (under engine _), both, lawWith_map, PMF.map_comp]
    rfl

/-! ## Worlds that start at their first call -/

/-- The key that a call is under. -/
def point : Below Z P B → Option S.Kid
  | .inl _ => none
  | .inr y => some y.1
variable {V} in
/-- The state with the answers apart. -/
def see (u : Front Z V × Upper S × Ground (cells Z C H cap strong)) : ((Rooms Z × Front Z V) × Sim S) × Tab fun kid : S.Kid => Told Z (mat kid) :=
  (((fun kid => (u.2.2.2.1 kid).elim (Store.start Z kid, none) fun c => (c.1, c.2.2), u.1), ((u.2.1, u.2.2.1), ())),
    fun kid => (u.2.2.2.1 kid).map (·.2.1))
theorem upper_engine (Y : Family Z) (c : S.E.Call) (u : Upper S × Ground Y) :
    (under (low Y none 0) upper (.inl c) u).map (fun r => (r.1, (((r.2.1, r.2.2.1), ()) : Sim S), r.2.2.2.1)) =
      (engine c ((u.1, u.2.1), ())).map fun r => (r.1, r.2, u.2.2.1) := by
  have e := lawWith_abs (h := fun x y => low Y none 0 (.inl x) y) (fun y => (y.1, y.2.1))
    (h' := fun x (v : _ × Y.All) => (base none 0 x v.1).map fun r => (r.1, r.2, v.2))
    (fun x y => by simp only [low, PMF.map_comp]; rfl) (layers c u.1) u.2
  rw [Joined.Proof.Keys.Ends.lawWith_still] at e
  have e' := congrArg (PMF.map fun r => (r.1.1.1, ((((r.1.1.2, r.1.2), r.2.1), ()) : Sim S), r.2.2)) e
  rw [PMF.map_comp, PMF.map_comp] at e'
  simp only [under, upper, lawWith_map, lawWith_via, lawWith_call, engine, simEngine, PMF.map_comp]
  exact e'
theorem lazy_eq {Φ : Filter Z P RB (Front Z V)} (go : Φ.go = through T F opens V ω g) (told : Φ.told = Front.told) (c : Below Z P B)
    (u : Front Z V × Upper S × Ground (cells Z C H cap strong)) :
    (under (under (low (cells Z C H cap strong) none 0) upper) (routed Φ) c u).map (fun r => (r.1, see H C cap strong r.2)) =
      lazily point (eager T F opens H C ω g) c (see H C cap strong u) := by
  obtain ⟨f, up, d, w, hit⟩ := u
  rcases c with c | ⟨kid, key, x⟩
  · have e := lawWith_abs (h := fun x y => under (low (cells Z C H cap strong) none 0) upper (.inl x) y)
      (fun y => ((((y.1, y.2.1), ()) : Sim S), y.2.2.1))
      (h' := fun x (v : Sim S × (cells Z C H cap strong).All) => (engine x v.1).map fun r => (r.1, r.2, v.2))
      (upper_engine _) (through T F opens V ω g c f) (up, d, w, hit)
    rw [Joined.Proof.Keys.Ends.lawWith_still] at e
    have e' := congrArg (PMF.map fun r => (r.1.1, see H C cap strong (r.1.2, r.2.1.1.1, r.2.1.1.2, r.2.2, hit))) e
    rw [PMF.map_comp, PMF.map_comp] at e'
    simp only [under.eq_1 (under _ _), routed, go, lawWith_via, lawWith_call, lazily, point, eager, see, PMF.map_comp]
    exact e'
  · have up' (c : Cell Z kid) : see H C cap strong (f, up, d, update w kid (some c), hit) =
        (((update (see H C cap strong (f, up, d, w, hit)).1.1.1 kid (c.1, c.2.2), f), ((up, d), ())),
          update (see H C cap strong (f, up, d, w, hit)).2 kid (some c.2.1)) := by
      refine Prod.ext (Prod.ext (Prod.ext (funext fun k => ?_) rfl) rfl) (funext fun k => ?_) <;> by_cases q : k = kid
      · subst q; simp only [see, update_self]; rfl
      · simp only [see, update_of_ne q]
      · subst q; simp only [see, update_self]; rfl
      · simp only [see, update_of_ne q]
    have left : (under (under (low (cells Z C H cap strong) none 0) upper) (routed Φ) (.inr ⟨kid, key, x⟩) (f, up, d, w, hit)).map
        (fun r => (r.1, see H C cap strong r.2)) = ((w kid).elim (Cell.start Z kid) pure).bind fun c =>
          (LowerBounds.Exact.law (Cell.answer H C kid (f.told kid) key x c)).map fun y =>
            (y.1, see H C cap strong (f, up, d, update w kid (some y.2), hit)) := by
      simp only [under, routed, told, upper, low, Family.call, cells, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_bind]
      rfl
    have step (c : Cell Z kid) (T' : Tab fun kid : S.Kid => Told Z (mat kid))
        (hs : (see H C cap strong (f, up, d, w, hit)).1.1.1 kid = (c.1, c.2.2))
        (hT : update (see H C cap strong (f, up, d, w, hit)).2 kid (some c.2.1) = T') :
        (LowerBounds.Exact.law (Cell.answer H C kid (f.told kid) key x c)).map (fun y =>
          (y.1, see H C cap strong (f, up, d, update w kid (some y.2), hit))) =
        (eager (RB := RB) T F opens H C ω g (fill T' (Classical.arbitrary _)) (.inr ⟨kid, key, x⟩)
          (see H C cap strong (f, up, d, w, hit)).1).map fun r => (r.1, r.2, T') := by
      have a := answer_eq (R := fun _ : Empty => Unit) H C kid (f.told kid) key x (c.1, c.2.2) c.2.1
      have v : fill T' (Classical.arbitrary _) kid = c.2.1 := by
        simp only [SeedEngine.Setup.Proof.fill, ← hT, update_self, Option.getD_some]
      have e : eager (RB := RB) T F opens H C ω g (fill T' (Classical.arbitrary _)) (.inr ⟨kid, key, x⟩)
          (see H C cap strong (f, up, d, w, hit)).1 = (LowerBounds.Exact.law (Cell.answer H C kid (f.told kid) key x c)).map fun y =>
            (y.1, (update (see H C cap strong (f, up, d, w, hit)).1.1.1 kid (y.2.1, y.2.2.2), f), ((up, d), ())) := by
        refine congrArg (fun c => PMF.map _ (LowerBounds.Exact.law (Cell.answer H C kid (f.told kid) key x c))) ?_
        rw [v]
        exact Prod.ext (congrArg (·.1) hs) (Prod.ext rfl (congrArg (·.2) hs))
      rw [e, show Cell.answer H C kid (f.told kid) key x c = _ from a]
      simp only [up', Joined.Proof.Whole.Store.law_map, PMF.map_comp, ← hT]
      rfl
    rw [left]
    simp only [lazily, point]
    cases e : w kid with
    | none =>
      have t : (see H C cap strong (f, up, d, w, hit)).2 kid = none := by simp only [see, e]; rfl
      rw [ro_none _ t]
      refine (PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun v => ?_)) (PMF.bind_map ..).symm)
      exact step (Store.start Z kid, v, none) _ (by simp only [see, e]; rfl) (by dsimp only; congr; exact Subsingleton.elim _ _)
    | some c =>
      have t : (see H C cap strong (f, up, d, w, hit)).2 kid = some c.2.1 := by simp only [see, e]; rfl
      rw [ro_some _ t]
      refine (PMF.pure_bind ..).trans (Eq.trans ?_ (PMF.pure_bind ..).symm)
      exact step c _ (by simp only [see, e]; rfl) (by rw [← t, update_eq_self])
end Cells
open Cells

theorem toCells : ToCells := by
  intro Γ G S Z P B RB T F opens V Φ H C cap strong z A fits
  let win (r : (S.Kid × Bytes × Sig) × S.Memory × Unit) (w : Stores Z) : ℝ≥0∞ :=
    ind (Wins H C cap strong r.2.1 r.1.1 (w r.1.1).1.1 r.1.2.1 r.1.2.2)
  let D := A.serve (atop RB C) (memory₀ S)
  have first (ω g) : (S.π.world S.X).law (layered S.X (filling Z.fill₀) {S.E.plus} (Classical.arbitrary _) ω g
      (beneath T F opens V (whole H C cap strong A))) True = mean V.first fun v => mean (lawWith (shared T F opens H C ω g) D
        ((Store.start Z, front₀ V v ω.2), opening S)) fun r => win r.1 r.2.1.1 := by
    rw [ideal_eq, layered_eq, mean_lawWith_sample_seq]
    refine congrArg _ (funext fun v => ?_)
    rw [mean_lawWith_map, mean_lawWith_serve, whole_eq, mean_lawWith_map, mean_lawWith_serve]
    have a := lawWith_abs (fun u : Stores Z × Front Z V × Sim S => ((u.1, u.2.1), u.2.2)) (shared_eq T F opens V H C ω g) D
      (Store.start Z, front₀ V v ω.2, opening S)
    exact Eq.symm ((congrArg (mean · _) a.symm).trans (mean_map _ _ _))
  have second (ω g r v) : mean (lawWith (shared T F opens H C ω (patch g r)) D ((Store.start Z, front₀ V v ω.2), opening S))
      (fun r => win r.1 r.2.1.1) = mean (lawWith (eager T F opens H C ω g r) D
        ((fun kid => (Store.start Z kid, none), front₀ V v ω.2), opening S)) fun r => win r.1 (bare r.2).1.1 := by
    have a := only_abs (fun u : (S.Memory × Unit) × (Rooms Z × Front Z V) × Sim S => (u.1, bare u.2))
      (fun c u _ i => same_step T F opens H C ω g r fits c u i) (fun c u _ i => settled_step T F opens H C ω g r c u i) (only_true A)
      (s := (memory₀ S, (fun kid => (Store.start Z kid, none), front₀ V v ω.2), opening S))
      ⟨fun _ h => absurd h Bool.false_ne_true, fun _ h => absurd rfl h, fun i h => h.elim (absurd rfl) fun ⟨_, h⟩ => absurd rfl h,
        fun kid => ⟨.first _, fun _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩, fun _ _ => rfl, fun _ h => absurd rfl h⟩
    rw [mean_lawWith_serve, mean_lawWith_serve]
    exact (congrArg (mean · _) a.symm).trans (mean_map _ _ _)
  have third (ω g v) : mean (unif (Hid Z)) (fun r => mean (lawWith (eager T F opens H C ω g r) D
      ((fun kid => (Store.start Z kid, none), front₀ V v ω.2), opening S)) fun r => win r.1 (bare r.2).1.1) =
      mean (lawWith (left (Φ.at' (ω, g)) C (cells Z C H cap strong) none 0) A (Left.start _ (front₀ V v ω.2)))
        fun r => ind (Won C (cells Z C H cap strong) r) := by
    refine (lazily_eq' (U := fun kid : S.Kid => Told Z (mat kid)) (pt := point) (h := eager T F opens H C ω g) _
      (fun c s d d' e => ?_) (fun a s => win a (bare s).1.1) D _).trans ?_
    · rcases c with c | ⟨kid, key, x⟩
      · rfl
      · simp only [eager, e kid rfl]
    have a := lawWith_abs (see H C cap strong) (lazy_eq T F opens V H C cap strong ω g (Φ.go (ω, g)) (Φ.told (ω, g))) D
      (front₀ V v ω.2, upper₀ S, desk₀ S, fun _ => none, False)
    refine (congrArg (mean · _) a.symm).trans ((mean_map _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans
      (congrArg _ (funext fun y => ?_))))
    simp only [win, Wins, Won, cells, Joined.Proof.Whole.Forged, see, bare]
    cases y.2.2.2.2.2.1 y.1.1 <;> rfl
  refine le_of_eq ((PMF.bind_apply _ _ _).trans ?_)
  rw [mean_unif_prod]
  refine congrArg (mean _) (funext fun ω => (PMF.bind_apply _ _ _).trans ?_)
  refine (congrArg (mean _) (funext fun g => first ω g)).trans ((mean_patch _).trans (congrArg (mean _) (funext fun g => ?_)))
  rw [mean_comm]
  exact congrArg _ (funext fun v => (congrArg _ (funext fun r => second ω g r v)).trans (third ω g v))
end ExactSeeds.SlotBatch.Joined.Specified.Proof
