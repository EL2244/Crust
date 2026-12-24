import ExactSeeds.SlotBatch.Proof.Joined.HopLow
import ExactSeeds.SlotBatch.Proof.Prep.All
/-! # From the real engine to the ideal world with marks -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Setup
open Common hiding law
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash front real ideal func)
open LowerBounds.Exact (law law_map)
open Prep (simulated)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

theorem law_marked {α : Type} (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (want : Option J.E.Dg)
    (p : Prog (J.E.User ⊕ Prep.Ask J.E (J.ρ h)) (Two (User.Ans J.E) Prep.Ask.Ans) α) (d : J.Desk h × Flags J) :
    (law (p.serve (marked ends want) d)).map (fun r => (r.1, r.2.1.state, r.2.1.table)) =
      lawWith (under (ro (Hash.law J.E)) (prepares J h)) p (d.1.state, d.1.table) := by
  rw [law_served]
  refine lawWith_abs (fun d : J.Desk h × Flags J => (d.1.state, d.1.table)) (fun c d => ?_) p d
  rw [← law_base ends want c d.1, marked, law_map, PMF.map_comp]
  rfl

variable (J h) in
/-- The simulator of the engine over the simulator of the preparation, over the preparation. -/
abbrev stacked : Env J.E.Call (Call.Ans J.E) :=
  (simulated (J.link h) J.π.reading J.D.A J.matching J.X).served (SeedEngine.Setting.frontBy J.X J.matching J.sampled) (Inner.start (J := J) (h := h)).sim

theorem law_watch (c : J.E.Call) (w : J.Inner h × Flags J) :
    (law (watch c w)).map (fun r => (r.1, r.2.1.sim, r.2.1.pages, r.2.1.desk.state, r.2.1.desk.table)) =
      (stacked J h).answer c (w.1.sim, w.1.pages, w.1.desk.state, w.1.desk.table) := by
  have e := law_marked (Ends w.1.desk.state.1 w.1.pages) (wanted w.1.sim c) (layers c w.1) (w.1.desk, w.2)
  have e' := congrArg (PMF.map fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) (e.trans (lawWith_serve _ _ _ _))
  rw [PMF.map_comp, PMF.map_comp] at e'
  rw [watch, law_map, PMF.map_comp]
  refine e'.trans ?_
  rw [← prepared_answer]
  refine congrArg (PMF.map _) (congrArg (lawWith · _ _) (?_ : _ = (simulated (J.link h) J.π.reading J.D.A J.matching J.X).answer))
  funext x u
  rcases x with x | x <;> rfl

theorem watched_law {α : Type} (E : Prog J.E.Call (Call.Ans J.E) α) : (watched J h).law E = (stacked J h).law E := by
  have e := lawWith_abs (h := (watched J h).answer) (h' := (stacked J h).answer)
    (fun w : J.Inner h × Flags J => (w.1.sim, w.1.pages, w.1.desk.state, w.1.desk.table)) law_watch E (first J h)
  have s : (stacked J h).start = .pure ((first J h).1.sim, (first J h).1.pages, (first J h).1.desk.state,
      (first J h).1.desk.table) := by
    exact (congrArg _ ((congrArg _ (PMF.pure_map _ _)).trans (PMF.pure_map _ _))).trans (PMF.pure_map _ _)
  unfold Env.law
  rw [s]
  refine (PMF.pure_bind _ _).trans (Eq.trans ?_ (PMF.pure_bind _ _).symm)
  have e' := congrArg (PMF.map Prod.fst) e
  rw [PMF.map_comp] at e'
  exact e'

theorem profile_ok (hm : Prep.Design.Matched) {A : Mat} {C : Finset G.H} {k : ℕ} (f : J.Fits A C k) : J.X.Ok J.matching := by
  refine ⟨fun x z hz => ?_, f.rings.1, f.rings.2.1, f.rings.2.2.1⟩
  obtain ⟨wide, got, shape, sep, -⟩ := f.programs x z hz
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 got
  have e := (J.π.ok _ _ hy).2
  refine ⟨?_, wide⟩
  have := hm _ J.D f.design J.X y (e ▸ shape) (e ▸ sep)
  rw [e] at this
  simpa only [matching, Prep.Design.Picker.matching, hy, Option.elim] using this

theorem toWatched_of (hr : SeedEngine.RealizesSampled) (hp : Prep.Realizes) (hc : Prep.Design.Computed) (hm : Prep.Design.Matched)
    (hf : Batch.Forms) : ToWatched := by
  intro Γ G J h A C k f α E n hn
  have ok := profile_ok hm f
  have sound : J.D.batch.Sound := ⟨hf.1, hf.2.2.1 _ f.design.most.1 f.design.most.2.1, f.design.cover⟩
  have same := hp J.E J.X J.matching Γ.N J.D.batch _ (J.link h) J.π.reading J.D.A f.design.setting ok sound rfl
    (fun x z hz => hc _ J.D h J.π f.design J.X _ (f.programs x z hz).2.1 (f.programs x z hz).2.2.1)
  have e : (SeedEngine.Setting.idealBy J.X J.matching J.sampled).law E = (watched J h).law E := by
    rw [watched_law, SeedEngine.Setting.idealBy, stacked, ← Env.law_serve, ← Env.law_serve, same]
    rfl
  rw [← e]
  refine hr J.E f.design.setting J.X J.matching ok _ (fun x z hz _ => ?_) k 1 f.rings.2.2.2.1 f.rings.2.2.2.2 (.inl rfl) α E n hn
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (f.programs x z hz).2.1
  obtain e := (J.π.ok _ _ hy).2
  refine ⟨Prep.Design.layout y, Prep.Design.gap y, e ▸ Prep.Proof.Rules.plain y f.design.times, ?_, ?_⟩
  · rw [← e]
    refine ⟨fun a m => Prod.ext rfl (funext fun p => ?_), fun a m p k => if_pos k, fun a m => ⟨Prod.ext rfl (funext fun p => ?_),
      fun p k _ => if_pos k⟩⟩
    · by_cases k : (Prep.Design.program y).Masked p <;> simp [Prep.Design.layout, k]
    · show (if (Prep.Design.program y).Masked p then 0 else if (Prep.Design.program y).Masked p then m p else
        if (Prep.Design.program y).Masked p then 0 else a.2 p) = if (Prep.Design.program y).Masked p then 0 else a.2 p
      split_ifs <;> rfl
  · simp only [matching, Prep.Design.Picker.matching, hy, Option.elim]
    rw [← e]; rfl
end ExactSeeds.SlotBatch.Joined.Proof
