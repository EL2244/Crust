import ExactSeeds.Robust.Proof.Join.HopLow
import ExactSeeds.SlotBatch.Proof.Prep.Top
import RobustTools.MainBatches
/-! # From the real batches to the ideal world with marks -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Setup
open Common hiding law
open RobustTools (Extra)
open SeedEngine.Setting (User Both func)
open LowerBounds.Exact (law law_map)
open SlotBatch.Prep (simulated)
namespace Hop

theorem map_abs {Q α β σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (abs : σ → τ) (e : ∀ x s, (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (p : Prog Q R α) (s : σ) (f : α × τ → β) :
    (lawWith h p s).map (fun r => f (r.1, abs r.2)) = (lawWith h' p (abs s)).map f := by
  rw [← lawWith_abs abs e, PMF.map_comp]; rfl
theorem map_twice {Q α β γ δ σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (f : α → β)
    (g : β × σ → γ) (k : γ → δ) : ((lawWith h (f <$> p) s).map g).map k = (lawWith h p s).map fun r => k (g (f r.1, r.2)) := by
  rw [lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
theorem law_keeps {Q Z σ : Type} {R : Q → Type} {V : Z → Type} (h : (x : Q) → σ → PMF (R x × σ)) (ν : (z : Z) → PMF (V z)) (z : Z)
    (T : Tab V) (s : σ) : lawWith h (keeps ν (.inr z) T) s = (ro ν z T).map (·, s) := by
  simp only [keeps]
  rcases e : T z with _ | v
  · rw [ro_none _ e]; simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [ro_some _ e]; simp only [lawWith_pure, PMF.pure_map]
/-- Oracles beside an environment are private oracles of the program. -/
theorem beside_law {S : SeedEngine.Setting} [S.Chosen] (E : Extra S) {Q α : Type} {R : Q → Type} (W : Env Q R)
    (p : Prog (Q ⊕ E.Hash) (Two R fun _ => S.Dg) α) : (E.beside W).law p = W.law (aside (fun _ => unif S.Dg) p) := by
  have e (s : W.σ) := lawWith_abs (h := under W.answer (keeps (V := R) fun _ : E.Hash => unif S.Dg)) (h' := (E.beside W).answer)
    Prod.swap (fun x u => by
      rcases x with x | z
      · simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp, Extra.beside]; rfl
      · simp only [under, keeps, Extra.beside, Env.random, Prod.snd_swap, Prod.fst_swap]
        cases u.1 z with
        | none => simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
        | some v => simp only [lawWith_pure, PMF.pure_map]; rfl) p (fun _ => none, s)
  rw [aside, Env.law_serve]
  simp only [Env.law, Env.served, Extra.beside, PMF.bind_map]
  refine congrArg _ (funext fun s => ?_)
  have e' := congrArg (PMF.map Prod.fst) (e s)
  rw [PMF.map_comp] at e'
  exact e'.symm

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

theorem law_marked {α : Type} (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (want : Option J.E.Dg)
    (p : Prog (J.E.User ⊕ SlotBatch.Prep.Ask J.E (J.ρ h)) (Two (User.Ans J.E) SlotBatch.Prep.Ask.Ans) α) (d : J.Desk h × Flags J) :
    (law (p.serve (marked ends want) d)).map (fun r => (r.1, r.2.1.state, r.2.1.table)) =
      lawWith (under (ro (SeedEngine.Setting.Hash.law J.E)) (prepares J h)) p (d.1.state, d.1.table) := by
  rw [law_served]
  refine lawWith_abs (fun d : J.Desk h × Flags J => (d.1.state, d.1.table)) (fun c d => ?_) p d
  rw [← law_base ends want c d.1, marked, law_map, PMF.map_comp]
  rfl

variable (J h) in
/-- The simulator of the preparation over the preparation, beside the hashes for tallies and locks. -/
abbrev lower := J.extra.beside (simulated (J.link h) J.π.reading J.D.A J.matching J.X)
variable (J) in
/-- The order of acts with the simulator of batches. -/
abbrev upper :=
  let up (c : J.E.Both) := call (R := Two (Both.Ans J.E) fun _ : J.extra.Hash => J.E.Dg) (.inl c)
  Extra.front J.X (fun z => up (.inr (.hash z))) (fun z => call (R := Two (Both.Ans J.E) fun _ => J.E.Dg) (.inr z))
    (Extra.simulator J.X J.matching up) True
variable (J h) in
/-- The simulator of batches over these. -/
abbrev stacked : Env J.extra.Call (Extra.Call.Ans J.extra) := (lower J h).served (upper J) (Inner'.start (J := J) (h := h)).sim
/-- The state of the stack in a state with marks. -/
def seen (w : J.Inner' h × Flags J) : (stacked J h).σ := (w.1.sim, (w.1.pages, w.1.desk.state, w.1.desk.table), w.1.tape)

theorem law_watch (c : J.extra.Call) (w : J.Inner' h × Flags J) :
    (law (watch c w)).map (fun r => (r.1, seen r.2)) = (stacked J h).answer c (seen w) := by
  have e := law_marked (Ends w.1.desk.state.1 w.1.pages) (wanted w.1.sim.2 c) (layers c w.1) (w.1.desk, w.2)
  have e' := congrArg (PMF.map fun r => (r.1.1.1, r.1.1.2, (r.1.2.1, r.2), r.1.2.2)) (e.trans (lawWith_serve _ _ _ _))
  rw [PMF.map_comp, PMF.map_comp] at e'
  rw [watch, law_map, PMF.map_comp]
  refine e'.trans ?_
  rw [← prepared_answer]
  refine map_abs (h' := (lower J h).answer)
    (fun u : (J.Pages h × (J.extra.Hash → Option J.E.Dg)) × (prepared J h).σ => ((u.1.1, u.2), u.1.2)) (fun x u => ?_) (upper J c w.1.sim)
      ((w.1.pages, w.1.tape), w.1.desk.state, w.1.desk.table) fun r => (r.1.1, r.1.2, r.2)
  rcases x with (x | x) | z
  · exact (map_twice ..).trans (Eq.symm ((map_twice ..).trans rfl))
  · exact (map_twice ..).trans (Eq.symm ((PMF.map_comp ..).trans rfl))
  · exact (map_twice ..).trans ((congrArg (PMF.map _) (law_keeps ..)).trans (PMF.map_comp ..))

theorem watched_law {α : Type} (E : Prog J.extra.Call (Extra.Call.Ans J.extra) α) : (watched J h).law E = (stacked J h).law E := by
  have e := lawWith_abs (h := (watched J h).answer) (h' := (stacked J h).answer) seen law_watch E (first J h)
  have s : (stacked J h).start = .pure (seen (first J h)) :=
    (congrArg _ ((congrArg _ ((congrArg _ (PMF.pure_map _ _)).trans (PMF.pure_map _ _))).trans (PMF.pure_map _ _))).trans (PMF.pure_map _ _)
  unfold Env.law
  rw [s]
  refine (PMF.pure_bind _ _).trans (Eq.trans ?_ (PMF.pure_bind _ _).symm)
  have e' := congrArg (PMF.map Prod.fst) e
  rw [PMF.map_comp] at e'
  exact e'

theorem profile_ok {A : Mat} (f : J.Fits A) : J.X.Ok J.matching := by
  refine ⟨fun x z hz => ?_, f.rings.1, f.rings.2.1, f.rings.2.2.1⟩
  obtain ⟨wide, got, shape, sep, -⟩ := f.programs x z hz
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 got
  have e := (J.π.ok _ _ hy).2
  refine ⟨?_, wide⟩
  have := SlotBatch.Prep.Proof.matched _ J.D f.design J.X y (e ▸ shape) (e ▸ sep)
  rw [e] at this
  simpa only [matching, SlotBatch.Prep.Design.Picker.matching, hy, Option.elim] using this
end Hop
open Hop

theorem toWatched : ToWatched := by
  intro Γ G J h A f α E n hn
  have ok := profile_ok f
  have hf := ExactSeeds.Proof.forms
  have sound : J.D.batch.Sound := ⟨hf.1, hf.2.2.1 _ f.design.most.1 f.design.most.2.1, f.design.cover⟩
  have same := SlotBatch.Prep.Proof.realizes J.E J.X J.matching Γ.N J.D.batch _ (J.link h) J.π.reading J.D.A f.design.setting ok sound rfl
    (fun x z hz => SlotBatch.Prep.Proof.computed _ J.D h J.π f.design J.X _ (f.programs x z hz).2.1 (f.programs x z hz).2.2.1)
  have e : J.extra.ideal J.X J.matching E = (watched J h).law E := by
    rw [watched_law, Extra.ideal, beside_law, same, ← beside_law, stacked, ← Env.law_serve]
    rfl
  rw [← e]
  haveI : Subsingleton J.E.Entry := inferInstanceAs (Subsingleton Unit)
  haveI : Subsingleton J.E.Read := inferInstanceAs (Subsingleton Unit)
  exact RobustTools.batches J.E J.extra f.design.setting J.X J.matching ok (fun x z hz => (f.programs x z hz).2.2.2.2.2)
    f.rings.2.2.2.1 f.rings.2.2.2.2 1 (.inl rfl) α E n hn
end ExactSeeds.Robust.Join.Proof
