import Refine.Glaze.Proof.Pairs.Moves
import Refine.Glaze.Proof.Reasons.Run
/-! # A run under other keys and masks -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common (Leaves)
variable {Y : Setup} {α β : Type}

/-! ## Logs that differ in responses alone -/
structure SameLog (w w' : Log Y.S) : Prop where
  pub : w.pub = w'.pub
  started : w.Started = w'.Started
  noted : w.Noted = w'.Noted
  corrupt : w.Corrupt = w'.Corrupt
  joins : joinsOf w = joinsOf w'
  answers : answersOf w = answersOf w'
theorem SameLog.symm {w w' : Log Y.S} (h : SameLog w w') : SameLog w' w := ⟨h.1.symm, h.2.symm, h.3.symm, h.4.symm, h.5.symm, h.6.symm⟩
theorem SameLog.add {w w' : Log Y.S} (h : SameLog w w') (i run x d y o n) :
    SameLog (w.add (.step i run x (shifted d y, o) n)) (w'.add (.step i run x (y, o) n)) := by
  refine ⟨h.pub, funext₃ fun j r t => propext ?_, funext₃ fun j r t => propext ?_, funext fun j => propext ?_, ?_, ?_⟩
  · have := congrFun₃ h.started j r t
    simp only [Log.Started, Log.add, List.mem_cons, exists_or, Common.Threshold.Event.step.injEq, eq_iff_iff] at this ⊢
    simp only [this, and_assoc, exists_and_left, exists_eq, and_true]
  · have := congrFun₃ h.noted j r t
    simp only [Log.Noted, Log.add, List.mem_cons, or_and_right, exists_or, Common.Threshold.Event.step.injEq, eq_iff_iff] at this ⊢
    simp only [this, and_assoc, exists_and_left, exists_eq_left, exists_eq, true_and]
  · have := congrFun h.corrupt j
    simpa [Log.Corrupt, Log.add] using this
  · simp only [joinsOf, Log.add, List.filterMap_cons]
    rw [show w.events.filterMap _ = w'.events.filterMap _ from h.joins]
    rcases x with _ | ⟨x, _⟩
    · rfl
    · cases x <;> rfl
  · simp only [answersOf, Log.add, List.filterMap_cons]
    rw [show w.events.filterMap _ = w'.events.filterMap _ from h.answers]
    rcases x with _ | ⟨x, _⟩
    · rfl
    · cases x <;> try rfl
      cases y <;> try rfl
      rename_i y; cases y <;> rfl
theorem SameLog.allows {w w' : Log Y.S} (h : SameLog w w') (i run x) : Y.model.allows w i run x ↔ Y.model.allows w' i run x := by
  by_cases c : x matches .inr (.pool1 .., _) | .inr (.answer .., _)
  · rcases x with _ | ⟨x, _⟩
    · cases c
    · cases x <;> first | cases c | skip
      · rw [allows_pool1, allows_pool1, h.joins]
      · rw [allows_answer, allows_answer, h.answers]
  · exact iff_of_true (allows_other w i run x c) (allows_other w' i run x c)
theorem SameLog.wins {w w' : Log Y.S} (h : SameLog w w') (f : Forgery (types Y.G)) :
    (Y.model.Protects w (Common.Threshold.strictAt 0) f.origin → Y.model.Protects w' (Common.Threshold.strictAt 0) f.origin) ∧
    (Y.model.New w w.Approved false 0 f → Y.model.New w' w'.Approved false 0 f) := by
  have agreed (a b) : Y.model.Agreed w' (Common.Threshold.strictAt 0) a b → Y.model.Agreed w (Common.Threshold.strictAt 0) a b := by
    simp only [Common.Threshold.Model.Agreed, Common.Threshold.strictAt, Log.Party, h.started]; exact id
  have honest : Y.model.Honest w = Y.model.Honest w' := by
    funext a b; simp only [Common.Threshold.Model.Honest, Log.Party, h.noted, h.corrupt]
  refine ⟨fun ⟨b, r⟩ => ⟨by simpa only [Log.Born, Log.Party, h.pub, h.started, h.noted] using b, fun a ha => ?_⟩, fun n a ha => ?_⟩
  · have : Y.model.Reach w (Common.Threshold.strictAt 0) f.origin a := by
      induction ha with
      | first => exact .first
      | next _ x ih => exact .next ih (agreed _ _ x)
    simpa only [Common.Threshold.Model.Fit, honest] using r a this
  · have : Y.model.Line w (Common.Threshold.strictAt 0) f.origin a := by
      induction ha with
      | first => exact .first
      | next _ x m y ih => exact .next ih (agreed _ _ x) m (by simpa only [Log.Party, h.started, h.noted] using y)
    refine fun ⟨r, e, c, m, y⟩ => n a this ⟨r, e, c, m, ?_⟩
    simpa only [Log.Approved, Log.Party, h.started] using y

/-! ## One step -/
def repairS (q : Party Y.ρ → B32) (s : Y.S.State) : Y.S.State := ((repair q s.1.1, s.1.2), s.2)
variable {g g' : Y.Tables}
theorem step_twin {p' : Party Y.ρ → B32} {s : Y.S.State} (h : Twin g g' s.1.1.1.2.2.pair p') (hN : Y.ρ.N ≤ 20) (i run x seed z) :
    ev g' i (Y.S.step i run x seed (repairS p' s)) z = (ev g i (Y.S.step i run x seed s) z).map fun r =>
      ((((shifted (gap g g' s.1.1.1.2.2.pair p' i s.1.1.1.2.1 (x.map id (·.1))) r.1.1.1.1, r.1.1.1.2), r.1.1.2), repairS p' r.1.2), r.2) := by
  show ev g' i (if Empty₃ x then _ else _) z = (ev g i (if Empty₃ x then _ else _) z).map _
  split
  · show PMF.pure _ = PMF.map _ (PMF.pure ((((Said₂.inner Said.refused, none), []), s), z))
    rw [PMF.pure_map]; rfl
  have e : supplied g' i seed (x.map id (·.1)) = supplied g i seed (x.map id (·.1)) := by
    rcases x with _ | ⟨x, _⟩
    · rfl
    · cases x <;> simp only [Sum.map_inr, supplied, h.plain (.inr _) rfl]
  rw [ev_bind, ev_bind, ev_supply, ev_supply, PMF.pure_bind, PMF.pure_bind, ev_map, ev_map, e]
  refine (congrArg (PMF.map _) (step₂_twin h hN i _ _ run _ s.2 (s.1.2, none) z)).trans ?_
  rw [PMF.map_comp, PMF.map_comp]; rfl
theorem step_marked (i run x seed) (s : Y.S.State) {t : Marks Y} (h : Marked t i s.1.1.1.2.1) :
    Leaves (fun r => Marked (t.after i (x.map id (·.1)) r.1.1.1) i r.2.1.1.1.2.1 ∧ ∀ id b y os v, x = .inr (.answer id b y, os) →
      r.1.1.1 = .inner (.response v) → provedAt s.1.1.1.2.1 id b ≠ none) (Y.S.step i run x seed s) := by
  show Leaves _ (if Empty₃ x then _ else _)
  split
  · rename_i e
    rcases x with _ | ⟨x, _⟩
    · cases e
    · cases x <;> first | exact ⟨h, nofun⟩ | cases e
  refine leaves_next _ fun u => leaves_map (leaves_serve _ _ _ (P := fun r => Marked (t.after i (x.map id (·.1)) r.1.1) i r.1.2.1.2.1 ∧
    ∀ id b y os v, x = .inr (.answer id b y, os) → r.1.1 = .inner (.response v) → provedAt s.1.1.1.2.1 id b ≠ none) ?_) fun _ c => c
  have both {γ : Type} {P P' : γ → Prop} (p : Calls₂ Y.G γ) (a : Leaves P p) (b : Leaves P' p) : Leaves (fun r => P r ∧ P' r) p := by
    induction p with
    | ret _ => exact ⟨a, b⟩
    | draw _ _ ih => exact fun v => ih v (a v) (b v)
    | ask _ _ ih => exact fun v => ih v (a v) (b v)
  refine both _ (step₂_marked u i run _ s.1.1 s.2 h) ?_
  by_cases c : ∃ id b y os, x = .inr (.answer id b y, os)
  · obtain ⟨id, b, y, os, rfl⟩ := c
    exact leaves_mono _ (step₂_proved u i run id b y s.1.1 s.2) fun r c _ _ _ _ v e => by cases e; exact c v
  · exact leaves_mono _ (leaves_all _) fun r _ id b y os v e => (c ⟨_, _, _, _, e⟩).elim

/-! ## The two hosts -/
variable (g g') (ans : Y.Tables) (corr : Marks Y → Party Y.ρ → Command (types Y.G) ⊕ In₂ Y.G → Response)
/-- The game on the tables g', with notes, where each response is moved by corr. -/
def mended : (x : Common.Threshold.Move Y.S) → Marks Y × Config Y.S → PMF (x.Reply × Marks Y × Config Y.S)
  | .oracle z, s => .pure (ans z, s)
  | .step i run x, s => (fixed g' (Y.model.answer (.step i run x) s.2)).map fun r =>
    (r.1.map fun y => ((shifted (corr s.1 i (x.map id (·.1))) y.1.1, y.1.2), y.2), r.1.elim s.1 fun y => s.1.after i (x.map id (·.1)) y.1.1, r.2)
  | .corrupt i, s => (fixed g' (Y.model.answer (.corrupt i) s.2)).map fun r => (r.1, s.1, r.2)
  | .ideal c x, s => (fixed g' (Y.model.answer (.ideal c x) s.2)).map fun r => (r.1, s.1, r.2)
def plainly : (x : Common.Threshold.Move Y.S) → Config Y.S → PMF (x.Reply × Config Y.S)
  | .oracle z, s => .pure (ans z, s)
  | .step i run x, s => fixed g (Y.model.answer (.step i run x) s)
  | .corrupt i, s => fixed g (Y.model.answer (.corrupt i) s)
  | .ideal c x, s => fixed g (Y.model.answer (.ideal c x) s)
variable (p p' : Party Y.ρ → Party Y.ρ → B32)
structure Paired (t : Marks Y) (c c' : Config Y.S) : Prop where
  log : SameLog c.log c'.log
  corrupt : c'.log.Corrupt = (· ∈ Y.C)
  shared : c.shared = c'.shared
  state : ∀ i ∉ Y.C, (c'.state i).1.1.1.2.2.pair = p i ∧ c.state i = repairS (p' i) (c'.state i) ∧ Marked t i (c'.state i).1.1.1.2.1
variable {g g' corr p p'}
theorem after_shifted (t : Marks Y) (i x d y) : t.after i x (shifted d y) = t.after i x y := by
  unfold shifted
  split
  · rcases x with _ | x
    · rfl
    · cases x <;> rfl
  · rfl
theorem one_move (hN : Y.ρ.N ≤ 20) (twin : ∀ i ∉ Y.C, Twin g g' (p i) (p' i))
    (hc : ∀ t, ∀ i ∉ Y.C, ∀ l x, Marked t i l → gap g g' (p i) (p' i) i l x + corr t i x = 0 ∨ ∃ id b y, x = .inr (.answer id b y) ∧ provedAt l id b = none)
    (x) {t c c'} (h : Paired p p' t c c') : ∃ F : x.Reply × Config Y.S → Marks Y × Config Y.S, mended g' ans corr x (t, c) = (plainly g ans x c').map (fun r => (r.1, F r)) ∧
      ∀ r ∈ (plainly g ans x c').support, Paired p p' (F r).1 (F r).2 r.2 := by
  have still (v : x.Reply) (e : mended g' ans corr x (t, c) = .pure (v, t, c)) (e' : plainly g ans x c' = .pure (v, c')) :
      ∃ F : x.Reply × Config Y.S → Marks Y × Config Y.S, mended g' ans corr x (t, c) = (plainly g ans x c').map (fun r => (r.1, F r)) ∧
      ∀ r ∈ (plainly g ans x c').support, Paired p p' (F r).1 (F r).2 r.2 :=
    ⟨fun _ => (t, c), by rw [e, e', PMF.pure_map], fun r hr => by rw [e'] at hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h⟩
  have bad : c.log.Corrupt = (· ∈ Y.C) := h.log.corrupt.trans h.corrupt
  rcases x with z | ⟨i, run, x⟩ | i | ⟨who, x⟩
  · exact still (ans z) rfl rfl
  · by_cases ok : i ∉ Y.C ∧ Y.model.allows c'.log i run x ∧ (x.isLeft → ∀ y, ¬ c'.log.Started i run y)
    swap
    · refine still none ?_ ?_
      · rw [mended, Common.Threshold.Model.answer, if_neg (by rwa [bad, h.log.allows, h.log.started])]; exact PMF.pure_map ..
      · rw [plainly, Common.Threshold.Model.answer, if_neg (by rwa [h.corrupt])]; rfl
    have law (g : Y.Tables) (c : Config Y.S) (b : c.log.Corrupt = (· ∈ Y.C))
        (ok : ¬ c.log.Corrupt i ∧ Y.model.allows c.log i run x ∧ (x.isLeft → ∀ y, ¬ c.log.Started i run y)) :
        fixed g (Y.model.answer (.step i run x) c) = (Common.unif B32).bind fun seed => (ev g i (Y.S.step i run x seed (c.state i)) c.shared).map fun r =>
          (some r.1.1, ⟨c.log.add (.step i run x r.1.1.1 r.1.1.2), @update _ _ (fun _ _ => propDecidable _) c.state i r.1.2, r.2⟩) := by
      rw [Common.Threshold.Model.answer, if_pos ok, fix_bind, b]
      refine (congrArg (PMF.bind · _) (PMF.bind_pure _)).trans (congrArg _ (funext fun seed => ?_))
      rw [fix_bind]; rfl
    obtain ⟨s1, s2, s3⟩ := h.state i ok.1
    have tw := twin i ok.1
    have self : Twin g g (c'.state i).1.1.1.2.2.pair (p i) := s1 ▸ ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    let d := gap g g' (p i) (p' i) i (c'.state i).1.1.1.2.1 (x.map id (·.1))
    have good (seed) (r) (hr : r ∈ (ev g i (Y.S.step i run x seed (c'.state i)) c'.shared).support) : r.1.2.1.1.1.2.2.pair = p i ∧
        Marked (t.after i (x.map id (·.1)) r.1.1.1.1) i r.1.2.1.1.1.2.1 ∧ shifted (corr t i (x.map id (·.1))) (shifted d r.1.1.1.1) = r.1.1.1.1 := by
      obtain ⟨m1, m2⟩ := leaves_fixed g _ (leaves_serve _ _ _ (step_marked i run x seed (c'.state i) s3)) r hr
      refine ⟨?_, m1, ?_⟩
      · have := step_twin self hN i run x seed c'.shared
        rw [show repairS (p i) (c'.state i) = c'.state i by rw [← s1]; rfl] at this
        rw [this] at hr
        obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        rfl
      · generalize r.1.1.1.1 = y at m2
        unfold shifted
        split
        · rename_i e
          split at e
          · cases e
            rcases hc t i ok.1 _ (x.map id (·.1)) s3 with z | ⟨id, b, y, e, n⟩
            · rw [add_assoc, z, add_zero]
            · rcases x with _ | ⟨x, os⟩ <;> cases e
              exact (m2 _ _ _ _ _ rfl rfl n).elim
          · rename_i n; exact (n _ e).elim
        · rename_i n
          split
          · exact (n _ rfl).elim
          · rfl
    refine ⟨fun r => r.1.elim (t, c) fun y => (t.after i (x.map id (·.1)) y.1.1,
      ⟨c.log.add (.step i run x (shifted d y.1.1, y.1.2) y.2), @update _ _ (fun _ _ => propDecidable _) c.state i (repairS (p' i) (r.2.state i)), r.2.shared⟩), ?_, fun r hr => ?_⟩
    · rw [mended, plainly, law g c' h.corrupt (by rwa [h.corrupt]), law g' c bad (by rwa [bad, h.log.allows, h.log.started]), PMF.map_bind, PMF.map_bind]
      refine congrArg _ (funext fun seed => ?_)
      rw [s2, h.shared, step_twin (s1 ▸ tw) hN, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      refine bind_same fun r hr => congrArg PMF.pure ?_
      simp only [Function.comp, Option.map_some, Option.elim_some, update_self, s1, after_shifted, (good seed r hr).2.2, d]
    · rw [plainly, law g c' h.corrupt (by rwa [h.corrupt])] at hr
      obtain ⟨seed, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨h.log.add .., Eq.trans (funext fun j => propext (by simp [Log.Corrupt, Log.add])) h.corrupt, rfl, fun j hj => ?_⟩
      by_cases e : j = i
      · subst e; simp only [Option.elim_some, update_self]; exact ⟨(good seed r hr').1, trivial, (good seed r hr').2.1⟩
      · have up (f : Party Y.ρ → Y.S.State) (v) : @update _ _ (fun _ _ => propDecidable _) f i v j = f j := by simp [e]
        simp only [Option.elim_some, up]
        refine ⟨(h.state j hj).1, (h.state j hj).2.1, ?_⟩
        rcases x with _ | ⟨x, _⟩
        · exact (h.state j hj).2.2
        · intro id q hq
          simp only [Marks.after, Sum.map_inr, Sum.elim_inr, next_other t e]
          exact (h.state j hj).2.2 id q hq
  · exact still none (PMF.pure_map ..|>.trans (by simp [Setup.model, Streams.model, Common.Threshold.Model.static]))
      (congrArg PMF.pure (by simp [Setup.model, Streams.model, Common.Threshold.Model.static]))
  · by_cases ok : ∀ i ∈ who, i ∈ Y.C
    swap
    · refine still none ?_ ?_
      · rw [mended, Common.Threshold.Model.answer, if_neg (by rwa [bad])]; exact PMF.pure_map ..
      · rw [plainly, Common.Threshold.Model.answer, if_neg (by rwa [h.corrupt])]; rfl
    refine ⟨fun r => (t, { c with shared := r.2.shared }), ?_, fun r hr => ?_⟩
    · rw [mended, plainly, Common.Threshold.Model.answer, Common.Threshold.Model.answer, if_pos (by rwa [bad]), if_pos (by rwa [h.corrupt]),
        fix_map, fix_map, PMF.map_comp, PMF.map_comp, bad, h.corrupt, h.shared]
      rfl
    · rw [plainly, Common.Threshold.Model.answer, if_pos (by rwa [h.corrupt]), fix_map] at hr
      obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨h.log, h.corrupt, rfl, h.state⟩
theorem whole_run (hN : Y.ρ.N ≤ 20) (twin : ∀ i ∉ Y.C, Twin g g' (p i) (p' i)) (plain : ∀ x, g' (.inl (.inl x)) = g (.inl (.inl x)))
    (hc : ∀ t, ∀ i ∉ Y.C, ∀ l x, Marked t i l → gap g g' (p i) (p' i) i l x + corr t i x = 0 ∨ ∃ id b y, x = .inr (.answer id b y) ∧ provedAt l id b = none)
    (B : Prog (Common.Threshold.Move Y.S) Common.Threshold.Move.Reply (Forgery (types Y.G))) : ∀ t c c', Paired p p' t c c' →
    ((lawWith (mended g' ans corr) B (t, c)).bind fun z => fixed g' (Y.model.unapproved 0 z.1 z.2.2)) =
      (lawWith (plainly g ans) B c').bind fun z => fixed g (Y.model.unapproved 0 z.1 z.2) := by
  induction B with
  | ret f =>
    intro t c c' h
    rw [lawWith, lawWith, PMF.pure_bind, PMF.pure_bind]
    have e : Y.model.unapproved 0 f c = Y.model.unapproved 0 f c' := by
      simp only [Common.Threshold.Model.unapproved, Common.Threshold.Model.forged, Common.Threshold.Model.valid,
        propext (Iff.intro (h.log.wins f).1 (h.log.symm.wins f).1), propext (Iff.intro (h.log.wins f).2 (h.log.symm.wins f).2), h.log.pub]
    rw [e]
    refine fixed_same (o := fun z => !(z matches .inl (.inl _))) (fun z hz => ?_) _ ?_
    · rcases z with (_ | _) | _ <;> first | exact plain _ | cases hz
    · exact c_then (c_then (c_via (o := fun y => !(y matches .inl _)) (fun y => c_call (by cases y <;> exact le_rfl)) _ 0 (by
        simp only [Common.accepts, Common.verify, Common.recompute, Common.digest, world₃, Common.World.romWith]; spare_walk)) fun _ => trivial) fun _ => trivial
  | draw l k ih => exact fun t c c' h => by rw [lawWith, lawWith, PMF.bind_bind, PMF.bind_bind]; exact congrArg _ (funext fun b => ih b t c c' h)
  | ask x k ih =>
    intro t c c' h
    obtain ⟨F, e, hF⟩ := one_move ans hN twin hc x h
    rw [lawWith, lawWith, PMF.bind_bind, PMF.bind_bind, e, PMF.bind_map]
    exact bind_same fun r hr => ih _ _ _ _ (hF r hr)

end Refine.Glaze.Play
