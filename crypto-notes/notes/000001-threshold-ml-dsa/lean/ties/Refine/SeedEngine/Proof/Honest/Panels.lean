import Refine.SeedEngine.Statement.PanelsBuilt
import Refine.SeedEngine.Proof.Honest.Placed
/-! # The builder gives each form enough senders -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c c' c'' : Program} {n : ℕ}

def Seats (t : keys.Terms) (s : Step) : Prop := ∀ f ∈ s.form, t.f.val < card s.senders ∧ (f.products.val ≠ [] ∨ f.star.isSome → 2 * t.f.val < card s.senders)
theorem Panel.both {U : U32} {p : Prop} (h : Panel c U p) : c.plan.terms.f.val < card U ∧ (p → 2 * c.plan.terms.f.val < card U) := by
  unfold Panel at h
  split at h
  · exact ⟨by omega, fun _ => h⟩
  · exact ⟨by omega, fun a => absurd a ‹_›⟩
def Seated (c : Program) : Prop := ∀ s ∈ c.plan.steps.val, Seats c.plan.terms s
/-- c' follows c and keeps the rule. -/
def Pan (c c' : Program) : Prop := c'.plan.terms = c.plan.terms ∧ (c'.refused = false → c.refused = false ∧ (Seated c → Seated c'))
theorem Pan.refl (c : Program) : Pan c c := ⟨rfl, fun o => ⟨o, id⟩⟩
theorem Pan.trans (h : Pan c c') (h' : Pan c' c'') : Pan c c'' :=
  ⟨h'.1.trans h.1, fun o => ⟨(h.2 (h'.2 o).1).1, fun s => (h'.2 o).2 ((h.2 (h'.2 o).1).2 s)⟩⟩
theorem Pan.same (e1 : c'.plan.terms = c.plan.terms) (e2 : c'.plan.steps = c.plan.steps) (ok : c'.refused = false → c.refused = false) :
    Pan c c' := ⟨e1, fun o => ⟨ok o, fun s => by unfold Seated at *; rwa [e1, e2]⟩⟩
theorem pan_need (c : Program) (p : Prop) : Pan c (need c p) := .same rfl rfl fun o => (refused_need.1 o).1
theorem pan_node (c : Program) (x) : Pan c (addNode x c).2 := .same rfl rfl fun o => (refused_addNode.1 o).1
theorem pan_drawn (c : Program) (u y r k z) : Pan c (drawn u y r k z c).2 := .same rfl rfl fun o => ((drawn_refused ..).1 o).1
theorem pan_apart (c : Program) (u r k s y) : Pan c (apart u r k s y c).2 := .same rfl rfl fun o => ((apart_refused ..).1 o).1
theorem pan_drawnAs (c : Program) (u y r k t s z) : Pan c (drawnAs u y r k t s z c).2 := .same rfl rfl fun o => ((drawnAs_refused ..).1 o).1
theorem pan_apartAs (c : Program) (u r k s y t z) : Pan c (apartAs u r k s y t z c).2 := .same rfl rfl fun o => ((apartAs_refused ..).1 o).1
theorem pan_source (c : Program) (y r k) : Pan c (source y r k c).2 := (pan_need c _).trans (pan_drawn ..)
theorem pan_second (c : Program) (w r z) : Pan c (second w r z c).2 := by
  unfold second; split
  exacts [pan_node .., .refl c]
theorem pan_shown (c : Program) (r k t b) : Pan c (addShown r k t b c).2 := .same rfl rfl id
theorem pan_line (c : Program) (r k f w u s i) : Pan c (addLine r k f w u s i c) := .same rfl rfl id
theorem pan_given (c : Program) (r k t U) : Pan c (given r k t U c).2 := (pan_need c _).trans (pan_node _ _)
theorem pan_step {s : Step} (h : c.refused = false → Seats c.plan.terms s) : Pan c (addStep s c).2 :=
  ⟨rfl, fun o => let a := ((addStep_refused ..).1 o).1
    ⟨a, fun q t ht => (List.mem_append.1 (vec_sub ht)).elim (q t) fun e => List.mem_singleton.1 e ▸ h a⟩⟩
theorem pan_told {s : Step} (h : c.refused = false → Seats c.plan.terms s) : Pan c (told s c).2 := by
  rw [told_eq]
  exact (pan_shown c ..).trans (pan_step h)
theorem pan_masked {s : Step} (y U) (h : c.refused = false → Seats c.plan.terms s) : Pan c (masked s y U c).2 := by
  rw [masked_eq]
  have a := ((pan_drawn c .Mask y s.ring s.count false).trans (pan_shown _ s.ring s.count s.round false)).trans
    (pan_node _ ⟨s.ring, s.count, s.round, U, false, slotOf c s.ring, false, .Shown⟩)
  exact a.trans (pan_step fun o => h (a.2 o).1)
theorem pan_opened (c : Program) (f U t i) : Pan c (opened f U t i c).2 :=
  ((pan_need c (Sendable c .Open f U t)).trans (pan_told (s := sends c .Open f U t) fun o => by
    rintro _ ⟨⟩; exact (refused_need.1 o).2.2.1.both)).trans (pan_line ..)
theorem pan_keep (c : Program) (f U t) : Pan c (keep f U t c).2 :=
  ((pan_need c (Sendable c .Kept f U t ∧ slotOf c (sends c .Kept f U t).ring = (sends c .Kept f U t).slot)).trans
    (pan_masked (s := sends c .Kept f U t) .All 0#u32 fun o => by rintro _ ⟨⟩; exact (refused_need.1 o).2.1.2.1.both)).trans
    (pan_line ..)
theorem pan_listed (c : Program) (j r k t) : Pan c (listed' j r k t c).2 := pan_masked _ _ fun _ => nofun
theorem pan_input (c : Program) (j r k t) : Pan c (input j r k t c).2 := (pan_need c _).trans (pan_listed ..)
theorem pan_loop {α β : Type} (f : α → Makes β) (hf : ∀ a c, Pan c (f a c).2) (l : List α) (c : Program) : Pan c (l.mapM f c).2 :=
  (mapM_inv f l (fun _ _ d => Pan c d) c (.refl c) fun _ _ _ _ _ e => e.trans (hf ..)).1

theorem call_pan (x : Call) : Pan c (x.next c) := by
  cases x <;> simp only [Call.next]
  case turnTo s => exact .same rfl rfl id
  case output w => exact .same rfl rfl id
  case source y r k => exact pan_source ..
  case checkRing | guard | «seal» => exact .same rfl rfl fun o => (refused_need.1 o).1
  case sourceUp k => exact (pan_drawnAs ..).trans (pan_second ..)
  case sourceDown k => exact (pan_drawnAs ..).trans (pan_second ..)
  case sourceSmall k => exact ((pan_loop _ (fun _ _ => pan_apartAs ..) ..).trans (pan_second ..)).trans (pan_second ..)
  case keepUnder f U t w =>
    simp only [keepUnder]
    generalize hp : (Sendable c .Kept f U t ∧ _) = p
    have a := (((pan_need (need c p) _).trans (pan_node _ _) : Pan _ (low w (need c p)).2).trans (pan_shown _ (sends c .Kept f U t).ring
      (sends c .Kept f U t).count (sends c .Kept f U t).round false)).trans (pan_node _ ⟨(sends c .Kept f U t).ring, (sends c .Kept f U t).count,
        (sends c .Kept f U t).round, 0#u32, false, slotOf c (sends c .Kept f U t).ring, false, .Shown⟩)
    refine (((pan_need c p).trans a).trans (pan_step fun o => ?_)).trans (pan_line ..)
    have y := (hp ▸ (refused_need.1 (a.2 o).1).2).1.2.1.both
    rintro _ ⟨⟩
    exact y
  case paired k =>
    unfold paired
    dsimp only
    split
    · exact pan_apart ..
    · exact (pan_apart ..).trans (pan_apart ..)
  case givenPublic k t => exact pan_shown ..
  case input j r k t => exact pan_input ..
  case keep f U t => exact pan_keep ..
  case «open» f U t => exact pan_opened ..
  case loose r k v U t => exact ((pan_need c _).trans (pan_drawn ..)).trans (pan_step fun _ => nofun)
  case sum U k t => exact pan_told fun _ => nofun
  case cut U k y t => exact (((pan_need c _).trans (pan_shown ..)).trans (pan_shown ..)).trans (pan_step fun _ => nofun)
  case claim f => exact (pan_need c _).trans (pan_line ..)
  case tie w => exact .same rfl rfl fun o => (refused_need.1 o).1
  case factors k t => exact .same rfl rfl id
  case numbers j l y => exact .same rfl rfl fun o => (refused_need.1 o).1
  case sourceInAll k => exact pan_loop _ (fun _ _ => pan_apart ..) ..
  case zeros k => exact pan_node ..
  case note j k t => exact (pan_need c _).trans (pan_told fun _ => nofun)
  all_goals exact (pan_need c _).trans (pan_node ..)
theorem Built.seated (h : Built c n) : c.refused = false → Seated c := by
  induction h with
  | new t p m _ _ _ => exact fun _ => by simp [Seated, Build.new]
  | pack _ _ ih => exact ih
  | call x _ _ _ _ ih => exact fun o => ((call_pan x).2 o).2 (ih ((call_pan x).2 o).1)

theorem pan_coin (c : Program) (r) : Pan c (coin r c).2 := (pan_source ..).trans (pan_opened ..)
theorem pan_dealer (c : Program) (r j s) : Pan c (dealer r j s c).2 := by
  rw [dealer_eq]
  exact (((((((pan_need c _).trans (pan_listed ..)).trans (pan_given ..)).trans (pan_given ..)).trans (pan_given ..)).trans
    (pan_given ..)).trans (pan_line ..)).trans (pan_line ..)
theorem pan_link (c : Program) : Pan c (link c).2 := by
  rw [link_eq]
  dsimp only
  generalize afterOf c.plan = after
  have nu (j c) : Pan c (nuOf j c).2 := by
    simp only [nuOf, run_bind, run_pure]
    exact (pan_source ..).trans (pan_input ..)
  have sm (x c) : Pan c (sumsOf after x c).2 := by
    simp only [sumsOf, run_bind, run_pure]
    refine Pan.trans ?_ (pan_input ..)
    exact pan_told fun _ => nofun
  have a := pan_loop nuOf nu (ownersOf c.plan) c
  generalize (ownersOf c.plan).mapM nuOf c = x at *
  have b := pan_coin x.2 after
  generalize coin after x.2 = y at *
  have s := pan_loop (sumsOf after) sm x.1 y.2
  generalize x.1.mapM (sumsOf after) y.2 = z at *
  have e := pan_coin z.2 (after + 2)
  generalize coin (after + 2) z.2 = u at *
  have d := pan_loop (fun x : ℕ × Sums => dealer after x.1 x.2) (fun _ _ => pan_dealer ..) z.1 u.2
  exact (((a.trans b).trans s).trans e).trans d
theorem pan_check (c : Program) (small whole pack levels) : Pan c (check small whole pack levels c) := by
  have a := pan_loop (fun b : ℕ × ℕ => level whole b.1 b.2) (fun b c => pan_masked (c := c) _ _ fun _ => nofun)
    (blocksIn c.plan small whole pack (if Binary small then levels else 0)).zipIdx c
  simp only [check, checkWith]
  generalize blocksIn c.plan small whole pack (if Binary small then levels else 0) = blocks at a ⊢
  generalize blocks.zipIdx.mapM (fun b => level whole b.1 b.2) c = places at a ⊢
  obtain ⟨last, e, b⟩ : ∃ last : Option (Wire × Place) × Program, (if blocks = [] then (none, places.2) else
      (some (lastMask whole levels places.2).1, (lastMask whole levels places.2).2)) = last ∧ Pan c last.2 := by
    refine ⟨_, rfl, ?_⟩
    split
    · exact a
    · exact (a.trans (pan_drawn ..)).trans (pan_told fun _ => nofun)
  rw [e]
  generalize (if blocks ≠ [] then 2 else if linesIn c.plan small ++ linesIn c.plan whole = [] then 0 else 1) = rows
  generalize (rows + if whole = .F ∧ c.plan.ties.val ≠ [] then 1 else 0) = tested
  split
  · exact b
  generalize (if rows = 1 ∧ whole ≠ .Six ∧ whole ≠ .Large6 ∨ whole = .F ∧ ∃ t ∈ c.plan.ties.val, ∃ w ∈ t.val, 0 < (node c.plan w.val).slot.val
    then c.plan.terms.slots.val - 1 else 0) = slots
  have d : Pan last.2 (blinded whole (word (tested * (allTargets c.plan).length)) slots last.2).2 :=
    (pan_drawn ..).trans (pan_loop _ (fun _ _ => pan_apart ..) ..)
  exact (b.trans d).trans (.same rfl rfl id)
theorem pan_closed (c : Program) : Pan c (closed c) := by
  have a : Pan c (linked (opening c)) := by
    refine (Pan.same (c' := opening c) rfl rfl id).trans ?_
    unfold linked
    split
    · exact pan_link _
    · exact .refl _
  unfold closed checked
  generalize linked (opening c) = d at *
  exact ((((((a.trans (.same (c' := weigh d) rfl rfl weigh_ok)).trans (pan_check ..)).trans (pan_check ..)).trans (pan_check ..)).trans
    (pan_check ..)).trans (pan_check ..)).trans
    (.same rfl rfl fun o => (settle_ok o).1)

theorem _root_.Refine.SeedEngine.Batch.Proof.builtPanels_holds : BuiltPanels := by
  intro c n h P e s hs f hf
  obtain ⟨run, -, binds, -⟩ := finish_ok h e
  have pl := Proof.builtPlaced_holds c n h P e
  obtain ⟨ok0, -, ok, rfl⟩ := finish_some e
  have seat := ((pan_closed c).2 ok).2 (h.seated ok0) s hs f hf
  generalize (closed c).plan = P at *
  obtain ⟨L, hL, rfl, -, -, r3, r4⟩ := binds.rows s hs f hf
  have ln := pl.lines L hL s.slot r3
  refine ⟨fun w hw => ?_, seat⟩
  · rcases List.mem_append.1 hw with d | d
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 d
      have ha : a ∈ s.mask := by simpa using ha
      obtain ⟨p, hp, rfl⟩ := Proof.Safe.exists_step hs
      have S := run.plain.steps p hp
      obtain ⟨w1, w2⟩ := S.2.2.2.2.2.2.2.2.2.2.2.2.1 a ha
      refine ⟨?_, fun z => by have := (pl.sums _ w1.1).2.2.1 z; rcases w2 with ⟨_, _, w2⟩ | ⟨_, w2⟩ <;> rw [w2] at this <;> cases this⟩
      have K := S.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rcases r4 with ⟨k1, k2, -⟩ | ⟨k1, -⟩ <;> simp only [k1] at K
      · obtain ⟨⟨_, o, _, -, eo, -⟩, -⟩ := K
        rw [← (pl.masks _ hs a ha).1 o eo]
        exact (ln o.val (by simp [k2, eo])).1
      · rw [K.1.1] at ha; cases ha
    · exact ln w (List.mem_append_left _ d)

end Refine.SeedEngine.Batch.Build
