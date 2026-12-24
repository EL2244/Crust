import MoulinCores.Proof.Late.SwapRel

/-! # The arc and the masked number take the place of the dither and of the hidden piece -/
noncomputable section
namespace MoulinCores.Late
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {N : Counts} {key : Key} {s : Pub p} {T T' : Cells p}

/-! ## Calls that change what later reads are named by -/
theorem getD_update {α β : Type} {_ : DecidableEq α} {f : α → Option β} {a b : α} {v d : β} (h0 : f a = none) (h : f b ≠ none) :
    (update f a (some v) b).getD d = (f b).getD d := by rw [update_of_ne fun e => h (by rw [e]; exact h0)]

theorem Swapped.nonce (h : Swapped key s T T') (sound : s.Sound) {n known} (al : s.seen.Allows N (.nonce n known))
    (drawn : T (.x n) ≠ none) (e) : Swapped key (s.note (.nonce n known) e) T T' := by
  refine { h with xs := fun m t => ?_, hid := fun a κ c D m => ?_ }
  · by_cases q : m = n
    · exact q ▸ drawn
    · exact h.xs m (by simpa [Pub.note, Seen.note, update_of_ne q] using t)
  · have : (s.note (.nonce n known) e).seen.cover a = s.seen.cover a :=
      getD_update al (sound.planned a (sound.plan_of_begun (sound.masks _ _ _ _ m).2)).1
    obtain ⟨x, v, h1, h2, h3⟩ := h.hid a κ c D m
    have e : (s.note (.nonce n known) e).stat key a = s.stat key a := by funext y c; unfold Pub.stat Pub.nonce; rw [this]
    exact ⟨x, v, h1, h2, by rw [e]; exact h3⟩

theorem Swapped.kit (h : Swapped key s T T') (sound : s.Sound) {κ known} (al : s.seen.Allows N (.kit κ known)) :
    Swapped key (s.note (.kit κ known) ()) T T' := by
  refine { h with hid := fun a κ' c D m => ?_ }
  have : (s.note (.kit κ known) ()).known κ' = s.known κ' := getD_update al (sound.spent _ (sound.masks _ _ _ _ m).1)
  obtain ⟨x, v, h1, h2, h3⟩ := h.hid a κ' c D m
  exact ⟨x, v, h1, h2, by rw [this]; exact h3⟩

theorem Swapped.block (h : Swapped key s T T') (sound : s.Sound) {b v} (al : s.seen.Allows N (.block b v))
    (drawn : T (.core b v) ≠ none) : Swapped key (s.note (.block b v) ()) T T' := by
  have keep {l : Block p} (t : s.seen.births l ≠ none) :
      ((s.note (.block b v) ()).seen.births l).getD default = (s.seen.births l).getD default := getD_update al t
  refine { h with cores := fun l t => ?_, late := fun a t => ?_ }
  · by_cases q : l = b
    · subst q; simpa [Pub.blockCell, Pub.note, Seen.note] using drawn
    · have t' : s.seen.births l ≠ none := by simpa [Pub.note, Seen.note, update_of_ne q] using t
      rw [Pub.blockCell, keep t']; exact h.cores l t'
  · have born := (sound.planned a (sound.plan_of_begun t)).2.1
    have e1 : (s.note (.block b v) ()).coreCell a = s.coreCell a := funext fun l => congrArg (Cell.core _) (keep (born l))
    have e2 : (s.note (.block b v) ()).held T a = s.held T a := by unfold Pub.held; rw [e1]
    have e3 : (s.note (.block b v) ()).gap a = s.gap a := by
      funext cs i
      exact congrArg (fun v => (s.seen.turn a).getD 0 i - (p.lift v (s.grid a).2 (s.grid a).1 (cs (p.slot i)).core.1 (cs (p.slot i)).core.2 i : ZMod 16))
        (keep (born (p.slot i)))
    rw [e1, e2, e3]; exact h.late a t

theorem Swapped.start (h : Swapped key s T T') (sound : s.Sound) {a π} (al : s.seen.Allows N (.start a π)) :
    Swapped key (s.note (.start a π) ()) T T' := by
  have keep {b} (t : b ∈ s.seen.begun) : (s.note (.start a π) ()).seen.plan b = s.seen.plan b :=
    plan_start fun e => sound.plan_of_begun t (e ▸ al.1)
  refine { h with late := fun b t => ?_, hid := fun b κ c D m => ?_ }
  · have e1 : (s.note (.start a π) ()).coreCell b = s.coreCell b := by funext l; unfold Pub.coreCell; rw [keep t]; rfl
    have e2 : (s.note (.start a π) ()).held T b = s.held T b := by unfold Pub.held; rw [e1]
    have e3 : (s.note (.start a π) ()).gap b = s.gap b := by funext cs i; unfold Pub.gap; rw [keep t]; rfl
    rw [e1, e2, e3]; exact h.late b t
  · have t := (sound.masks _ _ _ _ m).2
    have e1 : (s.note (.start a π) ()).xCell b = s.xCell b := by unfold Pub.xCell; rw [keep t]
    have e2 : (s.note (.start a π) ()).seen.cover b = s.seen.cover b := by unfold Seen.cover; rw [keep t]; rfl
    obtain ⟨x, v, h1, h2, h3⟩ := h.hid b κ c D m
    have e3 : (s.note (.start a π) ()).stat key b = s.stat key b := by funext y c; unfold Pub.stat Pub.nonce; rw [e2]
    exact ⟨x, v, e1 ▸ h1, h2, by rw [e3]; exact h3⟩

theorem Swapped.round (h : Swapped key s T T') (sound : s.Sound) {a J υ v} (al : s.seen.Allows N (.round a J υ v)) :
    Swapped key (s.note (.round a J υ v) ()) T T' := by
  refine { h with late := fun b t => ?_ }
  have ne : b ≠ a := fun e => (sound.begun b t).1 (e ▸ al.2.2.1)
  have e3 : (s.note (.round a J υ v) ()).gap b = s.gap b := by
    funext cs i; simp only [Pub.gap, Pub.note, Seen.note, update_of_ne ne]; rfl
  rw [e3]; exact h.late b t

/-! ## The calls -/
/-- The related states. -/
def SwapRel (key : Key) (u u' : Pub p × Cells p) : Prop := u.1 = u'.1 ∧ u.1.Sound ∧ Swapped key u.1 u.2 u'.2

/-- A call is coupled if its reads before the reply and its reply are. -/
theorem swap_call {x : Ask p} (sound : s.Sound) (al : s.seen.Allows N x) {Mid : Cells p → Cells p → Prop}
    (pre : Coupled (fun t t' => Mid t.2 t'.2) 1 0 (lawWith (ro (Cell.law key)) (atMessage .dit x s) T)
      (lawWith (ro (Cell.law key)) (atMessage .arc x s) T'))
    (body : ∀ t t', Mid t t' → Coupled (fun r r' => r.1 = r'.1 ∧ Swapped key (s.note x r.1) r.2 r'.2) 1 0
      (lawWith (ro (Cell.law key)) (s.body key false x) t) (lawWith (ro (Cell.law key)) (s.body key true x) t')) :
    Coupled (fun r r' => r.1 = r'.1 ∧ SwapRel key r.2 r'.2) 1 0 (onCells N key false (atMessage .dit) never x (s, T))
      (onCells N key true (atMessage .arc) never x (s, T')) := by
  rw [onCells_allowed N key _ _ _ T al, onCells_allowed N key _ _ _ T' al]
  refine coupled_seq pre fun t t' m => coupled_seq (body _ _ m) ?_
  rintro ⟨r, t⟩ ⟨_, t'⟩ ⟨rfl, e⟩
  show Coupled _ 1 0 (PMF.map _ (PMF.pure _)) (PMF.map _ (PMF.pure _))
  rw [PMF.pure_map, PMF.pure_map]
  exact Coupled.pure ⟨rfl, rfl, sound.note al r, e⟩
theorem no_read (h : Swapped key s T T') : Coupled (fun t t' => Swapped key s t.2 t'.2) 1 0
    (lawWith (ro (Cell.law key)) (pure () : OnCells p Unit) T) (lawWith (ro (Cell.law key)) (pure () : OnCells p Unit) T') :=
  Coupled.pure h

theorem swap_mask (sound : s.Sound) {a v} (al : s.seen.Allows N (.mask a v)) (h : Swapped key (s.begin a) T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Swapped key (s.note (.mask a v) r.1) r.2 r'.2) 1 0
      (lawWith (ro (Cell.law key)) (s.masked key a v) T) (lawWith (ro (Cell.law key)) (sample (unif Fp)) T') := by
  obtain ⟨h0, -, -, h3, h4⟩ := al
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (h.xs _ (sound.planned a (sound.plan_of_turn h0.1)).1)
  have hx : T (s.xCell a) = some x := hx
  rw [Pub.masked, lawWith_seq, cell_some key hx, PMF.pure_bind, lawWith_seq, cell_none key (h.fresh _ h3), lawWith_sample,
    Cell.law, PMF.map_comp, PMF.bind_map]
  refine coupled_seq (g := fun D => PMF.pure (D, T'))
    (coupled_unif (Equiv.addLeft (s.stat key a x.x v.chal + ∑ U, s.known v.kit U))) ?_
  rintro f _ rfl
  refine Coupled.pure ⟨(add_assoc ..).symm, ?_⟩
  have n1 {y : Cell p} (hy : y.Shared) : y ≠ .hid v.kit := fun e => by subst e; exact hy
  refine { same := fun y hy => ?_, xs := fun n t => update_ne_none (h.xs n t), cores := fun b t => update_ne_none (h.cores b t)
           late := fun b t => ?_, early := fun b t => ?_, hid := fun b κ c D e => ?_, fresh := fun κ t => ?_, agreed := fun b w e => ?_ }
  · exact (update_of_ne (n1 hy) _ _).trans (h.same y hy)
  · obtain ⟨h1, u, u', h2, h3, h4⟩ := h.late b t
    refine ⟨fun l => update_ne_none (h1 l), u, u', by simpa using h2, h3, ?_⟩
    exact h4.trans (congrArg (fun c => u.w + s.gap b c) (held_off (s := s) (T := T) (z := .hid v.kit) (by simp [Cell.Shared])).symm)
  · obtain ⟨g1, g2, g3⟩ := h.early b t
    exact ⟨g1, by simpa using g2, fun q => by simpa using g3 q⟩
  · by_cases q : b = a
    · subst q
      have : v.kit = κ ∧ v.chal = c ∧ s.stat key b x.x v.chal + (∑ U, s.known v.kit U + f) = D := by
        simpa [Pub.note, Seen.note] using e
      obtain ⟨rfl, rfl, rfl⟩ := this
      exact ⟨x, { f := f }, (update_of_ne (n1 (y := s.xCell b) trivial) _ _).trans hx, by simp, rfl⟩
    · have e : s.seen.masks b = some (κ, c, D) := by simpa [Pub.note, Seen.note, update_of_ne q] using e
      obtain ⟨y, u, h1, h2, h5⟩ := h.hid b κ c D e
      have ne : κ ≠ v.kit := fun q => h3 (q ▸ (sound.masks _ _ _ _ e).1)
      exact ⟨y, u, (update_of_ne (n1 (y := s.xCell b) trivial) _ _).trans h1, by simpa [ne] using h2, h5⟩
  · have ne : κ ≠ v.kit := fun q => t (.inl q)
    simpa [ne] using h.fresh κ fun q => t (.inr q)
  · have m := h.agreed b w e
    have ne : b ≠ a := fun q => by rw [q] at m; exact absurd (h4.symm.trans m) (by simp)
    exact (update_of_ne ne _ _).trans m

theorem swap_verdict (sound : s.Sound) {a v} (al : s.seen.Allows N (.verdict a v)) (h : Swapped key s T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Swapped key s r.2 r'.2) 1 0
      (lawWith (ro (Cell.law key)) (s.body key false (.verdict a v)) T) (lawWith (ro (Cell.law key)) (s.body key true (.verdict a v)) T') := by
  have hb := sound.settled a (sound.agreed a v al.1).1.1
  have m := h.agreed a v al.1
  obtain ⟨x, u, h1, h2, h3⟩ := h.hid _ _ _ _ m
  simp only [Pub.body]
  rw [lawWith_seq, lawWith_seq, cell_some key h1, cell_some key (h.same (s.xCell a) trivial ▸ h1), PMF.pure_bind, PMF.pure_bind,
    lawWith_seq, lawWith_seq]
  refine coupled_seq (h.read (z := .coin v.kit) trivial) ?_
  rintro ⟨E, t⟩ ⟨_, t'⟩ ⟨rfl, g, -, keep⟩
  have h2 : t (.hid v.kit) = some u := (keep _ (by simp [h2])).trans h2
  have e : v.mask - s.stat key a x.x v.chal - ∑ U, s.known v.kit U = u.f := by rw [h3]; ring
  have e1 : lawWith (ro (Cell.law key)) (s.hidden key a v x.x false) t = .pure (u.f, t) := by
    rw [Pub.hidden, lawWith_map, cell_some key h2, PMF.pure_map]
  have e2 : lawWith (ro (Cell.law key)) (s.hidden key a v x.x true) t' = .pure (u.f, t') := by rw [Pub.hidden, e]; rfl
  dsimp only at g ⊢
  rw [lawWith_seq, lawWith_seq, e1, e2, PMF.pure_bind, PMF.pure_bind]
  dsimp only
  split_ifs
  · obtain ⟨U, d1, d2⟩ := g.dither hb
    rw [lawWith_seq, lawWith_seq, g.cores_left hb, g.cores_right hb, PMF.pure_bind, PMF.pure_bind, lawWith_seq, lawWith_seq, d1, d2,
      PMF.pure_bind, PMF.pure_bind, lawWith_seq, lawWith_seq]
    refine coupled_seq (g.read (z := s.noiseCell a x.x U (s.held t a)) trivial) ?_
    rintro ⟨y, r⟩ ⟨_, r'⟩ ⟨rfl, g', -⟩
    exact Coupled.pure ⟨rfl, g'⟩
  · exact Coupled.pure ⟨rfl, g⟩

theorem swap_step : Sim (SwapRel key) (onCells (p := p) N key false (atMessage .dit) never) (onCells N key true (atMessage .arc) never) := by
  rintro x ⟨s, T⟩ ⟨_, T'⟩ ⟨rfl, sound, h⟩
  dsimp only at sound h
  by_cases al : s.seen.Allows N x
  swap
  · rw [onCells_refused N key _ _ _ T al, onCells_refused N key _ _ _ T' al]; exact Coupled.pure ⟨rfl, rfl, sound, h⟩
  cases x with
  | key => exact swap_call sound al (no_read h) fun t t' g => Coupled.pure ⟨rfl, { g with }⟩
  | nonce n known =>
    refine swap_call sound al (Mid := fun t t' => Swapped key s t t' ∧ t (.x n) ≠ none)
      ((h.touch (z := .x n) trivial).mono (fun _ _ r => ⟨r.1, r.2.1⟩) le_rfl le_rfl) fun t t' g => ?_
    exact coupled_maps _ fun e _ => ⟨rfl, g.1.nonce sound al g.2 e⟩
  | kit κ known => exact swap_call sound al (no_read h) fun t t' g => Coupled.pure ⟨rfl, g.kit sound al⟩
  | block b v =>
    exact swap_call sound al (Mid := fun t t' => Swapped key s t t' ∧ t (.core b v) ≠ none)
      ((h.touch (z := .core b v) trivial).mono (fun _ _ r => ⟨r.1, r.2.1⟩) le_rfl le_rfl) fun t t' g =>
        Coupled.pure ⟨rfl, g.1.block sound al g.2⟩
  | start a π => exact swap_call sound al (no_read h) fun t t' g => Coupled.pure ⟨rfl, g.start sound al⟩
  | enter a j R u => exact swap_call sound al (no_read h) fun t t' g => coupled_maps _ fun d _ => ⟨rfl, { g with }⟩
  | round a J υ v => exact swap_call sound al (no_read h) fun t t' g => Coupled.pure ⟨rfl, g.round sound al⟩
  | spoilBlock b =>
    refine swap_call sound al (no_read h) fun t t' g => ?_
    simp only [Pub.body, lawWith_map]
    exact ((g.read (z := s.blockCell b) trivial).mono (fun _ _ r => ⟨by rw [r.1], { r.2.1 with }⟩) le_rfl le_rfl).map
  | spoilDither a =>
    refine swap_call sound al (no_read h) fun t t' g => ?_
    obtain ⟨-, h2, h3⟩ := g.early a al.2.2
    have e := h3 al.2.1
    simp only [Pub.body, lawWith_map]
    rw [cell_none key e, cell_none key (h2 ▸ e), PMF.map_comp, PMF.map_comp]
    refine coupled_maps _ fun U _ => ⟨rfl, ?_⟩
    have n1 {y : Cell p} (hy : y.Shared) : y ≠ .dit a := fun e => by subst e; exact hy
    refine { same := fun y hy => ?_, xs := fun n q => update_ne_none (g.xs n q), cores := fun b q => update_ne_none (g.cores b q)
             late := fun b q => ?_, early := fun b q => ?_, hid := fun b κ c D e => ?_, fresh := fun κ q => ?_, agreed := g.agreed }
    · simp only [comp, update_of_ne (n1 hy), g.same y hy]
    · obtain ⟨h1, u, u', h2, h3, h4⟩ := g.late b q
      have ne : b ≠ a := fun e => al.2.2 (e ▸ q)
      refine ⟨fun l => update_ne_none (h1 l), u, u', by simpa [ne] using h2, by simpa using h3, ?_⟩
      exact h4.trans (congrArg (fun c => u.w + s.gap b c) (held_off (s := s) (T := t) (z := .dit a) (by simp [Cell.Shared])).symm)
    · obtain ⟨g1, g2, g3⟩ := g.early b q
      by_cases ne : b = a
      · subst ne; exact ⟨by simpa using g1, by simp, fun q => absurd (.inl rfl) q⟩
      · exact ⟨by simpa using g1, by simpa [ne] using g2, fun q => by simpa [ne] using g3 fun q' => q (.inr q')⟩
    · obtain ⟨x, u, h1, h2, h3⟩ := g.hid b κ c D e
      exact ⟨x, u, (update_of_ne (n1 (y := s.xCell b) trivial) _ _).trans h1, by simpa using h2, h3⟩
    · simpa using g.fresh κ q
  | top a slots =>
    refine swap_call sound al (h.begin sound al) fun t t' g => ?_
    obtain ⟨w, e, e'⟩ := g.arc (a := a) (.inl rfl)
    simp only [Pub.body, lawWith_map]
    rw [show lawWith _ (s.arc a false) t = _ from e, show lawWith _ (s.arc a true) t' = _ from e', PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, { g with }⟩
  | settle a msg =>
    refine swap_call sound al (h.begin sound al.1) fun t t' g => ?_
    obtain ⟨w, e, e'⟩ := g.arc (a := a) (.inl rfl)
    simp only [Pub.body]
    rw [show lawWith _ (s.arc a false) t = _ from e, show lawWith _ (s.arc a true) t' = _ from e']
    exact Coupled.pure ⟨rfl, { g with }⟩
  | low a slots c =>
    refine swap_call sound al (h.begin sound al.1) fun t t' g => ?_
    obtain ⟨cs, e, e'⟩ := g.some_cores (a := a) (.inl rfl) slots
    simp only [Pub.body, lawWith_map]
    rw [show lawWith _ (s.cores a slots) t = _ from e, show lawWith _ (s.cores a slots) t' = _ from e', PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, { g with }⟩
  | mask a v => exact swap_call sound al (h.begin sound al.1) fun t t' g => swap_mask sound al g
  | check a v =>
    refine swap_call sound al (no_read h) fun t t' g => ?_
    have hb := sound.settled a al.1
    obtain ⟨w, e, e'⟩ := g.arc hb
    obtain ⟨U, d, d'⟩ := g.dither hb
    simp only [Pub.body, lawWith_seq, e, e', g.cores_left hb, g.cores_right hb, d, d', PMF.pure_bind]
    exact Coupled.pure ⟨rfl, { g with }⟩
  | truth a v =>
    refine swap_call sound al (no_read h) fun t t' g => ?_
    have hb := sound.settled a al.1.1
    obtain ⟨w, e, e'⟩ := g.arc hb
    obtain ⟨D, m⟩ := al.2
    have e1 : lawWith (ro (Cell.law key)) (s.trueMask key a v false) t =
        .pure (s.seen.masks a = some (v.kit, v.chal, v.mask), t) := by
      rw [Pub.trueMask, lawWith_map, g.masked m, PMF.pure_map, m]
      exact congrArg (fun P => PMF.pure (P, t)) (by simp [eq_comm])
    have e2 : lawWith (ro (Cell.law key)) (s.trueMask key a v true) t' =
        .pure (s.seen.masks a = some (v.kit, v.chal, v.mask), t') := rfl
    simp only [Pub.body, lawWith_seq, e, e', g.cores_left hb, g.cores_right hb, e1, e2, PMF.pure_bind]
    refine Coupled.pure ⟨rfl, ?_⟩
    dsimp only
    generalize hr : (v.top = w ∧ v.low = s.low key a (s.held t a) v.chal ∧ s.seen.masks a = some (v.kit, v.chal, v.mask)) = r
    by_cases q : r
    · have e : s.note (.truth a v) r = { s with seen := { s.seen with agreed := update s.seen.agreed a (some v) } } := by
        simp [Pub.note, Seen.note, q]
      rw [e]
      refine { g with agreed := fun b w' e => ?_ }
      by_cases e' : b = a
      · subst e'
        obtain rfl : v = w' := by simpa using e
        exact (hr ▸ q :).2.2
      · exact g.agreed b w' (by simpa [update_of_ne e'] using e)
    · have e : s.note (.truth a v) r = s := by simp [Pub.note, Seen.note, q]
      rwa [e]
  | verdict a v =>
    exact swap_call sound al (no_read h) fun t t' g => (swap_verdict sound al g).mono (fun _ _ r => ⟨r.1, { r.2 with }⟩) le_rfl le_rfl

theorem swaps : Swaps := fun _ _ _ => swap_step.under ⟨rfl, Pub.sound_start, by constructor <;> simp⟩

end MoulinCores.Late
