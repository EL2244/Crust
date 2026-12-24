import MoulinTables.Proof.Two.Wire.Locks.Base
import MoulinTables.Proof.Wire.Locks.Both

/-! # The two hosts agree until a guess is true -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Swapping
open Common Common.KeyOnly Finset Function Classical
open MoulinTables.Wire.Locks (Both until_both)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (ω : Kept R) {ε : ℝ}

/-- The value of a point as the value of its spot. -/
def cast : (z : Hash R) → z.Val → (spotOf z).Val R
  | .body .., x | .lock .., x | .first .., x | .last .., x | .row .., x | .bundle .., x => x
def back (S : Side R) : (y : Spot p) → (S.pointAt C C' ω y).Val → y.Val R
  | .body .., x | .lock .., x | .first .., x | .last .., x | .row .., x | .bundle .., x => x
/-- The first host on cells. -/
def hostP : (x : Op R) → Side R → Code R (x.Val × Side R)
  | .own y, S => (·, S) <$> if S.Ready y then back C C' ω S y <$> cell (.plain (S.pointAt C C' ω y)) else pure y.zero
  | .hash z, S => (·, S) <$> cell (.plain z)
  | .test a j k, S => pure (S.named a ≠ none ∧ k = S.bunchAt C C' ω a j true, S)
  | x, S => hostC C C' ω x S
theorem fix_first (x : Op R) (S : Side R) : fix ω (host C C' false x S) = hostP C C' ω x S := by
  cases x with
  | kept z => simp only [host, hostP, hostC, fix_map, fix_look, map_pure]
  | rows a g | tables a g => exact (fix_map ..).trans (congrArg _ (fix_slot ..))
  | name a m | «open» U => rfl
  | own y =>
    simp only [host, hostP, fix_map, Bool.false_eq_true, if_false]
    split_ifs with r
    · refine congrArg _ ?_
      clear r
      cases y
      case body v i j =>
        simp only [Side.point, fix_bind, fix_read, pure_bind, fix_mapM ω _ _ _ fun n => fix_bunch C C' ω S (attemptAt v n) j false, fix_pure, fix_map,
          fix_slot, bind_assoc]; rfl
      all_goals simp only [Side.point, fix_bind, fix_map, fix_read, fix_bunch, map_pure, pure_bind, fix_slot]; rfl
    · rfl
  | hash z => simp only [host, hostP, Bool.false_eq_true, false_and, if_false, fix_map]; exact congrArg _ (fix_slot ..)
  | test a j k => simp only [host, hostP, Bool.false_eq_true, false_and, if_false, fix_map, fix_bunch, map_pure]

/-- The stream of a spot, if it is drawn. -/
def got (K : Cells R) : (y : Spot p) → Option (y.Val R)
  | .body v i j => (K (.terms v i j)).bind fun a => (K (.point v i j)).map (a, ·)
  | y => K (.spot y)
/-- The cells of a spot. -/
def Of : Spot p → Slot R → Prop
  | .body v i j, c => c = .terms v i j ∨ c = .point v i j
  | y, c => c = .spot y
/-- The call is at the true point of a spot. -/
def Real (S : Side R) (z : Hash R) : Prop := (spotOf z).Mine R C' ∧ S.Ready (spotOf z) ∧ S.pointAt C C' ω (spotOf z) = z
/-- Why a point has a cell of its own. -/
def Asked (S : Side R) (z : Hash R) : Prop :=
  ¬ (spotOf z).Mine R C' ∨ ¬ Shaped z ∨ (∃ g ∈ guesses C' z, g ∈ S.log) ∨ S.Ready (spotOf z) ∧ S.pointAt C C' ω (spotOf z) ≠ z
structure Rel (S : Side R) (T : Cells R) (S' : Side R) (K : Cells R) : Prop where
  named : S.named = S'.named
  opened : S.opened = S'.opened
  knows : ∀ c ∈ S'.opened, S'.Knows c
  rows : ∀ a g, T (.rows a g) = K (.rows a g)
  tables : ∀ a g, T (.tables a g) = K (.tables a g)
  real : ∀ z, Real C C' ω S' z → K (.plain z) = none → T (.plain z) = (got K (spotOf z)).map (uncast z)
  other : ∀ z, ¬ (Real C C' ω S' z ∧ K (.plain z) = none) → T (.plain z) = K (.plain z)
  fresh : ∀ y, got K y = none → ∀ c, Of y c → K c = none
  ready : ∀ y, got K y ≠ none → S'.Ready y
  asked : ∀ z, K (.plain z) ≠ none → Asked C C' ω S' z
variable {C C' ω} {S S' : Side R} {K K' T : Cells R} {z : Hash R}

theorem spot_point (S : Side R) (y : Spot p) : spotOf (S.pointAt C C' ω y) = y := by cases y <;> rfl
theorem shaped_point (S : Side R) (y : Spot p) : Shaped (S.pointAt C C' ω y) := by cases y <;> simp [Side.pointAt, Shaped]
theorem star_apart (F : Fine (R := R) C C' ε) (a : Name) (d : p.Party) : Apart C' (R.garblers a) (star R C' a d) := by
  have : ∃ g, Apart C' (R.garblers a) g := by
    have h : (R.garblers a \ C').Nonempty := by
      rw [← card_pos]; have := le_card_sdiff C' (R.garblers a); have := (F.rings.roles a).1; have := F.card; omega
    exact ⟨_, min'_mem _ h, fun l hl => min'_le _ l hl⟩
  rw [star, dif_pos this]; exact this.choose_spec
theorem tie_true (F : Fine (R := R) C C' ε) (S : Side R) (a : Name) {j : p.Party} (hj : j ∉ C') (b : Bool) :
    val C' ω (tieGuess C' a j b (S.bunchAt C C' ω a j b)).1 = (tieGuess C' a j b (S.bunchAt C C' ω a j b)).2 := by
  have s := star_apart F a j
  have m := mem_sdiff.1 s.1
  suffices ∀ g : Guess R, g = tieGuess C' a j b (S.bunchAt C C' ω a j b) → val C' ω g.1 = g.2 from this _ rfl
  intro g hg
  by_cases h : Apart C' (R.garblers a) j
  · rw [tieGuess, if_pos h] at hg; subst hg
    simp only [val, Side.bunchAt, Named.bunch, if_pos (mem_sdiff.1 h.1).1, Named.rho, if_true, Named.seedAt, Named.seeds, if_neg hj, hid]
  · rw [tieGuess, if_neg h] at hg; subst hg
    have ne : star R C' a j ≠ j := fun e => h (e ▸ s)
    have : ¬ (star R C' a j ∈ C ∨ j ∈ C) := fun e => e.elim (fun e => m.2 (F.sub e)) fun e => hj (F.sub e)
    simp only [val, Side.bunchAt, Named.bunch, if_pos m.1, Named.rho, if_neg ne, if_neg this, hid]
theorem Real.right (F : Fine (R := R) C C' ε) (r : Real C C' ω S z) : ∀ g ∈ guesses C' z, val C' ω g.1 = g.2 := by
  obtain ⟨m, -, e⟩ := r
  rw [← e]
  generalize spotOf z = y at m
  cases y
  case body v i j =>
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · rfl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
      rw [List.zip_map_right] at hx
      obtain ⟨⟨n, n'⟩, hn, rfl⟩ := List.mem_map.1 hx
      obtain rfl : n = n' := by rw [List.zip_eq_zipWith, List.zipWith_self] at hn; obtain ⟨_, -, e⟩ := List.mem_map.1 hn; cases e; rfl
      exact tie_true F S _ m false
  case lock v i j => intro g hg; rw [List.mem_singleton.1 hg]; exact tie_true F S _ m true
  all_goals intro g hg; rw [List.mem_singleton.1 hg]
theorem Rel.bad (F : Fine (R := R) C C' ε) (h : Rel C C' ω S T S' K) (r : Real C C' ω S' z) (e : K (.plain z) ≠ none) : Bad C' ω S'.log := by
  rcases h.asked z e with a | a | ⟨g, a, b⟩ | a
  · exact absurd r.1 a
  · exact absurd (r.2.2 ▸ shaped_point S' _) a
  · exact ⟨g, b, r.right F g a⟩
  · exact absurd r.2.2 a.2
theorem point_congr (e : S.named = S'.named) (y : Spot p) : S.pointAt C C' ω y = S'.pointAt C C' ω y := by
  cases y <;> simp only [Side.pointAt, Side.bunchAt, e]
theorem ready_congr (e : S.named = S'.named) (y : Spot p) : S.Ready y ↔ S'.Ready y := by cases y <;> simp only [Side.Ready, e]
theorem of_apart {y y' : Spot p} {c : Slot R} (a : Of y c) (b : Of y' c) : y = y' := by
  cases y <;> cases y' <;> simp_all [Of] <;> rcases a with rfl | rfl <;> simp_all
theorem got_congr {y : Spot p} (e : ∀ c, Of y c → K' c = K c) : got K' y = got K y := by
  cases y
  case body v i j => simp only [got, e _ (.inl rfl), e _ (.inr rfl)]
  all_goals exact e _ rfl
theorem not_of_plain (y : Spot p) (z : Hash R) : ¬ Of y (.plain z) := by cases y <;> simp [Of]
theorem not_of_rows (y : Spot p) (a g) : ¬ Of (R := R) y (.rows a g) ∧ ¬ Of (R := R) y (.tables a g) := by cases y <;> simp [Of]
theorem run_cell (c : Slot R) (K : Cells R) : lawWith (ro Slot.law) (cell c) K = ro Slot.law c K := lawWith_call _ _ _
theorem spot_drawn {y : Spot p} {x} (h : got K y = some x) : lawWith (ro Slot.law) (spotC y) K = .pure (x, K) := by
  cases y
  case body v i j =>
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [spotC, lawWith_seq, run_cell, ro_some _ ha, PMF.pure_bind, lawWith_seq, run_cell, ro_some _ hb, PMF.pure_bind]; rfl
  all_goals exact (run_cell _ _).trans (ro_some _ h)
theorem fresh_cell (c : Slot R) (h : K c = none) : Both (fun a r => r.1 = a ∧ r.2 c = some a ∧ ∀ c', c' ≠ c → r.2 c' = K c') c.law
    (lawWith (ro Slot.law) (cell c) K) := by
  rw [run_cell, ro_none _ h]
  have := Both.maps (Rel := fun a (r : c.Val × Cells R) => r.1 = a ∧ r.2 c = some a ∧ ∀ c', c' ≠ c → r.2 c' = K c') c.law (f := id)
    (g := fun v => (v, update K c (some v))) fun v => ⟨rfl, update_self c (some v) K, fun _ e => update_of_ne e (some v) K⟩
  rwa [PMF.map_id] at this
theorem spot_fresh (y : Spot p) (h : ∀ c, Of y c → K c = none) :
    Both (fun a r => r.1 = a ∧ got r.2 y = some a ∧ ∀ c, ¬ Of y c → r.2 c = K c) (Slot.law (R := R) (.spot y)) (lawWith (ro Slot.law) (spotC y) K) := by
  cases y
  case body v i j =>
    have e : Slot.law (R := R) (.spot (.body v i j)) = (unif (Body R)).bind fun a => (unif (Vec 5 Fq)).bind fun b => .pure (a, b) := unif_prod
    rw [e, spotC, lawWith_seq]
    refine (fresh_cell (.terms v i j) (h _ (.inl rfl))).seq ?_
    rintro a ⟨_, K₁⟩ ⟨rfl, s₁, o₁⟩
    rw [lawWith_seq]
    refine (fresh_cell (K := K₁) (.point v i j) ((o₁ (.point v i j) nofun).trans (h _ (.inr rfl)))).seq ?_
    rintro b ⟨_, K₂⟩ ⟨rfl, s₂, o₂⟩
    refine Both.pure ⟨rfl, ?_, fun c hc => (o₂ c fun e => hc (.inr e)).trans (o₁ c fun e => hc (.inl e))⟩
    have s₃ : K₂ (.terms v i j) = _ := (o₂ (.terms v i j) nofun).trans s₁
    have s₂ : K₂ (.point v i j) = _ := s₂
    simp only [got, s₃, s₂]; rfl
  all_goals exact fresh_cell _ (h _ rfl)
/-- A new spot has the law of a new point. -/
theorem spot_new (z : Hash R) (h : ∀ c, Of (spotOf z) c → K c = none) :
    Both (fun a r => a = uncast z r.1 ∧ got r.2 (spotOf z) = some r.1 ∧ ∀ c, ¬ Of (spotOf z) c → r.2 c = K c) (Table.law (.hash z))
      (lawWith (ro Slot.law) (spotC (spotOf z)) K) := by
  have law : Table.law (.hash z) = (Slot.law (R := R) (.spot (spotOf z))).map (uncast z) := by cases z <;> exact (PMF.map_id _).symm
  rw [law, ← PMF.map_id (lawWith _ _ _)]
  exact Both.map ((spot_fresh _ h).mono fun a r ⟨e, f, g⟩ => ⟨congrArg _ e.symm, e ▸ f, g⟩)
theorem plain_ne {z' : Hash R} (e : z' ≠ z) (T : Cells R) (y) : update T (.plain z) y (.plain z') = T (.plain z') := update_of_ne (by simpa using e) _ T
/-- A read at a true point is a read of its spot. -/
theorem read_spot (h : Rel C C' ω S T S' K) (r : Real C C' ω S' z) (e : K (.plain z) = none) :
    Both (fun a b => a.1 = uncast z b.1 ∧ Rel C C' ω S a.2 S' b.2) (lawWith (ro Slot.law) (cell (.plain z)) T)
      (lawWith (ro Slot.law) (spotC (spotOf z)) K) := by
  rw [run_cell]
  have t := h.real z r e
  rcases d : got K (spotOf z) with _ | y
  · rw [d] at t
    rw [ro_none _ t, ← PMF.map_id (lawWith _ _ _)]
    refine Both.map ((spot_new z (h.fresh _ d)).mono ?_)
    rintro _ ⟨y, K'⟩ ⟨rfl, here, off⟩
    dsimp only at here off
    have other {y'} (n : y' ≠ spotOf z) : got K' y' = got K y' := got_congr fun c hc => off c fun q => n (of_apart hc q)
    have pl (z') : K' (.plain z') = K (.plain z') := off _ (not_of_plain _ _)
    refine ⟨rfl, ?_⟩
    show Rel C C' ω S (update T (.plain z) (some (uncast z y))) S' K'
    refine ⟨h.named, h.opened, h.knows, fun a g => ?_, fun a g => ?_, fun z' r' n => ?_, fun z' n => ?_, fun y' n c hc => ?_, fun y' n => ?_,
      fun z' n => h.asked z' fun q => n ((pl z').trans q)⟩
    · exact (update_of_ne (by simp) ..).trans ((h.rows a g).trans (off _ (not_of_rows _ a g).1).symm)
    · exact (update_of_ne (by simp) ..).trans ((h.tables a g).trans (off _ (not_of_rows _ a g).2).symm)
    · by_cases c : z' = z
      · subst c; rw [here]; exact update_self (Slot.plain z') _ T
      · rw [plain_ne c, other fun q : spotOf z' = spotOf z => c (r'.2.2.symm.trans (q ▸ r.2.2))]; exact h.real z' r' ((pl z').symm.trans n)
    · have c : z' ≠ z := fun c => n (c ▸ ⟨r, (pl z).trans e⟩)
      rw [plain_ne c, pl]; exact h.other z' fun q => n ⟨q.1, (pl z').trans q.2⟩
    · have q : y' ≠ spotOf z := fun q => by subst q; rw [here] at n; cases n
      exact (off c fun w => q (of_apart hc w)).trans (h.fresh y' ((other q).symm.trans n) c hc)
    · by_cases q : y' = spotOf z
      · exact q ▸ r.2.1
      · exact h.ready y' fun w => n ((other q).trans w)
  · rw [d] at t
    rw [ro_some _ t, spot_drawn d]; exact Both.pure ⟨rfl, h⟩
/-- One new cell on both sides. -/
theorem Rel.put (h : Rel C C' ω S T S' K) {c : Slot R} (no : ∀ y, ¬ Of y c) (x : c.Val)
    (hz : ∀ z, c = .plain z → ¬ Real C C' ω S' z ∧ Asked C C' ω S' z) : Rel C C' ω S (update T c (some x)) S' (update K c (some x)) := by
  have off {y c'} (hc : Of y c') : update K c (some x) c' = K c' := update_of_ne (fun q : c' = c => no y (q ▸ hc)) ..
  have g (y') : got (update K c (some x)) y' = got K y' := got_congr fun c' hc' => off hc'
  have both (c' : Slot R) (e : c' ≠ c → T c' = K c') : update T c (some x) c' = update K c (some x) c' := by
    by_cases q : c' = c
    · subst q; simp
    · rw [update_of_ne q, update_of_ne q, e q]
  refine ⟨h.named, h.opened, h.knows, fun a g => both _ fun _ => h.rows a g, fun a g => both _ fun _ => h.tables a g, fun z r n => ?_,
    fun z n => both _ fun q => h.other z fun w => n ⟨w.1, (update_of_ne q ..).trans w.2⟩, fun y' n c' hc' => (off hc').trans (h.fresh y' ((g y').symm.trans n) c' hc'),
    fun y' n => h.ready y' fun w => n ((g y').trans w), fun z n => ?_⟩
  · have q : Slot.plain z ≠ c := fun q => (hz z q.symm).1 r
    rw [update_of_ne q] at n ⊢; rw [g]; exact h.real z r n
  · by_cases q : Slot.plain z = c
    · exact (hz z q.symm).2
    · rw [update_of_ne q] at n; exact h.asked z n
theorem read_both (h : Rel C C' ω S T S' K) {c : Slot R} (t : T c = K c) (no : ∀ y, ¬ Of y c)
    (hz : ∀ z, c = .plain z → ¬ Real C C' ω S' z ∧ Asked C C' ω S' z) :
    Both (fun x y => x.1 = y.1 ∧ Rel C C' ω S x.2 S' y.2) (lawWith (ro Slot.law) (cell c) T) (lawWith (ro Slot.law) (cell c) K) := by
  rw [run_cell, run_cell]
  rcases d : K c with _ | y
  · rw [ro_none _ (t.trans d), ro_none _ d]; exact Both.maps _ fun y => ⟨rfl, h.put no y hz⟩
  · rw [ro_some _ (t.trans d), ro_some _ d]; exact Both.pure ⟨rfl, h⟩
/-- A read at another point is a read of its own cell. -/
theorem read_plain (h : Rel C C' ω S T S' K) (r : ¬ Real C C' ω S' z) (a : Asked C C' ω S' z) :
    Both (fun x y => x.1 = y.1 ∧ Rel C C' ω S x.2 S' y.2) (lawWith (ro Slot.law) (cell (.plain z)) T) (lawWith (ro Slot.law) (cell (.plain z)) K) :=
  read_both h (h.other z fun c => r c.1) (fun y => not_of_plain y z) fun z' e => by cases e; exact ⟨r, a⟩
theorem Rel.logs (h : Rel C C' ω S T S' K) (g : Guess R) : Rel C C' ω S T { S' with log := g :: S'.log } K :=
  { h with asked := fun z o => (h.asked z o).imp_right (Or.imp_right (Or.imp_left fun ⟨x, a, b⟩ => ⟨x, a, List.mem_cons_of_mem _ b⟩)) }
theorem named_name (S : Side R) (a m b) (h : S.named b ≠ none) : (S.name a m).named b = S.named b := by
  by_cases e : b = a
  · subst e; obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h; simp [Side.name, hx]
  · exact update_of_ne e ..
theorem ready_name {a m y} (h : S.Ready y) : (S.name a m).Ready y ∧ (S.name a m).pointAt C C' ω y = S.pointAt C C' ω y := by
  cases y
  case body v i j =>
    refine ⟨fun n hn => (named_name S a m _ (h n hn)).symm ▸ h n hn, ?_⟩
    simp only [Side.pointAt, Side.bunchAt]
    congr 2
    exact List.map_congr_left fun n hn => by rw [named_name S a m _ (h n (List.mem_range.1 hn))]
  case lock v i j => exact ⟨(named_name S a m _ h).trans_ne h, by simp only [Side.pointAt, Side.bunchAt, named_name S a m _ h]⟩
  all_goals exact ⟨trivial, rfl⟩
theorem Rel.name (h : Rel C C' ω S T S' K) (a m) : Rel C C' ω (S.name a m) T (S'.name a m) K := by
  have rn {y} (r : S'.Ready y) := ready_name (C := C) (C' := C') (ω := ω) (a := a) (m := m) r
  refine ⟨by simp only [Side.name, h.named], h.opened, fun c o => ?_, h.rows, h.tables, fun z r n => ?_, fun z n => h.other z fun w => n ⟨?_, w.2⟩, h.fresh,
    fun y n => (rn (h.ready y n)).1, fun z o => (h.asked z o).imp_right (Or.imp_right (Or.imp_right fun ⟨x, y⟩ => ⟨(rn x).1, (rn x).2 ▸ y⟩))⟩
  · have := h.knows c o
    cases c <;> first | trivial | exact (named_name S' a m _ this).trans_ne this
  · by_cases q : S'.Ready (spotOf z)
    · exact h.real z ⟨r.1, q, (rn q).2 ▸ r.2.2⟩ n
    · have e : got K (spotOf z) = none := by_contra fun e => q (h.ready _ e)
      rw [e]; exact (h.other z fun w => q w.1.2.1).trans n
  · exact ⟨w.1.1, (rn w.1.2.1).1, (rn w.1.2.1).2.trans w.1.2.2⟩
theorem ready_of_open (h : ∀ c ∈ S.opened, S.Knows c) (s : Shaped z) (o : ∀ g ∈ guesses C' z, g.1 ∈ S.opened) : S.Ready (spotOf z) := by
  have tie {a j b k} (e : (tieGuess (R := R) C' a j b k).1 ∈ S.opened) : S.named a ≠ none := by
    have := h _ e
    unfold tieGuess at this; split_ifs at this <;> exact this
  cases z
  case body v i j k =>
    intro n hn
    have l : n < k.2.length := (show k.2.length = i from s) ▸ hn
    refine tie (j := j) (b := false) (k := k.2[n]) (o _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(n, k.2[n]), ?_, rfl⟩)))
    exact List.mem_iff_getElem.2 ⟨n, by simp [hn, l], by simp⟩
  case lock v i j k => exact tie (o _ (List.mem_singleton_self _))
  all_goals trivial

abbrev one (ω : Kept R) := under (ro Slot.law) (hostP C C' ω)
abbrev two (ω : Kept R) := under (ro Slot.law) (hostC C C' ω)
theorem log_grows (x : Op R) (s : Side R × Cells R) : ∀ r ∈ (two (C := C) (C' := C') ω x s).support, ∀ g ∈ s.1.log, g ∈ r.2.1.log := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  have m {β : Type} {c : Code R β} {f : β → x.Val × Side R} (e : hostC C C' ω x s.1 = f <$> c) (k : ∀ b, ∀ g ∈ s.1.log, g ∈ (f b).2.log) :
      ∀ g ∈ s.1.log, g ∈ y.1.2.log := by
    rw [e] at hy; obtain ⟨u, -, rfl⟩ := mem_lawWith_map.1 hy; exact k _
  cases x with
  | kept z | name a b | «open» U => rewrite [mem_lawWith_pure.1 hy]; exact fun _ e => e
  | rows a g | tables a g | own y => exact m rfl fun _ _ e => e
  | test a j k =>
    rw [mem_lawWith_pure.1 hy]
    by_cases c : tieKey R C' a j true ∉ s.1.opened
    · simp only [testC, if_pos c]; exact fun _ => List.mem_cons_of_mem _
    · simp only [testC, if_neg c]; exact fun _ e => e
  | hash z =>
    by_cases c : (spotOf z).Mine R C' ∧ Shaped z
    · rcases e : (guesses C' z).find? fun g => decide (g.1 ∉ s.1.opened) with _ | g
      · exact m (by simp only [hostC, hashC, if_pos c, e]; rfl) fun _ _ e => e
      · exact m (by simp only [hostC, hashC, if_pos c, e]; rfl) fun _ _ => List.mem_cons_of_mem _
    · exact m (by simp only [hostC, hashC, if_neg c]; rfl) fun _ _ e => e

theorem step (F : Fine (R := R) C C' ε) (x : Op R) (s t : Side R × Cells R) (o : Owned C' x) (h : Rel C C' ω s.1 s.2 t.1 t.2) (nb : ¬ Bad C' ω t.1.log) :
    Both (fun r r' => Bad C' ω r'.2.1.log ∨ r.1 = r'.1 ∧ Rel C C' ω r.2.1 r.2.2 r'.2.1 r'.2.2) (one (C := C) (C' := C') ω x s) (two (C := C) (C' := C') ω x t) := by
  obtain ⟨S, T⟩ := s; obtain ⟨S', K⟩ := t
  dsimp only at h nb
  refine Both.map (Rel₂ := fun (r r' : x.Val × Side R × Cells R) => Bad C' ω r'.2.1.log ∨ r.1 = r'.1 ∧ Rel C C' ω r.2.1 r.2.2 r'.2.1 r'.2.2) ?_
  dsimp only
  cases x with
  | kept z => exact Both.pure (.inr ⟨rfl, h⟩)
  | rows a g =>
    simp only [hostP, hostC, lawWith_map]
    refine Both.map ((read_both h (h.rows a g) (fun y => (not_of_rows y a g).1) nofun).mono ?_); exact fun _ _ e => .inr e
  | tables a g =>
    simp only [hostP, hostC, lawWith_map]
    refine Both.map ((read_both h (h.tables a g) (fun y => (not_of_rows y a g).2) nofun).mono ?_); exact fun _ _ e => .inr e
  | name a m => exact Both.pure (.inr ⟨rfl, h.name a m⟩)
  | «open» U =>
    refine Both.pure (.inr ⟨rfl, { h with opened := ?_, knows := fun c hc => hc.elim (h.knows c) fun hc => hc.2 }⟩)
    have : ∀ c, S.Knows c ↔ S'.Knows c := fun c => by cases c <;> simp only [Side.Knows, show S.named = S'.named from h.named]
    simp only [Side.open, show S.opened = S'.opened from h.opened, this]
  | own y =>
    simp only [hostP, hostC, ownC, lawWith_map, ready_congr h.named y]
    refine Both.map ?_
    split_ifs with r
    swap
    · exact Both.pure (.inr ⟨rfl, h⟩)
    have real : Real C C' ω S' (S.pointAt C C' ω y) := by
      rw [Real, spot_point]; exact ⟨o, r, (point_congr h.named y).symm⟩
    by_cases e : K (.plain (S.pointAt C C' ω y)) = none
    swap
    · exact absurd (h.bad F real e) nb
    rw [lawWith_map, ← PMF.map_id (lawWith _ (spotC y) K)]
    refine Both.map ?_
    cases y <;> (refine (read_spot h real e).mono ?_; exact fun _ _ e => .inr e)
  | test a j k =>
    have b : S.bunchAt C C' ω a j true = S'.bunchAt C C' ω a j true := by simp only [Side.bunchAt, show S.named = S'.named from h.named]
    refine Both.pure ?_
    by_cases c : tieKey R C' a j true ∉ S'.opened
    · simp only [testC, if_pos c]
      by_cases e : k = S'.bunchAt C C' ω a j true
      · exact .inl ⟨_, List.mem_cons_self, e ▸ tie_true F S' a o true⟩
      · exact .inr ⟨eq_false fun ⟨_, x⟩ => e (x.trans b), h.logs _⟩
    · simp only [testC, if_neg c]; exact .inr ⟨by simp only [b, h.named], h⟩
  | hash z =>
    by_cases c : (spotOf z).Mine R C' ∧ Shaped z
    swap
    · simp only [hostP, hostC, hashC, if_neg c, lawWith_map]
      refine Both.map ((read_plain h (fun r => c ⟨r.1, r.2.2 ▸ shaped_point S' _⟩) ((not_and_or.1 c).elim .inl fun n => .inr (.inl n))).mono ?_)
      exact fun _ _ e => .inr e
    rcases e : (guesses C' z).find? fun g => decide (g.1 ∉ S'.opened) with _ | g
    · have rd : S'.Ready (spotOf z) := ready_of_open h.knows c.2 fun g m => by simpa using List.find?_eq_none.1 e g m
      by_cases a : S'.pointAt C C' ω (spotOf z) = z
      · have r : Real C C' ω S' z := ⟨c.1, rd, a⟩
        simp only [hostP, hostC, hashC, if_pos c, e, if_pos a, lawWith_map, PMF.map_comp]
        refine Both.map ((read_spot h r (by_contra fun n => nb (h.bad F r n))).mono ?_); exact fun _ _ e => .inr e
      · simp only [hostP, hostC, hashC, if_pos c, e, if_neg a, lawWith_map]
        refine Both.map ((read_plain h (fun r => a r.2.2) (.inr (.inr (.inr ⟨rd, a⟩)))).mono ?_); exact fun _ _ e => .inr e
    · have m := List.mem_of_find?_eq_some e
      simp only [hostP, hostC, hashC, if_pos c, e, lawWith_map]
      refine Both.map ?_
      by_cases r : Real C C' ω S' z
      · exact Both.of_forall _ fun w hw _ => .inl ⟨g, List.mem_cons_self, r.right F g m⟩
      · refine (read_plain (h.logs g) r (.inr (.inr (.inl ⟨g, m, List.mem_cons_self⟩)))).mono ?_; exact fun _ _ e => .inr e

theorem odds_win (b : Bool) (E : Ops R Prop) : odds ω (winning C C' b E) =
    mean (lawWith (under (ro Slot.law) fun x S => fix ω (host C C' b x S)) E ({}, fun _ => none)) fun r => ind r.1 := by
  rw [odds, winning, fix_map, fix, via_serve, MoulinCores.Blur.lazy_ro, ← mean_ind_true, mean_map, mean_lawWith_map, mean_lawWith_serve]; rfl
theorem odds_lose (E : Ops R Prop) : odds ω (losing C C' E) =
    mean (lawWith (two (C := C) (C' := C') ω) E ({}, fun _ => none)) fun r => ind (Bad C' ω r.2.1.log) := by
  rw [odds, losing, fix_bind, MoulinCores.Blur.lazy_ro, ← mean_ind_true, mean_map]
  simp only [fix_anyTrue, ← map_eq_pure_bind]
  rw [mean_lawWith_map, fix, via_serve, mean_lawWith_serve]
  exact congrArg (fun h => mean (lawWith (under (ro Slot.law) h) E _) _) (funext fun x => funext fun S => fix_host C C' ω x S)

theorem swap : Swap := fun p R C C' ε ω E F o => by
  have start : Rel C C' ω ({} : Side R) (fun _ => none) {} fun _ => none :=
    ⟨rfl, rfl, nofun, fun _ _ => rfl, fun _ _ => rfl, fun z _ _ => by cases z <;> rfl, fun _ _ => rfl, fun _ _ _ _ => rfl,
      fun y e => absurd (by cases y <;> rfl) e, fun _ e => absurd rfl e⟩
  obtain ⟨a, b⟩ := until_both (Rel := fun s t => Rel C C' ω s.1 s.2 t.1 t.2) (Bad := fun t => Bad C' ω t.1.log) (step F)
    (fun x t ⟨g, m, e⟩ r hr => ⟨g, log_grows x t r hr g m, e⟩) E o (s := ({}, fun _ => none)) (t := ({}, fun _ => none)) (.inr start)
  rw [odds_win, odds_win, odds_lose]
  simp only [fix_first, fix_host]
  refine ⟨a.trans (mean_add _ _ _).le, le_trans ?_ (add_le_add b le_rfl)⟩
  rw [← mean_add]
  refine mean_mono _ fun r _ => ?_
  by_cases c : Bad C' ω r.2.1.log
  · exact (ind_le_one _).trans ((ind_pos c).ge.trans le_add_self)
  · simp only [c, not_false_iff, and_true]; exact le_self_add

end MoulinTables.Two.Wire.Locks.Swapping
