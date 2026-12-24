import Coordinator.DThink2
/-! The steps of think keep the shape of the coordinator's record. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {s : Sheet} {D D' D'' : PhaseCoord} {i u : Place} {X : List Place} {j k : Nat} {K K' : Nat → Prop} {a : Bytes}

theorem th_same {g : Nat} {d v : Bool} (w : Wf o s D) (g1 : D.chalIx < 8 → g = D.chalIx) (g2 : g = 7 → D.chalIx = 7) (d1 : D.done = true → d = true)
    (v1 : D.void = true → v = true) (chalIx : D.chalIx = 8 → g = 8 ∧ d = false ∨ g = 7 ∧ d = true ∧ D.C 0 ≠ none ∨
      g = 6 ∧ d = true ∧ val D (1 + s.n) 0 = [0] ∨ g < 6 ∧ val D (2 + g / 2) 0 = [if g % 2 = 0 then 1 else -1]) :
    Thinks o s D { D with chalIx := g, done := d, void := v } K :=
  th_all w ⟨fun _ => .refl _, fun _ _ => rfl, ⟨g1, fun _ => ⟨rfl, g2⟩⟩, fun a => ⟨d1 a, rfl⟩, id, v1⟩ (fun _ => .inl rfl) ⟨rfl, rfl⟩
    (fun _ _ a b => nomatch a.symm.trans b) (fun a b => absurd a b) (fun _ a b => absurd a b) chalIx
    (fun a b => absurd (b.imp_right (.imp_right g2)) a) (.inl rfl)
/-- The challenge is set. -/
theorem chalIx_thinks (w : Wf o s D) (hj : j < 3) (c : D.C (2 + j) ≠ none) : let b := (val D (2 + j) 0).headD 0
    (b = 0 → j + 1 = s.n → Thinks o s D { D with chalIx := 6, done := true } fun _ => False) ∧
    (b = 0 ∨ b = 1 ∨ b = -1 → ¬ (b = 0 ∧ j + 1 = s.n) → let E := if b = 0 then D else { D with chalIx := 2 * j + if b = 1 then 0 else 1 }
      Thinks o s D E (fun _ => False) ∧ Aim s E j) := by
  intro b
  have v : val D (2 + j) 0 = [b] := w.val_one c 0
  have n7 := (w.up.1 (w.one c)).2 (if z : j = 0 then by rw [z] at c; exact c else
    val_ne (y := 0) (by rw [show val D 2 0 = [0] from w.below c 0 (by omega)]; nofun))
  have lt := (w.up.2 j c).1
  have lo : D.chalIx < 6 → j ≤ D.chalIx / 2 := fun y => Nat.le_of_not_lt fun z => (w.bit y).2 (w.below c _ z)
  refine ⟨fun b0 e => th_same (v := D.void) w (fun y => ?_) nofun (fun _ => rfl) id fun _ => .inr (.inr (.inl ⟨rfl, rfl, ?_⟩)), fun b3 e => ?_⟩
  · refine Classical.byContradiction fun z => (w.bit (by omega)).2 ?_
    have := (w.known (by omega)).2.2.2; have := lo (by omega)
    rw [show D.chalIx / 2 = j by omega, v, b0]
  · rw [← e, show 1 + (j + 1) = 2 + j by omega, v, b0]
  · dsimp only
    split
    · next b0 => exact ⟨.refl w, c, .inl ⟨by rw [v, b0], by have : j + 1 ≠ s.n := fun y => e ⟨b0, y⟩; omega⟩⟩
    next b0 =>
    have nz : val D (2 + j) 0 ≠ [0] := fun y => b0 (List.cons.inj (v.symm.trans y)).1
    have r : ∀ g, g = (2 * j + if b = 1 then 0 else 1) → g < 6 ∧ g / 2 = j ∧ b = if g % 2 = 0 then 1 else -1 := fun g y => by
      split at y
      · next z => exact ⟨by omega, by omega, by rw [if_pos (by omega)]; exact z⟩
      · next z => exact ⟨by omega, by omega, by rw [if_neg (by omega)]; exact (b3.resolve_left b0).resolve_left z⟩
    generalize (2 * j + if b = 1 then 0 else 1) = g at r
    obtain ⟨r1, r2, r3⟩ := r g rfl
    refine ⟨th_same (d := D.done) (v := D.void) w (fun y => ?_) (fun y => by omega) id id fun _ => .inr (.inr (.inr ⟨r1, by rw [r2, v, r3]⟩)),
      c, .inr ⟨b0, r1, r2⟩⟩
    rcases w.chalIx with z | z | z | z
    · omega
    · omega
    · obtain ⟨m, q⟩ : ∃ m, 1 + s.n = 2 + m := ⟨s.n - 1, by omega⟩
      have z := z.2.2
      rw [q] at z
      by_cases x : j = m
      · exact absurd (x ▸ z) nz
      · exact absurd (w.below (val_ne (y := 0) (by rw [z]; nofun)) j (by omega)) nz
    · have x : D.chalIx / 2 = j := Nat.le_antisymm (Nat.le_of_not_lt fun x => nz (w.below (w.known z.1).2.2.1 j x)) (lo z.1)
      have z2 := z.2
      rw [x, v, r3] at z2
      have z2 := (List.cons.inj z2).1
      split at z2 <;> split at z2
      · omega
      · exact absurd z2.symm Hon.g_two
      · exact absurd z2 Hon.g_two
      · omega
theorem row_thinks (w : Wf o s D) (am : Aim s D j) (hi : i ∈ s.S) : Thinks o s D (row o s D j i) (· = 3 + j) := by
  unfold row
  dsimp only
  split
  · exact .refl w
  next c =>
  have c := Classical.not_not.1 c
  have go : ∀ (x : Option (FP → List FP)) y, (x.bind fun c => tryKey o s D (D.partySlot i) j (c 0)) = some y → Thinks o s D (D.put i y) (· = 3 + j) :=
    fun x y e => by
      obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨a1, a2, a3, -, a5⟩ := tryKey_wf (w.partySlot i hi) w am (Option.isSome_iff_ne_none.1 c.1.2) c.2 e
      exact th_put w a1 a2 a3 a5
  split
  · generalize decode ptP _ _ _ _ _ = x
    cases e : x.bind fun c => tryKey o s D (D.partySlot i) j (c 0) with
    | none => exact th_put w (w.partySlot i hi).name (.name _) rfl fun _ _ => rfl
    | some y => exact go x y e
  · generalize decode ptP _ _ _ (List.take _ _) _ = x
    generalize decode ptP _ _ _ _ _ = x'
    cases e : x.bind fun c => tryKey o s D (D.partySlot i) j (c 0) with
    | some y => exact go x y e
    | none =>
      cases e' : x'.bind fun c => tryKey o s D (D.partySlot i) j (c 0) with
      | none => exact th_put w (w.partySlot i hi) (.refl _) rfl fun _ _ => rfl
      | some y => exact go x' y e'
theorem rows_thinks (w : Wf o s D) (am : Aim s D j) (hX : X ⊆ s.S) : Thinks o s D (X.foldl (fun D l => row o s D j l) D) (· = 3 + j) := by
  induction X generalizing D with
  | nil => exact .refl w
  | cons x l ih =>
    have a := row_thinks w am (hX List.mem_cons_self)
    exact a.trans (ih a.wf (a.grow.aim am) fun _ m => hX (List.mem_cons_of_mem _ m))
theorem level_thinks (w : Wf o s D) (hj : j < 3) : Thinks o s D (level o s D j) (· = 3 + j) := by
  unfold level
  split
  · exact .refl w
  next c =>
  have c := Classical.not_not.1 (not_or.1 c).2
  have a : Thinks o s D (sift s D (2 + j)) (· = 3 + j) := (sift_bit w ⟨c.1, Option.isSome_iff_ne_none.1 c.2.1, c.2.2⟩).mono nofun
  dsimp only
  generalize sift s D (2 + j) = E at a ⊢
  split
  · exact a
  next e =>
  have g := chalIx_thinks a.wf hj e
  dsimp only at g
  split
  · exact a.trans (th_same (g := E.chalIx) (d := E.done) a.wf (fun _ => rfl) id id (fun _ => rfl) fun y => .inl ⟨y, th_undone a.wf y⟩)
  next b =>
  split
  · next z => exact a.trans ((g.1 z.1 z.2).mono nofun)
  · next z =>
    have g := g.2 (Classical.byContradiction fun y => b ⟨fun x => y (.inl x), fun x => y (.inr (.inl x)), fun x => y (.inr (.inr x))⟩) z
    exact a.trans ((g.1.mono nofun).trans (rows_thinks g.1.wf g.2 fun _ m => m))
attribute [local irreducible] asm in
theorem gather_thinks (w : Wf o s D) : Thinks o s D (gather o s D) fun _ => False := by
  unfold gather
  dsimp only
  split
  · exact .refl w
  next c =>
  have lt : D.chalIx < 6 := Nat.lt_of_not_le fun y => c (.inl y)
  have un : ¬ D.done = true := fun y => c (.inr (.inl y))
  split
  · exact th_all w ⟨th_names (th_brand _), fun _ _ => rfl, ⟨fun _ => rfl, fun _ => ⟨rfl, id⟩⟩, fun a => absurd a un, id, id⟩ (th_brand _) ⟨rfl, rfl⟩
      (fun _ _ a b => nomatch a.symm.trans b) (fun a b => absurd a b) (fun _ a b => absurd a b) (fun _ => by omega) (fun a b => absurd b a)
      (.inr (.inr ⟨rfl, lt, _, rfl⟩))
  · next x _ _ =>
    refine th_all w ⟨fun _ => .refl _, fun _ _ => rfl, ⟨fun _ => rfl, fun _ => ⟨rfl, id⟩⟩, fun a => absurd a un, id, id⟩ (fun _ => .inl rfl) ⟨rfl, rfl⟩
      (fun _ _ a b => nomatch a.symm.trans b) (fun a b => absurd a b) (fun _ a b => absurd a b) (fun _ => by omega) (fun a b => absurd b a) (.inr ?_)
    by_cases e : asm o s D (x 0) = []
    · exact .inl e
    · exact .inr ⟨decide_eq_true e, lt, _, rfl⟩
  · exact .refl w
attribute [local irreducible] gather level sift pick peel in
theorem think_eq : think o s D = let E := sift s (s.S.foldl (peel o s) D) 0
    if D.C 0 = none then E else gather o s (level o s (level o s (level o s (sift s (lead o s E) 1) 0) 1) 2) := rfl
theorem th_head (w : Wf o s D) : Thinks o s D (sift s (s.S.foldl (peel o s) D) 0) fun k => k = 0 ∨ 3 ≤ k :=
  have a := (peels_thinks w (X := s.S) fun _ m => m).1
  (a.mono fun _ => .inl).trans ((sift_zero a.wf).mono nofun)
theorem th_tail (w : Wf o s D) (p : Picked o s D) :
    Thinks o s D (gather o s (level o s (level o s (level o s (sift s D 1) 0) 1) 2)) fun k => k = 0 ∨ 3 ≤ k := by
  have a : Thinks o s D _ fun k => k = 0 ∨ 3 ≤ k := (sift_one w p).mono nofun
  have a := a.trans ((level_thinks (j := 0) a.wf (by omega)).mono fun _ y => .inr (by omega))
  have a := a.trans ((level_thinks (j := 1) a.wf (by omega)).mono fun _ y => .inr (by omega))
  have a := a.trans ((level_thinks (j := 2) a.wf (by omega)).mono fun _ y => .inr (by omega))
  exact a.trans ((gather_thinks a.wf).mono nofun)
theorem think_thinks (w : Wf o s D) : Thinks o s D (think o s D) fun k => k = 0 ∨ 3 ≤ k := by
  rw [think_eq]
  have a := th_head w
  dsimp only
  split
  · exact a
  next c =>
  have b := lead_thinks a.wf (a.grow.ne c)
  exact a.trans ((b.1.mono nofun).trans (th_tail b.1.wf b.2))
theorem Picked.some (hs : SOk s) (p : Picked o s D) : D.chalIx = 7 ∨ D.picks ≠ [] := by
  have p := p.2
  split at p
  · next L q =>
    refine .inr fun e => ?_
    have a := congrArg List.length (Hon.lb_mapM q)
    have b := (Hon.lb_flat 0 L).1
    rw [(Hon.lb_seed ..).2] at a
    rw [← p.1, e] at b
    have := hs.n.1
    simp only [List.length_map, List.length_zipIdx, tab, List.length_range, List.length_nil] at a b
    omega
  · exact .inl p.1
theorem think_pick (hs : SOk s) (w : Wf o s D) (c : D.C 0 ≠ none) : (think o s D).chalIx = 7 ∨ (think o s D).picks ≠ [] := by
  rw [think_eq]
  have a := th_head w
  have b := lead_thinks a.wf (a.grow.ne c)
  have g := (th_tail b.1.wf b.2).grow
  dsimp only
  rw [if_neg c]
  exact (b.2.some hs).imp (fun e => (g.chalIx.1 (by omega)).trans e) fun e => by rw [(g.chalIx.2 (.inr (.inl e))).1]; exact e
end Threshold.Moulin.Out
