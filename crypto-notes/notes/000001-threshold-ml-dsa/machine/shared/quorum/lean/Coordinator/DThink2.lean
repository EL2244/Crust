import Coordinator.DThink1
/-! The steps of think keep the shape of the coordinator's record. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {s : Sheet} {D D' D'' : PhaseCoord} {i u : Place} {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {K K' : Nat → Prop}
  {a : Bytes}

theorem th_put (w : Wf o s D) (h1 : PartySlotWf s D i h) (h2 : PartySlotGrow (D.partySlot i) h) (h3 : h.ctl = (D.partySlot i).ctl)
    (h4 : ∀ k, ¬ K k → h.ent k = (D.partySlot i).ent k) : Thinks o s D (D.put i h) K := by
  refine ⟨(w.put h1 h2).1, (w.put h1 h2).2, ⟨⟨rfl, rfl⟩, fun u => ?_⟩, fun u k n => ?_⟩
  · by_cases e : u = i
    · rw [e, put_self]; exact h3
    · rw [put_ne e]
  · by_cases e : u = i
    · rw [e, put_self]; exact h4 k n
    · rw [put_ne e]
theorem th_names (e : ∀ i, D'.partySlot i = D.partySlot i ∨ D'.partySlot i = (D.partySlot i).name) (i : Place) : PartySlotGrow (D.partySlot i) (D'.partySlot i) := by
  rcases e i with y | y <;> rw [y]
  · exact .refl _
  · exact .name _
theorem th_brand (p : Place → Prop) (i : Place) : (D.brand X p).partySlot i = D.partySlot i ∨ (D.brand X p).partySlot i = (D.partySlot i).name := by
  unfold PhaseCoord.brand
  dsimp only
  split
  · exact .inr rfl
  · exact .inl rfl
/-- A step that names at most, and changes the common fields. -/
theorem th_all (w : Wf o s D) (g : Grow D D') (e : ∀ i, D'.partySlot i = D.partySlot i ∨ D'.partySlot i = (D.partySlot i).name)
    (ov : D'.over = D.over ∧ D'.lates = D.lates) (len : ∀ k c, D.C k = none → D'.C k = some c → ∀ y, (c y).length = s.len k)
    (up1 : D.C 1 = none → D'.C 1 ≠ none → D.C 0 ≠ none)
    (up2 : ∀ j, D.C (2 + j) = none → D'.C (2 + j) ≠ none →
      (j < s.n ∧ D.C (1 + j) ≠ none ∧ (j = 0 ∨ val D (1 + j) 0 = [0])) ∧ (j = 0 → D.chalIx ≠ 7))
    (chalIx : D.chalIx = 8 → D'.chalIx = 8 ∧ D'.done = false ∨ D'.chalIx = 7 ∧ D'.done = true ∧ D'.C 0 ≠ none ∨
      D'.chalIx = 6 ∧ D'.done = true ∧ val D' (1 + s.n) 0 = [0] ∨ D'.chalIx < 6 ∧ val D' (2 + D'.chalIx / 2) 0 = [if D'.chalIx % 2 = 0 then 1 else -1])
    (picks : ¬ (D.C 1 ≠ none ∨ D.picks ≠ [] ∨ D.chalIx = 7) → D'.C 1 ≠ none ∨ D'.picks ≠ [] ∨ D'.chalIx = 7 → Picked o s D')
    (sig : D'.sig = D.sig ∨ D'.sig = [] ∨ D'.done = true ∧ D.chalIx < 6 ∧ ∃ z, D'.sig = asm o s D z) : Thinks o s D D' K := by
  have kn : ∀ k, D.C k ≠ none → D'.C k ≠ none := fun k c => by rw [g.C k c]; exact c
  have vl : ∀ k x, val D k 0 = [x] → val D' k 0 = [x] := fun k x c => by rw [g.val (val_ne (y := 0) (by rw [c]; nofun))]; exact c
  refine ⟨⟨fun i hi => ?_, fun k c y => ?_, ⟨fun c => ?_, fun j c => ?_⟩, ?_, fun c => ?_, ?_⟩, g, ⟨ov, fun i => ?_⟩, fun i k _ => ?_⟩
  · rcases e i with y | y <;> rw [y]
    · exact (w.partySlot i hi).mono g
    · exact (w.partySlot i hi).name.mono g
  · by_cases z : D.C k = none
    · exact len k c z y
    · exact w.len k c (g.C k z ▸ y)
  · refine ⟨kn _ (if z : D.C 1 = none then up1 z c else (w.up.1 z).1), fun y => (g.seven ?_).2⟩
    exact if z : D.C 2 = none then ⟨(up2 0 z y).1.2.1, (up2 0 z y).2 rfl⟩ else ⟨w.down 0 z, (w.up.1 (w.down 0 z)).2 z⟩
  · have a : j < s.n ∧ D.C (1 + j) ≠ none ∧ (j = 0 ∨ val D (1 + j) 0 = [0]) := if z : D.C (2 + j) = none then (up2 j z c).1 else w.up.2 j z
    exact ⟨a.1, kn _ a.2.1, a.2.2.imp_right (vl _ _)⟩
  · rcases w.chalIx with y | y | y | y
    · exact chalIx y.1
    · exact .inr (.inl ⟨(g.chalIx.1 (by omega)).trans y.1, (g.flags.1 y.2.1).1, kn _ y.2.2⟩)
    · exact .inr (.inr (.inl ⟨(g.chalIx.1 (by omega)).trans y.1, (g.flags.1 y.2.1).1, vl _ _ y.2.2⟩))
    · rw [g.chalIx.1 (by omega)]; exact .inr (.inr (.inr ⟨y.1, vl _ _ y.2⟩))
  · by_cases z : D.C 1 ≠ none ∨ D.picks ≠ [] ∨ D.chalIx = 7
    case neg => exact picks z c
    obtain ⟨b, a⟩ := w.picks z
    refine ⟨kn _ b, ?_⟩
    rw [g.val b]
    revert a
    split
    · exact fun a => have y := g.chalIx.2 z; ⟨y.1.trans a.1, fun x => a.2 (y.2 x)⟩
    · exact fun a => ⟨(g.chalIx.1 (by omega)).trans a.1, (g.chalIx.2 z).1.trans a.2⟩
  · have f : ∀ z, D'.done = true → D.chalIx < 6 → D'.sig = asm o s D z → D'.done = true ∧ D'.chalIx < 6 ∧ ∃ z, D'.sig = asm o s D' z := fun z a b c =>
      ⟨a, by rw [g.chalIx.1 (by omega)]; exact b, z, by rw [g.asm w b]; exact c⟩
    rcases sig with y | y | ⟨a, b, z, c⟩
    · rcases w.sig with x | ⟨a, b, z, c⟩
      · exact .inl (y.trans x)
      · exact .inr (f z (g.flags.1 a).1 b (y.trans c))
    · exact .inl y
    · exact .inr (f z a b c)
  · rcases e i with y | y <;> rw [y]; rfl
  · rcases e i with y | y <;> rw [y]; rfl
theorem th_undone (w : Wf o s D) (e : D.chalIx = 8) : D.done = false := by
  rcases w.chalIx with y | y | y | y
  · exact y.2
  · omega
  · omega
  · omega
theorem peel_thinks (w : Wf o s D) (hi : i ∈ s.S) : Thinks o s D (peel o s D i) (· = 0) ∧ (peel o s D i).C = D.C := by
  unfold peel
  dsimp only
  split
  · next c =>
    refine ⟨?_, rfl⟩
    cases e : unlock o s (D.partySlot i) i (sumU s D i) with
    | none => exact th_put w (w.partySlot i hi) (.refl _) rfl fun _ _ => rfl
    | some x =>
      obtain ⟨a1, a2, a3, -, a5⟩ := unlock_wf (w.partySlot i hi) c.2.1 (Option.isSome_iff_ne_none.1 c.1) e
      exact th_put w a1 a2 a3 a5
  · exact ⟨.refl w, rfl⟩
theorem peels_thinks (w : Wf o s D) (hX : X ⊆ s.S) : Thinks o s D (X.foldl (peel o s) D) (· = 0) ∧ (X.foldl (peel o s) D).C = D.C := by
  induction X generalizing D with
  | nil => exact ⟨.refl w, rfl⟩
  | cons x l ih =>
    have a := peel_thinks w (hX List.mem_cons_self)
    have b := ih a.1.wf fun _ m => hX (List.mem_cons_of_mem _ m)
    exact ⟨a.1.trans b.1, b.2.trans a.2⟩
theorem sift_cases (k : Nat) : sift s D k = D ∧ D.C k = none ∨ ∃ c p, sift s D k = { D.brand (s.S.filter (has D k ·)) p with C := upd D.C k (some c) } ∧
    (D.C k = some c ∨ D.C k = none ∧ (∀ y, (c y).length = s.len k) ∧ ∃ i ∈ s.S, (D.partySlot i).ent k ≠ none) := by
  unfold sift
  dsimp only
  split
  · next c e =>
    refine .inr ⟨c, _, rfl, ?_⟩
    cases z : D.C k with
    | some x => rw [z] at e; exact .inl e
    | none =>
      rw [z, Option.none_or] at e
      obtain ⟨i, m⟩ := List.exists_mem_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (decode_count e).1)
      have m := List.mem_filter.1 m
      exact .inr ⟨rfl, decode_len e, i, m.1, Option.isSome_iff_ne_none.1 (of_decide_eq_true m.2).2⟩
  · next e => exact .inl ⟨rfl, (Option.or_eq_none_iff.1 e).1⟩
theorem th_keep {c} (e : D.C k = some c ∨ D.C k = none) (u : Nat) (z : D.C u ≠ none) : upd D.C k (some c) u = D.C u := by
  by_cases y : u = k
  · rw [y, th_upd]; exact (e.resolve_right (y ▸ z)).symm
  · exact th_off _ _ y
theorem th_new {c} {u : Nat} (z : D.C u = none) (e : upd D.C k (some c) u ≠ none) : u = k :=
  Classical.byContradiction fun y => e ((th_off _ _ y).trans z)
theorem th_sift (w : Wf o s D) (c1 : k = 1 → Picked o s D)
    (c2 : ∀ j, k = 2 + j → j < s.n ∧ D.C (1 + j) ≠ none ∧ (j = 0 ∨ val D (1 + j) 0 = [0])) : Thinks o s D (sift s D k) K := by
  rcases sift_cases (s := s) (D := D) k with y | ⟨c, p, y, e⟩
  · rw [y.1]; exact .refl w
  rw [y]
  refine th_all w ⟨th_names (th_brand p), th_keep (e.imp_right (·.1)), ⟨fun _ => rfl, fun _ => ⟨rfl, id⟩⟩, fun a => ⟨a, rfl⟩, id, id⟩ (th_brand p)
    ⟨rfl, rfl⟩ (fun u x a b => ?_) (fun a b => (c1 (th_new a b).symm).1) (fun j a b => ⟨c2 j (th_new a b).symm, ?_⟩)
    (fun a => .inl ⟨a, (th_undone w a :)⟩) (fun a b => ?_) (.inl rfl)
  · replace b : upd D.C k (some c) u = some x := b
    obtain rfl := th_new a (c := c) (k := k) (by rw [b]; nofun)
    rw [th_upd] at b
    cases b
    exact (e.resolve_left (by rw [a]; nofun)).2.1
  · rintro rfl
    obtain rfl := th_new a b
    obtain ⟨i, hi, z⟩ := (e.resolve_left (by rw [a]; nofun)).2.2
    exact ((w.partySlot i hi).chain.2.2.2.2 z).2.2
  · obtain rfl := th_new (Classical.byContradiction fun z => a (.inl z)) (b.resolve_right fun z => a (.inr z))
    exact c1 rfl
theorem th_eight (w : Wf o s D) (e : D.C 1 = none) (n : D.chalIx ≠ 7) : D.chalIx = 8 := by
  rcases w.chalIx with y | y | y | y
  · exact y.1
  · exact absurd y.1 n
  · have a : D.C (1 + s.n) ≠ none := val_ne (y := 0) (by rw [y.2.2]; nofun)
    cases z : s.n with
    | zero => rw [z] at a; exact absurd e a
    | succ n => rw [z, show 1 + (n + 1) = 2 + n by omega] at a; exact absurd e (w.one a)
  · exact absurd e (w.known y.1).2.1
theorem th_pick (w : Wf o s D) : Picked o s D ∨ D.chalIx = 8 ∧ ¬ (D.C 1 ≠ none ∨ D.picks ≠ [] ∨ D.chalIx = 7) :=
  Classical.or_iff_not_imp_left.2 fun z => ⟨th_eight w (Classical.byContradiction fun y => z (w.picks (.inl y))) fun y => z (w.picks (.inr (.inr y))),
    fun y => z (w.picks y)⟩
theorem lead_thinks (w : Wf o s D) (c : D.C 0 ≠ none) : Thinks o s D (lead o s D) (fun _ => False) ∧ Picked o s (lead o s D) := by
  unfold lead
  split
  case isFalse z => exact ⟨.refl w, w.picks (.inr (.inl z))⟩
  next e =>
  have p := th_pick w
  unfold Picked at p
  unfold pick
  split
  · next L q =>
    rw [q] at p
    have k : Picked o s { D with picks := flatP L } := by
      refine ⟨c, ?_⟩
      rw [show val { D with picks := flatP L } 0 0 = val D 0 0 from rfl, q]
      exact ⟨rfl, p.elim (·.2.2) fun y => by show D.chalIx ≠ 7; omega⟩
    exact ⟨th_all w ⟨fun _ => .refl _, fun _ _ => rfl, ⟨fun _ => rfl, fun a => ⟨(p.resolve_right fun y => y.2 a).2.1.symm, id⟩⟩, fun a => ⟨a, rfl⟩, id, id⟩
      (fun _ => .inl rfl) ⟨rfl, rfl⟩ (fun _ _ a b => nomatch a.symm.trans b) (fun a b => absurd a b) (fun _ a b => absurd a b)
      (fun a => .inl ⟨a, (th_undone w a :)⟩) (fun _ _ => k) (.inl rfl), k⟩
  · next q =>
    rw [q] at p
    have k : Picked o s { D with chalIx := 7, done := true } := by
      refine ⟨c, ?_⟩
      rw [show val { D with chalIx := 7, done := true } 0 0 = val D 0 0 from rfl, q]
      exact ⟨rfl, e⟩
    exact ⟨th_all w ⟨fun _ => .refl _, fun _ _ => rfl, ⟨fun a => (p.resolve_right fun y => by omega).2.1.symm,
      fun a => ⟨rfl, fun _ => (p.resolve_right fun y => y.2 a).2.1⟩⟩, fun _ => ⟨rfl, rfl⟩, id, id⟩
      (fun _ => .inl rfl) ⟨rfl, rfl⟩ (fun _ _ a b => nomatch a.symm.trans b) (fun a b => absurd a b) (fun _ a b => absurd a b)
      (fun _ => .inr (.inl ⟨rfl, rfl, c⟩)) (fun _ _ => k) (.inl rfl), k⟩
theorem sift_zero (w : Wf o s D) : Thinks o s D (sift s D 0) fun _ => False := th_sift w nofun fun j a => by omega
theorem sift_one (w : Wf o s D) (p : Picked o s D) : Thinks o s D (sift s D 1) fun _ => False := th_sift w (fun _ => p) fun j a => by omega
theorem sift_bit (w : Wf o s D) (c : j < s.n ∧ D.C (1 + j) ≠ none ∧ (j = 0 ∨ val D (1 + j) 0 = [0])) : Thinks o s D (sift s D (2 + j)) fun _ => False :=
  th_sift w (fun a => by omega) fun u a => by obtain rfl : j = u := by omega
                                              exact c
end Threshold.Moulin.Out
