import Coordinator.DForm
/-! After think, the entries of holders that are not named lie on the known lists. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {s : Sheet} {D D' D'' : PhaseCoord} {h h' : PartySlot} {i : Place} {j k : Nat} {K K' : Nat → Prop} {late : Bool}

theorem report_len (s : Sheet) (N : PhaseCoord) : 516 ≤ (report s N).length := by
  simp only [report, List.length_append, PB.Alg.tab_len, List.length_cons, List.length_nil]; omega
def Fam (s : Sheet) (D : PhaseCoord) : Prop :=
  ∀ k c, D.C k = some c → ∃ g : Nat → FP → FP, (∀ t, IsPoly (s.f + 1) (g t)) ∧ c = fun y => tab (s.len k) (g · y)
def On (s : Sheet) (D : PhaseCoord) (k : Nat) : Prop :=
  ∀ c, D.C k = some c → ∀ i ∈ s.S, (D.partySlot i).named = false → ∀ e, (D.partySlot i).ent k = some e → e.take (s.len k) = c (ptP i)
def Near2 (h h' : PartySlot) : Prop := h'.ent 1 = h.ent 1 ∧ h'.ent 2 = h.ent 2 ∧ (h.named = true → h'.named = true)
/-- A step that keeps the entries 1 and 2 and the names, and the lists outside K. -/
structure Lite (s : Sheet) (K : Nat → Prop) (D D' : PhaseCoord) : Prop where
  partySlot : ∀ i, Near2 (D.partySlot i) (D'.partySlot i)
  C : ∀ k, ¬ K k → D'.C k = D.C k
  fam : Fam s D → Fam s D'
theorem Lite.of (a : ∀ i, Near2 (D.partySlot i) (D'.partySlot i)) (e : D'.C = D.C) : Lite s K D D' := ⟨a, fun _ _ => by rw [e], fun f k c z => f k c (e ▸ z)⟩
theorem Lite.refl : Lite s K D D := .of (fun _ => ⟨rfl, rfl, id⟩) rfl
theorem Lite.trans (a : Lite s K D D') (b : Lite s K D' D'') : Lite s K D D'' :=
  ⟨fun i => ⟨(b.partySlot i).1.trans (a.partySlot i).1, (b.partySlot i).2.1.trans (a.partySlot i).2.1, fun c => (b.partySlot i).2.2 ((a.partySlot i).2.2 c)⟩,
    fun k c => (b.C k c).trans (a.C k c), fun f => b.fam (a.fam f)⟩
theorem Lite.mono (a : Lite s K D D') (e : ∀ k, K k → K' k) : Lite s K' D D' := ⟨a.partySlot, fun k c => a.C k fun z => c (e k z), a.fam⟩
theorem On.lite (x : On s D k) (a : Lite s K D D') (hk : k = 1 ∨ k = 2) (n : ¬ K k) : On s D' k := fun c e i hi nm y z =>
  x c (a.C k n ▸ e) i hi (Bool.eq_false_iff.2 fun v => by rw [(a.partySlot i).2.2 v] at nm; cases nm) y (by
    rcases hk with rfl | rfl
    · exact (a.partySlot i).1 ▸ z
    · exact (a.partySlot i).2.1 ▸ z)
theorem lite_put (c : Near2 (D.partySlot i) h) : Lite s K D (D.put i h) := .of (fun u => by
  by_cases e : u = i
  · rw [e, put_self]; exact c
  · rw [put_ne e]; exact ⟨rfl, rfl, id⟩) rfl
theorem near_brand {X p} (i : Place) : Near2 (D.partySlot i) ((D.brand X p).partySlot i) := by
  rcases th_brand (D := D) (X := X) p i with e | e <;> rw [e]
  · exact ⟨rfl, rfl, id⟩
  · exact ⟨rfl, rfl, fun _ => rfl⟩
theorem near_getD {x : Option PartySlot} (a : ∀ y, x = some y → Near2 h y) (b : Near2 h h') : Near2 h (x.getD h') := by
  cases x with
  | none => exact b
  | some y => exact a y rfl
theorem lite_fold {g : PhaseCoord → Place → PhaseCoord} (e : ∀ D i, Lite s K D (g D i) ∧ (g D i).void = D.void) :
    ∀ (X : List Place) D, Lite s K D (X.foldl g D) ∧ (X.foldl g D).void = D.void
  | [], _ => ⟨.refl, rfl⟩
  | x :: X, D => ⟨(e D x).1.trans (lite_fold e X _).1, (lite_fold e X _).2.trans (e D x).2⟩
theorem lite_peel : Lite s K D (peel o s D i) ∧ (peel o s D i).void = D.void := by
  unfold peel
  dsimp only
  split
  · refine ⟨lite_put (near_getD (fun y e => ?_) ⟨rfl, rfl, id⟩), rfl⟩
    rcases unlock_cases e with ⟨_, _, rfl⟩ | rfl
    · exact ⟨rfl, rfl, id⟩
    · exact ⟨rfl, rfl, fun _ => rfl⟩
  · exact ⟨.refl, rfl⟩
theorem lite_sift : Lite s (· = k) D (sift s D k) ∧ (sift s D k).void = D.void ∧ On s (sift s D k) k ∧ ((sift s D k).C k = none → D.C k = none) := by
  unfold sift
  dsimp only
  split
  · next c e =>
    refine ⟨⟨near_brand, fun u n => th_off _ _ n, fun f u x z => ?_⟩, rfl, fun x z i hi nm y v => ?_, fun z => nomatch (th_upd D.C k _).symm.trans z⟩
    · by_cases n : u = k
      · subst n
        cases (th_upd D.C u _).symm.trans z
        rcases Option.or_eq_some_iff.1 e with a | ⟨-, a⟩
        · exact f u c a
        · exact let ⟨g, p, q⟩ := decode_some a; ⟨g, p.1, q⟩
      · exact f u x ((th_off D.C _ n).symm.trans z)
    · cases (th_upd D.C k _).symm.trans z
      dsimp only [PhaseCoord.brand] at nm v
      split at nm
      · cases nm
      next n =>
      rw [if_neg n] at v
      refine Classical.byContradiction fun q => n ⟨List.mem_filter.2 ⟨hi, decide_eq_true ⟨by simp [nm], by simp [v]⟩⟩, ?_⟩
      rw [entry, v]; exact q
  · next e => exact ⟨.refl, rfl, fun c z => (by rw [z] at e; cases e), id⟩
theorem near_key {F : List FP} (e : tryKey o s D h j F = some h') : Near2 h h' := by
  unfold tryKey at e
  dsimp only at e
  repeat' split at e
  all_goals cases e
  · exact ⟨th_off _ _ (by omega), th_off _ _ (by omega), id⟩
  · exact ⟨rfl, rfl, fun _ => rfl⟩
  · rcases content_cases (o := o) (D := D) _ with ⟨_, y⟩ | y <;> rw [y]
    · exact ⟨rfl, rfl, id⟩
    · exact ⟨rfl, rfl, fun _ => rfl⟩
  · exact ⟨rfl, rfl, id⟩
attribute [local irreducible] tryKey decode in
theorem lite_row : Lite s K D (row o s D j i) ∧ (row o s D j i).void = D.void := by
  have go : ∀ (x : Option (FP → List FP)) y, (x.bind fun c => tryKey o s D (D.partySlot i) j (c 0)) = some y → Near2 (D.partySlot i) y := fun x y e =>
    let ⟨_, _, z⟩ := Option.bind_eq_some_iff.1 e; near_key z
  unfold row
  dsimp only
  split
  · exact ⟨.refl, rfl⟩
  split
  · exact ⟨lite_put (near_getD (go _) ⟨rfl, rfl, fun _ => rfl⟩), rfl⟩
  · exact ⟨lite_put (near_getD (fun y e => (Option.or_eq_some_iff.1 e).elim (go _ y) fun z => go _ y z.2) ⟨rfl, rfl, id⟩), rfl⟩
theorem lite_level : level o s D j = D ∧ (D.void = true ∨ ¬ (j < s.n ∧ (D.C (1 + j)).isSome ∧ (j = 0 ∨ val D (1 + j) 0 = [0]))) ∨
    Lite s K (sift s D (2 + j)) (level o s D j) := by
  unfold level
  split
  · next c => exact .inl ⟨rfl, c⟩
  refine .inr ?_
  dsimp only
  generalize sift s D (2 + j) = E
  split
  · exact .refl
  split
  · exact .of (fun _ => ⟨rfl, rfl, id⟩) rfl
  split
  · exact .of (fun _ => ⟨rfl, rfl, id⟩) rfl
  refine .trans ?_ (lite_fold (fun _ _ => lite_row) _ _).1
  split
  · exact .refl
  · exact .of (fun _ => ⟨rfl, rfl, id⟩) rfl
theorem lite_lev : Lite s (· = 2 + j) D (level o s D j) := lite_level.elim (fun e => by rw [e.1]; exact .refl) lite_sift.1.trans
attribute [local irreducible] asm in
theorem lite_gather : Lite s K D (gather o s D) := by
  unfold gather
  dsimp only
  split
  · exact .refl
  split
  · exact .of near_brand rfl
  · exact .of (fun _ => ⟨rfl, rfl, id⟩) rfl
  · exact .refl
theorem lite_pick : Lite s K D (pick o s D) ∧ (pick o s D).void = D.void := by
  unfold pick
  split <;> exact ⟨.of (fun _ => ⟨rfl, rfl, id⟩) rfl, rfl⟩
attribute [local irreducible] gather level sift pick peel in
theorem think_on (hn : 1 ≤ s.n) (w : Wf o s D) (v : D.void = false) (f : Fam s D) :
    Fam s (think o s D) ∧ On s (think o s D) 1 ∧ On s (think o s D) 2 := by
  have a := lite_fold (s := s) (K := fun _ => False) (g := peel o s) (fun _ _ => lite_peel) s.S D
  have b := lite_sift (s := s) (D := s.S.foldl (peel o s) D) (k := 0)
  have c := (a.1.mono nofun).trans b.1
  have two : D.C 1 = none → D.C 2 = none := fun e => Classical.byContradiction fun z => w.one (j := 0) z e
  unfold think
  dsimp only
  split
  · next z =>
    have z : D.C 0 = none := by first | exact z | exact (a.1.C 0 id).symm.trans (b.2.2.2 z)
    have y : D.C 1 = none := Classical.byContradiction fun e => (w.up.1 e).1 z
    exact ⟨c.fam f, fun _ e => (nomatch ((c.C 1 nofun).trans y).symm.trans e), fun _ e => nomatch ((c.C 2 nofun).trans (two y)).symm.trans e⟩
  suffices k : ∀ E, Lite s (· = 0) D E → E.void = false → let T := gather o s (level o s (level o s (level o s (sift s E 1) 0) 1) 2)
      Fam s T ∧ On s T 1 ∧ On s T 2 by
    have u := (b.2.1.trans a.2).trans v
    split
    · exact k _ (c.trans lite_pick.1) ((lite_pick (K := fun _ => False)).2.trans u)
    · exact k _ c u
  intro E e u
  obtain ⟨d1, d2, d3, d4⟩ := lite_sift (s := s) (D := E) (k := 1)
  have r : ∀ D, Lite s (3 ≤ ·) D (gather o s (level o s (level o s D 1) 2)) := fun D =>
    ((lite_lev.mono fun _ z => by omega).trans (lite_lev.mono fun _ z => by omega)).trans lite_gather
  refine ⟨(r _).fam (lite_lev.fam (d1.fam (e.fam f))), (d3.lite lite_lev (.inl rfl) (by omega)).lite (r _) (.inl rfl) (by omega),
    On.lite ?_ (r _) (.inr rfl) (by omega)⟩
  rcases lite_level (o := o) (D := sift s E 1) (j := 0) (K := fun _ => False) with ⟨x, y⟩ | x
  · rw [x]
    have y := y.resolve_left (by rw [d2, u]; nofun)
    have z := two ((e.C 1 nofun).symm.trans (d4 (Classical.byContradiction fun q => y ⟨hn, pg_some q, .inl rfl⟩)))
    exact fun _ q => nomatch (((d1.C 2 nofun).trans (e.C 2 nofun)).trans z).symm.trans q
  · exact lite_sift.2.2.1.lite x (.inr rfl) id
theorem lite_act (e : Acted s (mark s D late) D' late) : Lite s K D D' := by
  obtain ⟨F, n, y, z⟩ := act_mark (s := s) (D := D) (late := late)
  refine .trans (D' := mark s D late) (by
    rw [y]
    exact .of (fun i => by obtain ⟨_, q⟩ := z i; dsimp only; rw [q]; exact ⟨rfl, rfl, id⟩) rfl) (.of (fun i => ?_) (by rw [e.same.1]))
  have q := (e.partySlot i).1
  exact ⟨by rw [q.2.2.2.1], by rw [q.2.2.2.1], fun c => q.1.trans c⟩
theorem known_two (hn : 1 ≤ s.n) (w : Wf o s D) (g : D.chalIx ≤ 6) : D.C 1 ≠ none ∧ D.C 2 ≠ none := by
  obtain ⟨j, c⟩ : ∃ j, D.C (2 + j) ≠ none := by
    by_cases l : D.chalIx < 6
    · exact ⟨_, (w.known l).2.2.1⟩
    rcases w.chalIx with y | y | y | y
    iterate 2 omega
    · exact ⟨s.n - 1, val_ne (y := 0) (by rw [show 2 + (s.n - 1) = 1 + s.n by omega, y.2.2]; nofun)⟩
    · omega
  exact ⟨w.one c, if z : j = 0 then by rw [z] at c; exact c else val_ne (y := 0) (by rw [show val D 2 0 = [0] from w.below c 0 (by omega)]; nofun)⟩
end Threshold.Moulin.Out.F
