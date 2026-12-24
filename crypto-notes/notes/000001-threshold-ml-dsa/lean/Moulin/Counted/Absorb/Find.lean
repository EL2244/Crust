import Moulin.Counted.Absorb.Facts
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
namespace Cost.Circuit
open Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Circuit.Ab'
variable {A x y x' y' u u' : Ab'} {t t' : Shape} {v v' T : Val} {w w' s s' i j k k' n l l' : ℕ}

instance (priority := low) : Wid' (kn v) v.nat.size v.nat.size := ⟨le_rfl, le_rfl⟩
instance : Wid' (kn (num i)) i.size i.size := ⟨le_rfl, le_rfl⟩
instance : Wid' (cell w s x y) w s := ⟨le_rfl, le_rfl⟩
instance : Wid' (reg w) w 0 := ⟨le_rfl, le_rfl⟩
instance : Wid' (span l w) w 0 := ⟨le_rfl, le_rfl⟩
instance : Txt' (span l w) (3 + w / 2 ^ 64) := ⟨le_rfl⟩
instance : Siz (span l w) (w + 3) := ⟨by simp only [siz]; omega⟩
instance : Wire' (span l w) (w + 2) := ⟨le_rfl⟩
instance : Live' (span l w) := ⟨fun _ ⟨_, _, _, e⟩ => e ▸ rfl⟩
instance : Txt' (kn (num i)) (i.size + 1) := ⟨le_rfl⟩
instance [h : Txt' x k] [h' : Txt' y k'] : Txt' (node x y) (k + k' + 1) := ⟨Nat.succ_le_succ (add_le_add h.out h'.out)⟩
instance [h : Txt' x k] [h' : Txt' y k'] : Txt' (cell w s x y) (s + k + k' + 1 + w / 2 ^ 64) :=
  ⟨by have := h.out; have := h'.out; simp only [txt]; omega⟩
instance (priority := 1100) : Txt' (Ab'.nat w s) (s + 3 + w / 2 ^ 64) := ⟨by simp only [txt, Val.size, Nat.size_zero]; omega⟩
instance : Txt' (reg w) (3 + w / 2 ^ 64) := ⟨le_rfl⟩
instance : Siz (kn (num i)) (i.size + 1) := ⟨le_rfl⟩
instance [h : Siz x k] [h' : Siz y k'] : Siz (node x y) (k + k' + 1) := ⟨Nat.succ_le_succ (add_le_add h.out h'.out)⟩
instance [h : Siz x k] [h' : Siz y k'] : Siz (cell w s x y) (max (w + 1) (k + k' + 1)) :=
  ⟨max_le_max le_rfl (Nat.succ_le_succ (add_le_add h.out h'.out))⟩
instance : Siz (reg w) (w + 3) := ⟨by simp only [siz]; omega⟩
instance : Wire' (kn v) 0 := ⟨le_rfl⟩
instance [h : Wire' x k] [h' : Wire' y k'] : Wire' (node x y) (k + k' + 1) := ⟨Nat.succ_le_succ (add_le_add h.out h'.out)⟩
instance [h : Wire' x k] [h' : Wire' y k'] : Wire' (cell w s x y) (w + k + k' + 2) := ⟨by
  have := h.out; have := h'.out
  show w + 1 + x.rd .all + y.rd .all + 1 ≤ _; omega⟩
instance (priority := 1100) : Wire' (Ab'.nat w s) (w + 2) := ⟨le_rfl⟩
instance : Wire' (reg w) (w + 2) := ⟨le_rfl⟩
instance : Zero zero := ⟨rfl⟩
instance : Live' (reg w) := ⟨fun _ ⟨_, _, _, e⟩ => e ▸ rfl⟩
instance [h : Live' x] : Live' (node x y) := ⟨fun
  | .node .., _ => rfl | .known (.pair ..), p => nomatch h.out _ p.2.1 | .known (.num _), p | .cell .., p | .table .., p => p.1.elim⟩
instance [h : Live' y] : Live' (node x y) := ⟨fun
  | .node .., _ => rfl | .known (.pair ..), p => nomatch h.out _ p.2.2 | .known (.num _), p | .cell .., p | .table .., p => p.1.elim⟩

class Open (s : ℕ) (x y : Ab') : Prop where out : s = 0 ∨ (x.Has (.known (num 0)) ∧ y.Has (.known (num 0)))
instance : Open 0 x y := ⟨.inl rfl⟩
instance [h : Zero x] [h' : Zero y] : Open s x y := ⟨.inr ⟨h.out, h'.out⟩⟩
theorem orNum_has [o : Open s x y] (h : (cell w s x y).Has t) (e : i.size ≤ s) (e' : i.size ≤ w) : (cell w s x y).Has (t.orNum i) := by
  rcases t with (m | _) | _ | _ | _
  · simp only [Shape.orNum]
    split_ifs with c
    · exact h
    have b : max m.size i.size ≤ w := max_le h.2 e'
    rcases o.out with z | z
    · exact absurd ((Nat.size_eq_zero.1 (by have := h.1; omega)).trans (Nat.size_eq_zero.1 (by omega)).symm) c
    · generalize max m.size i.size = r at b
      cases r; exacts [⟨Nat.zero_le _, Nat.zero_le _⟩, ⟨b, z⟩]
  · exact ⟨max_le h.1 e', h.2⟩
  · exact ⟨max_le h.1 e', h.2⟩
  · exact ⟨max_le h.1 e', h.2⟩
  · exact h.elim
theorem orVal_self : ∀ v : Val, Shape.orVal v (.known v) = .known v
  | .num n => by simp [Shape.orVal, Shape.orNum]
  | .pair p q => by
    show Shape.both (Shape.orVal p (.known p)) (Shape.orVal q (.known q)) = _
    rw [orVal_self p, orVal_self q]; rfl
instance : Closed (kn v) := ⟨fun _ _ h h' => by subst h h'; exact orVal_self v⟩
instance : Closed (reg w) := ⟨fun _ _ ⟨p, h1, h2, e⟩ ⟨q, h3, h4, e'⟩ => by
  subst e e'; exact ⟨max p q, le_max_of_le_left h1, max_le h2 h4, rfl⟩⟩
instance : Closed (span l w) := ⟨fun _ _ ⟨p, h1, h2, e⟩ ⟨q, h3, h4, e'⟩ => by
  subst e e'; exact ⟨max p q, ⟨le_max_of_le_left h1.1, le_max_of_le_left h1.2⟩, max_le h2 h4, rfl⟩⟩
instance [h : Closed x] [h' : Closed y] : Closed (node x y) := ⟨fun
  | .known (.pair ..), .known (.pair ..), p, q | .known (.pair ..), .node .., p, q | .node .., .known (.pair ..), p, q
  | .node .., .node .., p, q => node_both (h.out _ _ p.2.1 q.2.1) (h'.out _ _ p.2.2 q.2.2)
  | .known (.num _), _, p, _ | .cell .., _, p, _ | .table .., _, p, _ => p.1.elim
  | _, .known (.num _), _, p | _, .cell .., _, p | _, .table .., _, p => p.1.elim⟩
instance [h : Closed x] [h' : Closed y] [o : Open s x y] : Closed (cell w s x y) := ⟨fun
  | .known (.num _), _, p, q => orNum_has q p.1 p.2
  | .known (.pair ..), .known (.num _), p, q | .node .., .known (.num _), p, q | .cell .., .known (.num _), p, q => orNum_has p q.1 q.2
  | .known (.pair ..), .known (.pair ..), p, q | .known (.pair ..), .node .., p, q | .node .., .known (.pair ..), p, q
  | .node .., .node .., p, q => cell_both (h.out _ _ p.2.1 q.2.1) (h'.out _ _ p.2.2 q.2.2)
  | .known (.pair ..), .cell .., p, q | .node .., .cell .., p, q => ⟨q.1, h.out _ _ p.2.1 q.2.1, h'.out _ _ p.2.2 q.2.2⟩
  | .cell .., .known (.pair ..), p, q | .cell .., .node .., p, q | .cell .., .cell .., p, q =>
    ⟨max_le p.1 q.1, h.out _ _ p.2.1 q.2.1, h'.out _ _ p.2.2 q.2.2⟩
  | .table .., _, p, _ => p.elim | .known (.pair ..), .table .., _, p | .node .., .table .., _, p | .cell .., .table .., _, p => p.elim⟩
theorem Cover.symm (h : Cover x y u) : Cover y x u := ⟨h.out.2.1, h.out.1, h.out.2.2⟩
instance (priority := 1100) [h : Closed x] : Cover x x x := ⟨.refl _, .refl _, h⟩
instance : Cover (kn (num i)) (kn (num j)) (Ab'.nat (max i.size j.size) (max i.size j.size)) :=
  ⟨known_nat (le_max_left ..) (le_max_left ..), known_nat (le_max_right ..) (le_max_right ..), inferInstance⟩
instance [h : Closed (cell (max i.size w) (max i.size s) x y)] : Cover (kn (num i)) (cell w s x y) (cell (max i.size w) (max i.size s) x y) :=
  ⟨known_nat (le_max_left ..) (le_max_left ..), cells (le_max_right ..) (le_max_right ..) (.refl _) (.refl _), h⟩
instance (priority := 1050) [h : Closed (cell w s x y)] : Cover zero (cell w s x y) (cell w s x y) := ⟨zero_in, .refl _, h⟩
instance (priority := 1050) : Cover zero (reg w) (Ab'.nat w 0) := ⟨zero_in, reg_in le_rfl, inferInstance⟩
instance [h : Cover zero x u] [h' : Cover zero y u'] : Cover (reg w) (node x y) (cell w 0 u u') :=
  have := h.out.2.2; have := h'.out.2.2
  ⟨fun _ ⟨_, _, p, q⟩ => q ▸ ⟨p, h.out.1 _ rfl, h'.out.1 _ rfl⟩, into_cell h.out.2.1 h'.out.2.1, inferInstance⟩
instance [h : Cover x x' u] [h' : Cover y y' u'] : Cover (node x y) (node x' y') (node u u') :=
  have := h.out.2.2; have := h'.out.2.2
  ⟨nodes h.out.1 h'.out.1, nodes h.out.2.1 h'.out.2.1, inferInstance⟩
instance [h : Cover x x' u] [h' : Cover y y' u'] [Open (max s s') u u'] :
    Cover (cell w s x y) (cell w' s' x' y') (cell (max w w') (max s s') u u') :=
  have := h.out.2.2; have := h'.out.2.2
  ⟨cells (le_max_left ..) (le_max_left ..) h.out.1 h'.out.1, cells (le_max_right ..) (le_max_right ..) h.out.2.1 h'.out.2.1, inferInstance⟩
instance [h : Cover (kn (num i)) (cell w s x y) u] : Cover (cell w s x y) (kn (num i)) u := h.symm
instance [h : Cover (kn (num i)) (reg w) u] : Cover (reg w) (kn (num i)) u := h.symm
instance [h : Cover (reg w) (node x y) u] : Cover (node x y) (reg w) u := h.symm
instance : Cover (span l w) (span l' w') (span (l - (l - l')) (max w w')) :=
  ⟨span_le (by omega) (le_max_left ..), span_le (by omega) (le_max_right ..), inferInstance⟩
instance (priority := 950) [h : Cover (reg w) y u] : Cover (span l w) y u := ⟨(span_reg le_rfl).trans h.out.1, h.out.2⟩
instance (priority := 950) [h : Cover x (reg w) u] : Cover x (span l w) u := ⟨h.out.1, (span_reg le_rfl).trans h.out.2.1, h.out.2.2⟩

instance : Parts (node x y) x y 0 := ⟨fun
  | .node .., p | .known (.pair ..), p => ⟨p.2.1, p.2.2, le_rfl, le_rfl⟩ | .known (.num _), p | .cell .., p | .table .., p => p.1.elim⟩
instance : Parts (kn (pair v v')) (kn v) (kn v') 0 := ⟨fun _ e => e ▸ ⟨rfl, rfl, le_rfl, le_rfl⟩⟩
end Cost.Circuit
