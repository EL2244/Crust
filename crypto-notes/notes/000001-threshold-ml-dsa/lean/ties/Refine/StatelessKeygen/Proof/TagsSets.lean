import Rust.NunatakStatelessKeygen.Funs.Keygen
import Refine.StatelessKeygen.Proof.TagsMacsBase
import Refine.StatelessKeygen.Proof.KeyTags
/-! # Sets of key tags in a delivery -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open Check
open Refine.Nunatak (RustTag set_at)

namespace Check
/-- Place (W, g) of a table of four rows of four. -/
def cell {T : Type} [Inhabited T] (a : Std.Array (Std.Array T 4#usize) 4#usize) (W g : ℕ) : T := (a.val[W]!).val[g]!
theorem cell_set {T : Type} [Inhabited T] (a : Std.Array (Std.Array T 4#usize) 4#usize) (w g : Usize) (x : T) (hw : w.val < 4)
    (hg : g.val < 4) (W i : ℕ) :
    cell (a.set w ((a.val[w.val]!).set g x)) W i = if W = w.val ∧ i = g.val then x else cell a W i := by
  rw [cell, Std.Array.set_val_eq, set_at _ _ _ _ (by simpa using hw)]
  by_cases c : W = w.val
  · rw [if_pos c, Std.Array.set_val_eq, set_at _ _ _ _ (by simpa using hg), cell, c]; simp
  · rw [if_neg c, if_neg fun h => c h.1, cell]
theorem set_same {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    a.set i a.val[i.val]! = a := by
  apply Std.Array.ext
  rw [Std.Array.set_val_eq, getElem!_pos a.val i.val (by simpa using h), List.set_getElem_self]
end Check
theorem GoodSets.none_iff {t : RustSets} {s : RustSums} (h : GoodSets t s) {W g : ℕ} (hW : W < 4) (hg : g < 4) :
    (cell t W g).val.isEmpty = true ↔ toSets t s W g = none := by
  have := h W hW g hg
  rw [List.isEmpty_iff, cell]
  simp only [toSets, hW, hg, and_self, if_true, Option.map_eq_none_iff]
  split_ifs at this with c
  · exact iff_of_true this c
  · exact iff_of_false (fun e => by have l := this.1; rw [e] at l; simp at l) c
theorem GoodSets.written {t : RustSets} {s : RustSums} (h : GoodSets t s) (w g : Usize) (hw : w.val < 4) (hg : g.val < 4)
    (x : alloc.vec.Vec RustTag) (d : Std.Array U8 64#usize) (hl : x.val.length = 2816) (hx : ∀ y ∈ x.val, Low y.val) :
    toSets (t.set w ((t.val[w.val]!).set g x)) (s.set w ((s.val[w.val]!).set g (some d))) =
      (toSets t s).put w.val g.val (tagged x.val, bytes d.val) ∧
    GoodSets (t.set w ((t.val[w.val]!).set g x)) (s.set w ((s.val[w.val]!).set g (some d))) := by
  have a := Check.cell_set t w g x hw hg
  have b := Check.cell_set s w g (some d) hw hg
  simp only [cell] at a b
  refine ⟨funext₂ fun W i => ?_, fun W hW i hi => ?_⟩
  · simp only [toSets, Sets.put, a, b]
    by_cases c : W = w.val ∧ i = g.val
    · simp only [c, hw, hg, and_self, if_true, Option.map_some]
    · simp only [c, if_false]
  · simp only [a, b]
    by_cases c : W = w.val ∧ i = g.val
    · simp only [c, and_self, if_true]
      exact (if_neg nofun).mpr ⟨hl, hx⟩
    · simp only [c, if_false]
      exact h W hW i hi
namespace Check
theorem read_cell {T : Type} [Inhabited T] {β : Type} (a : Std.Array (Std.Array T 4#usize) 4#usize) (w g : Usize) (hw : w.val < 4)
    (hg : g.val < 4) {k : T → Result β} {P : β → Prop} (h : k (cell a w.val g.val) ⦃ P ⦄) :
    (Array.index_usize a w >>= fun r => Array.index_usize r g >>= k) ⦃ P ⦄ := by
  step with read_array a w hw as ⟨r, er, _⟩
  step with read_array r g hg as ⟨v, ev, _⟩
  rwa [ev, er]
theorem mut_array {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_mut_usize a i = ok (a.val[i.val]!, a.set i) := by
  obtain ⟨⟨x, back⟩, e, hx, hb⟩ := spec_imp_exists (Array.index_mut_usize_spec a i (by simpa using h))
  rw [e, getElem!_pos a.val i.val (by simpa using h)]
  exact congrArg ok (Prod.ext hx hb)
theorem at_array {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i = ok a.val[i.val]! := eq_ok_of_spec (spec_mono (read_array a i h) fun _ h => h.1.symm)
theorem put_array {T : Type} {N : Usize} (a : Std.Array T N) (i : Usize) (x : T) (h : i.val < N.val) :
    Array.update a i x = ok (a.set i x) := eq_ok_of_spec (by step as ⟨r, e⟩; exact e.symm)end Check

theorem absent_spec (me : Usize) (tags : RustSets) (sums : RustSums) (hme : me.val < 4) (hg : GoodSets tags sums) :
    keygen.absent me tags ⦃ r => r = true ↔ ∃ W ∈ others me.val me.val,
      toSets tags sums W (givers me.val W).1 = none ∨ toSets tags sums W (givers me.val W).2 = none ⦄ := by
  have p4 := parties
  unfold keygen.absent keygen.absent_loop
  refine index_loop _ (fun k (b : Bool) => b = true ↔ ∃ W < k, W ≠ me.val ∧
    (toSets tags sums W (givers me.val W).1 = none ∨ toSets tags sums W (givers me.val W).2 = none)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro w it it' b hw e h
    rw [p4] at hw
    simp only [keygen.absent_loop.body, e, bind_tc_ok, Nat.exists_lt_succ_right, ← h]
    refine Check.choose (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, by simp [show w.val = me.val by scalar_tac]⟩
    have ne : w.val ≠ me.val := by scalar_tac
    obtain ⟨-, lt, l4, -⟩ := givers_facts hme hw ne
    step with givers_spec me w hme hw ne as ⟨g, g0, g1⟩
    refine Check.choose (fun d => (spec_ok _).2 ⟨_, rfl, by simp [d]⟩) fun d => ?_
    refine given (at_array g 0#usize (by simp)) (read_cell tags w _ hw (by exact g0 ▸ lt.trans l4) ?_)
    step as ⟨x, ex⟩
    replace ex : x = true ↔ toSets tags sums w.val (givers me.val w.val).1 = none := by
      rw [ex, g0]; exact hg.none_iff hw (lt.trans l4)
    refine Check.choose (fun f => (spec_ok _).2 ⟨_, rfl, by simp [ne, ex.1 f]⟩) fun f => ?_
    refine given (at_array g 1#usize (by simp)) (read_cell tags w _ hw (by exact g1 ▸ l4) ?_)
    step as ⟨y, ey⟩
    replace ey : y = true ↔ toSets tags sums w.val (givers me.val w.val).2 = none := by rw [ey, g1]; exact hg.none_iff hw l4
    exact ⟨_, rfl, by rw [ey]; simp [d, ne, mt ex.2 f]⟩
  · intro it it' b e h
    simp only [keygen.absent_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h, p4]; simp only [mem_others, and_self, and_assoc]

section
variable [Outside] {E : Setting} (law : Laws E.toCalls)
include law
theorem take_set_spec (me w g : Usize) (kd pair) (x : keygen.wire.Given) (tags : RustSets) (sums : RustSums) (d : Disk) (f : Final)
    (hme : me.val = d.me) (h4 : me.val < 4) (hw : w.val < 4) (hg : g.val < 4) (hk : bytes kd.val = f.kd)
    (hp : pair.map (bytes ·.val) = E.signingPair d f g.val) (hx : (toGiven x).Fits) (hs : GoodSets tags sums) :
    keygen.take_set me w g kd pair x tags sums ⦃ t s =>
      toSets t s = E.takeSet d f w.val g.val (toSets tags sums) (toGiven x) ∧ GoodSets t s ⦄ := by
  have keep (h : ¬ (x.from.val = g.val ∧ x.about.val = w.val ∧ x.full = true ∧ toSets tags sums w.val g.val = none)) :
      toSets tags sums = E.takeSet d f w.val g.val (toSets tags sums) (toGiven x) := by
    unfold Setting.takeSet
    split
    · exact (if_neg fun c => h ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩).symm
    · rfl
  unfold keygen.take_set
  rcases pair with _ | p
  · exact (spec_ok _).2 ⟨by simp [Setting.takeSet, ← hp], hs⟩
  refine Check.choose (fun c1 => Check.choose (fun c2 => Check.choose (fun c3 => read_cell tags w g hw hg ?_) fun c3 =>
    (spec_ok _).2 ⟨keep fun h => c3 h.2.2.1, hs⟩) fun c2 => (spec_ok _).2 ⟨keep fun h => c2 (UScalar.eq_of_val_eq h.2.1), hs⟩)
    fun c1 => (spec_ok _).2 ⟨keep fun h => c1 (UScalar.eq_of_val_eq h.1), hs⟩
  step as ⟨b, eb⟩
  replace eb : b = true ↔ toSets tags sums w.val g.val = none := by rw [eb]; exact hs.none_iff hw hg
  refine Check.choose (fun c4 => ?_) fun c4 => (spec_ok _).2 ⟨keep fun h => c4 (eb.2 h.2.2.2), hs⟩
  step with open_given_spec law p kd me x h4 hx as ⟨o, eo, lo⟩
  have opened : (E.signingPair d f g.val).bind (E.openGiven · f.kd d.me (toGiven x)) = o.map (bytes ·.val) := by
    rw [← hp, eo, hk, hme]; rfl
  rcases o with _ | body
  · exact (spec_ok _).2 ⟨by simp [Setting.takeSet, opened], hs⟩
  have lb := lo _ rfl
  rw [if_pos c3] at lb
  dsimp only
  step with read_key_tags_spec body.deref as ⟨t, et⟩
  rw [deref_val] at et
  rcases t with _ | set
  · dsimp only
    step as ⟨_⟩
    exact ⟨by simp only [Setting.takeSet, opened, Option.map_some]; rw [if_neg fun c => et c.2.2.2.2], hs⟩
  dsimp only at et ⊢
  step with tags_digest_spec law kd me w body.deref h4 hw (by simp; omega) as ⟨a, ea⟩
  have gl : g < 4#usize := hg
  obtain ⟨z, ez, -⟩ := spec_imp_exists (Nunatak.vec_zeroize_spec
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) body)
  refine given (mut_array sums w hw) (given (put_array _ g _ hg) (given (at_array tags w hw) (given (a := ()) (if_pos gl)
    (given (mut_array tags w hw) (given (mut_array _ g hg) (given (mut_array _ w hw) (given (put_array _ g _ hg)
    (given ez ((spec_ok _).2 ?_)))))))))
  rw [set_same (tags.val[w.val]!) g hg, set_same tags w hw]
  dsimp only
  obtain ⟨e1, e2⟩ := hs.written w g hw hg set a et.2.2.1 et.2.2.2
  refine ⟨?_, e2⟩
  simp only [Setting.takeSet, opened, Option.map_some]
  rw [e1, if_pos ⟨congrArg (·.val) c1, congrArg (·.val) c2, c3, eb.1 c4, et.1⟩, et.2.1, ea, hk, hme, deref_val]
theorem take_hash_spec (me w g other : Usize) (pg : Std.Array Usize 2#usize) (kd pair) (x : keygen.wire.Given) (tags : RustSets)
    (sums : RustSums) (d : Disk) (f : Final) (eg : pg.val = [g, other]) (hme : me.val = d.me) (h4 : me.val < 4) (hw : w.val < 4)
    (hg : g.val < 4) (ho : other.val < 4) (hk : bytes kd.val = f.kd)
    (hp : pair.map (bytes ·.val) = E.signingPair d f g.val) (hx : (toGiven x).Fits) (hs : GoodSets tags sums) :
    keygen.take_hash me w pg kd pair x tags sums ⦃ t s =>
      toSets t s = E.takeHash d f w.val g.val other.val (toSets tags sums) (toGiven x) ∧ GoodSets t s ⦄ := by
  have keep (h : ¬ (x.from.val = g.val ∧ x.about.val = w.val ∧ ¬ x.full = true ∧ toSets tags sums w.val g.val = none)) :
      toSets tags sums = E.takeHash d f w.val g.val other.val (toSets tags sums) (toGiven x) := by
    unfold Setting.takeHash
    split
    · exact (if_neg fun c => h ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩).symm
    · rfl
  have held : toSets tags sums w.val other.val =
      (cell sums w.val other.val).map fun h => (tagged (cell tags w.val other.val).val, bytes h.val) := by
    simp only [toSets, hw, ho, and_self, if_true, cell]
  have good := hs w.val hw other.val ho
  unfold keygen.take_hash
  refine given (a := g) (by rw [at_array pg _ (by simp), eg]; rfl) (given (a := other) (by rw [at_array pg _ (by simp), eg]; rfl)
    (read_cell sums w other hw ho ?_))
  rw [show (sums.val[w.val]!).val[other.val]! = cell sums w.val other.val from rfl] at good
  generalize cell sums w.val other.val = sum at held good ⊢
  rcases pair with _ | p
  · exact (spec_ok _).2 ⟨by simp [Setting.takeHash, ← hp], hs⟩
  rcases sum with _ | s
  · refine (spec_ok _).2 ⟨?_, hs⟩
    unfold Setting.takeHash
    split
    · next h => rw [held] at h; cases h
    · rfl
  refine Check.choose (fun c1 => Check.choose (fun c2 => Check.choose (fun c3 => (spec_ok _).2 ⟨keep fun h => h.2.2.1 c3, hs⟩)
    fun c3 => read_cell tags w g hw hg ?_) fun c2 => (spec_ok _).2 ⟨keep fun h => c2 (UScalar.eq_of_val_eq h.2.1), hs⟩)
    fun c1 => (spec_ok _).2 ⟨keep fun h => c1 (UScalar.eq_of_val_eq h.1), hs⟩
  step as ⟨b, eb⟩
  replace eb : b = true ↔ toSets tags sums w.val g.val = none := by rw [eb]; exact hs.none_iff hw hg
  refine Check.choose (fun c4 => ?_) fun c4 => (spec_ok _).2 ⟨keep fun h => c4 (eb.2 h.2.2.2), hs⟩
  step with open_given_spec law p kd me x h4 hx as ⟨o, eo, lo⟩
  have opened : (E.signingPair d f g.val).bind (E.openGiven · f.kd d.me (toGiven x)) = o.map (bytes ·.val) := by
    rw [← hp, eo, hk, hme]; rfl
  rcases o with _ | body
  · exact (spec_ok _).2 ⟨by simp [Setting.takeHash, opened], hs⟩
  dsimp only
  step as ⟨s2, e2⟩
  step as ⟨m, em⟩
  rw [deref_val, e2, to_slice_val] at em
  refine Check.choose (fun c5 => read_cell tags w other hw ho ?_) fun c5 => ?_
  swap
  · step as ⟨_⟩
    exact ⟨by simp only [Setting.takeHash, opened, held, Option.map_some]; rw [if_neg fun c => c5 (em.2 c.2.2.2.2)], hs⟩
  have gl : g < 4#usize := hg
  have : Copies (core.clone.CloneArray 9#usize core.clone.CloneU32) := ⟨fun x => array_copy _ x⟩
  obtain ⟨z, ez, -⟩ := spec_imp_exists (Nunatak.vec_zeroize_spec
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) body)
  refine given (vec_copy _ _) (given (at_array tags w hw) (given (a := ()) (if_pos gl) (given (mut_array tags w hw)
    (given (mut_array _ g hg) (given (mut_array _ w hw) (given (put_array _ g _ hg) (given (mut_array sums w hw)
    (given (put_array _ g _ hg) (given ez ((spec_ok _).2 ?_))))))))))
  rw [set_same (tags.val[w.val]!) g hg, set_same tags w hw]
  dsimp only
  replace good := (if_neg nofun).mp good
  obtain ⟨e1, e2⟩ := hs.written w g hw hg (cell tags w.val other.val) s good.1 good.2
  refine ⟨?_, e2⟩
  simp only [Setting.takeHash, opened, held, Option.map_some]
  rw [e1, if_pos ⟨congrArg (·.val) c1, congrArg (·.val) c2, c3, eb.1 c4, em.1 c5⟩]
theorem take_tags_spec (me : Usize) (kd pair) (given : Slice keygen.wire.Given)
    (tags : RustSets) (sums : RustSums) (d : Disk) (f : Final) (hme : me.val = d.me) (h4 : me.val < 4)
    (hk : bytes kd.val = f.kd) (hp : toKeys pair = E.signingPair d f) (hx : ∀ x ∈ given.val, (toGiven x).Fits)
    (hg : GoodSets tags sums) : keygen.take_tags me kd pair given tags sums ⦃ t s =>
      toSets t s = E.takeTags d f (given.val.map toGiven) (toSets tags sums) ∧ GoodSets t s ⦄ := by
  have p4 := parties
  have key (i : Usize) (hi : i.val < 4) : (pair.val[i.val]!).map (bytes ·.val) = E.signingPair d f i.val := by
    rw [← hp, keys_at pair (x := pair.val[i.val]!) (by simp [hi])]
  have two (body : Span × RustSets × RustSums → Result (ControlFlow (Span × RustSets × RustSums) (RustSets × RustSums)))
      (F : ℕ → Sets → Sets) (t : RustSets) (s : RustSums) (h : GoodSets t s)
      (hs : ∀ (e : Usize) it it' t s, e.val < 2 → nextOf it = ok (some e, it') → GoodSets t s → body (it, t, s) ⦃ r =>
        ∃ y, r = cont (it', y) ∧ toSets y.1 y.2 = F e.val (toSets t s) ∧ GoodSets y.1 y.2 ⦄)
      (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (done y)) :
      loop body (⟨0#usize, 2#usize⟩, t, s) ⦃ y => toSets y.1 y.2 = F 1 (F 0 (toSets t s)) ∧ GoodSets y.1 y.2 ⦄ :=
    fold_loop body (fun y => toSets y.1 y.2) (fun a i => F i a) (fun _ y => GoodSets y.1 y.2) _ _ (t, s) (by simp) h
      (fun e it it' y _ he n k => hs e it it' y.1 y.2 he n k) fun it it' y n => by rw [hd it it' y n]; exact (spec_ok _).2 rfl
  have each (body : Span × RustSets × RustSums → Result (ControlFlow (Span × RustSets × RustSums) (RustSets × RustSums)))
      (F : Sets → Given → Sets) (t : RustSets) (s : RustSums) (h : GoodSets t s)
      (hs : ∀ (k : Usize) it it' t s (hk : k.val < given.val.length), nextOf it = ok (some k, it') → GoodSets t s →
        body (it, t, s) ⦃ r => ∃ y, r = cont (it', y) ∧ toSets y.1 y.2 = F (toSets t s) (toGiven given.val[k.val]) ∧
          GoodSets y.1 y.2 ⦄)
      (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (done y)) :
      loop body (⟨0#usize, given.len⟩, t, s) ⦃ y =>
        toSets y.1 y.2 = (given.val.map toGiven).foldl F (toSets t s) ∧ GoodSets y.1 y.2 ⦄ := by
    refine index_loop body (fun n y => toSets y.1 y.2 = ((given.val.take n).map toGiven).foldl F (toSets t s) ∧
      GoodSets y.1 y.2) _ _ _ _ (by simp) ⟨rfl, h⟩ ?_ ?_
    · rintro k it it' y hk n ⟨h1, h2⟩
      have hk : k.val < given.val.length := by simpa using hk
      refine spec_mono (hs k it it' y.1 y.2 hk n h2) ?_
      rintro _ ⟨z, rfl, e1, e2⟩
      exact ⟨z, rfl, by rw [e1, h1, take_next _ hk, List.map_append, List.foldl_append]; rfl, e2⟩
    · rintro it it' y n ⟨h1, h2⟩
      rw [hd it it' y n]
      exact (spec_ok _).2 ⟨y, rfl, by simpa using h1, h2⟩
  unfold keygen.take_tags keygen.take_tags_loop0
  refine spec_mono (fold_loop _ (fun y : RustSets × RustSums => toSets y.1 y.2) (fun s W => if W = d.me then s else
    (given.val.map toGiven).foldl (fun s x => E.takeHash d f W (givers d.me W).2 (givers d.me W).1
      (E.takeHash d f W (givers d.me W).1 (givers d.me W).2 s x) x) ((given.val.map toGiven).foldl
      (fun s x => E.takeSet d f W (givers d.me W).2 (E.takeSet d f W (givers d.me W).1 s x) x) s))
    (fun _ y => GoodSets y.1 y.2) _ _ (tags, sums) (by simp) hg ?_ ?_) fun y h => ⟨?_, h.2⟩
  · rintro w it it' ⟨t, s⟩ _ hw e h
    rw [p4] at hw
    simp only [keygen.take_tags_loop0.body, e, bind_tc_ok]
    refine Check.choose (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, (if_pos (by scalar_tac)).symm, h⟩
    have ne : w.val ≠ me.val := by scalar_tac
    obtain ⟨-, lt, l4, -⟩ := givers_facts h4 hw ne
    step with givers_spec me w h4 hw ne as ⟨g, g0, g1⟩
    rw [hme] at g0 g1 lt l4
    have gi (e : Usize) (he : e.val < 2) : (g.val[e.val]!).val < 4 := by
      rcases (by omega : e.val = 0 ∨ e.val = 1) with c | c <;> rw [c] <;> omega
    have sets : keygen.take_tags_loop0_loop0 ⟨0#usize, given.len⟩ me kd pair given t s w g ⦃ y =>
        toSets y.1 y.2 = (given.val.map toGiven).foldl
          (fun s x => E.takeSet d f w.val (givers d.me w.val).2 (E.takeSet d f w.val (givers d.me w.val).1 s x) x)
          (toSets t s) ∧ GoodSets y.1 y.2 ⦄ := by
      unfold keygen.take_tags_loop0_loop0
      refine each _ _ t s h (fun k it it' t s hk' n h => ?_) fun it it' y n => by simp [keygen.take_tags_loop0_loop0.body, n]
      simp only [keygen.take_tags_loop0_loop0.body, n, bind_tc_ok]
      unfold keygen.take_tags_loop0_loop0_loop0
      refine spec_bind (two _ (fun e a => E.takeSet d f w.val (g.val[e]!).val a (toGiven given.val[k.val])) t s h
        (fun e it it' t s he n h => ?_) fun it it' y n => by simp [keygen.take_tags_loop0_loop0_loop0.body, n])
        fun y hy => (spec_ok _).2 ⟨y, rfl, by rw [hy.1, g0, g1], hy.2⟩
      simp only [keygen.take_tags_loop0_loop0_loop0.body, n, bind_tc_ok]
      refine Check.given (at_array g e he) (Check.given (at_array g e he) (Check.given (at_array pair _ (gi e he))
        (Check.given (slice_at given k hk') (spec_bind (take_set_spec law me w _ kd _ _ t s d f hme h4 hw (gi e he) hk
          (key _ (gi e he)) (hx _ (List.getElem_mem hk')) h) fun y hy => (spec_ok _).2 ⟨y, rfl, hy⟩))))
    refine spec_bind sets fun y hy => ?_
    have hashes : keygen.take_tags_loop0_loop1 ⟨0#usize, given.len⟩ me kd pair given y.1 y.2 w g ⦃ z =>
        toSets z.1 z.2 = (given.val.map toGiven).foldl (fun s x => E.takeHash d f w.val (givers d.me w.val).2
          (givers d.me w.val).1 (E.takeHash d f w.val (givers d.me w.val).1 (givers d.me w.val).2 s x) x)
          (toSets y.1 y.2) ∧ GoodSets z.1 z.2 ⦄ := by
      unfold keygen.take_tags_loop0_loop1
      refine each _ _ y.1 y.2 hy.2 (fun k it it' t s hk' n h => ?_) fun it it' y n => by
        simp [keygen.take_tags_loop0_loop1.body, n]
      simp only [keygen.take_tags_loop0_loop1.body, n, bind_tc_ok]
      unfold keygen.take_tags_loop0_loop1_loop0
      refine spec_bind (two _ (fun e a => E.takeHash d f w.val (g.val[e]!).val (g.val[1 - e]!).val a
        (toGiven given.val[k.val])) t s h (fun e it it' t s he n h => ?_)
        fun it it' y n => by simp [keygen.take_tags_loop0_loop1_loop0.body, n])
        fun y hy => (spec_ok _).2 ⟨y, rfl, by rw [hy.1, g0, g1], hy.2⟩
      simp only [keygen.take_tags_loop0_loop1_loop0.body, n, bind_tc_ok]
      refine Check.given (at_array g e he) ?_
      step as ⟨e', ee⟩
      rw [← ee]
      refine Check.given (at_array g e' (by simp; omega)) (Check.given (at_array g e he) (Check.given (at_array pair _ (gi e he))
        (Check.given (slice_at given k hk') (spec_bind (take_hash_spec law me w _ _ _ kd _ _ t s d f rfl hme h4 hw (gi e he)
          (gi e' (by omega)) hk (key _ (gi e he)) (hx _ (List.getElem_mem hk')) h) fun y hy => (spec_ok _).2 ⟨y, rfl, hy⟩))))
    exact spec_bind hashes fun z hz => (spec_ok _).2 ⟨z, rfl, by rw [hz.1, hy.1, if_neg (hme ▸ ne)], hz.2⟩
  · intro it it' y e
    simp [keygen.take_tags_loop0.body, e]
  · rw [h.1, p4, Setting.takeTags, others, List.foldl_filter, List.range_eq_range']
    exact congrArg (List.foldl · _ _) (funext₂ fun s W => by simp)
end

end Refine.StatelessKeygen
