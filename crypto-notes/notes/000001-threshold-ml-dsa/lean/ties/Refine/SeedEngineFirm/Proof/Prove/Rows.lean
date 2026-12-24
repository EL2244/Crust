import Refine.SeedEngineFirm.Proof.Prove.Grow
/-! # Sums, inputs and weights of rows in one ring -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
open Refine.SeedEngineFirm.Proof
section Lists
variable {good : T → Prop} {el : T → R}
/-- The first k words are new, and the others old. -/
def Upto (good : T → Prop) (el : T → R) (n : ℕ) (new old : ℕ → R) (k : ℕ) (l : List T) : Prop :=
  l.length = n ∧ (∀ a ∈ l, good a) ∧ ∀ j < n, (l.map el).getD j 0 = if j < k then new j else old j
theorem Upto.start {l y} (h : Are good el l y) (new : ℕ → R) : Upto good el y.length new (y.getD · 0) 0 l :=
  ⟨h.length, h.1, fun j _ => by simp [h.2]⟩
theorem Upto.set {n new old k l l' c} (h : Upto good el n new old k l) (hk : k < n) (hc : Is good el c (new k)) (e : l' = l.set k c) :
    Upto good el n new old (k + 1) l' := by
  subst e
  have a := (are_self (el := el) h.2.1).set hc k
  refine ⟨by simp [h.1], a.1, fun j hj => ?_⟩
  rw [a.2, getD_set]
  split
  · next c => rw [← c.1, if_pos (by omega)]
  · next c =>
    have : k ≠ j := fun e => c ⟨e, by simp [h.1, hk]⟩
    rw [h.2.2 j hj]; simp only [show j < k + 1 ↔ j < k by omega]
theorem Upto.old {n new old k l a} (h : Upto good el n new old k l) (hk : k < n) (ha : Is good el a ((l.map el).getD k 0)) :
    Is good el a (old k) := by rwa [h.2.2 k hk, if_neg (by omega)] at ha
theorem Upto.done {n new old l} (h : Upto good el n new old n l) : Are good el l ((List.range n).map new) :=
  ⟨h.2.1, ext_getD (by simp [h.1]) fun j hj => by
    have hj : j < n := by simpa [h.1] using hj
    rw [h.2.2 j hj, getD_range_map]; simp [hj]⟩
theorem zip_eq (f : R → R → R) {a b : List R} (h : a.length ≤ b.length) :
    List.zipWith f a b = (List.range a.length).map fun j => f (a.getD j 0) (b.getD j 0) :=
  List.ext_getElem (by simp [h]) fun j h1 h2 => by
    have : j < a.length := by simpa using h2
    simp [List.getD_eq_getElem?_getD, this, show j < b.length by omega]
theorem modify_eq (l : List R) {i : ℕ} (f : R → R) (h : i < l.length) : l.modify i f = l.set i (f (l.getD i 0)) :=
  List.ext_getElem (by simp) fun j h1 h2 => by
    rw [List.getElem_modify, List.getElem_set]
    split
    · next e => subst e; rw [List.getD_eq_getElem _ _ h]
    · rfl
/-- Turn i appends the element g i. -/
theorem grow_loop (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T))) (g : ℕ → R)
    (a b : Usize) (s : alloc.vec.Vec T) {y} (hab : a.val ≤ b.val) (h0 : Are good el s.val y)
    (hs : ∀ (i : Usize) it it' x, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → x.val.length = s.val.length + (i.val - a.val) →
      body (it, x) ⦃ r => ∃ x' v, r = cont (it', x') ∧ x'.val = x.val ++ [v] ∧ Is good el v (g i.val) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => Are good el r.val (y ++ (List.range' a.val (b.val - a.val)).map g) ⦄ := by
  refine spec_mono (push_loop (·.val) body (fun j v => Is good el v (g j)) (fun _ _ => True) a b s hab trivial ?_ hd) ?_
  · intro i it it' x h1 h2 e hl _
    exact spec_mono (hs i it it' x h1 h2 e hl) fun r ⟨x', v, h1, h2, h3⟩ => ⟨x', v, h1, h2, h3, trivial⟩
  · rintro r ⟨-, l, h1, h2⟩
    rw [h1]
    refine h0.append ⟨fun v hv => ?_, map_of_rel (h2.imp fun _ _ h => h.2)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact (List.forall₂_iff_get.1 h2).2 i hi (by rw [← h2.length_eq]; exact hi) |>.1
end Lists
theorem joined_spec {α : Type} (W : Words64) (I : core.marker.Copy α) (hI : ∀ a, I.cloneInst.clone a = ok a) (a b c : Slice α)
    (h : a.val.length + b.val.length + c.val.length < 2 ^ 60) : check.prove.joined I a b c ⦃ r => r.val = a.val ++ b.val ++ c.val ⦄ := by
  have := umax W
  unfold check.prove.joined
  refine spec_bind (add_ok W _ _ (by simp; omega)) fun i ei => spec_bind (add_ok W _ _ (by simp at ei ⊢; omega)) fun _ _ => ?_
  refine spec_bind (extend_spec' _ hI _ a (by simp)) fun u eu => spec_bind (extend_spec' _ hI _ b (by simp [eu]; omega)) fun v ev => ?_
  exact spec_mono (extend_spec' _ hI _ c (by simp [eu, ev]; omega)) fun w ew => by simp [ew, ev, eu]

variable (W : Words64) (L : Levels C B) {r : check.prove.Rows T} {y : Rows R}
include L
theorem given_of {d e} (hd : Given C d e) : B.WholeInst.of d ⦃ s => Are C.good C.el s.val e ⦄ := by
  rcases hd with ⟨v, rfl, hv⟩ | ⟨rfl, rfl⟩
  · exact spec_mono (L.read.1 v) fun s e => e ▸ hv
  · exact spec_mono L.read.2 fun s e => e ▸ are_nil
theorem draw_new {st t i l j} (n : Usize) (hn : n.val < 2 ^ 40) (g : Gives st t i) (e : C.draw t n.val i = some (l, j)) :
    B.WholeInst.draw_many st n (alloc.vec.Vec.new T) ⦃ st' r => Are C.good C.el r.val l ∧ r.val.length = n.val ∧ Gives st' t j ⦄ := by
  refine spec_mono (L.whole.draw st t i n _ l j hn (by simp) g e) ?_
  rintro ⟨st', r⟩ ⟨⟨v, ev, hv⟩, g'⟩
  have : r.val = v := by simpa using ev
  exact ⟨this ▸ hv, by rw [this, hv.length]; exact (L.whole.draws t n.val 0 i l j e).1, g'⟩
include W
theorem grows_on : GrowsOn C B.WholeInst.zeroizeDefaultIsZeroesInst := grows_of W L.wipes
theorem add_spec (h : IsRows C r y) (ok : y.Ok) {r' y'} (h' : IsRows C r' y') (ok' : y'.Ok) (e : y.lin.length = y'.lin.length)
    (e' : y.left.length = y'.left.length) : check.prove.add B r r' ⦃ u => IsRows C u (y.add y') ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  obtain ⟨m1, m2, m3, m4, m5⟩ := h'.lengths
  have o := ok.2.1; have o' := ok'.2.1
  unfold check.prove.add check.prove.add_loop0 check.prove.add_loop1
  refine spec_bind (index_loop _ (fun k v => Upto C.good C.el y.lin.length (fun j => y.lin.getD j 0 + y'.lin.getD j 0) (y.lin.getD · 0) k v.val)
    (fun p => p.2 = r' ∧ Are C.good C.el p.1.val (.zipWith (· + ·) y.lin y'.lin)) _ _ _ (by simp) (.start h.1 _) ?_ ?_) ?_
  · intro i it it' v hi e g
    have hi : i.val < y.lin.length := by simpa [l1] using hi
    simp only [check.prove.add_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_at (are_self (el := C.el) g.2.1) i (g.1 ▸ hi)) fun t ht => spec_bind (vec_at h'.1 i (by omega)) fun t1 ht1 => ?_
    refine spec_bind (L.whole.plus' (g.old hi ht) ht1) fun t2 ht2 => write_ok v i (g.1 ▸ hi) fun _ back hb => ?_
    exact (spec_ok _).2 ⟨_, rfl, g.set hi ht2 (hb _)⟩
  · intro it it' v k g
    simp only [check.prove.add_loop0.body, k, bind_tc_ok]
    rw [vec_len_val, l1] at g
    exact (spec_ok _).2 ⟨_, rfl, rfl, zip_eq _ e.le ▸ g.done⟩
  rintro ⟨v, _⟩ ⟨rfl, hv⟩
  refine spec_bind (index_loop _ (fun k v =>
      Upto C.good C.el y.left.length (fun j => y.left.getD j 0 + y'.left.getD j 0) (y.left.getD · 0) k v.1.val ∧
      Upto C.good C.el y.right.length (fun j => y.right.getD j 0 + y'.right.getD j 0) (y.right.getD · 0) k v.2.val)
    (fun p => Are C.good C.el p.1.val (.zipWith (· + ·) y.left y'.left) ∧ Are C.good C.el p.2.val (.zipWith (· + ·) y.right y'.right))
    _ _ _ (by simp) ⟨.start h.2.1 _, .start h.2.2.1 _⟩ ?_ ?_) ?_
  · rintro i it it' ⟨u, v⟩ hi e ⟨g, g'⟩
    have hi : i.val < y.left.length := by simpa [l2] using hi
    have hi' : i.val < y.right.length := o ▸ hi
    simp only [check.prove.add_loop1.body, e, bind_tc_ok]
    refine spec_bind (vec_at (are_self (el := C.el) g.2.1) i (g.1 ▸ hi)) fun t ht => spec_bind (vec_at h'.2.1 i (by omega)) fun t1 ht1 => ?_
    refine spec_bind (L.whole.plus' (g.old hi ht) ht1) fun t2 ht2 => write_ok u i (g.1 ▸ hi) fun _ back hb => ?_
    refine spec_bind (vec_at (are_self (el := C.el) g'.2.1) i (g'.1 ▸ hi')) fun t3 ht3 => spec_bind (vec_at h'.2.2.1 i (by omega)) fun t4 ht4 => ?_
    refine spec_bind (L.whole.plus' (g'.old hi' ht3) ht4) fun t5 ht5 => write_ok v i (g'.1 ▸ hi') fun _ back' hb' => ?_
    exact (spec_ok _).2 ⟨_, rfl, g.set hi ht2 (hb _), g'.set hi' ht5 (hb' _)⟩
  · rintro it it' ⟨u, v⟩ k ⟨g, g'⟩
    simp only [check.prove.add_loop1.body, k, bind_tc_ok]
    rw [vec_len_val, l2] at g g'
    rw [o] at g'
    exact (spec_ok _).2 ⟨_, rfl, zip_eq _ e'.le ▸ g.done, zip_eq _ (show y.right.length ≤ y'.right.length by omega) ▸ g'.done⟩
  rintro ⟨u, u'⟩ ⟨hu, hu'⟩
  exact (spec_ok _).2 ⟨hv, hu, hu', h.2.2.2⟩
theorem enter_spec (h : IsRows C r y) (ok : y.Ok) {d e} (hd : Given C d e) (hl : y.inputs.length ≤ e.length) :
    check.prove.enter B r d ⦃ u => IsRows C u (y.enter e) ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  have o := ok.2.1
  unfold check.prove.enter check.prove.enter_loop
  let f : Rows R → (ℕ × ℕ) × ℕ → Rows R := fun r a =>
    { r with lin := r.lin.modify a.1.1 (· - e.getD a.2 0), right := r.right.set a.1.2 (e.getD a.2 0) }
  refine spec_bind (index_loop _ (fun k v => IsRows C { r with lin := v.1, right := v.2 } ((y.inputs.zipIdx.take k).foldl f y) ∧
    v.1.val.length = y.lin.length ∧ v.2.val.length = y.right.length)
    (fun v => IsRows C { r with lin := v.1, right := v.2 } (y.enter e)) _ _ _ (by simp) ⟨h, l1, l3⟩ ?_ ?_) fun v hv => (spec_ok _).2 hv
  · rintro i it it' ⟨u, v⟩ hi k ⟨g, g1, g2⟩
    have hi : i.val < y.inputs.length := by simpa [l5] using hi
    simp only [check.prove.enter_loop.body, k, bind_tc_ok]
    refine spec_bind (h.input i hi) ?_
    rintro ⟨a, b⟩ ea
    have m := ok.2.2.2.2 _ (List.getElem_mem hi)
    rw [← ea] at m
    dsimp only at m g1 g2 ⊢
    refine spec_bind (vec_at g.1 a (by dsimp only; omega)) fun t ht => spec_bind (given_of L hd) fun s hs => ?_
    refine spec_bind (slice_is hs i (by rw [hs.length]; omega)) fun t1 ht1 => spec_bind (L.whole.minus' ht ht1) fun t2 ht2 => ?_
    refine write_ok u a (by omega) fun _ back hb => spec_bind (given_of L hd) fun s1 hs1 => ?_
    refine spec_bind (slice_is hs1 i (by rw [hs1.length]; omega)) fun t3 ht3 => write_ok v b (by omega) fun _ back' hb' => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simp [hb, g1], by simp [hb', g2]⟩
    rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by simpa using hi), List.getElem_zipIdx, ← ea]
    refine ⟨?_, g.2.1, ?_, g.2.2.2⟩
    · simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, f, hb, Nat.zero_add]
      rw [modify_eq _ _ (by rw [← Are.length g.1]; dsimp only; omega)]
      exact Are.set g.1 ht2 _
    · simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, f, hb', Nat.zero_add]
      exact Are.set g.2.2.1 ht3 _
  · rintro it it' ⟨u, v⟩ k ⟨g, -⟩
    simp only [check.prove.enter_loop.body, k, bind_tc_ok]
    rw [List.take_of_length_le (by simp [l5])] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem constants_spec (h : IsRows C r y) (ok : y.Ok) :
    check.prove.constants B r ⦃ d => ∃ v, d = C.data v ∧ v.val = r.lin.val ++ r.left.val ++ r.right.val ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  obtain ⟨r1, r2, r3⟩ := ok.room
  unfold check.prove.constants
  refine spec_bind (joined_spec W _ L.whole.clone _ _ _ (by simp; omega)) fun v ev => ?_
  rw [L.wrap]; exact (spec_ok _).2 ⟨v, rfl, by simpa using ev⟩
theorem size_spec (h : IsRows C r y) : check.prove.size B r ⦃ a => nats a.val = [y.lin.length, y.left.length, y.inputs.length] ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  simp [check.prove.size, nats, l1, l2, l5]
theorem pile_of (h : IsRows C r y) (ok : y.Ok) (cl : y.Closed) (room : Usize) (hr : room.val < 2 ^ 40) {st t i c j} (g : Gives st t i)
    (e : Book.drawn C.toChecks y t i = some (c, j)) (without : U64) :
    check.prove.Pile.of B r room st without ⦃ p st' => IsPile C p c ∧ c.xw.length = y.left.length ∧ Gives st' t j ⦄ := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := h.lengths
  have o1 := ok.1; have o2 := ok.2.1; have o3 := ok.2.2.1; have := umax W
  unfold cap at o3
  obtain ⟨⟨w, j'⟩, ew, k⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  unfold check.prove.Pile.of
  refine spec_bind (add_ok W _ _ (by simp; omega)) fun _ _ => spec_bind (add_ok W _ _ (by simp; omega)) fun _ _ => ?_
  refine spec_bind (draw_new L _ (by simp; omega) g (by simpa [l1] using ew)) ?_
  rintro ⟨st', v⟩ ⟨hv, lv, g'⟩
  rw [vec_len_val] at lv
  simp only [rule.off, bind_tc_ok, Bool.false_eq_true, if_false, hz]
  step as ⟨_⟩
  unfold check.prove.Pile.of_loop0
  refine spec_bind (index_loop _ (fun k x => x.2.val = y.start k ∧ x.1.val.length = y.start k ∧ Are C.good C.el x.1.val ((List.range k).flatMap
      fun i => (List.range' (y.start i) (y.start (i + 1) - y.start i)).map fun k => w.getD i 0 * y.left.getD k 0))
    (fun x => x.val.length = y.left.length ∧ Are C.good C.el x.val (y.weigh w).xw) _ _ _ (by simp)
    ⟨by simp [Rows.start], by simp [Rows.start], by simpa using are_nil⟩ ?_ ?_) fun x ⟨lx, hx⟩ => ?_
  · rintro n it it' ⟨x, a⟩ hn k ⟨g1, g2, g3⟩
    have hn : n.val < y.lin.length := by simpa [l1] using hn
    obtain ⟨s1, s2⟩ := ok.start hn
    dsimp only at g1 g2 g3
    simp only [check.prove.Pile.of_loop0.body, k, bind_tc_ok]
    refine spec_bind (size_at h.2.2.2.1 n (by omega)) fun b eb => ?_
    change b.val = y.start (n.val + 1) at eb
    unfold check.prove.Pile.of_loop0_loop0
    refine spec_bind (grow_loop _ (fun k => w.getD n.val 0 * y.left.getD k 0) a b x (by omega) g3 ?_ ?_) fun x1 hx1 => ?_
    · intro m it it' u h1 h2 k lu
      simp only [check.prove.Pile.of_loop0_loop0.body, k, bind_tc_ok]
      refine spec_bind (vec_at hv n (by omega)) fun t1 ht1 => spec_bind (vec_at h.2.1 m (by omega)) fun t2 ht2 => ?_
      refine spec_bind (L.whole.times' ht1 ht2) fun t3 ht3 => spec_bind (alloc.vec.Vec.push_spec u t3 (by omega)) fun o eo => ?_
      exact (spec_ok _).2 ⟨_, _, rfl, eo, ht3⟩
    · intro it it' u k
      simp [check.prove.Pile.of_loop0_loop0.body, k]
    refine spec_bind (size_at h.2.2.2.1 n (by omega)) fun b' eb' => (spec_ok _).2 ⟨_, rfl, eb', ?_, ?_⟩
    · have := g3.length
      rw [hx1.length, List.length_append, ← this]; simp; omega
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← g1, ← eb]; exact hx1
  · rintro it it' ⟨x, a⟩ k ⟨-, g2, g3⟩
    simp only [check.prove.Pile.of_loop0.body, k, bind_tc_ok]
    rw [vec_len_val, l1] at g2 g3
    exact (spec_ok _).2 ⟨_, rfl, g2.trans cl, g3⟩
  refine spec_bind (extend_spec' _ L.whole.clone _ _ (by simp)) fun y1 ey => ?_
  refine spec_bind (L.whole.dot' (a := v.deref) (b := r.lin.deref) (by simpa using hv) (by rw [deref_val]; exact h.1) (by simpa using lv)) fun t1 ht1 => ?_
  refine spec_bind (L.whole.minus' zero ht1) fun t2 ht2 => (spec_ok _).2 ?_
  have lw := hx.length
  refine ⟨⟨rfl, rfl, hx, ?_, by rwa [zero_sub] at ht2, by rw [← lw, lx]; exact o2, by omega⟩, by omega, g'⟩
  dsimp only; rw [ey, with_capacity_val, deref_val]; exact h.2.2.1

end Refine.SeedEngineFirm.Prove
