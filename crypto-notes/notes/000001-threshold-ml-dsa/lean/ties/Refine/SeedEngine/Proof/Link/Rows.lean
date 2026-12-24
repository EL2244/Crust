import Refine.SeedEngine.Proof.Link.Shared
import Refine.SeedEngine.Proof.Link.Expand
import Refine.SeedEngine.Proof.Link.Start
import Refine.SeedEngine.Proof.Tree.Follow
import SeedEngine.Proof.Tree
/-! # The rows of the link -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {s : store.Store} {x : Mem} {pt : ℕ → Vec} {u : ℕ → List K} {y : Linked} {χ : ℕ → Expo} {g : Bytes}

/-- v differs from the points of x at given wires over K alone. -/
def Same (P : Plan) (x : Mem) (v : ℕ → Vec) : Prop := ∀ a, ¬ ((node P a).ring = .K ∧ (node P a).op = .Given) → v a = x.points a
theorem Same.update {v a c z} (h : Same P x v) (ha : IsGiven P a c) : Same P x (Function.update v a z) := fun b hb => by
  rw [Function.update_of_ne (by rintro rfl; exact hb ⟨ha.1.2.1, ha.2⟩), h b hb]
theorem set_given {v a c} {l : alloc.vec.Vec k.K} {z : List K} (h : Stands P s {x with points := v}) (ha : IsGiven P a c)
    (e : elsK l.val = z) (hl : z.length = c) {p : alloc.vec.Vec store.Data} (hp : p.val = s.points.val.set a (.K l)) :
    Stands P {s with points := p} {x with points := Function.update v a (.k z)} :=
  h.set_point (v := .k z) (by rw [ha.1.2.1, ha.1.2.2]; exact ⟨rfl, by rw [← hl, ← e, elsK_length], e⟩) hp
theorem foldl_succ {α : Type} (f : α → Dealer → α) (a : α) {k : ℕ} (h : k < (dealers P).length) :
    ((dealers P).take (k + 1)).foldl f a = f (((dealers P).take k).foldl f a) (dealerAt P k) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.foldl_append, dealerAt, getElem!_pos (dealers P) k h]; rfl
theorem get_snoc {α : Type} [Inhabited α] {l : List α} {a : α} {n : ℕ} (h : l.length = n) (i : ℕ) :
    (l ++ [a])[i]! = if i = n then a else l[i]! := by
  subst h
  split_ifs with c
  · subst c; simp
  · rcases Nat.lt_or_gt_of_ne c with c | c
    · simp [List.getElem?_append_left c]
    · rw [getElem!_neg _ _ (by simp; omega), getElem!_neg _ _ (by omega)]

theorem Tal.congr {p v T T'} (h : Tal P u p v T) (e : ∀ i, T i = T' i) : Tal P u p v T' := (funext e : T = T') ▸ h
/-- The last state of the tree of dealer p. -/
def final (P : Plan) (g : Bytes) (χ : ℕ → Expo) (x : Mem) (p : ℕ) : Stage K := stage P g χ x (dealerAt P p) (parts (dealerAt P p).depth.val)
theorem final_length (p : ℕ) : (final P g χ x p).u.length = (dealerAt P p).depth.val :=
  (SeedEngine.Proof.TreeAt.after_last _ _ _ _ _).1

theorem claims_spec (h : Linking P s x) {w} (hw : Expanded P y g χ w) {v : alloc.vec.Vec Dealer} (hv : v.val = dealers P)
    (t : ∀ d ∈ dealers P, (replyAt P x d.list.val).There ∧ (∀ u ∈ d.sums.val, (replyAt P x u.gaps.val).There) ∧
      (x.points (listWire P d)).There)
    (a b c o) (ends : alloc.vec.Vec k.K) (he : ends.val = []) :
    link.State.rows_loop0 ⟨0#usize, alloc.vec.Vec.len v⟩ a b c o P.terms P.parties P.nodes P.steps P.publics P.lines P.regions P.ties P.numbers P.factors P.factors_ready P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals s w v (alloc.vec.Vec.new _) ends (alloc.vec.Vec.new _)
      ⦃ s' w' sums ends points => w' = w ∧ Stands P s' {x with points := (dealers P).foldl (firstLine P g χ x) x.points} ∧
        Same P x ((dealers P).foldl (firstLine P g χ x) x.points) ∧ sums.val.length = (dealers P).length ∧
        ends.val.length = (dealers P).length ∧ points.val.length = (dealers P).length ∧ ∀ p < (dealers P).length,
          (sums.val[p]!).val = [] ∧ elK ends.val[p]! = (final P g χ x p).c ∧ elsK (points.val[p]!).val = (final P g χ x p).u ⦄ := by
  have lv : (alloc.vec.Vec.len v).val = (dealers P).length := by simp [hv]
  have um := umax h.words
  have cp := cap_eq
  have lc := h.link.lengths.1
  unfold link.State.rows_loop0
  refine index_loop _ (fun n (z : store.Store × alloc.vec.Vec (alloc.vec.Vec link.Last) × alloc.vec.Vec k.K × alloc.vec.Vec (alloc.vec.Vec k.K)) =>
    Stands P z.1 {x with points := ((dealers P).take n).foldl (firstLine P g χ x) x.points} ∧
    Same P x (((dealers P).take n).foldl (firstLine P g χ x) x.points) ∧ z.2.1.val.length = n ∧ z.2.2.1.val.length = n ∧
    z.2.2.2.val.length = n ∧ ∀ p < n, (z.2.1.val[p]!).val = [] ∧ elK z.2.2.1.val[p]! = (final P g χ x p).c ∧
      elsK (z.2.2.2.val[p]!).val = (final P g χ x p).u) _ _ _ _ (by simp)
    ⟨h.stands, fun _ _ => rfl, rfl, by simp [he], rfl, by simp⟩ ?_ ?_
  · rintro p it it' ⟨s', sums, ends, points⟩ hp e ⟨f1, f2, l1, l2, l3, f3⟩
    dsimp only at f1 l1 l2 l3 f3
    rw [lv] at hp
    have D := dealerOk h.link hp
    obtain ⟨t1, t2, t3⟩ := t _ (dealerAt_mem hp)
    obtain ⟨-, w1, w2⟩ := list_wires h.framed D
    have h' : Linking P s' _ := ⟨h.words, h.framed, h.link, f1⟩
    have same := f2 (listWire P (dealerAt P p.val)) fun c => by rw [w2] at c; exact absurd c.2 (by simp)
    simp only [link.State.rows_loop0.body, e, bind_tc_ok]
    step with dealer_at hv p hp as ⟨d, hd⟩
    subst hd
    step with reply_is h'.showing _ D.list t1 as ⟨d1, hd1⟩
    step as ⟨listed, hlisted⟩
    step with wires_spec h.framed D as ⟨_, wi, _, hwi⟩
    step with point_is f1 wi (hwi ▸ w1.1) as ⟨d2, hd2⟩
    rw [hwi, w1.2.1, w1.2.2] at hd2
    rw [same] at hd2
    step as ⟨own, hown⟩
    step with root_spec h'.showing D hw t2 as ⟨rt, hrt⟩
    step with coins_spec _ w.g (dealerAt P p.val).owner (pair (elsK listed.val)) as ⟨co, hco⟩
    step with follows_holds rt (dealerAt P p.val).depth listed own co _ _ (by rw [hlisted, hd1.ksOf.2 t1]) (by rw [hown, hd2.ksOf.2 t3]) hco
      as ⟨cl, _, c1, c2, c3, c4, c5, _⟩
    rw [hlisted, hd1.ksOf.1, hown, hd2.ksOf.1, hrt, hw.digest] at c3 c4 c5
    rw [hown, hd2.ksOf.1] at c1 c2
    obtain ⟨g1, g2, g3, -⟩ := D.rows
    have ls : s'.points.val.length = P.nodes.val.length := f1.points.1
    have b1 := g1.1.1
    have b2 := g2.1.1
    have b3 := g3.1.1
    step as ⟨_, back, _, hback⟩
    subst hback
    step as ⟨_, back1, _, hback1⟩
    subst hback1
    step as ⟨_, back2, _, hback2⟩
    subst hback2
    step as ⟨sums1, hsums⟩
    step as ⟨ends1, hends⟩
    step as ⟨points1, hpoints⟩
    refine ⟨_, rfl, ?_, ?_, by simp [hsums, l1], by simp [hends, l2], by simp [hpoints, l3], fun j hj => ?_⟩
    · rw [foldl_succ _ _ hp]
      exact set_given (set_given (set_given f1 g1 c1 (by simp) (alloc.vec.Vec.set_val_eq ..)) g2 c2 (by simp) (alloc.vec.Vec.set_val_eq ..))
        g3 c3 (by simp) (alloc.vec.Vec.set_val_eq ..)
    · rw [foldl_succ _ _ hp]
      exact ((f2.update g1).update g2).update g3
    · dsimp only
      rw [hsums, hends, hpoints, get_snoc l1, get_snoc l2, get_snoc l3]
      split_ifs with c
      · subst c; exact ⟨rfl, c4, c5⟩
      · exact f3 j (by omega)
  · rintro it it' ⟨s', sums, ends, points⟩ e f
    simp only [link.State.rows_loop0.body, e, bind_tc_ok]
    rw [lv, List.take_length] at f
    exact (spec_ok _).2 ⟨_, rfl, rfl, f⟩

/-- The vectors in Z have been added. Dealers before p are closed. -/
structure Added (P : Plan) (y : Linked) (χ : ℕ → Expo) (pt : ℕ → Vec) (u : ℕ → List K) (p : ℕ) (Z : ℕ → Prop)
    (sums : List (alloc.vec.Vec link.Last)) (done : List Bool) : Prop where
  closed : ∀ a b, Z a → Alike P a b → Z b
  done : done.length = P.numbers.val.length ∧ ∀ n < P.numbers.val.length,
    (done[n]! = true ↔ Z n ∧ ∃ j < (dealers P).length, ∃ l < lenAt P j, numOf P (j, l) = n)
  before : ∀ j < p, ∀ l < lenAt P j, Z (numOf P (j, l))
  length : sums.length = (dealers P).length
  sums : ∀ j, p ≤ j → j < (dealers P).length → ((sums[j]!).val = [] ∧ ∀ l < lenAt P j, ¬ Z (numOf P (j, l))) ∨
    Tal P u j (sums[j]!).val fun i => ∑ l ∈ range (lenAt P j) with Z (numOf P (j, l)), block P y χ pt (u j) (dealerAt P j) l i

theorem shared_loop (h : Setting P s x pt u) {a b c o w} (hk : Known P ⟨a, b, c, o⟩ y) (hw : Expanded P y g χ w)
    (points : alloc.vec.Vec (alloc.vec.Vec k.K)) (hl : points.val.length = (dealers P).length)
    (hu : ∀ p < (dealers P).length, elsK (points.val[p]!).val = u p) {p : ℕ} (hp : p < (dealers P).length) {Z}
    (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (done : alloc.vec.Vec Bool) (h0 : Added P y χ pt u p Z sums.val done.val) :
    link.State.rows_loop1_loop0 ⟨0#usize, alloc.vec.Vec.len (dealerAt P p).numbers⟩ a b c o P.terms P.parties P.nodes P.steps P.publics P.lines P.regions P.ties P.numbers P.factors P.factors_ready P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals s w sums points done
      (dealerAt P p).numbers ⦃ sums done => ∃ Z, Added P y χ pt u p Z sums.val done.val ∧ ∀ l < lenAt P p, Z (numOf P (p, l)) ⦄ := by
  have D := dealerOk h.linking.link hp
  unfold link.State.rows_loop1_loop0
  refine index_loop _ (fun n (z : alloc.vec.Vec (alloc.vec.Vec link.Last) × alloc.vec.Vec Bool) =>
    ∃ Z, Added P y χ pt u p Z z.1.val z.2.val ∧ ∀ l < n, Z (numOf P (p, l))) _ _ _ _ (by simp) ⟨Z, h0, by simp⟩ ?_ ?_
  · rintro l it it' ⟨sums, done⟩ hl' e ⟨Z, f, fz⟩
    dsimp only at f
    have hl' : l.val < lenAt P p := by simpa using hl'
    have hn := numAt_lt D hl'
    simp only [link.State.rows_loop1_loop0.body, e, bind_tc_ok]
    step with numAt_at (d := dealerAt P p) l hl' as ⟨n, hn'⟩
    step with cell_spec done n (by rw [f.done.1]; omega) as ⟨b1, hb1⟩
    have dn := f.done.2 _ hn
    rw [← hn', ← hb1] at dn
    have more (Z' : ℕ → Prop) (h1 : ∀ a, Z a → Z' a) (h2 : Z' n.val) : ∀ j < l.val + 1, Z' (numOf P (p, j)) := fun j hj => by
      by_cases c : j = l.val
      · rw [c, numOf, ← hn']; exact h2
      · exact h1 _ (fz j (by omega))
    split
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, Z, f, more Z (fun _ h => h) (dn.1 c).1⟩
    · rename_i c
      have nz : ¬ Z n.val := fun z => c (dn.2 ⟨z, p, hp, l.val, hl', hn'.symm⟩)
      have fresh (a : ℕ) (ha : Alike P n.val a) : ¬ Z a := fun z => nz (f.closed _ _ z ha.symm)
      step with numAt_at (d := dealerAt P p) l hl' as ⟨n', hn''⟩
      obtain rfl : n' = n := UScalar.eq_of_val_eq (by omega)
      simp only [alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok, uncurry_apply_pair]
      step with add_shared_spec (T := fun j i => ∑ l ∈ range (lenAt P j) with Z (numOf P (j, l)), block P y χ pt (u j) (dealerAt P j) l i)
        h hk hw n' (by omega) points.deref (by simpa using hl) (by simpa using hu) sums.slice done.slice f.length f.done.1 (fun a ha => by
          obtain ⟨m1, m2, m3⟩ := mem_usersTo.1 ha
          refine (f.sums a.1 (not_lt.1 fun c => fresh _ m3 (f.before _ c _ m2)) m1).imp_left fun c => ⟨c.1, ?_⟩
          funext i
          beta_reduce
          rw [filter_false_of_mem fun l hl => c.2 l (mem_range.1 hl)]; rfl) as ⟨sums', done', r1, r2, r3⟩
      refine ⟨_, rfl, fun a => Z a ∨ Alike P n'.val a, ⟨fun a b z al => z.imp (f.closed _ _ · al) (·.trans al), ⟨r2, fun m hm => ?_⟩,
        fun j hj l hl => .inl (f.before j hj l hl), r1.1, fun j h1 h2 => ?_⟩, more (fun a => Z a ∨ Alike P n'.val a) (fun _ => Or.inl) (Or.inr (.refl _))⟩
      · rw [vec_mk_val, r3 m hm, show done.slice.val = done.val from rfl, f.done.2 m hm]
        constructor
        · rintro (⟨z, d⟩ | ⟨a, ha, rfl⟩)
          · exact ⟨.inl z, d⟩
          · obtain ⟨m1, m2, m3⟩ := mem_usersTo.1 ha
            exact ⟨.inr m3, a.1, m1, a.2, m2, rfl⟩
        · rintro ⟨z | z, j, hj, l, hl, rfl⟩
          · exact .inl ⟨z, j, hj, l, hl, rfl⟩
          · exact .inr ⟨(j, l), mem_usersTo.2 ⟨hj, hl, z⟩, rfl⟩
      · change ((sums'.val[j]!).val = [] ∧ _) ∨ Tal P u j (sums'.val[j]!).val _
        by_cases c : Uses P n'.val j
        · refine .inr (((r1.2 j h2).1 c).congr fun i => ?_)
          simp only [sum_filter, ← sum_add_distrib]
          refine sum_congr rfl fun l _ => ?_
          by_cases al : Alike P n'.val (numOf P (j, l))
          · simp [al, fresh _ al]
          · simp [al]
        · have no (l : ℕ) (hl : l < lenAt P j) : ¬ Alike P n'.val (numOf P (j, l)) := fun al => c ⟨(j, l), mem_usersTo.2 ⟨h2, hl, al⟩, rfl⟩
          rw [(r1.2 j h2).2 c, show sums.slice.val = sums.val from rfl]
          refine (f.sums j h1 h2).imp (fun c => ⟨c.1, fun l hl z => z.elim (c.2 l hl) (no l hl)⟩) fun c => c.congr fun i => ?_
          simp only [sum_filter]
          exact sum_congr rfl fun l hl => by simp [no l (mem_range.1 hl)]
  · rintro it it' ⟨sums, done⟩ e ⟨Z, f, fz⟩
    simp only [link.State.rows_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, Z, f, fun l hl => fz l (by simpa using hl)⟩

/-- The words of an added wire. -/
theorem added_words (h : Setting P s x pt u) (m p j n : Usize) (hm : m.val = deg P) (hp : p.val < (dealers P).length)
    (v places : alloc.vec.Vec Usize) (planes : Slice U64) (factors : alloc.vec.Vec (Array k.K 64#usize)) {wire c place : ℕ} {η T}
    (hw : Planar P pt wire c planes.val) (h0 : (node P wire).slot.val = 0) (hf : Rows factors.val c fun i => gen ^ (η i).val + 1)
    (hn : n.val = (c + 63) / 64) (hj : v.val.length + j.val < places.val.length) (ha : (places.val[v.val.length + j.val]!).val = place)
    (hb : place + n.val ≤ leafWords P (dealerAt P p.val)) (sums : alloc.vec.Vec (alloc.vec.Vec link.Last))
    (hl : p.val < sums.val.length) (ht : Tal P u p.val (sums.val[p.val]!).val T) :
    link.State.rows_loop1_loop1_loop0 ⟨0#usize, n⟩ m sums p v places j planes factors ⦃ r => r.val.length = sums.val.length ∧
      (∀ i ≠ p.val, r.val[i]! = sums.val[i]!) ∧
      Tal P u p.val (r.val[p.val]!).val fun i => T i + ∑ w ∈ range n.val, term P pt (u p.val) wire (place + w) w η i ⦄ := by
  have W := h.linking.words
  have um := umax W
  have pl := h.place hp
  have pw := h.words hp
  have sl := h.linking.framed.slots_bounds
  have lp := places.property
  unfold link.State.rows_loop1_loop1_loop0
  refine index_loop _ (fun l (r : alloc.vec.Vec (alloc.vec.Vec link.Last)) => r.val.length = sums.val.length ∧
    (∀ i ≠ p.val, r.val[i]! = sums.val[i]!) ∧
    Tal P u p.val (r.val[p.val]!).val fun i => T i + ∑ w ∈ range l, term P pt (u p.val) wire (place + w) w η i) _ _ _ _ (by simp)
    ⟨rfl, fun _ _ => rfl, by simpa using ht⟩ ?_ ?_
  · rintro w it it' r hi e ⟨f1, f2, tal⟩
    simp only [link.State.rows_loop1_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨v3, back, hv3, hback⟩
    rw [getElem!_pos r.val _ (by omega), ← hv3] at tal
    have kl : 0 < v3.val.length := List.length_pos_of_ne_nil tal.ne
    obtain ⟨t1, S, t2, t3⟩ := tal.set kl
    step as ⟨L, back1, hL, hback1⟩
    step as ⟨i2, h2⟩
    have h2 : i2.val = v.val.length + j.val := by simpa using h2
    step with cell_spec places i2 (by omega) as ⟨i3, h3⟩
    rw [h2] at h3
    rw [← h3] at ha
    step as ⟨i4, h4⟩
    step with cell_spec factors w (by rw [hf.1]; omega) as ⟨a, ha'⟩
    step with add_root W (hL ▸ t2) h.linking.framed.degree t1 m 0#usize i4 a planes w hm (by simp; omega) pl.1 (by omega) hw.length (by omega)
      as ⟨L', hL'⟩
    subst hback hback1
    refine ⟨_, rfl, by simp [f1], fun i c => ?_, ?_⟩ <;> rw [alloc.vec.Vec.set_val_eq, Groups.get_set (by omega)]
    · rw [if_neg c, f2 i c]
    · have := t3 L' _ hL'
      simp only [pow_zero, pow_one] at this
      rw [if_pos rfl, alloc.vec.Vec.set_val_eq]
      refine this.congr fun i => ?_
      have z := rootTerm_zero (u := u p.val) (place := i4.val) (w := w.val) (F := fun i => elK a.val[i]!) (η := η) hw (by omega)
        (fun b hb c' => by
          have := hf.2 _ c'
          rw [show (64 * w.val + b) / 64 = w.val by omega, show (64 * w.val + b) % 64 = b by omega] at this
          rw [ha']; exact this) i
      rw [h0] at z
      rw [sum_range_succ, ← add_assoc, ← ha, ← h4, ← z]
  · rintro it it' r e f
    simp only [link.State.rows_loop1_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, f⟩

theorem added_loop (h : Setting P s x pt u) {w} (hw : Expanded P y g χ w) (e : small.Small) (he : IsSmall e (deg P)) (p : Usize)
    (hp : p.val < (dealers P).length) {d : Dealer} (hd : d = dealerAt P p.val) (more : alloc.vec.Vec (Wire × Usize × Usize))
    (lm : more.val.length = 2 * d.sums.val.length) (hm : ∀ j < 2 * d.sums.val.length, (more.val[j]!).1.val = moreWire d j ∧
      (more.val[j]!).2.1 = (sumsAt d (j / 2)).modulus ∧ (more.val[j]!).2.2.val = j % 2)
    (places : alloc.vec.Vec Usize) (h1 : places.val.length = d.numbers.val.length + 2 * d.sums.val.length + 1)
    (h2 : ∀ j ≤ 2 * d.sums.val.length, (places.val[d.numbers.val.length + j]!).val = moreAt P d j)
    (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (hl : p.val < sums.val.length) {T} (ht : Tal P u p.val (sums.val[p.val]!).val T) :
    link.State.rows_loop1_loop1 ⟨0#usize, alloc.vec.Vec.len more⟩ s w e sums p d.numbers more places ⦃ w' e' r => w' = w ∧ e' = e ∧
      r.val.length = sums.val.length ∧ (∀ i ≠ p.val, r.val[i]! = sums.val[i]!) ∧
      Tal P u p.val (r.val[p.val]!).val fun i => T i + extra P χ pt (u p.val) d (2 * d.sums.val.length) i ⦄ := by
  have D := hd ▸ dealerOk h.linking.link hp
  have lm' : (alloc.vec.Vec.len more).val = 2 * d.sums.val.length := by simp [lm]
  have db := h.linking.framed.deg_bounds
  unfold link.State.rows_loop1_loop1
  refine index_loop _ (fun l (r : alloc.vec.Vec (alloc.vec.Vec link.Last)) => r.val.length = sums.val.length ∧
    (∀ i ≠ p.val, r.val[i]! = sums.val[i]!) ∧ Tal P u p.val (r.val[p.val]!).val fun i => T i + extra P χ pt (u p.val) d l i) _ _ _ _ (by simp)
    ⟨rfl, fun _ _ => rfl, by simpa [extra] using ht⟩ ?_ ?_
  · rintro j it it' r hj e' ⟨g1, g2, tal⟩
    rw [lm'] at hj
    simp only [link.State.rows_loop1_loop1.body, e', bind_tc_ok]
    obtain ⟨m1, m2, m3⟩ := hm _ hj
    obtain ⟨wire, md, side, em⟩ : ∃ a b c, more.val[j.val]! = (a, b, c) := ⟨_, _, _, rfl⟩
    rw [em] at m1 m2 m3
    dsimp only at m1 m2 m3
    obtain ⟨lt, rows, hr, hf⟩ := fixed_rows h.linking.link D hw hj
    rw [← m2] at lt hr
    have ec : more.index_usize j = ok (wire, md, side) := by
      obtain ⟨z, e, rfl⟩ := spec_imp_exists (cell_spec more j (by omega))
      rw [← em, ← e]
    obtain ⟨hi, h0⟩ := more_is D hj
    simp only [alloc.vec.Vec.index_slice_index, ec, bind_tc_ok, uncurry_apply_pair]
    step with h.planes wire (m1 ▸ hi) (h.there _ (hd ▸ dealerAt_mem hp) _ (m1 ▸ more_mem hj)) as ⟨d1, hd1⟩
    step as ⟨planes, hplanes⟩
    rw [← hplanes, m1] at hd1
    step with cell_spec w.fixed md lt as ⟨fx, hfx⟩
    step with Residue.at_spec fx side (by show _ < 2; omega) as ⟨factors, hfac⟩
    rw [hfx, m3, hr] at hfac
    subst hfac
    have em := he.2.1
    step as ⟨n, hn⟩
    have hn : n.val = (moreCount d j.val + 63) / 64 := by
      rw [hn, em, Slice.len_val, show planes.length = _ from hd1.length, Nat.mul_div_cancel_left _ (by omega)]
    have le := moreAt_mono (P := P) (d := d) (show j.val + 1 ≤ _ from hj)
    rw [moreAt_succ, ← leafWords_eq h.linking.link D] at le
    step with added_words h e.m p j n em hp d.numbers places planes factors hd1 h0 hf hn (by omega) (h2 _ hj.le) (by rw [← hd]; omega) r
      (by omega) tal as ⟨r', k1, k2, k3⟩
    refine ⟨_, rfl, k1.trans g1, fun i c => (k2 i c).trans (g2 i c), ?_⟩
    simpa only [extra, sum_range_succ, ← add_assoc, hn] using k3
  · rintro it it' r e' f
    simp only [link.State.rows_loop1_loop1.body, e', bind_tc_ok]
    rw [lm'] at f
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, f⟩

theorem totals_loop {p : Usize} {T} (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (hl : p.val < sums.val.length)
    (ht : Tal P u p.val (sums.val[p.val]!).val T) (parts : alloc.vec.Vec k.K) (f : ℕ → K) (h1 : 1 ≤ P.terms.slots.val)
    (h0 : elsK parts.val = [f 0]) (hf : ∀ j, 1 ≤ j → f j = T j) :
    link.State.rows_loop1_loop2 ⟨1#usize, P.terms.slots⟩ sums p parts ⦃ r => elsK r.val = (List.range P.terms.slots.val).map f ⦄ := by
  obtain ⟨most, -, -, ht⟩ := ht
  unfold link.State.rows_loop1_loop2
  refine index_loop _ (fun l (r : alloc.vec.Vec k.K) => 1 ≤ l ∧ elsK r.val = (List.range l).map f) _ _ _ _ (by simpa using h1)
    ⟨by simp, by simpa using h0⟩ ?_ ?_
  · rintro j it it' r hj e ⟨f1, f2⟩
    simp only [link.State.rows_loop1_loop2.body, e, bind_tc_ok]
    step with cell_spec sums p hl as ⟨v, hv⟩
    step with total_spec v.deref (by rw [deref_val, hv]; exact ht) j hj as ⟨t, ht'⟩
    have : r.val.length = j.val := by simpa using congrArg List.length f2
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hr', List.range_succ, List.map_append, ← f2, List.map_singleton, hf _ f1, ← ht']
    simp [elsK]
  · rintro it it' r e f
    simp only [link.State.rows_loop1_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, f.2⟩

/-- The last row of dealer d enters v. -/
def lastLine (P : Plan) (y : Linked) (g : Bytes) (χ : ℕ → Expo) (x : Mem) (v : ℕ → Vec) (d : Dealer) : ℕ → Vec :=
  Function.update v d.last.val (.k ((List.range P.terms.slots.val).map (lastPart P y g χ x d)))
theorem lasts_loop (h : Linking P s x) {s' v₀} (h1 : Stands P s' {x with points := v₀}) (h2 : Same P x v₀) {a b c o w}
    (hk : Known P ⟨a, b, c, o⟩ y) (hw : Expanded P y g χ w) (t : ∀ d ∈ dealers P, ∀ a ∈ leafWires P d, (x.points a).There)
    {v : alloc.vec.Vec Dealer} (hv : v.val = dealers P) (e : small.Small) (he : IsSmall e (deg P))
    (sums : alloc.vec.Vec (alloc.vec.Vec link.Last)) (ends : alloc.vec.Vec k.K) (points : alloc.vec.Vec (alloc.vec.Vec k.K))
    (done : alloc.vec.Vec Bool) (l1 : sums.val.length = (dealers P).length) (l2 : ends.val.length = (dealers P).length)
    (l3 : points.val.length = (dealers P).length) (f : ∀ p < (dealers P).length, (sums.val[p]!).val = [] ∧
      elK ends.val[p]! = (final P g χ x p).c ∧ elsK (points.val[p]!).val = (final P g χ x p).u)
    (hd : done.val = List.replicate P.numbers.val.length false) :
    link.State.rows_loop1 ⟨0#usize, alloc.vec.Vec.len v⟩ a b c o P.terms P.parties P.nodes P.steps P.publics P.lines P.regions P.ties P.numbers P.factors P.factors_ready P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals s' w v e sums ends points done
      ⦃ r => Stands P r {x with points := (dealers P).foldl (lastLine P y g χ x) v₀} ⦄ := by
  have lv : (alloc.vec.Vec.len v).val = (dealers P).length := by simp [hv]
  have W := h.words
  have sl := h.framed.slots_bounds
  unfold link.State.rows_loop1
  refine index_loop _ (fun n (z : store.Store × link.Powers × small.Small × alloc.vec.Vec (alloc.vec.Vec link.Last) × alloc.vec.Vec Bool) =>
    z.2.1 = w ∧ z.2.2.1 = e ∧ Stands P z.1 {x with points := ((dealers P).take n).foldl (lastLine P y g χ x) v₀} ∧
    Same P x (((dealers P).take n).foldl (lastLine P y g χ x) v₀) ∧
    ∃ Z, Added P y χ x.points (fun p => (final P g χ x p).u) n Z z.2.2.2.1.val z.2.2.2.2.val) _ _ _ _ (by simp)
    ⟨rfl, rfl, h1, h2, fun _ => False, ⟨fun _ _ z _ => z, ⟨by simp [hd], fun n hn => by simp [hd, hn]⟩, by simp, l1,
      fun j _ hj => .inl ⟨(f j hj).1, by simp⟩⟩⟩ ?_ ?_
  · rintro p it it' ⟨s1, w', e', sums, done⟩ hp e1 ⟨rfl, rfl, f1, f2, Z, f3⟩
    dsimp only at f1 f3 hw he
    rw [lv] at hp
    have D := dealerOk h.link hp
    have st : Setting P s1 _ x.points fun p => (final P g χ x p).u :=
      ⟨⟨W, h.framed, h.link, f1⟩, fun a ha => f2 a fun c => by rw [ha] at c; exact absurd c.1 (by simp), t, fun p _ => final_length p⟩
    simp only [link.State.rows_loop1.body, e1, bind_tc_ok]
    step with dealer_at hv p hp as ⟨d, hd⟩
    subst hd
    step with dealer_at hv p hp as ⟨d, hd⟩
    subst hd
    step with added_spec _ (sums_length D) as ⟨more, lmore, hmore⟩
    step with dealer_at hv p hp as ⟨d, hd⟩
    subst hd
    step with starts_spec W h.link D as ⟨places, p1, p2, p3⟩
    step with shared_loop st hk hw points l3 (fun p hp => (f p hp).2.2) hp sums done f3 as ⟨sums1, done1, Z1, a1, a2⟩
    have tal := (a1.sums _ le_rfl hp).resolve_left fun c =>
      c.2 0 (List.length_pos_of_ne_nil D.numbers.1) (a2 0 (List.length_pos_of_ne_nil D.numbers.1))
    have ls := a1.length
    step with added_loop st hw _ he p hp rfl more lmore hmore places p1 p3 sums1 (by omega) tal as ⟨w2, e2, sums2, k1, k2, k3, k4, k5⟩
    have tot : ∀ i, lastPart P y g χ x (dealerAt P p.val) i = (if i = 0 then (final P g χ x p.val).c + 1 else 0) +
        (∑ l ∈ range (lenAt P p.val) with Z1 (numOf P (p.val, l)), block P y χ x.points (final P g χ x p.val).u (dealerAt P p.val) l i +
          extra P χ x.points (final P g χ x p.val).u (dealerAt P p.val) (2 * (dealerAt P p.val).sums.val.length) i) := fun i => by
      rw [filter_true_of_mem fun l hl => a2 l (mem_range.1 hl), ← last_sum h.link D]
      rfl
    step with cell_spec ends p (by omega) as ⟨c0, hc0⟩
    step as ⟨c1, hc1⟩
    step with cell_spec sums2 p (by omega) as ⟨v13, hv13⟩
    obtain ⟨most, m1, m2, m3⟩ := id k5
    step with total_spec v13.deref (by rw [deref_val, hv13]; exact m3) 0#usize (by simp; omega) as ⟨c2, hc2⟩
    step as ⟨c3, hc3⟩
    have : (alloc.vec.Vec.with_capacity k.K P.terms.slots).val.length < Usize.max := by simp [umax W]
    step as ⟨parts1, hparts1⟩
    step with totals_loop sums2 (by omega) k5 parts1 (lastPart P y g χ x (dealerAt P p.val)) sl.1
      (by rw [hparts1, tot, if_pos rfl, ← (f _ hp).2.1, ← hc0]; simp [elsK, hc3, hc1, hc2])
      (fun j hj => by rw [tot, if_neg (by omega), zero_add]) as ⟨parts2, hparts2⟩
    have g4 := D.rows.2.2.2
    have b4 := g4.1.1
    have lp : s1.points.val.length = P.nodes.val.length := f1.points.1
    step as ⟨_, back, _, hback⟩
    step as ⟨_, back1, _, hback1⟩
    subst hback hback1
    refine ⟨_, rfl, k1, k2, ?_, ?_, Z1, a1.closed, a1.done, fun j hj l hl => ?_, by simp [k3, ls], fun j hj hj' => ?_⟩
    · rw [foldl_succ _ _ hp]
      exact set_given f1 g4 hparts2 (by simp) (alloc.vec.Vec.set_val_eq ..)
    · rw [foldl_succ _ _ hp]
      exact f2.update g4
    · by_cases c : j = p.val
      · subst c; exact a2 l hl
      · exact a1.before j (by omega) l hl
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq, Groups.get_set (by omega), if_neg (by omega), k4 j (by omega)]
      exact a1.sums j (by omega) hj'
  · rintro it it' ⟨s1, w', e', sums, done⟩ e1 ⟨-, -, f1, -⟩
    simp only [link.State.rows_loop1.body, e1, bind_tc_ok]
    rw [lv, List.take_length] at f1
    exact (spec_ok _).2 ⟨_, rfl, f1⟩

theorem rows : LinkRows := by
  rintro P s x ⟨a, b, c, o⟩ y h ⟨h1, h2, h3, h4⟩ ⟨n1, n2, n3⟩
  obtain ⟨⟨g, χ⟩, hc⟩ := Option.isSome_iff_exists.1 n1
  rw [hc] at h4
  cases o with
  | none => exact h4.elim
  | some w =>
    have hw : Expanded P y g χ w := h4
    unfold link.State.rows
    simp only [core.option.Option.take, uncurry_apply_pair]
    step with link_spec h.link as ⟨l, hl, _⟩
    step with small_spec P.terms h.framed.terms as ⟨e, he⟩
    step with claims_spec h hw hl (fun d hd => ⟨(n3 d hd).1, (n3 d hd).2.1, (n3 d hd).2.2 _ (by simp)⟩) a b c none _ (with_capacity_val _)
      as ⟨s1, w1, sums, ends, points, k1, k2, k3, k4, k5, k6, k7⟩
    subst k1
    step with fromElem_spec core.clone.CloneBool false rfl as ⟨done, hdone⟩
    step with lasts_loop (o := none) h k2 k3 ⟨h1, h2, h3, n2⟩ hw (fun d hd a ha => (n3 d hd).2.2 a (by simp [ha])) hl e he sums ends points done
      k4 k5 k6 k7 (by simpa using hdone) as ⟨s2, hs2⟩
    have wipe : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket k.K.Insts.ZeroizeDefaultIsZeroes) ends ⦃ _ => True ⦄ := by
      unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      refine spec_bind (wipe_each _ (fun _ => ?_) _) fun _ _ => (spec_ok _).2 trivial
      exact spec_mono defaultK_spec fun _ _ => trivial
    step with wipe
    refine ⟨⟨h1, h2, h3, trivial⟩, ?_⟩
    rw [linkRows, hc]
    exact hs2

end Refine.SeedEngine.Batch.Proof.Link
