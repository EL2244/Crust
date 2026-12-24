import Refine.Yedoma.Statement.Adders
import Refine.Yedoma.Proof.Basics
/-! # The code of sums and products follows the steps -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop} (T : Tracks I G R) {c : C} {s t : σ}

theorem big : 2 ^ 24 ≤ Usize.max := lanes_le
omit T in
theorem clone_member {k : core.clone.Clone W} (h : ∀ w, k.clone w = ok w) (x : Member W) :
    (gates.Bit.Insts.CoreCloneClone k).clone x = ok x := by
  cases x <;> simp [gates.Bit.Insts.CoreCloneClone.clone, h]
include T
theorem to_vec_member (l : Slice (Member W)) :
    alloc.slice.Slice.to_vec (gates.Bit.Insts.CoreCloneClone I.coremarkerCopyInst.cloneInst) l ⦃ v => v.val = l.val ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec _ l fun x _ => clone_member T.copy x) fun v h => by rw [h]; rfl

theorem wire_follows (h : R c s) (a : Member W) (n : Usize) {w} (run : G.wire n.val a s = some (w, t)) :
    gates.wire I c a n ⦃ w' c' => w' = w ∧ R c' t ⦄ := by
  cases a with
  | Is x => cases run; simp [gates.wire, h]
  | Zero => exact T.zeros c s n h _ _ run
  | One =>
    obtain ⟨z, t', e, run⟩ := run_bind.1 run
    unfold gates.wire
    step with T.zeros c s n h _ _ e as ⟨z', c', eq0, h'⟩
    subst eq0
    exact T.not c' t' _ h' _ _ run

theorem wires_follows (h : R c s) (l : Slice (Member W)) (n : Usize) {x ws} (hl : l.val = x) (run : G.wires x n.val s = some (ws, t)) :
    gates.wires I c l n ⦃ v c' => v.val = ws ∧ R c' t ⦄ := by
  subst hl
  unfold gates.wires gates.wires_loop
  refine map_follows _ _ l.val (fun x y t => x.2.val = y ∧ R x.1 t) _ _ _ (by simp) run ⟨rfl, h⟩ ?_ ?_
  · rintro i it it' ⟨c, out⟩ y t z u hi e hy ⟨rfl, h⟩ run
    simp only [gates.wires_loop.body, e, bind_tc_ok]
    step as ⟨b, eq0⟩
    subst eq0
    step with wire_follows T h _ n run as ⟨w, c', eq0, h'⟩
    subst eq0
    step as ⟨o, ho⟩
    exact ⟨_, rfl, ho, h'⟩
  · rintro it it' ⟨c, out⟩ e h
    simpa [gates.wires_loop.body, e] using h

/-- The loop of xor, one member at a time. -/
def joins (G : Gates σ W S) (o : Option W) : Member W → Does σ (Option W)
  | .Is w => o.elim (pure (some w)) fun x => some <$> G.xor x w
  | _ => pure o
omit T in
theorem joins_some (l : List (Member W)) (w : W) : l.foldlM (joins G) (some w) = some <$> (Gates.live l).foldlM G.xor w := by
  induction l generalizing w with
  | nil => simp [Gates.live]
  | cons a l ih => cases a <;> simp [Gates.live, joins, List.foldlM_cons] <;> simp [ih, Gates.live]
omit T in
theorem joins_none (l : List (Member W)) : l.foldlM (joins G) none = match Gates.live l with
    | [] => pure none
    | w :: rest => some <$> rest.foldlM G.xor w := by
  induction l with
  | nil => simp [Gates.live]
  | cons a l ih => cases a <;> simp [Gates.live, joins, List.foldlM_cons] <;> simp [ih, joins_some, Gates.live]

theorem joins_follows (h : R c s) (o : Option W) (a : Member W) {z} (run : joins G o a s = some (z, t)) :
    gates.joins I c o a ⦃ z' c' => z' = z ∧ R c' t ⦄ := by
  unfold gates.joins
  cases a with
  | Is w =>
    cases o with
    | none => cases run; simp [h]
    | some x =>
      obtain ⟨b, u', e', e''⟩ := run_map.1 run
      cases e''
      step with T.xor c s x w h _ _ e' as ⟨b', c', hb, h'⟩
      exact ⟨by rw [hb], h'⟩
  | Zero => cases run; simp [h]
  | One => cases run; simp [h]
omit T in
theorem ones_append (l m : List (Member W)) : Gates.ones (l ++ m) = Gates.ones l + Gates.ones m := List.countP_append

theorem xor_follows (h : R c s) (l : Slice (Member W)) {x a} (hl : l.val = x) (run : G.sum x s = some (a, t)) :
    gates.xor I c l ⦃ a' c' => a' = a ∧ R c' t ⦄ := by
  subst hl
  have loop {o t} (run : l.val.foldlM (joins G) none s = some (o, t)) :
      gates.xor_loop I ⟨0#usize, l.len⟩ c l none false ⦃ c' o' f => R c' t ∧ o' = o ∧ f = decide (Gates.ones l.val % 2 = 1) ⦄ := by
    unfold gates.xor_loop
    refine list_follows _ _ l.val (fun k x y t => R x.1 t ∧ x.2.1 = y ∧ x.2.2 = decide (Gates.ones (l.val.take k) % 2 = 1)) _ _ _ _
      (by simp) run ⟨h, rfl, by simp [Gates.ones]⟩ ?_ ?_
    · rintro i it it' ⟨c, o, f⟩ y t z u - - e ⟨h, ho, hf⟩ hi run
      dsimp only at h ho hf
      subst ho
      have hi : i.val < l.val.length := by simpa using hi
      simp only [gates.xor_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      have run : joins G o a t = some (z, u) := by simpa [ha] using run
      step with joins_follows T h o a run as ⟨z', c', hz, h'⟩
      rw [List.take_succ_eq_append_getElem hi, ← ha, ones_append]
      generalize Gates.ones (l.val.take i.val) = k at hf
      subst hf
      cases a <;> simp only [bind_tc_ok, spec_ok] <;> refine ⟨_, rfl, h', hz, ?_⟩ <;>
        rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp [Gates.ones, e, Nat.add_mod]
    · rintro it it' ⟨c, o, f⟩ e h
      simp only [gates.xor_loop.body, e, bind_tc_ok]
      exact spec_of_eq rfl ⟨_, rfl, by simpa using h⟩
  unfold gates.xor
  rw [joins_none] at loop
  unfold Gates.sum at run
  generalize Gates.live l.val = q at loop run
  rcases q with _ | ⟨w, rest⟩
  · cases run
    step with loop rfl as ⟨c', o, f, h', eq0, eq1⟩
    subst eq0 eq1
    by_cases p : Gates.ones l.val % 2 = 1 <;> simp [p, constant, h']
  · obtain ⟨x, u, e', run⟩ := run_bind.1 run
    step with loop (o := some x) (t := u) (by simp [e']) as ⟨c', o, f, h', eq0, eq1⟩
    subst eq0 eq1
    by_cases p : Gates.ones l.val % 2 = 1
    · simp only [p, if_true, decide_true] at run ⊢
      obtain ⟨y, v, e'', run⟩ := run_map.1 run
      cases run
      step with T.not c' u x h' _ _ e'' as ⟨y', c'', eq0, h''⟩
      subst eq0
      exact ⟨rfl, h''⟩
    · simp only [p, if_false] at run
      cases run
      simp [p, h']

theorem no_follows (h : R c s) (a : Member W) {b} (run : G.no a s = some (b, t)) : gates.no I c a ⦃ b' c' => b' = b ∧ R c' t ⦄ := by
  unfold gates.no
  step as ⟨l, hl⟩
  exact xor_follows T h l (by simp [hl]) run

/-- The linear parts and the products among some pairs. -/
def plainOf (p : List (Member W × Member W)) : List (Member W) :=
  p.filterMap fun | (.One, b) => some b | (.Is x, .One) => some (.Is x) | _ => none
def productsOf (p : List (Member W × Member W)) : List (W × W) := p.filterMap fun | (.Is x, .Is y) => some (x, y) | _ => none
omit T in
theorem term_spec (k : core.marker.Copy W) (a b : Member W) (x : alloc.vec.Vec _) (y : alloc.vec.Vec _) (hx : x.val.length < Usize.max)
    (hy : y.val.length < Usize.max) :
    gates.term k a b x y ⦃ x' y' => x'.val = x.val ++ plainOf [(a, b)] ∧ y'.val = y.val ++ productsOf [(a, b)] ⦄ := by
  unfold gates.term
  cases a <;> cases b <;> dsimp only <;> (try step as ⟨o, ho⟩) <;> simp [plainOf, productsOf, *]

theorem terms_spec (p : Slice (Member W × Member W)) (l : Slice (Member W)) (hp : p.val.length < 2 ^ 23) (hl : l.val.length < 2 ^ 23) :
    gates.terms I.coremarkerCopyInst p l ⦃ a b => a.val = l.val ++ plainOf p.val ∧ b.val = productsOf p.val ⦄ := by
  unfold gates.terms gates.terms_loop
  step with to_vec_member T as ⟨v, hv⟩
  have := big
  refine index_loop _ (fun k x => x.1.val = l.val ++ plainOf (p.val.take k) ∧ x.2.val = productsOf (p.val.take k)) _ _ _ _ (by simp)
    (by simp [hv, plainOf, productsOf]) ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨hx, hy⟩
    have hi : i.val < p.val.length := by simpa using hi
    have l1 : (plainOf (p.val.take i.val)).length ≤ i.val := (List.length_filterMap_le ..).trans (by simp)
    have l2 : (productsOf (p.val.take i.val)).length ≤ i.val := (List.length_filterMap_le ..).trans (by simp)
    have l3 : x.val.length < Usize.max := by simp only at hx; rw [hx, List.length_append]; omega
    have l4 : y.val.length < Usize.max := by simp only at hy; rw [hy]; omega
    simp only [gates.terms_loop.body, e, bind_tc_ok]
    step as ⟨a, b, hab⟩
    step as ⟨a', b', hab'⟩
    cases hab.trans hab'.symm
    rw [List.take_succ_eq_append_getElem hi, ← hab]
    step with term_spec _ a b x y l3 l4 as ⟨x', y', hx', hy'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hx', hx]; simp [plainOf, List.filterMap_append]
    · rw [hy', hy]; simp [productsOf, List.filterMap_append]
  · rintro it it' ⟨x, y⟩ e h
    simpa [gates.terms_loop.body, e] using h

theorem place_follows (h : R c s) (p : Slice (Member W × Member W)) (l : Slice (Member W)) {x y a} (ex : p.val = x) (ey : l.val = y)
    (hp : x.length < 2 ^ 23) (hl : y.length < 2 ^ 23) (run : G.place x y s = some (a, t)) :
    gates.place I c p l ⦃ a' c' => a' = a ∧ R c' t ⦄ := by
  subst ex ey
  unfold gates.place
  step with terms_spec T p l hp hl as ⟨plain, products, h1, h2⟩
  obtain ⟨b, u, e, run⟩ := run_bind.1 run
  step with xor_follows T h plain.deref ((deref_val _).trans h1) e as ⟨b', c', eq0, h'⟩
  subst eq0
  step as ⟨z, hz⟩
  change (if productsOf p.val = [] then _ else _ : Does σ _) u = _ at run
  rw [← h2] at run
  by_cases q : products.val = []
  · have : z = true := by simp [hz, q]
    simp only [q, if_true] at run
    cases run
    simp [this, h']
  · have : z = false := by simp [hz, q]
    simp only [q, if_false] at run
    simp only [this, Bool.false_eq_true, if_false]
    change (match b' with | .Is w => _ | .Zero => _ | .One => _ : Does σ _) u = _ at run
    cases b' with
    | Is w =>
      obtain ⟨y, v, e', run⟩ := run_map.1 run
      cases run
      step with T.keep c' u products _ h' _ _ (by rw [h2]; exact e') as ⟨y', c'', eq0, h''⟩
      subst eq0
      exact ⟨rfl, h''⟩
    | Zero =>
      obtain ⟨y, v, e', run⟩ := run_map.1 run
      cases run
      step with T.keep c' u products _ h' _ _ (by rw [h2]; exact e') as ⟨y', c'', eq0, h''⟩
      subst eq0
      exact ⟨rfl, h''⟩
    | One =>
      obtain ⟨y, v, e', run⟩ := run_map.1 run
      cases run
      obtain ⟨k, v', e', e''⟩ := run_bind.1 e'
      step with T.keep c' u products _ h' _ _ (by rw [h2]; exact e') as ⟨y', c'', eq0, h''⟩
      subst eq0
      step with T.not c'' v' _ h'' _ _ e'' as ⟨y'', c3, eq0, h3⟩
      subst eq0
      exact ⟨rfl, h3⟩

theorem mul_follows (h : R c s) (a b : Member W) {x} (run : G.mul a b s = some (x, t)) :
    gates.mul I c a b ⦃ x' c' => x' = x ∧ R c' t ⦄ := by
  unfold gates.mul
  step as ⟨l, hl⟩
  step as ⟨m, hm⟩
  exact place_follows T h l m (by simp [hl]) (by simp [hm]; rfl) (by simp) (by simp) run

end Refine.Yedoma.Proof
