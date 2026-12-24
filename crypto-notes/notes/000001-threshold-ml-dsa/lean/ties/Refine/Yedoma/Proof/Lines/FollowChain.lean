import Refine.Yedoma.Proof.Lines.FollowPure
import Refine.Yedoma.Proof.Adders
/-! # The chain of a code follows its steps -/
namespace Refine.Yedoma.Proof.Follow
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop} (T : Tracks I G R) {c : C} {s t : σ}

def none' (α : Type) : Slice α := .from [] (by simp)
theorem add_length {columns : List (List (Member W))} {width top y} (run : G.add columns width top s = some (y, t)) :
    y.1.length = width := by
  simp only [Gates.add, run_bind, run_pure] at run
  obtain ⟨⟨out, up, n⟩, u, run, e⟩ := run
  cases e
  refine (List.length_range (n := width)) ▸ foldlM_keeps (fun i a _ => a.1.length = i) run rfl ?_
  rintro i h ⟨o, p, k⟩ s b t hp e
  simp only [run_bind, run_pure] at e
  obtain ⟨⟨d, q⟩, u, -, e⟩ := e
  cases e; simpa using hp

include T
section Adders
variable (h : R c s)
include h
theorem wires_f (l : Slice (Member W)) (n : Usize) {x k y} (hl : l.val = x) (hn : n.val = k) (len : x.length < 2 ^ 16)
    (run : G.wires x k s = some (y, t)) : gates.wires I c l n ⦃ r c' => r.val = y ∧ R c' t ⦄ := by
  subst hl hn; exact (addersFollow _ _ _ _ I G R T c s h l (none' _) .Zero .Zero n len (by simp [none'])).1 _ _ run
theorem sum_f (l : Slice (Member W)) {x y} (hl : l.val = x) (len : x.length < 2 ^ 16)
    (run : G.sum x s = some (y, t)) : gates.xor I c l ⦃ r c' => r = y ∧ R c' t ⦄ := by
  subst hl; exact (addersFollow _ _ _ _ I G R T c s h l (none' _) .Zero .Zero 0#usize len (by simp [none'])).2.1 _ _ run
theorem no_f {a y} (run : G.no a s = some (y, t)) : gates.no I c a ⦃ r c' => r = y ∧ R c' t ⦄ :=
  (addersFollow _ _ _ _ I G R T c s h (none' _) (none' _) a .Zero 0#usize (by simp [none']) (by simp [none'])).2.2.1 _ _ run
theorem place_f (p : Slice (Member W × Member W)) (l : Slice (Member W)) {q x y} (hp : p.val = q) (hl : l.val = x) (len : x.length < 2 ^ 16)
    (len' : q.length < 2 ^ 16) (run : G.place q x s = some (y, t)) : gates.place I c p l ⦃ r c' => r = y ∧ R c' t ⦄ := by
  subst hl hp; exact (addersFollow _ _ _ _ I G R T c s h l p .Zero .Zero 0#usize len len').2.2.2.1 _ _ run
theorem mul_f {a b y} (run : G.mul a b s = some (y, t)) : gates.mul I c a b ⦃ r c' => r = y ∧ R c' t ⦄ :=
  (addersFollow _ _ _ _ I G R T c s h (none' _) (none' _) a b 0#usize (by simp [none']) (by simp [none'])).2.2.2.2.1 _ _ run
theorem equal_f (l : Slice (Member W)) {x y} (hl : l.val = x) (len : x.length < 2 ^ 16)
    (run : G.equal x s = some (y, t)) : gates.equal I c l ⦃ r c' => r = y ∧ R c' t ⦄ := by
  subst hl; exact (addersFollow _ _ _ _ I G R T c s h l (none' _) .Zero .Zero 0#usize len (by simp [none'])).2.2.2.2.2.2.1 _ _ run
theorem add_f (l : Slice (alloc.vec.Vec (Member W))) (n : Usize) {top x k y} (hl : columnsOf l.val = x) (hn : n.val = k) (hk : k ≤ 64)
    (len : ∀ a ∈ x, a.length < 2 ^ 16) (run : G.add x k top s = some (y, t)) :
    gates.add I c l n top ⦃ r c' => (r.1.val = y.1 ∧ r.2.val = y.2) ∧ R c' t ⦄ := by
  subst hl hn
  exact (addersFollow _ _ _ _ I G R T c s h (none' _) (none' _) .Zero .Zero n (by simp [none']) (by simp [none'])).2.2.2.2.2.2.2.2 l top hk
    (fun a m => len _ (List.mem_map_of_mem m)) _ _ run
theorem count_f {w n} (run : G.lanesOf w s = some (n, t)) : t = s ∧ I.count c w ⦃ k => k.val = n ∧ n < lanes ⦄ := by
  simp only [Gates.lanesOf, Option.map_eq_some_iff, Prod.mk.injEq] at run
  obtain ⟨m, e, rfl, rfl⟩ := run
  exact ⟨rfl, T.count c _ w h _ e⟩
theorem wire_f {a y} (n : Usize) {k} (hn : n.val = k) (run : G.wire k a s = some (y, t)) : gates.wire I c a n ⦃ r c' => r = y ∧ R c' t ⦄ := by
  subst hn
  cases a <;> simp only [gates.wire, Gates.wire, run_bind, run_pure] at run ⊢
  · exact T.zeros c s n h _ _ run
  · obtain ⟨z, u, e, run⟩ := run
    step with T.zeros c s n h _ _ e as ⟨z', c1, hx, h1⟩
    subst hx
    exact T.not _ _ _ h1 _ _ run
  · cases run; exact (spec_ok _).2 ⟨rfl, h⟩
end Adders
theorem to_vec_f (x : Slice W) : alloc.slice.Slice.to_vec I.coremarkerCopyInst.cloneInst x ⦃ r => r.val = x.val ⦄ := by
  step as ⟨r, hr⟩
  · intro a _; exact T.copy a
  · rw [hr]; rfl
theorem to_vec_m (x : Slice (Member W)) :
    alloc.slice.Slice.to_vec (gates.Bit.Insts.CoreCloneClone I.coremarkerCopyInst.cloneInst) x ⦃ r => r.val = x.val ⦄ := by
  step as ⟨r, hr⟩
  · intro a _; cases a <;> simp [gates.Bit.Insts.CoreCloneClone.clone, T.copy]
  · rw [hr]; rfl

theorem moved_f (h : R c s) (a : Member W) (size e : Usize) (h0 : 0 < size.val) {y} (run : G.moved size.val e.val a s = some (y, t)) :
    lines.moved I c a size e ⦃ r c' => r = y ∧ R c' t ⦄ := by
  cases a <;> simp only [lines.moved, Gates.moved, run_pure] at run ⊢
  · cases run; exact (spec_ok _).2 ⟨rfl, h⟩
  · cases run; exact (spec_ok _).2 ⟨rfl, h⟩
  · simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok]
    rw [run_ite] at run
    split at run
    · rw [if_pos (by simpa)]; cases run; exact (spec_ok _).2 ⟨rfl, h⟩
    · rw [if_neg (by simpa)]
      simp only [run_bind, run_map] at run
      obtain ⟨n, u, e1, z, u', e2, e3⟩ := run
      obtain ⟨rfl, hc⟩ := count_f T h e1
      cases e3
      step with hc as ⟨n1, hn1, hl⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have le : i1.val * i2.val ≤ n := by
        rw [hi1, hi2, hn1]
        exact (Nat.mul_le_mul_left _ (Nat.mod_lt _ h0).le).trans (Nat.div_mul_le_self _ _)
      have := lanes_le
      step as ⟨m, hm⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨l, hl⟩
      step with T.concat c _ l h _ _ (by rw [← e2, hl]; simp [runs, hi3, hi4, hm, hi1, hi2, hn1]) as ⟨z', c1, hx, h1⟩
      subst hx
      exact ⟨rfl, h1⟩

theorem turned_f (h : R c s) (x : lines.Word W) (size e : Usize) (minus : Bool) (h0 : 0 < size.val) (len : x.digits.val.length ≤ 40) {k y}
    (hk : e.val = k) (run : G.turned (wordOf x) size.val k minus s = some (y, t)) :
    lines.turned I c x size e minus ⦃ r c' => wordOf r = y ∧ r.digits.val.length ≤ 40 ∧ R c' t ⦄ := by
  subst hk
  simp only [Gates.turned, run_bind, run_pure] at run
  obtain ⟨d, u, run, e'⟩ := run
  cases e'
  have dl : d.length = x.digits.val.length := mapM_length run
  unfold lines.turned lines.turned_loop
  have := map_follows (fun p => lines.turned_loop.body I x.digits size e minus p.1 p.2.1 p.2.2) _ x.digits.val
    (fun p y t => R p.1 t ∧ p.2.val = y) (fun p => R p.1 t ∧ p.2.val = d) x.digits.len
    (c, alloc.vec.Vec.with_capacity _ x.digits.len) (by simp) run ⟨h, by simp⟩ (by
      rintro i it it' ⟨c1, v⟩ y t z u hi e1 hl ⟨h1, hv⟩ run
      simp only [lines.turned_loop.body, e1, bind_tc_ok]
      simp only [run_bind] at run hv h1
      obtain ⟨a, u1, e2, run⟩ := run
      step as ⟨b, hb⟩
      step with moved_f T h1 b size e h0 (hb ▸ e2) as ⟨b', c2, hx, h2⟩
      subst hx
      have sign : lines.signed I c2 b' minus ⦃ r c' => r = z ∧ R c' u ⦄ := by
        unfold lines.signed
        split
        · rw [if_pos ‹_›] at run; exact no_f T h2 run
        · rw [if_neg ‹_›] at run; cases run; exact (spec_ok _).2 ⟨rfl, h2⟩
      step with sign as ⟨b1, c3, hx, h3⟩
      step as ⟨o, ho⟩
      exact ⟨(_, _), Eq.refl _, h3, by simp [ho, hv, hx]⟩) (by
      rintro it it' ⟨c1, v⟩ e1 hJ
      simp only [lines.turned_loop.body, e1, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hJ⟩)
  step with this as ⟨c1, v, h1, hv⟩
  split
  · next hm =>
    refine pow_less_one _ (by simp [hv]; omega) _ _ fun top ht => ?_
    simp [wordOf, hv, ht, hm, dl, len, h1]
  · next hm => simp [wordOf, hv, hm, dl, len, h1]

omit T in
theorem columns_short (x : List (Word W)) (a b : ℕ) : ∀ l ∈ columns x a b, l.length ≤ x.length := by
  intro l m
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
  exact List.length_filterMap_le ..

theorem total_f (h : R c s) (x : Slice (lines.Word W)) {l y} (hl : wordsOf x.val = l) (len : l.length < 2 ^ 16)
    (run : G.total l s = some (y, t)) : lines.total I c x ⦃ r c' => wordOf r = y ∧ r.digits.val.length ≤ 40 ∧ R c' t ⦄ := by
  subst hl
  simp only [Gates.total, run_bind, run_pure, run_need] at run
  obtain ⟨_, _, ⟨small, e⟩, z, u, run, e'⟩ := run
  cases e; cases e'
  unfold lines.total lines.total_loop
  have := index_loop (fun p => lines.total_loop.body x p.1 p.2) (fun k (a : U64) => a.val = (((wordsOf x.val).take k).map (·.top)).sum)
    (fun a => a.val = ((wordsOf x.val).map (·.top)).sum) 0#usize x.len 0#u64 (by simp) (by simp) (by
      intro i it it' a hi e ha
      simp only [lines.total_loop.body, e, bind_tc_ok]
      have hi : i.val < x.val.length := by simpa using hi
      have e1 : (((wordsOf x.val).take (i.val + 1)).map (·.top)).sum = a.val + x.val[i.val].top.val := by
        rw [List.take_succ_eq_append_getElem (by simpa [wordsOf] using hi)]; simp [ha, wordsOf, wordOf]
      have e2 : (((wordsOf x.val).take (i.val + 1)).map (·.top)).sum ≤ ((wordsOf x.val).map (·.top)).sum :=
        List.Sublist.sum_le_sum ((List.take_sublist _ _).map _) (by simp)
      step as ⟨w, hw⟩
      step as ⟨b, hb⟩
      exact ⟨b, rfl, by rw [e1, hb, hw]⟩) (by
      intro it it' a e ha
      simp only [lines.total_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [wordsOf, List.take_of_length_le] using ha⟩)
  step with this as ⟨top, ht⟩
  have hs : top.val.size ≤ 40 := Nat.size_le.2 (ht ▸ small)
  step as ⟨n, hn⟩
  step as ⟨v, hv⟩
  step as ⟨n', hn'⟩
  step with add_f T h v.deref n' (by rw [deref_val, hv, hn, ht]) (by rw [hn', ht]) (by rw [← ht]; omega)
    (fun a m => (columns_short _ _ _ a m).trans_lt len) run as ⟨a, b, c1, ha, _, h1⟩
  have := add_length run
  simp [wordOf, ha, h1, this, ← ht, hs]

omit T in
theorem known_leaders {f} (h : (Code.leaders f).Known) : 1 ≤ f ∧ f ≤ 3 := by
  obtain ⟨a, m, e⟩ | e := h
  swap
  · simp [Code.further] at e
  unfold Code.of at e
  split at e
  · cases e; assumption
  · split at e <;> cases e
omit T in
theorem known_circle {x : Circle} (h : (Code.circulant x).Known) :
    0 < x.size ∧ 0 < x.factors.length ∧ x.shift ≤ 32 ∧ ∀ e ∈ x.factors, e.1 ≤ 32 := by
  obtain ⟨a, m, e⟩ | e := h
  swap
  · simp only [Code.further, List.mem_cons, Code.circulant.injEq, List.not_mem_nil, or_false] at e
    rcases e with rfl | rfl | rfl | rfl <;> simp
  unfold Code.of at e
  split at e
  · cases e
  · split at e <;> cases e <;> (try split) <;> simp

theorem pair_total (h : R c s) (u v : lines.Word W) {a b y} (hu : wordOf u = a) (hv : wordOf v = b) (run : G.total [a, b] s = some (y, t)) :
    (do let s ← lift (Array.to_slice (Array.make 2#usize [u, v])); lines.total I c s) ⦃ r c' =>
      wordOf r = y ∧ r.digits.val.length ≤ 40 ∧ R c' t ⦄ := by
  step as ⟨l, hl⟩
  exact total_f T h l (by simp [hl, wordsOf, hu, hv]) (by simp) run

theorem operands_f (h : R c s) {code k} (hc : IsCode code k) (hk : k.Known) (words : Slice (alloc.vec.Vec W))
    (len : ∀ x ∈ words.val, x.val.length ≤ 32) {y} (run : G.operands k (columnsOf words.val) s = some (y, t)) :
    lines.operands I c code words ⦃ r c' => wordsOf r.val = y ∧ y.length ≤ 4 ∧ R c' t ⦄ := by
  simp only [Gates.operands, run_bind, run_need] at run
  obtain ⟨_, _, ⟨hw, e⟩, run⟩ := run
  cases e
  have hw' : words.val.length = k.words := by simpa [columnsOf] using hw
  unfold lines.operands
  cases code with
  | Leaders f =>
    cases hc
    have := known_leaders hk
    simp only [Code.words] at hw'
    simp only [profile.Code.words, SharedUsize.Insts.CoreOpsArithAddUsizeUsize.add]
    step as ⟨i, hi⟩
    step
    step as ⟨all, hall⟩
    cases run
    simp [hall, h, columnsOf]; omega
  | Circulant x =>
    obtain ⟨hn, rfl⟩ := hc
    obtain ⟨k1, k2, k3, k4⟩ := known_circle hk
    simp only [Code.words, Option.isSome_map] at hw' k1 k2 k3 k4
    simp only [profile.Code.words]
    step as ⟨b, hb⟩
    step as ⟨i, hi⟩
    step
    step as ⟨all, hall⟩
    simp only [run_bind, run_entry, run_pure] at run
    rw [← hall] at run
    obtain ⟨_, _, ⟨l1, e⟩, u1, s1, run1, u2, s2, run2, _, _, ⟨l2, e2⟩, a1, s3, run3, _, _, ⟨l0, e0⟩, a2, s4, run4, e4⟩ := run
    cases e; cases e2; cases e0; cases e4
    have la : all.val.length = 2 + x.third.isSome.toNat := by
      rw [← hw']; simpa [wordsOf, columnsOf] using congrArg List.length hall
    have short : ∀ w ∈ all.val, w.digits.val.length ≤ 40 := by
      intro w m
      have : wordOf w ∈ wordsOf all.val := List.mem_map_of_mem m
      rw [hall] at this
      simp only [columnsOf, List.map_map, List.mem_map, Function.comp] at this
      obtain ⟨v, m, e⟩ := this
      have := len v m
      have := congrArg (·.digits.length) e
      simp [wordOf] at this; omega
    unfold lines.chain
    step as ⟨u, all1, hu, hall1⟩
    have third : (match x.third with
        | none => ok (c, all1, u)
        | some r => do
          let (w, all3) ← alloc.vec.Vec.remove Global all1 1#usize
          let (third, c2) ← lines.turned I c w x.size r false
          let s ← lift (Array.to_slice (Array.make 2#usize [ u, third ]))
          let (u2, c3) ← lines.total I c2 s
          ok (c3, all3, u2)) ⦃ c1 all2 u' => R c1 s1 ∧ all2.val = all.val.take 1 ∧ wordOf u' = u1 ∧ u'.digits.val.length ≤ 40 ⦄ := by
      have su := short u (by simp [hu])
      cases e : x.third with
      | none =>
        simp only [e, Option.map_none, Option.elim_none, run_pure] at run1 la
        cases run1
        refine (spec_ok _).2 ⟨h, ?_, by simp [hu, wordsOf], su⟩
        rw [hall1]
        obtain ⟨_, _, e⟩ := List.length_eq_two.1 la
        simp [e]
      | some r =>
        simp only [e, Option.map_some, Option.elim_some, run_bind, run_entry] at run1 la
        obtain ⟨_, _, ⟨l2, e2⟩, w1, s2, run1, run1'⟩ := run1
        cases e2
        have la1 : all1.val.length = 2 := by simp [hall1, List.length_eraseIdx, la]
        step as ⟨w, all3, hw3, hall3⟩
        have ew : w = all.val[2]'(by simp [la]) := by simp [hw3, hall1, List.getElem_eraseIdx]
        step with turned_f T h w x.size r false k1 (short w (by simp [ew])) rfl (by simpa [ew, wordsOf] using run1) as ⟨z, c2, hz, _, h2⟩
        have := pair_total T h2 u z (by simp [hu, wordsOf]) hz run1'
        simp only [lift, bind_tc_ok] at this ⊢
        step with this as ⟨u', c3, hu', lu, h3⟩
        refine ⟨h3, ?_, hu', lu⟩
        rw [hall3, hall1]
        obtain ⟨_, _, _, e⟩ := List.length_eq_three.1 la
        simp [e]
    step with third as ⟨c1, all2, u', h1, hall2, hu', lu⟩
    have lf : x.factors.val.length = 3 := x.factors.property
    simp only [List.length_map, List.length_take, lf, min_eq_left hn] at k2 l2 run3 run4 ⊢
    step as ⟨last, hlast⟩
    have lp := list_follows (fun p => lines.chain_loop.body I x.size x.factors p.1 p.2.1 p.2.2) _ _
      (fun _ p y t => R p.1 t ∧ wordOf p.2 = y ∧ p.2.digits.val.length ≤ 40) (fun p => R p.1 s2 ∧ wordOf p.2 = u2 ∧ p.2.digits.val.length ≤ 40)
      0#usize last (c1, u') (by simp [lf, min_eq_left hn, hlast]) run2 ⟨h1, hu', lu⟩ (by
        rintro i it it' ⟨c2, v⟩ y t z s' - hi e ⟨h2, rfl, lv⟩ _ run
        simp only [lines.chain_loop.body, e, bind_tc_ok]
        simp only [run_bind] at run h2 lv
        obtain ⟨o, s'', run, run'⟩ := run
        step as ⟨e1, b1, he⟩
        step as ⟨e2, b2, he'⟩
        cases he.trans he'.symm
        step with turned_f T h2 v x.size e1 b1 k1 lv rfl (by simpa [← he] using run) as ⟨z, c3, hz, _, h3⟩
        have := pair_total T h3 v z rfl hz run'
        simp only [lift, bind_tc_ok] at this ⊢
        step with this as ⟨u', c4, hu', lu, h4⟩
        exact ⟨(_, _), Eq.refl _, h4, hu', lu⟩) (by
        rintro it it' ⟨c2, v⟩ e hJ
        simp only [lines.chain_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hJ⟩)
    unfold lines.chain_loop
    step with lp as ⟨c2, v, h2, hv, lv⟩
    subst hv
    step with turned_f T h2 v x.size x.shift false k1 lv rfl run3 as ⟨w1, c3, hw1, _, h3⟩
    have := usize_big
    have l2' : all2.val.length = 1 := by simp [hall2, la]; omega
    step as ⟨all3, hall3⟩
    step as ⟨e1, b1, he⟩
    have := k4 (e1.val, b1) (List.mem_map.2 ⟨(e1, b1), by rw [he, List.mem_take_iff_getElem]; exact ⟨last.val, by omega, rfl⟩, rfl⟩)
    step as ⟨j, hj⟩
    step as ⟨e2, b2, he'⟩
    cases he.trans he'.symm
    step with turned_f T h3 v x.size j b1 k1 lv hj (by simpa [← hlast, ← he] using run4) as ⟨w2, c4, hw2, _, h4⟩
    have l3 : all3.val.length = 2 := by simp [hall3, l2']
    step as ⟨all4, hall4⟩
    simp [hall4, hall3, hall2, wordsOf, hw1, hw2, h4, List.take_one, List.head?_eq_getElem?, la]

theorem line_f (h : R c s) {code k} (hc : IsCode code k) (hk : k.Known) (words : Slice (alloc.vec.Vec W))
    (len : ∀ x ∈ words.val, x.val.length ≤ 32) (further : Slice (alloc.vec.Vec W × U32)) {l y} (lf : further.val.length ≤ 32)
    (hl : further.val.map (fun x => (x.1.val, x.2.val)) = l) (run : G.line k (columnsOf words.val) l s = some (y, t)) :
    lines.line I c code words further ⦃ r c' => wordOf r = y ∧ r.digits.val.length ≤ 40 ∧ R c' t ⦄ := by
  subst hl
  simp only [Gates.line, run_bind] at run
  obtain ⟨o, u, run, run'⟩ := run
  unfold lines.line
  step with operands_f T h hc hk words len run as ⟨all, c1, ha, la, h1⟩
  have : all.val.length ≤ 4 := by simpa [← ha, wordsOf] using la
  step as ⟨all1, ha1⟩
  exact total_f T h1 _ (by simp [ha1, ha]) (by simp; omega) run'

end Refine.Yedoma.Proof.Follow
