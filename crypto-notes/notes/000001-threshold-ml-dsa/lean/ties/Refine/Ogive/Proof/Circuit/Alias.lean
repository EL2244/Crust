import Refine.Ogive.Proof.Circuit.Chains
/-! # The lists thr and alias -/
noncomputable section
namespace Refine.Ogive.Circ
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed
open Program

/-- The rule Table ends within k turns, and each turn finds its indexes and its masses in range. -/
def settles : ℕ → (n small large : List ℕ) → Bool
  | _, _, [], _ => true
  | k + 1, n, s :: small, big :: large =>
    let left := n[big]! - (2 ^ 80 - n[s]!)
    decide (s < n.length ∧ big < n.length ∧ n[s]! ≤ 2 ^ 80 ∧ 2 ^ 80 - n[s]! ≤ n[big]!) &&
      settles k (n.set big left) (if left < 2 ^ 80 then big :: small else small) (if left < 2 ^ 80 then large else big :: large)
  | _, _, _, _ => false
theorem cast128 (x : Usize) : (UScalar.cast .U128 x).val = x.val := by
  have := usize_small
  have : x.val ≤ Usize.max := by scalar_tac
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega)
theorem word_write {ty : UScalarTy} (v : alloc.vec.Vec (UScalar ty)) {l : List ℕ} (hl : nats v.val = l) (i : Usize) {k : ℕ} (e : i.val = k)
    (h : k < l.length) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (UScalar ty)) v i ⦃ r back =>
      r.val = l[k]! ∧ ∀ y, nats (back y).val = l.set k y.val ⦄ := by
  subst hl e
  have h : i.val < v.val.length := by simpa using h
  step as ⟨r, back, e1, e2⟩
  exact ⟨by rw [nats_get, e1, getElem!_pos v.val _ h], fun y => by simp [e2, nats, List.map_set]⟩
/-- The last entry of a list, and the list without it. -/
theorem last_of (v : alloc.vec.Vec Usize) {a : ℕ} {l : List ℕ} (h : nats v.val = (a :: l).reverse) :
    (v.len - 1#usize) ⦃ i => i.val = l.length ∧ (nats v.val)[i.val]! = a ∧ nats (v.val.take i.val) = l.reverse ∧ i.val < (nats v.val).length ⦄ := by
  have len : v.val.length = l.length + 1 := by simpa using congrArg List.length h
  refine spec_mono (usub _ _ (by simp [len])) fun i hi => ?_
  replace hi : i.val = l.length := by simp [len] at hi; exact hi
  refine ⟨hi, by rw [h, hi]; simp, ?_, by simp [len, hi]⟩
  rw [show nats (v.val.take i.val) = (nats v.val).take i.val from List.map_take .., h, hi]; simp
theorem settle_spec (one : U128) (h1 : one.val = 2 ^ 80) (n thr other : alloc.vec.Vec U128) (small large : alloc.vec.Vec Usize) {k L : ℕ}
    {n' t o s l : List ℕ} (en : nats n.val = n') (et : nats thr.val = t) (eo : nats other.val = o) (es : nats small.val = s.reverse)
    (el : nats large.val = l.reverse) (hL : n'.length = L ∧ t.length = L ∧ o.length = L ∧ s.length + l.length ≤ 16) (ok' : settles k n' s l) :
    circuit.alias_loop2 n one thr other small large ⦃ r => (nats r.1.val, nats r.2.val) = settleAlias k n' t o s l ∧
      r.1.val.length = L ∧ r.2.val.length = L ⦄ := by
  unfold circuit.alias_loop2
  refine loop.spec_decr_nat (fun z => z.2.2.2.1.val.length + z.2.2.2.2.val.length) (fun z => ∃ k' s' l',
    nats z.2.2.2.1.val = s'.reverse ∧ nats z.2.2.2.2.val = l'.reverse ∧ (z.1.val.length = L ∧ z.2.1.val.length = L ∧ z.2.2.1.val.length = L ∧
      s'.length + l'.length ≤ 16) ∧ settles k' (nats z.1.val) s' l' ∧
      settleAlias k' (nats z.1.val) (nats z.2.1.val) (nats z.2.2.1.val) s' l' = settleAlias k n' t o s l) _ _ _ ?_
    ⟨k, s, l, es, el, by subst en et eo; simpa using hL, en ▸ ok', by rw [en, et, eo]⟩
  rintro ⟨n, thr, other, small, large⟩ ⟨k, s, l, es, el, ⟨l1, l2, l3, l4⟩, fine, same⟩
  dsimp only at es el l1 l2 l3 fine same
  unfold circuit.alias_loop2.body
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b hb => ?_
  match k, s, l, fine with
  | k, [], l, _ =>
    have : small.val = [] := by simpa [nats] using es
    rw [if_pos (by simp [hb, this])]
    refine (spec_ok _).2 ⟨?_, l2, l3⟩
    rw [← same]; cases k <;> rfl
  | k + 1, a :: s, big :: l, fine =>
    have ls : small.val.length = s.length + 1 := by simpa using congrArg List.length es
    have ll : large.val.length = l.length + 1 := by simpa using congrArg List.length el
    rw [if_neg (by simp [hb, ← List.length_eq_zero_iff, ls])]
    simp only [settles, Bool.and_eq_true, decide_eq_true_eq, nats_length] at fine
    obtain ⟨⟨f1, f2, f3, f4⟩, fine⟩ := fine
    simp only [List.length_cons] at l4
    simp only [lift, bind_tc_ok]
    refine spec_bind (last_of small es) fun i ⟨_, i2, _, i4⟩ => spec_bind (word_read small rfl i rfl i4) fun x hx =>
      spec_bind (last_of large el) fun j ⟨_, j2, _, j4⟩ => spec_bind (word_read large rfl j rfl j4) fun y hy =>
      spec_bind (last_of small es) fun i' ⟨_, _, i3, _⟩ => spec_bind (alloc.vec.Vec.truncate_spec _ _ _) fun s1 hs1 =>
      spec_bind (last_of large el) fun j' ⟨_, _, j3, _⟩ => spec_bind (alloc.vec.Vec.truncate_spec _ _ _) fun g1 hg1 => ?_
    rw [i2] at hx; rw [j2] at hy
    rw [← hs1] at i3; rw [← hg1] at j3
    refine spec_bind (word_read n rfl x hx (by simpa using f1)) fun m hm => spec_bind (word_write thr rfl x hx (by simp; omega)) ?_
    rintro ⟨_, b0⟩ ⟨-, hb0⟩
    refine spec_bind (word_write other rfl x hx (by simp; omega)) ?_
    rintro ⟨_, b1⟩ ⟨-, hb1⟩
    refine spec_bind (word_read n rfl x hx (by simpa using f1)) fun m' hm' =>
      spec_bind (Pₘ := fun r => r.val = 2 ^ 80 - (nats n.val)[a]!) (by step as ⟨r, hr⟩; omega) fun d hd =>
      spec_bind (word_write n rfl y hy (by simpa using f2)) ?_
    rintro ⟨w, b2⟩ ⟨hw, hb2⟩
    refine spec_bind (Pₘ := fun r => r.val = (nats n.val)[big]! - (2 ^ 80 - (nats n.val)[a]!)) (by step as ⟨r, hr⟩; omega) fun e he => ?_
    have k2 := hb2 e
    have k1 := hb1 (UScalar.cast .U128 y)
    have k0 := hb0 m
    rw [show (UScalar.cast .U128 y).val = big by rw [← hy, cast128]] at k1
    rw [hm] at k0; rw [he] at k2
    have n1 : (b2 e).val.length = L := by rw [← nats_length, k2]; simpa using l1
    have n2 : (b0 m).val.length = L := by rw [← nats_length, k0]; simpa using l2
    have n3 : (b1 (UScalar.cast .U128 y)).val.length = L := by rw [← nats_length, k1]; simpa using l3
    have s1l : s1.val.length = s.length := by simpa using congrArg List.length i3
    have g1l : g1.val.length = l.length := by simpa using congrArg List.length j3
    refine spec_bind (word_read (b2 e) k2 y hy (by simpa using f2)) fun z hz => ?_
    rw [getElem!_pos _ _ (by simpa using f2), List.getElem_set_self] at hz
    rw [settleAlias] at same
    split
    next c =>
      have c : (nats n.val)[big]! - (2 ^ 80 - (nats n.val)[a]!) < 2 ^ 80 := by rw [← hz, ← h1]; exact c
      simp only [if_pos c] at fine same
      refine spec_bind (word_push s1 i3 y hy (by simp; omega)) fun s2 hs2 => (spec_ok _).2
        ⟨⟨k, big :: s, l, by simpa using hs2, j3, ⟨n1, n2, n3, by simp; omega⟩, k2 ▸ fine, by rw [k2, k0, k1]; exact same⟩, ?_⟩
      have : s2.val.length = s.length + 1 := by simpa using congrArg List.length hs2
      dsimp only; omega
    next c =>
      have c : ¬ (nats n.val)[big]! - (2 ^ 80 - (nats n.val)[a]!) < 2 ^ 80 := by rw [← hz, ← h1]; exact c
      simp only [if_neg c] at fine same
      refine spec_bind (word_push g1 j3 y hy (by simp; omega)) fun s2 hs2 => (spec_ok _).2
        ⟨⟨k, s, big :: l, i3, by simpa using hs2, ⟨n1, n2, n3, by simp; omega⟩, k2 ▸ fine, by rw [k2, k0, k1]; exact same⟩, ?_⟩
      have : s2.val.length = l.length + 1 := by simpa using congrArg List.length hs2
      dsimp only; omega
theorem split_spec (one : U128) (h1 : one.val = 2 ^ 80) (n : alloc.vec.Vec U128) {m : List ℕ} (en : nats n.val = m) (hl : m.length ≤ 16) :
    circuit.alias_loop1 ⟨0#usize, n.len⟩ n one (.new _) (.new _) (.new _) ⦃ r => nats r.1.val = List.range m.length ∧
      nats r.2.1.val = (List.range m.length).filter (m[·]! < 2 ^ 80) ∧ nats r.2.2.val = (List.range m.length).filter (2 ^ 80 ≤ m[·]!) ⦄ := by
  have len : n.len.val = m.length := by rw [← en]; simp
  unfold circuit.alias_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec U128 × alloc.vec.Vec Usize × alloc.vec.Vec Usize) => nats r.1.val = List.range k ∧
    nats r.2.1.val = (List.range k).filter (m[·]! < 2 ^ 80) ∧ nats r.2.2.val = (List.range k).filter (2 ^ 80 ≤ m[·]!)) _ _ _ _ (by simp)
    ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨o, s, l⟩ hi e ⟨a1, a2, a3⟩
    rw [len] at hi
    have few (p : ℕ → Bool) : ((List.range i.val).filter p).length < 2 ^ 31 := (List.length_filter_le ..).trans_lt (by simp; omega)
    simp only [circuit.alias_loop1.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    refine spec_bind (word_push o a1 _ (cast128 i) (by simp; omega)) fun o' ho => spec_bind (word_read n en i rfl hi) fun y hy => ?_
    split
    next c =>
      have c : m[i.val]! < 2 ^ 80 := by rw [← hy, ← h1]; exact c
      exact spec_bind (word_push s a2 i rfl (few _)) fun s' hs => (spec_ok _).2 ⟨_, rfl, by rw [ho, List.range_succ],
        by rw [hs, List.range_succ, List.filter_append, List.filter_singleton, decide_eq_true c]; rfl,
        by rw [a3, List.range_succ, List.filter_append, List.filter_singleton, decide_eq_false (by omega)]; simp⟩
    next c =>
      have c : ¬ m[i.val]! < 2 ^ 80 := by rw [← hy, ← h1]; exact c
      exact spec_bind (word_push l a3 i rfl (few _)) fun s' hs => (spec_ok _).2 ⟨_, rfl, by rw [ho, List.range_succ],
        by rw [a2, List.range_succ, List.filter_append, List.filter_singleton, decide_eq_false c]; simp,
        by rw [hs, List.range_succ, List.filter_append, List.filter_singleton, decide_eq_true (by omega)]; rfl⟩
  · rintro it it' ⟨o, s, l⟩ e h
    simp only [circuit.alias_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, len ▸ h⟩
theorem total_spec (n : alloc.vec.Vec U128) {m : List ℕ} (en : nats n.val = m) (h : m.sum < 2 ^ 128) :
    circuit.alias_loop0 ⟨0#usize, n.len⟩ n 0#u128 ⦃ r => r.val = m.sum ⦄ := by
  have len : n.len.val = m.length := by rw [← en]; simp
  unfold circuit.alias_loop0
  refine index_loop _ (fun k (r : U128) => r.val = (m.take k).sum) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' s hi e hs
    rw [len] at hi
    have next : (m.take (i.val + 1)).sum = (m.take i.val).sum + m[i.val]! := by
      rw [List.sum_take_succ _ _ hi, getElem!_pos m _ hi]
    have le : (m.take (i.val + 1)).sum ≤ m.sum := (List.take_sublist ..).sum_le_sum fun _ _ => Nat.zero_le _
    simp only [circuit.alias_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (word_read n en i rfl hi) fun y hy => spec_bind (Pₘ := fun r => r.val = s.val + y.val)
      (by step as ⟨r, hr⟩; exact hr) fun r hr => (spec_ok _).2 ⟨_, rfl, by omega⟩
  · intro it it' s e h
    simp only [circuit.alias_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, len, List.take_length]⟩
/-- The masses after the first one has taken the rest. -/
def filled (g : ℕ) : List ℕ := (masses g).set 0 ((masses g)[0]! + (2 ^ (80 + g) - (masses g).sum))
theorem masses_fine : ∀ g ∈ [3, 4], (masses g).length = 2 ^ g ∧ (masses g).sum ≤ 2 ^ (80 + g) ∧ (masses g)[0]! < 2 ^ 100 ∧
    settles (2 ^ g) (filled g) ((List.range (2 ^ g)).filter ((filled g)[·]! < 2 ^ 80)).reverse
      ((List.range (2 ^ g)).filter (2 ^ 80 ≤ (filled g)[·]!)).reverse = true ∧
    ((List.range (2 ^ g)).filter ((filled g)[·]! < 2 ^ 80)).length + ((List.range (2 ^ g)).filter (2 ^ 80 ≤ (filled g)[·]!)).length ≤ 16 ∧
    settleAlias (2 ^ g) (filled g) (List.replicate (2 ^ g) 0) (List.range (2 ^ g))
      ((List.range (2 ^ g)).filter ((filled g)[·]! < 2 ^ 80)).reverse ((List.range (2 ^ g)).filter (2 ^ 80 ≤ (filled g)[·]!)).reverse =
      aliasTable g := by decide +kernel
theorem alias_spec (g : U32) (hg : g.val = 3 ∨ g.val = 4) : circuit.alias g ⦃ r => nats r.1.val = (aliasTable g.val).1 ∧
    nats r.2.val = (aliasTable g.val).2 ∧ r.1.val.length = 2 ^ g.val ∧ r.2.val.length = 2 ^ g.val ⦄ := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := masses_fine g.val (by simpa using hg)
  have p84 : 2 ^ (80 + g.val) ≤ 2 ^ 84 := Nat.pow_le_pow_right (by decide) (by omega)
  have p16 : 8 ≤ 2 ^ g.val ∧ 2 ^ g.val ≤ 16 := by rcases hg with e | e <;> rw [e] <;> decide
  have copy (s : Slice U128) : alloc.slice.Slice.to_vec core.clone.CloneU128 s ⦃ r => r.val = s.val ⦄ :=
    spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun r h => by rw [h]; rfl
  unfold circuit.alias
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun n => nats n.val = masses g.val) ?_ fun n en => ?_
  · split
    next c => exact spec_mono (copy _) fun r hr => by rw [hr, c]; unfold circuit.EIGHT; decide +kernel
    next c =>
      have : g.val = 4 := by scalar_tac
      exact spec_mono (copy _) fun r hr => by rw [hr, this]; unfold circuit.SIXTEEN; decide +kernel
  have b80 : circuit.BITS.val = 80 := by unfold circuit.BITS; rfl
  have size : U128.size = 2 ^ 128 := by simp only [U128.size, U128.numBits, UScalarTy.numBits]
  refine spec_bind (Pₘ := fun r => r.val = 2 ^ 80) (by step as ⟨r, hr⟩; rw [hr, b80, size]; rfl) fun one h1 =>
    spec_bind (total_spec n en (by omega)) fun sum hs => spec_bind (Pₘ := fun r => r.val = 2 ^ (80 + g.val)) ?_ fun top ht =>
    spec_bind (Pₘ := fun r => r.val = 2 ^ (80 + g.val) - (masses g.val).sum) (by step as ⟨r, hr⟩; omega) fun rest hr =>
    spec_bind (word_write n en 0#usize (k := 0) rfl (by omega)) ?_
  · refine spec_mono (UScalar.ShiftLeft_spec one g _ (by show _ < 128; omega) rfl) fun r ⟨hr, _⟩ => ?_
    rw [hr, h1, Nat.shiftLeft_eq, ← pow_add, Rust.Scalar.size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega)
  rintro ⟨w, back⟩ ⟨hw, hb⟩
  refine spec_bind (Pₘ := fun r => r.val = w.val + rest.val) (by step as ⟨r, hr⟩; exact hr) fun y hy => ?_
  have e1 : nats (back y).val = filled g.val := by rw [hb, hy, hw, hr]; rfl
  have lf : (filled g.val).length = 2 ^ g.val := by rw [filled, List.length_set, m1]
  generalize back y = n1 at e1 ⊢
  have l1 : n1.len.val = 2 ^ g.val := by rw [← lf, ← e1]; simp
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun thr ⟨et, _⟩ => spec_bind (split_spec one h1 n1 e1 (by omega)) ?_
  rintro ⟨o, s, l⟩ ⟨a1, a2, a3⟩
  rw [lf] at a1 a2 a3
  refine spec_mono (settle_spec one h1 n1 thr o s l (L := 2 ^ g.val) (t := List.replicate (2 ^ g.val) 0) e1 (by rw [et, l1]; simp [nats]) a1
    (a2.trans (List.reverse_reverse _).symm) (a3.trans (List.reverse_reverse _).symm) ⟨lf, by simp, by simp, by simpa using m5⟩ m4) ?_
  rintro ⟨r1, r2⟩ ⟨h, k⟩
  rw [m6] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h, k⟩
end Refine.Ogive.Circ
