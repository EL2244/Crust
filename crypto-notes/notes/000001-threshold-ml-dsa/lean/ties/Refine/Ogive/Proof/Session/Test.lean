import Refine.Ogive.Proof.Session.Base
import Refine.Ogive.Proof.Stage.Public
/-! # The requests of a stage -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}

omit X in
theorem owned_concat (v : List (alloc.vec.Vec U8)) (a : alloc.vec.Vec U8) : owned (v ++ [a]) = owned v ++ [bytes a.val] := by simp [owned]
omit X in
theorem take_succ' {α : Type} [Inhabited α] (l : List α) {k : ℕ} (h : k < l.length) : l.take (k + 1) = l.take k ++ [l[k]!] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, getElem!_pos l k h]; rfl
theorem asks_spec (hX : Computes φ) (x : session.Session) (three : Bool) (head : Slice U8) (tails : Slice (alloc.vec.Vec U8))
    (h3 : three = true → tails.val.length = 3 ∧ x.digests.val.length = 3) (hh : head.length ≤ cap)
    (ht : ∀ t ∈ tails.val, t.val.length ≤ cap) :
    session.Session.asks x three head tails ⦃ out x' => owned out.val = (owned tails.val).map (bytes head.val ++ ·) ∧
      ∃ d, x' = { x with digests := d } ∧ d.val.map (bytes ·.val) = if three then
        List.zipWith (asked φ) (x.digests.val.map (bytes ·.val)) (owned out.val) else x.digests.val.map (bytes ·.val) ⦄ := by
  have := usize_big
  unfold session.Session.asks session.Session.asks_loop
  generalize hD : x.digests.val.map (bytes ·.val) = D
  refine index_loop _ (fun k (z : session.Session × Bool × alloc.vec.Vec (alloc.vec.Vec U8)) => z.2.1 = three ∧
    owned z.2.2.val = ((owned tails.val).take k).map (bytes head.val ++ ·) ∧ ∃ d, z.1 = { x with digests := d } ∧
      d.val.map (bytes ·.val) = if three then List.zipWith (asked φ) (D.take k) (owned z.2.2.val) ++ D.drop k else D)
    _ _ _ _ (by simp) ⟨rfl, rfl, x.digests, rfl, by simp [hD]⟩ ?_ ?_
  · rintro i it it' ⟨z, b, out⟩ hi e ⟨rfl, ho, d, rfl, hd⟩
    dsimp only at ho hd
    have hi : i.val < tails.val.length := by simpa using hi
    have lo : out.val.length = i.val := by
      rw [← owned_length, ho, List.length_map, List.length_take, owned_length]; omega
    unfold session.Session.asks_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index tails i hi) fun t et => ?_
    have lt : t.val.length ≤ cap := ht t (by rw [et, getElem!_pos tails.val i.val hi]; exact List.getElem_mem _)
    refine spec_bind (join_spec head _ (by simp only [Slice.length, deref_val] at *; unfold cap at *; omega)) fun v hv => ?_
    step as ⟨out1, ho1⟩
    have e1 : owned out1.val = ((owned tails.val).take (i.val + 1)).map (bytes head.val ++ ·) := by
      rw [ho1, owned_concat, ho, take_succ' _ (by rwa [owned_length]), List.map_append, hv, bytes_append, deref_val, owned_get _ hi, et]; rfl
    cases b
    · exact (spec_ok _).2 ⟨_, rfl, rfl, e1, d, rfl, hd⟩
    · obtain ⟨l1, l2⟩ := h3 rfl
      have lD : D.length = 3 := by rw [← hD, List.length_map, l2]
      simp only [if_true] at hd ⊢
      have lz : (List.zipWith (asked φ) (D.take i.val) (owned out.val)).length = i.val := by simp [owned_length]; omega
      have ld : d.val.length = 3 := by
        have := congrArg List.length hd
        rw [List.length_map, List.length_append, lz, List.length_drop] at this; omega
      refine spec_bind (vec_index d i (by omega)) fun a ha => spec_bind (vec_index out1 i (by rw [ho1]; simp; omega)) fun v2 hv2 => ?_
      refine spec_bind (asked_spec hX a _) fun a1 ha1 => spec_bind (vec_mut d i (by omega)) ?_
      rintro ⟨_, back⟩ ⟨-, hb⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, e1, _, rfl, ?_⟩
      have ea : bytes a.val = D[i.val]! := by
        have : (d.val.map (bytes ·.val))[i.val]! = bytes a.val := by
          rw [ha, getElem!_pos d.val i.val (by omega), getElem!_pos _ i.val (by simp; omega)]; simp
        rw [← this, hd, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), lz, List.getElem?_drop,
          List.getElem!_eq_getElem?_getD]; simp
      have ev : v2 = v := by rw [hv2, ho1, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]; simp
      rw [hb, List.map_set, hd, ha1, ea, deref_val, ev, ho1, owned_concat, take_succ' D (by omega),
        List.zipWith_append (by simp [owned_length]; omega), List.set_append_right _ _ (by omega), lz, Nat.sub_self,
        List.drop_eq_getElem_cons (l := D) (i := i.val) (by omega), List.set_cons_zero, List.append_assoc]
      rfl
  · rintro it it' ⟨z, b, out⟩ e ⟨rfl, ho, d, rfl, hd⟩
    unfold session.Session.asks_loop.body
    simp only [e, bind_tc_ok]
    dsimp only at ho hd
    have l : (Slice.len tails).val = (owned tails.val).length := by simp [owned_length]
    rw [l, List.take_length] at ho
    refine (spec_ok _).2 ⟨_, rfl, ho, d, rfl, ?_⟩
    cases b
    · exact hd
    · obtain ⟨l1, l2⟩ := h3 rfl
      have lD : D.length = 3 := by rw [← hD, List.length_map, l2]
      rw [l, owned_length, l1, ← lD, List.take_length, List.drop_length, List.append_nil] at hd
      exact hd

omit X in
theorem found_succ (n : ℕ) : s.found φ c (n + 1) = s.found φ c n ++
    ((pick φ c.g s.mu (s.attempts[s.done + n]!).w s.coin s.d1 (s.done + n)).map fun y => (⟨s.done + n, y.1, y.2⟩ : Place)).toList := by
  unfold Session.found
  rw [List.range'_concat, List.filterMap_append, Nat.one_mul]
  refine congrArg _ ?_
  rw [List.filterMap_cons]
  split <;> rename_i e <;> rw [e] <;> rfl
omit X in
theorem found_shape (n : ℕ) : (s.found φ c n).length ≤ n ∧ ∀ p ∈ s.found φ c n, p.k < s.done + n := by
  refine ⟨(List.length_filterMap_le ..).trans (by simp), fun p hp => ?_⟩
  obtain ⟨k, hk, e⟩ := List.mem_filterMap.1 hp
  obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (List.mem_range'_1.1 hk).2
omit X in
theorem least_eq {S : Set ℕ} {n : ℕ} (h : n ∈ S) (k : ∀ m < n, m ∉ S) : sInf S = n :=
  le_antisymm (Nat.sInf_le h) (not_lt.1 fun c => k _ c (Nat.sInf_mem ⟨n, h⟩))
theorem test_loop_spec (hX : Computes φ) (h : IsDesk y c) (hs : IsSession c.g.τ x s) (wanted stop : Usize) (hl : stop.val ≤ s.attempts.length)
    (hd : s.done ≤ stop.val) :
    session.Session.test_loop0 x.mu x.d1 x.attempts x.coin x.done (alloc.vec.Vec.new session.Place) y.g wanted stop ⦃ k v =>
      let n := sInf {n | stop.val ≤ s.done + n ∨ wanted.val ≤ (s.found φ c n).length}
      k.val = s.done + n ∧ k.val ≤ stop.val ∧ List.Forall₂ (IsPlace c.g.τ) v.val (s.found φ c n) ⦄ := by
  have := usize_big
  have la := hs.attempts.2
  unfold session.Session.test_loop0
  refine loop.spec_decr_nat (fun z => stop.val - z.1.val) (fun z => ∃ n, z.1.val = s.done + n ∧ z.1.val ≤ stop.val ∧
    List.Forall₂ (IsPlace c.g.τ) z.2.val (s.found φ c n) ∧ ∀ m < n, ¬ (stop.val ≤ s.done + m ∨ wanted.val ≤ (s.found φ c m).length))
    _ _ _ ?_ ⟨0, hs.done.1, by rw [hs.done.1]; exact hd, .nil, by simp⟩
  rintro ⟨k, v⟩ ⟨n, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 ⊢
  have lv : v.val.length = (s.found φ c n).length := h3.length_eq
  have lf := (found_shape (φ := φ) (c := c) (s := s) n).1
  have fin (e : stop.val ≤ s.done + n ∨ wanted.val ≤ (s.found φ c n).length) :
      let n := sInf {n | stop.val ≤ s.done + n ∨ wanted.val ≤ (s.found φ c n).length}
      k.val = s.done + n ∧ k.val ≤ stop.val ∧ List.Forall₂ (IsPlace c.g.τ) v.val (s.found φ c n) := by
    rw [least_eq (S := {n | stop.val ≤ s.done + n ∨ wanted.val ≤ (s.found φ c n).length}) (n := n) e h4]
    exact ⟨h1, h2, h3⟩
  unfold session.Session.test_loop0.body
  split
  · rename_i c1
    have c1 : k.val < stop.val := c1
    dsimp only
    split
    · rename_i c2
      have c2 : v.val.length < wanted.val := by simpa using c2
      refine spec_bind (vec_at x.attempts k (by rw [hs.attempts.1.length_eq]; omega)) fun o ho => ?_
      have ro := rel_get hs.attempts.1 ho
      refine spec_bind (pick_spec hX h.g x.mu _ (by rw [deref_val]; exact ro.w) _ x.d1 k (by omega)) fun o1 ho1 => ?_
      rw [deref_val, hs.names.2.2.1, hs.names.2.2.2, hs.text.2.2, h1] at ho1
      refine spec_bind (Pₘ := fun u : alloc.vec.Vec session.Place => List.Forall₂ (IsPlace c.g.τ) u.val (s.found φ c (n + 1))) ?_ fun u hu => ?_
      · rw [found_succ]
        generalize pick φ c.g s.mu (s.attempts[s.done + n]!).w s.coin s.d1 (s.done + n) = o2 at ho1
        cases ho1 with
        | none => simpa using h3
        | @some a b hab =>
          obtain ⟨a1, a2⟩ := a
          dsimp only
          step as ⟨u, hu⟩
          rw [hu]
          exact rel_concat h3 ⟨h1, hab.1, hab.2⟩
      step as ⟨k', hk'⟩
      refine ⟨⟨n + 1, by omega, by omega, hu, fun m hm => ?_⟩, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with d | rfl
      · exact h4 m d
      · omega
    · rename_i c2
      have c2 : ¬ v.val.length < wanted.val := by simpa using c2
      exact (spec_ok _).2 (fin (.inr (by omega)))
  · rename_i c1
    have c1 : ¬ k.val < stop.val := c1
    exact (spec_ok _).2 (fin (.inl (by omega)))
omit X in
theorem le_cast (n : Usize) {m : ℕ} (h : n.val = m) : [byte (UScalar.cast .U8 n)] = le 1 m := by
  subst h
  rw [le_succ]; simp only [le, List.range_zero, List.map_nil, List.cons.injEq, and_true]
  exact Fin.ext (by simp [UScalar.cast_val_eq])
/-- The session at the start of a stage. -/
theorem staged (hs : IsSession c.g.τ x s) {k : Usize} {v : alloc.vec.Vec session.Place} {n : ℕ} (hk : k.val = s.done + n)
    (hl : k.val ≤ s.attempts.length) (hv : List.Forall₂ (IsPlace c.g.τ) v.val (s.found φ c n)) {d D} (hd : d.val.map (bytes ·.val) = D)
    (hD : D.length = 3) : IsSession c.g.τ { x with done := k, stage := v, digests := d, awaits := .Test }
      { s with done := s.done + n, stage := s.found φ c n, awaits := .test, digests := D } := by
  have f := found_shape (φ := φ) (c := c) (s := s) n
  have := hs.attempts.2
  exact ⟨hs.names, hs.text, hs.plan, rfl, hs.attempts, ⟨hk, hk ▸ hl⟩, ⟨hv, by have := f.1; dsimp only; omega,
    fun p hp => by have := f.2 p hp; dsimp only; omega⟩, ⟨hs.called.1, nofun⟩, ⟨hd, hD⟩, hs.taken⟩
theorem test_spec (hX : Computes φ) (h : IsDesk y c) (hs : IsSession c.g.τ x s) (tails : alloc.vec.Vec (alloc.vec.Vec U8))
    (h3 : c.g.τ.form = .three → tails.val.length = 3) (ht : ∀ t ∈ tails.val, t.val.length ≤ cap) :
    session.Session.test x y tails ⦃ Goes c (s.test φ c (owned tails.val)) ⦄ := by
  have := usize_big
  have la := hs.attempts.2
  have lx : x.attempts.val.length = s.attempts.length := hs.attempts.1.length_eq
  have ld := hs.done
  have l3 : x.digests.val.length = 3 := by rw [← hs.digests.2, ← hs.digests.1, List.length_map]
  unfold session.Session.test Session.test
  simp only [group.Group.form, three_is h, bind_tc_ok]
  refine spec_bind (desk_pool_spec h x.pool) fun r hr => ?_
  rw [hs.names.2.1] at hr
  rcases hr.cases with ⟨a, b, rfl, e, rfl, hb⟩ | ⟨a, rfl, e⟩
  swap
  · simp only [e, branch_err, bind_tc_ok, residual_err, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [e, branch_ok, bind_tc_ok, step_ok]
  have ep := hs.plan.1
  refine spec_bind (Pₘ := fun w : Usize => w.val = if 0 < s.plan.slots then 64 else if s.done = 0 then s.plan.first else s.plan.later) ?_
    fun w hw => ?_
  · rw [← ep, ← ld.1]
    simp only [plan]
    have a1 : (x.plan.slots > 0#usize) ↔ 0 < x.plan.slots.val := by scalar_tac
    have a2 : (x.done = 0#usize) ↔ x.done.val = 0 := by scalar_tac
    simp only [a1, a2]
    split_ifs <;> simp [*]
  rw [← hw]
  have lp : a.val < y.pools.val.length := by rw [h.pools.length_eq]; exact hb
  by_cases c3 : c.g.τ.form = .three
  · simp only [c3, decide_true, if_true]
    refine spec_bind (desk_left_spec h x.pool) fun r hr => ?_
    rw [hs.names.2.1, Coordinator.left, e] at hr
    rcases hr.cases with ⟨⟨u, left⟩, b, rfl, e2, hb2⟩ | ⟨_, -, e2⟩
    swap
    · cases e2
    have el : left.val = (c.pools[a.val]!).seen.kits - (c.pools[a.val]!).counter := by
      cases e2; exact congrArg Prod.snd hb2
    obtain ⟨k0, hk0⟩ : ∃ k0, y.pools.val[a.val]? = some k0 := ⟨_, List.getElem?_eq_getElem lp⟩
    have rk := rel_get h.pools hk0
    have := rk.seen.counts; have := rk.counter
    simp only [branch_ok, bind_tc_ok]
    step as ⟨i2, hi2⟩
    refine spec_bind (min_spec _ _) fun stop hstop => ?_
    have es : stop.val = min s.attempts.length (s.done + ((c.pools[a.val]!).seen.kits - (c.pools[a.val]!).counter)) := by
      rw [hstop, hi2, el, ld.1]; simp [lx]
    rw [← es]
    refine spec_bind (test_loop_spec hX h hs w stop (by omega) (by omega)) ?_
    rintro ⟨k, v⟩ ⟨h1, h2, hv⟩
    generalize sInf {n | stop.val ≤ s.done + n ∨ w.val ≤ (s.found φ c n).length} = n at h1 hv ⊢
    have lv : v.val.length = (s.found φ c n).length := hv.length_eq
    have lf := (found_shape (φ := φ) (c := c) (s := s) n).1
    step as ⟨b, hb⟩
    have nm : ∀ z : session.Session, z.d1 = x.d1 → session.Session.name z ⦃ r => bytes r.val = s.id ⦄ := fun z hz => by
      unfold session.Session.name; rw [hz]; exact id_spec hs
    split
    · rename_i cb
      have : s.found φ c n = [] := List.length_eq_zero_iff.1 (by rw [← lv]; simpa [hb] using cb)
      rw [if_pos this]
      exact spec_bind (nm _ rfl) fun a ha => (spec_ok _).2 ⟨ha, h⟩
    · rename_i cb
      have ne : ¬ s.found φ c n = [] := fun z => cb (by rw [hb]; simpa [z] using lv)
      rw [if_neg ne]
      refine spec_bind (nm _ rfl) fun nm hnm => ?_
      simp only [lift, bind_tc_ok]
      step as ⟨head, hh⟩
      step as ⟨i4, hi4⟩
      step as ⟨head1, hh1⟩
      refine spec_bind (vec_at _ a lp) fun k1 hk1 => ?_
      obtain rfl : k1 = k0 := Option.some.inj (hk1.symm.trans hk0)
      step as ⟨head2, hh2⟩
      · simp [hh1, hh]; omega
      refine spec_bind (mut_at _ a lp) ?_
      rintro ⟨k2, back⟩ ⟨hk2, hback⟩
      obtain rfl : k2 = k1 := Option.some.inj (hk2.symm.trans hk0)
      have e7 : (UScalar.cast .U16 v.len).val = (s.found φ c n).length := by
        rw [UScalar.cast_val_eq, ← lv]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      step as ⟨i8, hi8⟩
      have eh : bytes head2.val = s.id ++ (le 1 n ++ le 2 (c.pools[a.val]!).counter) := by
        rw [hh2, hh1, hh, bytes_append, bytes_append, Array.val_to_slice, Array.val_to_slice, hnm, u16_to_le, rk.counter.1, bytes_cons,
          bytes_nil, le_cast i4 (m := n) (by omega), List.append_assoc]
      refine spec_bind (asks_spec hX _ true _ _ (fun _ => ⟨by rw [deref_val]; exact h3 c3, l3⟩)
        (by have := congrArg List.length eh; simp [id_length hs] at this; simp [Slice.length, this, cap])
        (by rw [deref_val]; exact ht)) ?_
      rintro ⟨out, x'⟩ ⟨ho, d, rfl, hd⟩
      simp only [deref_val, eh, if_true, hs.digests.1] at ho hd
      refine (spec_ok _).2 ⟨⟨?_, ho⟩, h.g, h.set, h.places, ?_, h.free, h.named.1, List.length_set.trans_le h.named.2⟩
      · refine staged hs h1 (by omega) hv (hd.trans (by rw [ho]; rfl)) ?_
        simp [Session.ask, hs.digests.2, owned_length, h3 c3]
      · dsimp only
        rw [hback]
        exact rel_set h.pools _ ⟨rk.seen, rk.next, ⟨by dsimp only; omega, by dsimp only; omega⟩, rk.taken⟩
  · simp only [c3, decide_false, Bool.false_eq_true, if_false]
    have es : (x.attempts.len).val = s.attempts.length := by simp [lx]
    rw [← es]
    refine spec_bind (test_loop_spec hX h hs w x.attempts.len (by omega) (by omega)) ?_
    rintro ⟨k, v⟩ ⟨h1, h2, hv⟩
    generalize sInf {n | x.attempts.len.val ≤ s.done + n ∨ w.val ≤ (s.found φ c n).length} = n at h1 hv ⊢
    have lv : v.val.length = (s.found φ c n).length := hv.length_eq
    step as ⟨b, hb⟩
    have nm : ∀ z : session.Session, z.d1 = x.d1 → session.Session.name z ⦃ r => bytes r.val = s.id ⦄ := fun z hz => by
      unfold session.Session.name; rw [hz]; exact id_spec hs
    split
    · rename_i cb
      have : s.found φ c n = [] := List.length_eq_zero_iff.1 (by rw [← lv]; simpa [hb] using cb)
      rw [if_pos this]
      exact spec_bind (nm _ rfl) fun a ha => (spec_ok _).2 ⟨ha, h⟩
    · rename_i cb
      have ne : ¬ s.found φ c n = [] := fun z => cb (by rw [hb]; simpa [z] using lv)
      rw [if_neg ne]
      refine spec_bind (nm _ rfl) fun nm hnm => ?_
      simp only [lift, bind_tc_ok]
      step as ⟨head, hh⟩
      step as ⟨head1, hh1⟩
      step as ⟨i2, hi2⟩
      step as ⟨head2, hh2⟩
      · simp [hh1, hh]; omega
      have eh : bytes head2.val = s.id ++ le 1 s.done ++ le 1 n := by
        rw [hh2, hh1, hh, bytes_append, bytes_append, Array.val_to_slice, hnm, bytes_cons, bytes_cons,
          bytes_nil, le_cast i2 (m := n) (by omega), le_cast x.done ld.1]
      refine spec_bind (asks_spec hX _ false _ _ nofun
        (by have := congrArg List.length eh; simp [id_length hs] at this; simp [Slice.length, this, cap])
        (by rw [deref_val]; exact ht)) ?_
      rintro ⟨out, x'⟩ ⟨ho, d, rfl, hd⟩
      simp only [deref_val, eh, Bool.false_eq_true, if_false, hs.digests.1] at ho hd
      exact (spec_ok _).2 ⟨⟨staged hs h1 (by omega) hv hd hs.digests.2, ho⟩, h⟩
end Refine.Ogive.Sess
