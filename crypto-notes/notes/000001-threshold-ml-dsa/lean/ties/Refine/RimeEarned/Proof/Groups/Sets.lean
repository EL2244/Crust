import Refine.RimeEarned.Proof.Groups.Masks
/-! # The calls of sets.rs -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
theorem ones_spec (x : U32) : core.num.U32.count_ones x ⦃ r => r.val = size x.val ∧ (UScalar.cast .Usize r).val = size x.val ⦄ := by
  have : size x.val ≤ 32 := (List.length_filter_le ..).trans (by simp)
  have e := u32_mk_val (size x.val) (by omega)
  exact (spec_ok _).2 ⟨e, by rw [← e]; simp; rfl⟩
theorem size32 : U32.size = 2 ^ 32 := by rw [U32.size, U32.numBits]; rfl
theorem one_shl (p : Usize) (hp : p.val < 32) : (1#u32 <<< p : Result U32) ⦃ y => y.val = 2 ^ p.val ⦄ := by
  step as ⟨y, e, _⟩
  rw [e, Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_eq_of_lt (by rw [size32]; exact Nat.pow_lt_pow_right (by norm_num) hp)
theorem bit_one (x : U32) (p : Usize) (hp : p.val < 32) :
    (x >>> p : Result U32) ⦃ y => ((y &&& 1#u32) = 1#u32 ↔ x.val.testBit p.val = true) ⦄ := by
  step as ⟨y, e, _⟩
  rw [UScalar.eq_equiv, UScalar.val_and, e, Nat.testBit, show (1#u32).val = 1 from rfl, Nat.and_comm]
  simp [Nat.one_and_eq_mod_two]
theorem gcd_spec (a b : Usize) : groups.sets.gcd a b ⦃ r => r.val = a.val.gcd b.val ⦄ := by
  induction h : b.val using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    rw [groups.sets.gcd]
    split_ifs with c
    · have : b.val = 0 := by rw [c]; rfl
      exact (spec_ok _).2 (by rw [← h, this, Nat.gcd_zero_right])
    · have c : b.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq e)
      step as ⟨i, hi⟩
      refine spec_mono (ih i.val (by rw [hi, ← h]; exact Nat.mod_lt _ (by omega)) b i rfl) fun r hr => ?_
      rw [hr, hi, ← h, Nat.gcd_comm a.val, Nat.gcd_rec b.val a.val, Nat.gcd_comm]
omit [rime_earned.Ext] in
theorem choose_small : ∀ n ≤ 25, ∀ i ≤ 25, n.choose i ≤ 5200300 := by
  intro n hn i _
  exact (Nat.choose_le_choose i hn).trans ((Nat.choose_le_middle i 25).trans (by decide +kernel))
theorem choose_spec (n k : Usize) (hn : n.val ≤ 25) : groups.sets.choose n k ⦃ r => r.val = n.val.choose k.val ⦄ := by
  have := @usize_big
  unfold groups.sets.choose groups.sets.choose_loop
  simp only [lift, bind_tc_ok]
  step as ⟨e, he⟩
  have he : e.val = min k.val n.val := by rw [he, core.cmp.impls.OrdUsize.min_val]
  refine index_loop _ (fun i (o : Usize) => o.val = if k.val ≤ n.val then n.val.choose i else 0) _ _ _ _ (by simp) ?_ ?_ ?_
  · by_cases c : k.val ≤ n.val <;> simp [c]
  · intro i it it' o hi en h
    have b := choose_small n.val hn i.val (by omega)
    have b' : o.val ≤ 5200300 := by rw [h]; split_ifs <;> omega
    simp only [groups.sets.choose_loop.body, en, bind_tc_ok]
    step as ⟨i1, h1⟩
    have : o.val * i1.val ≤ 5200300 * 25 := Nat.mul_le_mul b' (by omega)
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨o', ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, h2, h3, h1, h]
    split_ifs
    · rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
    · simp
  · intro it it' o en h
    simp only [groups.sets.choose_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h, he]
    split_ifs with c
    · rw [min_eq_left c]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
theorem all_spec (n : Usize) (hn : n.val < 32) : groups.sets.all n ⦃ r => r.val = all n.val ⦄ := by
  unfold groups.sets.all
  refine spec_bind (one_shl n hn) fun i hi => ?_
  have := Nat.one_le_two_pow (n := n.val)
  step as ⟨r, hr⟩
  rw [hr, hi]; rfl
theorem members_spec (set : U32) : groups.sets.members set ⦃ r => nats r.val = members set.val ⦄ := by
  have := @usize_big
  unfold groups.sets.members groups.sets.members_loop
  refine spec_bind (ones_spec set) fun i _ => ?_
  simp only [lift, bind_tc_ok]
  refine index_loop _ (fun k (o : alloc.vec.Vec Usize) => nats o.val = (List.range k).filter set.val.testBit) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' o hj en h
    have hj : j.val < 32 := hj
    have lo : o.val.length ≤ j.val := by rw [← nats_length, h]; exact (List.length_filter_le ..).trans (by simp)
    simp only [groups.sets.members_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (bit_one set j hj) fun y hy => ?_
    rw [List.range_succ, List.filter_append, ← h]
    split_ifs with c
    · step as ⟨o', ho⟩
      exact ⟨_, rfl, by simp [ho, hy.1 c, nats]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [show ¬ _ from fun e => c (hy.2 e)]⟩
  · intro it it' o en h
    simp only [groups.sets.members_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem picked_spec (list pick : Slice Usize) (hl : ∀ u ∈ nats list.val, u < 32) (hp : ∀ a ∈ nats pick.val, a < list.val.length) :
    groups.sets.picked list pick ⦃ r => r.val = mask ((nats pick.val).map ((nats list.val)[·]!)) ⦄ := by
  unfold groups.sets.picked groups.sets.picked_loop
  refine index_loop _ (fun k (o : U32) => o.val = mask (((nats pick.val).take k).map ((nats list.val)[·]!))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro a it it' o ha en h
    have ha : a.val < pick.val.length := by simpa using ha
    have e := hp _ (get_mem (l := nats pick.val) (j := a.val) (by simpa using ha))
    simp only [groups.sets.picked_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (slice_index pick a ha) fun i hi => ?_
    rw [Picks.size_get, ← hi] at e
    refine spec_bind (slice_index list i e) fun u hu => ?_
    have eu : u.val = (nats list.val)[i.val]! := by rw [hu, Picks.size_get]
    refine spec_bind (one_shl u (eu ▸ hl _ (get_mem (by simpa using e)))) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [take_succ_get _ _ (by simpa using ha), Picks.size_get, ← hi, UScalar.val_or, h, hy, eu]
    simp [mask]
  · intro it it' o en h
    simp only [groups.sets.picked_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, List.take_of_length_le (by simp)]⟩
omit [rime_earned.Ext] in
theorem ordered_lists (Z k : ℕ) : ordered Z k = (Picks.lists (size Z) k).map fun x => mask (x.map ((members Z)[·]!)) := by
  have e : members Z = (List.range' 0 (size Z)).map ((members Z)[·]!) :=
    List.ext_getElem (by simp [size]) fun j h1 h2 => by simp [getElem!_pos, h1]
  rw [ordered]; conv_lhs => rw [e, Picks.subsets_map, List.map_map]
  rfl
theorem subsets_spec (set : U32) (k : Usize) (h : size set.val ≤ 25) : groups.sets.subsets set k ⦃ r => nats r.val = ordered set.val k.val ⦄ := by
  have := @usize_big
  unfold groups.sets.subsets groups.sets.subsets_loop
  refine spec_bind (members_spec set) fun list hl => ?_
  have ll : list.val.length = size set.val := by rw [← nats_length, hl]; rfl
  have ln : (alloc.vec.Vec.len list).val = size set.val := by simpa using ll
  refine spec_bind (choose_spec _ k (by omega)) fun c _ => spec_bind (Picks.first_spec k) fun p hp => ?_
  rw [ordered_lists]
  have top : (Picks.lists (size set.val) k.val).length ≤ 5200300 := by
    rw [Picks.lists_length]
    by_cases c : k.val ≤ 25
    · exact choose_small _ h _ c
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
  generalize hL : Picks.lists (size set.val) k.val = L at top
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec U32 × alloc.vec.Vec Usize × Bool => L.length + 1 - x.1.val.length)
    (fun x => nats x.1.val = (L.take x.1.val.length).map (fun x => mask (x.map ((members set.val)[·]!))) ∧
      L[x.1.val.length]? = if x.2.2 then some (nats x.2.1.val) else none) _ _ _ ?_ ⟨by simp [nats], ?_⟩
  · rintro ⟨o, q, more⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    unfold groups.sets.subsets_loop.body
    cases more
    · simp only [Bool.false_eq_true, if_false, List.getElem?_eq_none_iff] at h2 ⊢
      exact (spec_ok _).2 (show nats o.val = _ by rw [h1, List.take_of_length_le h2])
    · simp only [if_true] at h2 ⊢
      have lt : o.val.length < L.length := (List.getElem?_eq_some_iff.1 h2).1
      have mq := Picks.mem_lists (hL ▸ List.mem_of_getElem? h2)
      refine spec_bind (picked_spec _ _ (by rw [deref_val, hl]; exact fun u a => (mem_members.1 a).1)
        (by rw [deref_val, deref_val, ll]; exact mq.2.2)) fun y hy => ?_
      step as ⟨o', ho⟩
      simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
      refine spec_bind (Picks.next_spec _ (by omega) (k := k.val) (i := o.val.length) _ (by rw [ln, hL]; exact h2)) fun ⟨more, q'⟩ hq => ?_
      rw [ln, hL] at hq
      refine (spec_ok _).2 (And.intro ?_ (And.intro (by simpa [ho] using hq) (by simp [ho]; omega)))
      simp only [ho, nats_append, List.length_append, List.length_singleton, List.take_add_one, h2, List.map_append, ← h1]
      simp [nats, hy, ← hl]
  · simp only [with_capacity_val, List.length_nil, decide_eq_true_eq, ← hL, hp]
    split_ifs with c
    · exact Picks.lists_zero (by scalar_tac)
    · rw [List.getElem?_eq_none_iff, Picks.lists_length, Nat.choose_eq_zero_of_lt (by scalar_tac)]
omit [rime_earned.Ext] in section
/-- The place of the sublist of entries that pass g among the sublists of its length. -/
def idx (g : ℕ → Bool) (l : List ℕ) : ℕ := (subsets (l.filter g).length l).idxOf (l.filter g)
theorem idx_cons (g : ℕ → Bool) (a : ℕ) (l : List ℕ) (h : a ∉ l) : idx g (a :: l) =
    (if g a = true ∨ (l.filter g).length = 0 then 0 else l.length.choose ((l.filter g).length - 1)) + idx g l := by
  have mem : l.filter g ∈ subsets (l.filter g).length l := (Picks.mem_subsets _ _ _).2 ⟨List.filter_sublist, rfl⟩
  unfold idx
  by_cases c : g a = true
  · rw [List.filter_cons_of_pos c, List.length_cons, subsets, List.idxOf_append_of_mem (List.mem_map_of_mem mem), if_pos (.inl c),
      Nat.zero_add]
    generalize subsets _ l = S
    induction S with
    | nil => rfl
    | cons x S ih => simp [List.idxOf_cons, ih]
  · rw [List.filter_cons_of_neg c]
    obtain e | ⟨n, e⟩ : (l.filter g).length = 0 ∨ ∃ n, (l.filter g).length = n + 1 := by cases (l.filter g).length <;> simp
    · rw [if_pos (.inr e), e, List.length_eq_zero_iff.1 e]; simp [subsets]
    · rw [if_neg (by simp [c, e]), e, subsets, List.idxOf_append_of_notMem, List.length_map, Picks.subsets_length, Nat.add_sub_cancel]
      intro z
      obtain ⟨y, -, z⟩ := List.mem_map.1 z
      exact h (List.filter_sublist.subset (z ▸ List.mem_cons_self : a ∈ l.filter g))
theorem idxOf_mask (M : List ℕ) (hM : members (mask M) = M) : ∀ S : List (List ℕ), (∀ x ∈ S, members (mask x) = x) →
    (S.map mask).idxOf (mask M) = S.idxOf M
  | [], _ => rfl
  | x :: S, h => by
    have : (mask x == mask M) = (x == M) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨fun e => by rw [← h x List.mem_cons_self, e, hM], fun e => by rw [e]⟩
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, this, idxOf_mask M hM S fun y hy => h y (List.mem_cons_of_mem _ hy)]
theorem idx_eq {Z M : ℕ} (hM : M < 2 ^ 32) (hs : M &&& Z = M) : idx M.testBit (members Z) = (ordered Z (size M)).idxOf M := by
  have e : (members Z).filter M.testBit = members M := order_ext (fun _ _ => lt_asymm) ((members_sorted Z).filter _) (members_sorted M)
    fun u => by rw [List.mem_filter, mem_members, mem_members]; exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, sub_iff.1 hs u a.2⟩, a.2⟩⟩
  rw [idx, e, ordered, ← idxOf_mask (members M) (by rw [mask_members hM]) _ fun x hx => sub_members ((Picks.mem_subsets _ _ _).1 hx).1,
    mask_members hM]; rfl
end
theorem rank_spec (set sub : U32) (h : size set.val ≤ 25) (hs : sub.val &&& set.val = sub.val) :
    groups.sets.rank set sub ⦃ r => r.val = (ordered set.val (size sub.val)).idxOf sub.val ⦄ := by
  have := @usize_big
  have s32 : sub.val < 2 ^ 32 := sub.hBounds
  have e0 : ((members set.val).filter sub.val.testBit).length = size sub.val := by
    have := idx_eq s32 hs
    refine le_antisymm ((List.subperm_of_subset ((members_nodup _).filter _) fun u a => ?_).length_le) (size_le_of fun u a b => ?_)
    · rw [List.mem_filter, mem_members] at a; exact mem_members.2 ⟨a.1.1, a.2⟩
    · exact List.mem_filter.2 ⟨mem_members.2 ⟨a, sub_iff.1 hs u b⟩, b⟩
  have top : idx sub.val.testBit (members set.val) ≤ 5200300 := by
    rw [idx_eq s32 hs]
    exact List.idxOf_le_length.trans (by rw [ordered_length]; exact choose_small _ h _ ((size_mono hs).trans h))
  rw [← idx_eq s32 hs]
  unfold groups.sets.rank groups.sets.rank_loop
  refine spec_bind (members_spec set) fun list hl => spec_bind (ones_spec sub) fun c hc => ?_
  have ll : list.val.length = size set.val := by rw [← nats_length, hl]; rfl
  have ln : (alloc.vec.Vec.len list).val = size set.val := by simpa using ll
  simp only [lift, bind_tc_ok]
  refine index_loop _ (fun k (y : Usize × Usize) => y.1.val = (((members set.val).drop k).filter sub.val.testBit).length ∧
    y.2.val + idx sub.val.testBit ((members set.val).drop k) = idx sub.val.testBit (members set.val)) _ _ _ _ (by simp)
    ⟨by rw [hc.2, ← e0]; rfl, by simp⟩ ?_ ?_
  · rintro x it it' ⟨need, o⟩ hx en ⟨h1, h2⟩
    dsimp only at h1 h2
    have hx : x.val < (members set.val).length := by rw [ln] at hx; exact hx
    have cut := List.drop_eq_getElem_cons hx
    have nd := cut ▸ (members_nodup set.val).sublist (List.drop_sublist x.val _)
    have step := idx_cons sub.val.testBit _ _ (List.nodup_cons.1 nd).1
    rw [← cut, List.length_drop] at step
    rw [cut, List.filter_cons] at h1
    have sz : (members set.val).length = size set.val := rfl
    simp only [groups.sets.rank_loop.body, en, bind_tc_ok, lift, uncurry_apply_pair]
    by_cases c : need > 0#usize
    · have c' : 0 < need.val := c
      rw [if_pos c]
      refine spec_bind (vec_index list x (by omega)) fun u hu => ?_
      have eu : u.val = (members set.val)[x.val] := by rw [hu, ← Picks.size_get, hl, getElem!_pos]
      refine spec_bind (bit_one sub u (eu ▸ (mem_members.1 (List.getElem_mem hx)).1)) fun y hy => ?_
      rw [eu] at hy
      split_ifs with d
      · rw [if_pos (hy.1 d), List.length_cons] at h1
        rw [if_pos (.inl (hy.1 d))] at step
        step as ⟨n1, hn⟩
        exact ⟨_, rfl, by dsimp only; omega, by dsimp only; omega⟩
      · have d' : ¬ _ := fun e => d (hy.2 e)
        rw [if_neg d'] at h1
        rw [if_neg (by rintro (e | e); exacts [d' e, by omega]), ← h1] at step
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        refine spec_bind (choose_spec i5 i6 (by omega)) fun i7 e7 => ?_
        rw [e6, show i5.val = (members set.val).length - (x.val + 1) by omega] at e7
        step as ⟨o', ho⟩
        exact ⟨_, rfl, h1, by dsimp only; omega⟩
    · have c' : need.val = 0 := by scalar_tac
      rw [if_neg c, if_neg c]
      have z : (((members set.val).drop (x.val + 1)).filter sub.val.testBit).length = 0 := by
        rw [c'] at h1
        by_cases d : sub.val.testBit (members set.val)[x.val] = true
        · rw [if_pos d, List.length_cons] at h1; omega
        · rw [if_neg d] at h1; exact h1.symm
      rw [if_pos (.inr z)] at step
      exact (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only; omega⟩
  · rintro it it' ⟨need, o⟩ en ⟨_, h2⟩
    simp only [groups.sets.rank_loop.body, en, bind_tc_ok]
    rw [ln, List.drop_of_length_le (l := members set.val) (i := size set.val) (le_of_eq rfl)] at h2
    exact (spec_ok _).2 ⟨_, rfl, h2⟩
theorem run_spec (set : U32) (list : alloc.vec.Vec Usize) (hl : nats list.val = members set.val) (h z d w : Usize)
    (hz : z.val = size set.val ∧ 0 < z.val) (hh : h.val ≤ 32) (hw : w.val * d.val ≤ 2 ^ 10) :
    groups.sets.windows_loop0_loop0 ⟨0#usize, h⟩ list z d w 0#u32
      ⦃ r => r.val = mask ((List.range h.val).map fun x => (members set.val)[(w.val * d.val + x) % size set.val]!) ⦄ := by
  have := @usize_big
  have ll : list.val.length = size set.val := by rw [← nats_length, hl]; rfl
  unfold groups.sets.windows_loop0_loop0
  refine index_loop _ (fun k (o : U32) => o.val = mask ((List.range k).map fun x => (members set.val)[(w.val * d.val + x) % size set.val]!))
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro x it it' o hx en e
    simp only [groups.sets.windows_loop0_loop0.body, en, bind_tc_ok, lift]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have lt : i2.val < size set.val := by rw [e2, hz.1]; exact Nat.mod_lt _ (by omega)
    refine spec_bind (vec_index list i2 (by omega)) fun u hu => ?_
    have eu : u.val = (members set.val)[i2.val]! := by rw [hu, ← Picks.size_get, hl]
    refine spec_bind (one_shl u (eu ▸ (mem_members.1 (get_mem lt)).1)) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, e, hy, eu, e2, e1, e0, hz.1, List.range_succ]
    simp [mask]
  · intro it it' o en e
    simp only [groups.sets.windows_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e⟩
theorem windows_spec (set : U32) (h : Usize) (h0 : 0 < h.val ∧ h.val ≤ 32) : groups.sets.windows set h ⦃ r => nats r.val = windows h.val set.val ⦄ := by
  have := @usize_big
  have s32 : size set.val ≤ 32 := size_le set.hBounds
  unfold groups.sets.windows windows
  refine spec_bind (members_spec set) fun list hl => ?_
  have ll : list.val.length = size set.val := by rw [← nats_length, hl]; rfl
  have ln : (alloc.vec.Vec.len list).val = size set.val := by simpa using ll
  dsimp only
  split_ifs with a b b
  · simp [lift, nats, alloc.slice.Slice.into_vec]
  · exact absurd (ln ▸ a : size set.val ≤ h.val) b
  · exact absurd (show (alloc.vec.Vec.len list).val ≤ h.val from ln ▸ b) a
  refine spec_bind (gcd_spec _ h) fun d hd => ?_
  rw [ln] at hd
  have d0 : 0 < d.val := hd ▸ Nat.gcd_pos_of_pos_right _ h0.1
  have d1 : d.val ≤ 32 := (hd ▸ Nat.gcd_le_right _ h0.1 : d.val ≤ h.val).trans h0.2
  step as ⟨_, _⟩
  step as ⟨n, hn⟩
  rw [ln] at hn
  have n32 : n.val ≤ 32 := (hn ▸ Nat.div_le_self _ _ : n.val ≤ _).trans s32
  unfold groups.sets.windows_loop0
  rw [← hd, ← hn]
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => nats o.val = (List.range k).map fun w =>
    mask ((List.range h.val).map fun x => (members set.val)[(w * d.val + x) % size set.val]!)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro w it it' o hw en e
    have lo : o.val.length = w.val := by simpa using congrArg List.length e
    simp only [groups.sets.windows_loop0.body, en, bind_tc_ok]
    refine spec_bind (run_spec set list hl h _ d w ⟨ln, by omega⟩ h0.2 ((Nat.mul_le_mul (show w.val ≤ 32 by omega) d1).trans (by norm_num)))
      fun y hy => ?_
    step as ⟨o', ho⟩
    exact ⟨_, rfl, by rw [ho, nats_append, e, List.range_succ, List.map_append, List.map_singleton, ← hy]; rfl⟩
  · intro it it' o en e
    simp only [groups.sets.windows_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e⟩
omit [rime_earned.Ext] in
/-- The sets of h that hold i are those of h - 1 among the other parties, with i. -/
theorem holding_one (h3 : Three ρ) {i : ℕ} (hi : i < ρ.N) :
    holding ρ (2 ^ i) = (ordered (all ρ.N ^^^ 2 ^ i) (ρ.h - 1)).map (2 ^ i ||| ·) ∧ size (all ρ.N ^^^ 2 ^ i) ≤ 25 := by
  have := h3.nums
  have lt : all ρ.N < 2 ^ 32 := lt_of_bits fun u b => by rw [testBit_all, decide_eq_true_iff] at b; omega
  refine ⟨?_, size_le (n := 25) (lt_of_bits fun u b => ?_)⟩
  · rw [holding, filter_ordered (Y := all ρ.N ^^^ 2 ^ i) lt (sub_iff.2 fun u b => ?_) (by rw [size_pow (by omega)]; omega) fun u => ?_,
      size_pow (by omega)]
    · rw [Nat.testBit_two_pow, decide_eq_true_iff] at b; rw [testBit_all, ← b]; simpa using hi
    · rw [Nat.testBit_xor, testBit_all, Nat.testBit_two_pow]
      by_cases c : i = u <;> simp [c]
      omega
  · rw [Nat.testBit_xor, testBit_all, Nat.testBit_two_pow] at b
    by_cases c : i = u <;> simp [c] at b <;> omega
theorem holders_spec (h3 : Three ρ) (n h i : Usize) (hn : n.val = ρ.N) (hh : h.val = ρ.h) (hi : i.val < ρ.N) :
    groups.sets.holders n h i ⦃ r => nats r.val = holding ρ (2 ^ i.val) ⦄ := by
  have := h3.nums
  obtain ⟨e, sz⟩ := holding_one h3 hi
  unfold groups.sets.holders groups.sets.holders_loop
  refine spec_bind (all_spec n (by omega)) fun a ha => spec_bind (one_shl i (by omega)) fun b hb => ?_
  simp only [lift, bind_tc_ok]
  have h1 : 1 ≤ h.val := by omega
  clear this
  step as ⟨c, hc⟩
  have := h3.nums
  have ex : (a ^^^ b).val = all ρ.N ^^^ 2 ^ i.val := by rw [UScalar.val_xor, ha, hb, hn]
  refine spec_bind (subsets_spec _ c (ex ▸ sz)) fun o ho => ?_
  rw [ex, hc, hh] at ho
  rw [e, ← ho]
  refine spec_mono (fill_list (·.val) _ (fun j (u : U32) => u.val = 2 ^ i.val ||| (o.val[j]!).val) _ _ o (by simp) (by simp) ?_ ?_) ?_
  · intro x it it' s _ hx en hl _ h2
    have hx : x.val < s.val.length := by rw [hl]; simpa using hx
    simp only [groups.sets.holders_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (one_shl i (by omega)) fun y hy => spec_bind (Signed.vec_write s x hx) fun ⟨u, back⟩ ⟨hu, hback⟩ => ?_
    exact (spec_ok _).2 ⟨_, u ||| y, by rw [UScalar.val_or, hy, hu, h2 _ (.inr le_rfl), Nat.or_comm], hback _, rfl⟩
  · intro it it' s en
    simp [groups.sets.holders_loop.body, en]
  · rintro r ⟨hl, h1, -⟩
    refine List.ext_getElem (by simp [hl]) fun j a b => ?_
    have hj : j < o.val.length := by simpa using b
    have := h1 j (by simp) (by simpa using hj)
    rw [getElem!_pos _ j (by omega), getElem!_pos _ j hj] at this
    simpa [nats] using this
end Refine.RimeEarned.Groups
