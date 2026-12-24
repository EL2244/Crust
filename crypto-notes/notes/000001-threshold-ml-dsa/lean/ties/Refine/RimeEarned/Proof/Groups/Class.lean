import Refine.RimeEarned.Proof.Groups.Class.Loops
/-! # The calls of class.rs -/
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
variable {x : groups.class.Class}
abbrev Line := Array Usize 3#usize × Array U64 9#usize × Array (Array I64 3#usize) 2#usize
/-- A line of the table, as numbers. -/
def view (e : Line) : List ℕ × List ℕ × List (List ℤ) := (nats e.1.val, nats e.2.1.val, e.2.2.val.map (ints ·.val))
def table : List (List ℕ × List ℕ × List (List ℤ)) :=
  [([7, 10, 2], [18520, 18520, 52380, 8728, 0, 0, 0, 0, 0], [[466034, 0, 0], [699051, 0, 0]]),
   ([7, 10, 3], [19780, 16220, 18130, 19470, 0, 0, 0, 0, 0], [[484635, 90956, 118835], [684180, 0, 153005]]),
   ([13, 19, 2], [54660, 109400, 772900, 515300, 772900, 154600, 51530, 0, 0], [[133055, 0, 0], [199656, 0, 0]]),
   ([13, 19, 3], [56690, 93060, 247700, 1101000, 825200, 110100, 55010, 0, 0], [[136320, 13826, 15738], [190488, 0, 21049]]),
   ([17, 25, 3], [91680, 201200, 738800, 4969000, 6211000, 1657000, 2485000, 709800, 29580], [[79107, 6154, 6771], [110274, 0, 9140]]),
   ([17, 25, 4], [84200, 184800, 678500, 1318000, 6587000, 2635000, 2635000, 188200, 94090], [[79102, 6155, 6771], [110269, 0, 9141]]),
   ([17, 25, 5], [79950, 175500, 644200, 1251000, 1399000, 5594000, 2797000, 799100, 99890], [[79095, 6158, 6771], [110259, 0, 9142]])]
theorem table_eq : groups.class.TABLE.val.map view = table := by unfold groups.class.TABLE; rfl
omit [rime_earned.Ext] in
theorem three : ∀ l : List Usize, l.length = 3 → nats l = [(l[0]!).val, (l[1]!).val, (l[2]!).val]
  | [_, _, _], _ => rfl
/-- The last line with this name. -/
def found (ρ : Row) : Option (List ℕ × List ℕ × List (List ℤ)) :=
  (List.range' 0 7).foldl (fun o a => if table[a]!.1 = [ρ.T, ρ.N, ρ.h] then some table[a]! else o) none
theorem line_spec {r : params.Row} (h : IsRow r ρ) : groups.class.line r ⦃ o => o.map view = found ρ ⦄ := by
  unfold groups.class.line groups.class.line_loop
  simp only [lift, bind_tc_ok]
  have l7 : (Slice.len groups.class.TABLE.to_slice).val = 7 := by simp
  refine spec_mono (fold_loop _ (Option.map view) (fun o a => if table[a]!.1 = [ρ.T, ρ.N, ρ.h] then some table[a]! else o)
    (fun _ _ => True) _ _ none (by simp) trivial ?_ ?_) fun o ho => by rw [ho.1, l7]; rfl
  · intro a it it' o _ ha en _
    rw [l7] at ha
    simp only [groups.class.line_loop.body, en, bind_tc_ok]
    have et : table[a.val]! = view groups.class.TABLE.val[a.val]! := by
      rw [← table_eq, getElem!_pos _ _ (by simpa using ha), getElem!_pos _ _ (by simpa using ha), List.getElem_map]
    refine spec_bind (array_index _ a (by simpa using ha)) fun ⟨nm, al, ga⟩ e => ?_
    rw [← e] at et
    have en := three nm.val (by simp)
    have key : table[a.val]!.1 = [ρ.T, ρ.N, ρ.h] ↔ nm.val[0]! = r.t ∧ nm.val[1]! = r.n ∧ nm.val[2]! = r.h := by
      rw [et, view, en, ← h.t, ← h.n, ← h.h]
      simp only [List.cons.injEq, and_true, UScalar.eq_equiv]
    refine spec_bind (array_index nm 0#usize (by simp)) fun i0 e0 => ?_
    by_cases c0 : i0 = r.t
    · rw [if_pos c0]
      refine spec_bind (array_index nm 1#usize (by simp)) fun i1 e1 => ?_
      by_cases c1 : i1 = r.n
      · rw [if_pos c1]
        refine spec_bind (array_index nm 2#usize (by simp)) fun i2 e2 => ?_
        by_cases c2 : i2 = r.h
        · rw [if_pos c2]
          refine spec_bind (array_index _ a (by simpa using ha)) fun t e' => (spec_ok _).2 ⟨_, rfl, ?_, trivial⟩
          rw [if_pos (key.2 ⟨e0.symm.trans c0, e1.symm.trans c1, e2.symm.trans c2⟩), et, e', ← e]; rfl
        · rw [if_neg c2]
          exact (spec_ok _).2 ⟨_, rfl, (if_neg fun q => c2 (e2.trans (key.1 q).2.2)).symm, trivial⟩
      · rw [if_neg c1]
        exact (spec_ok _).2 ⟨_, rfl, (if_neg fun q => c1 (e1.trans (key.1 q).2.1)).symm, trivial⟩
    · rw [if_neg c0]
      exact (spec_ok _).2 ⟨_, rfl, (if_neg fun q => c0 (e0.trans (key.1 q).1)).symm, trivial⟩
  · intro it it' o en
    unfold groups.class.line_loop.body
    simp [en]
omit [rime_earned.Ext] in
set_option synthInstance.maxSize 4096 in
theorem found_facts (h : Three ρ) : (found ρ).isSome ∧ ∀ e ∈ found ρ, (∀ z < m ρ, e.2.1[z]! = (line (ρ.T, ρ.N, ρ.h)).1[z]!) ∧
    ∀ s < 2, let n := if s = 0 then ρ.T else ρ.N; (e.2.2[s]!)[0]! * (ρ.den * bar ρ : ℕ) = many ρ n 2 2 ∧
      (e.2.2[s]!)[1]! * (ρ.den * bar ρ : ℕ) = many ρ n 3 2 ∧ (e.2.2[s]!)[2]! * (ρ.den * bar ρ : ℕ) = many ρ n 3 3 := by
  have : ∀ ρ ∈ rows, ρ.kind = .groups → (found ρ).isSome ∧ ∀ e ∈ found ρ, (∀ z < m ρ, e.2.1[z]! = (line (ρ.T, ρ.N, ρ.h)).1[z]!) ∧
    ∀ s < 2, (e.2.2[s]!)[0]! * (ρ.den * bar ρ : ℕ) = many ρ (if s = 0 then ρ.T else ρ.N) 2 2 ∧
      (e.2.2[s]!)[1]! * (ρ.den * bar ρ : ℕ) = many ρ (if s = 0 then ρ.T else ρ.N) 3 2 ∧
      (e.2.2[s]!)[2]! * (ρ.den * bar ρ : ℕ) = many ρ (if s = 0 then ρ.T else ρ.N) 3 3 := by decide +kernel
  exact this ρ h.mem h.kind
omit [rime_earned.Ext] in
theorem ints_get (l : List I64) (i : ℕ) : (ints l)[i]! = (l[i]!).val := by
  simp only [ints, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl
theorem class_of_spec {r : params.Row} (h : IsRow r ρ) :
    groups.class.Class.of r ⦃ o => if ρ.kind = .groups then ∃ c, o = some c ∧ IsClass c ρ else o = none ⦄ := by
  unfold groups.class.Class.of
  rw [ne_of_eq _ (kind_eq r.kind .Groups), bind_tc_ok, h.kind]
  by_cases k : ρ.kind = .groups
  swap
  · rw [if_pos (by simp [kind, k])]
    exact (spec_ok _).2 (by rw [if_neg k])
  rw [if_neg (by simp [kind, k])]
  obtain ⟨f1, f2⟩ := found_facts ⟨h.1, k⟩
  refine spec_bind (line_spec h) fun o ho => ?_
  rw [← ho] at f1 f2
  obtain ⟨⟨nm, al, ga⟩, rfl⟩ := Option.isSome_iff_exists.1 (by simpa using f1 : o.isSome)
  obtain ⟨g1, g2⟩ := f2 _ rfl
  have eg (s j : ℕ) (hs : s < 2) : ((view (nm, al, ga)).2.2[s]!)[j]! = ((ga.val[s]!).val[j]!).val := by
    rw [view, getElem!_pos (ga.val.map _) s (by simp; omega), List.getElem_map, ints_get, getElem!_pos ga.val s (by simp; omega)]
  simp only [branch_some, bind_tc_ok]
  step as ⟨r', hr⟩
  subst hr
  have pre {w} : Pre ⟨r', al, w⟩ ρ := ⟨h, k⟩
  have a0 := g2 0 (by omega)
  have a1 := g2 1 (by omega)
  simp only [eg 0 _ (by omega), eg 1 _ (by omega), if_true, one_ne_zero, if_false, ← h.t, ← h.n] at a0 a1
  refine spec_bind (array_index ga 0#usize (by simp)) fun γ eγ => ?_
  refine spec_bind (solve_spec pre r'.t (.inl h.t) γ (eγ ▸ a0.1) (eγ ▸ a0.2.1) (eγ ▸ a0.2.2)) fun _ ⟨w0, e0, p0⟩ => ?_
  subst e0
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (array_index ga 1#usize (by simp)) fun δ eδ => ?_
  refine spec_bind (solve_spec pre r'.n (.inr h.n) δ (eδ ▸ a1.1) (eδ ▸ a1.2.1) (eδ ▸ a1.2.2)) fun _ ⟨w1, e1, p1⟩ => ?_
  subst e1
  simp only [branch_some, bind_tc_ok]
  refine (spec_ok _).2 ?_
  rw [if_pos k]
  refine ⟨_, rfl, h, k, fun z hz => (nats_get _ z).symm.trans (g1 z hz), fun s hs z hz j hj => ?_⟩
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · rw [if_pos rfl, ← h.t]; exact p0 z hz j hj
  · rw [if_neg (by omega), ← h.n]; exact p1 z hz j hj
theorem clone_array {T : Type} {N : Usize} (i : core.clone.Clone T) (hc : ∀ y, i.clone y = ok y) (a : Array T N) :
    core.array.CloneArray.clone i a = ok a := by
  obtain ⟨a', e, e'⟩ := spec_imp_exists (core.array.CloneArray.clone_spec i a fun y _ => hc y)
  rw [e, ← e']
theorem class_clone (x : groups.class.Class) : groups.class.Class.Insts.CoreCloneClone.clone x = ok x := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists (row_clone_spec x.row)
  unfold groups.class.Class.Insts.CoreCloneClone.clone
  rw [e, clone_array core.clone.CloneU64 fun _ => rfl, clone_array _ (clone_array _ (clone_array core.clone.CloneI64 fun _ => rfl))]
  simp only [bind_tc_ok]
theorem class_t (h : IsClass x ρ) : groups.class.Class.t x ⦃ r => r.val = ρ.T ⦄ := h.pre.t
theorem class_n (h : IsClass x ρ) : groups.class.Class.n x ⦃ r => r.val = ρ.N ⦄ := h.pre.n
theorem class_h (h : IsClass x ρ) : groups.class.Class.h x ⦃ r => r.val = ρ.h ⦄ := h.pre.h
theorem class_m (h : IsClass x ρ) : groups.class.Class.m x ⦃ r => r.val = m ρ ⦄ := h.pre.m
theorem class_small (h : IsClass x ρ) : groups.class.Class.small x ⦃ r => r.val = 3 ⦄ := h.pre.small
theorem class_l (h : IsClass x ρ) : groups.class.Class.l x ⦃ r => r.val = 7 ⦄ := h.pre.l
theorem class_polys (h : IsClass x ρ) : groups.class.Class.polys x ⦃ r => r.val = 15 ⦄ := h.pre.polys
theorem class_seeds (h : IsClass x ρ) : groups.class.Class.seeds x ⦃ r => r.val = seeds ρ ⦄ := h.pre.seeds
theorem class_bar (h : IsClass x ρ) : groups.class.Class.kappa_bar x ⦃ r => r.val = bar ρ ⦄ := h.pre.bar
theorem class_weights (h : IsClass x ρ) (n : Usize) (hn : n.val = ρ.T ∨ n.val = ρ.N) : groups.class.Class.impl.weights x n
    ⦃ w => ∀ z < 9, ∀ j < 3, ((w.val[z]!).val[j]!).val = W ρ n.val (z + 1) (j + 1) ⦄ := by
  have := h.three.ranges
  unfold groups.class.Class.impl.weights
  refine spec_bind h.pre.t fun t ht => ?_
  simp only [lift, bind_tc_ok]
  have e : (core.convert.num.FromUsizeBool.from (n != t)).val = if n.val = ρ.T then 0 else 1 := by
    rw [bool_size, ← ht]
    by_cases c : n = t
    · simp [c]
    · rw [if_neg fun q => c (UScalar.eq_of_val_eq q)]; simp [c]
  refine spec_mono (array_index _ _ (by rw [e]; split_ifs <;> simp)) fun w hw z hz j hj => ?_
  rw [hw, h.weights _ (by rw [e]; split_ifs <;> omega) z hz j hj, e]
  by_cases c : n.val = ρ.T
  · rw [if_pos c, if_pos rfl, c]
  · rw [if_neg c, if_neg (by omega), hn.resolve_left c]
/-- The numbers of the size z in cd. -/
def numbers (ρ : Row) (z : ℕ) : Bytes := le 8 (steps ρ z).1 ++ le 8 (steps ρ z).2 ++
  [ρ.T, ρ.N].flatMap fun n => [1, 2, 3].flatMap fun j => le 8 (W ρ n z j % 2 ^ 64).toNat
theorem put_size_spec (h : IsClass x ρ) (z : Usize) (hz : 1 ≤ z.val ∧ z.val ≤ m ρ) (out : alloc.vec.Vec U8) (ho : out.length ≤ 2 ^ 10) :
    groups.class.Class.put_size x z out ⦃ r => bytes r.val = bytes out.val ++ numbers ρ z.val ∧ r.length = out.length + 64 ⦄ := by
  have := h.three.ranges
  unfold groups.class.Class.put_size
  refine spec_bind (class_steps h z hz) fun a ha => spec_bind (array_index a 0#usize (by simp)) fun u hu => ?_
  refine spec_bind (put_spec out u (by omega)) fun o1 ⟨b1, l1⟩ => spec_bind (class_steps h z hz) fun a' ha' => ?_
  refine spec_bind (array_index a' 1#usize (by simp)) fun v hv => spec_bind (put_spec o1 v (by omega)) fun o2 ⟨b2, l2⟩ => ?_
  unfold groups.class.Class.put_size_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.length = o2.length + 8 * k ∧ bytes r.val = bytes o2.val ++
    (List.range k).flatMap fun y => le 8 (W ρ (if y / 3 = 0 then ρ.T else ρ.N) z.val (y % 3 + 1) % 2 ^ 64).toNat) _ _ _ _
    (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro y it it' r hy en ⟨h1, h2⟩
    have hy : y.val < 6 := hy
    simp only [groups.class.Class.put_size_loop.body, en, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    refine spec_bind (array_index _ i (by simp; omega)) fun _ _ => ?_
    step as ⟨i2, hi2⟩
    refine spec_bind (array_index _ i (by simp; omega)) fun w _ => spec_bind (array_index w i1 (by simp; omega)) fun _ _ => ?_
    refine spec_bind (array_index _ i (by simp; omega)) fun w1 e1 => entry_read w1 i1 i2 (by omega) (by omega) _ fun c ec => ?_
    rw [entry, e1, h.weights _ (by omega) _ (by omega) _ (by omega), hi, hi1, hi2, Nat.sub_add_cancel hz.1] at ec
    refine spec_bind (put_spec r _ (by omega)) fun r' ⟨c1, c2⟩ => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [c1, h2, List.range_succ, List.flatMap_append, List.append_assoc, IScalar.hcast_val_eq, ec]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  · rintro it it' r en ⟨h1, h2⟩
    simp only [groups.class.Class.put_size_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by have : r.length = o2.length + 8 * 6 := h1; omega⟩
    rw [h2, b2, b1, hu, hv, numbers, ← ha.1, ← ha'.2]
    simp [List.range_succ]
theorem class_digest (h : IsClass x ρ) : groups.class.Class.digest x ⦃ a => bytes a.val = cd ρ ⦄ := by
  have := h.three.ranges
  have := @usize_big
  unfold groups.class.Class.digest
  refine spec_bind h.pre.h fun a ha => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (put_spec _ _ (by simp)) fun o1 ⟨b1, l1⟩ => spec_bind prime_val fun p hp => ?_
  have l1 : o1.length = 8 := by simpa using l1
  refine spec_bind (put_spec o1 _ (by omega)) fun o2 ⟨b2, l2⟩ => spec_bind h.pre.m fun mm hm => ?_
  step as ⟨e, he⟩
  have loop : groups.class.Class.digest_loop ⟨1#usize, e⟩ x o2 ⦃ r => r.length ≤ 2 ^ 10 ∧
      bytes r.val = bytes o2.val ++ (List.range' 1 (m ρ)).flatMap (numbers ρ) ⦄ := by
    unfold groups.class.Class.digest_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec U8) => 1 ≤ k ∧ r.length = 16 + 64 * (k - 1) ∧
      bytes r.val = bytes o2.val ++ (List.range' 1 (k - 1)).flatMap (numbers ρ)) _ _ _ _ (by simp; omega) ⟨by simp, show o2.length = 16 by omega, by simp⟩ ?_ ?_
    · rintro z it it' r hz en ⟨h1, h2, h3⟩
      simp only [groups.class.Class.digest_loop.body, en, bind_tc_ok]
      refine spec_bind (put_size_spec h z (by omega) r (by omega)) fun r' ⟨c1, c2⟩ => (spec_ok _).2 ⟨_, rfl, by omega, by omega, ?_⟩
      rw [c1, h3, Nat.add_sub_cancel, List.append_assoc]
      conv_rhs => rw [show z.val = z.val - 1 + 1 by omega, List.range'_concat, List.flatMap_append]
      simp [show 1 + (z.val - 1) = z.val by omega]
    · rintro it it' r en ⟨-, h2, h3⟩
      simp only [groups.class.Class.digest_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [h3, he, hm, Nat.add_sub_cancel]⟩
  refine spec_bind loop fun r ⟨r1, r2⟩ => ?_
  refine spec_bind (hx_spec _ "class" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => ?_
  refine spec_bind (record_spec h.row) fun v ⟨v1, v2⟩ => spec_bind (h0.part _ (by simp at v2 ⊢; omega)) fun x1 h1 => ?_
  refine spec_bind (h1.part _ (by simp)) fun x2 h2 => spec_bind (h2.part _ (by simp at r1 ⊢; omega)) fun x3 h3 => ?_
  refine spec_mono h3.public fun d hd => ?_
  rw [hd, deref_val, deref_val, v1, r2, b2, b1, usize_cast_u64, ha, show (core.convert.num.FromU64U32.from p).val = p.val by simp, hp]
  rfl
end Refine.RimeEarned.Groups
