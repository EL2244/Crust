import Refine.MoulinUnaided.Proof.Program.Carry
/-! # mac::link_keys -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable [Ext] {V : View} {R : Run} {p : program.Program} {ls ms : List Lab} {h c n w m : ℕ} {ρ : ℕ → RowId}
  {S : mac.Placed} {sets : List mac.Placed} {v : program.Wires} {X : ℕ → Lin} {k : Kind}

abbrev Triple := Array U32 3#usize
/-- The entry names a set, a row of it and a later place of that row, which lies at v. -/
def Entry (k : Kind) (v : ℕ) (a : Triple) : Prop := ∃ n w ρ u, (setsOf k)[a.val[0]!.val]? = some (n, w, ρ) ∧ a.val[1]!.val < n ∧
  0 < u ∧ u < span k w ∧ a.val[2]!.val = span k w * a.val[1]!.val + u ∧ k.rowAt (ρ a.val[1]!.val) u = v
/-- The table has an entry at each place of D, and no false entry. -/
def Table (k : Kind) (t : List Triple) (D : ℕ → Prop) : Prop :=
  t.length = 16384 * k.stacks ∧ ∀ v < t.length, t[v]!.val[0]!.val = U32.max ∧ ¬ D v ∨ Entry k v t[v]!
theorem Table.weaken {t D D'} (a : Table k t D) (e : ∀ v, D' v → D v) : Table k t D' :=
  ⟨a.1, fun v hv => (a.2 v hv).imp (fun b => ⟨b.1, mt (e v) b.2⟩) id⟩
theorem Table.set {t D v x} (a : Table k t D) (e : Entry k v x) : Table k (t.set v x) fun y => D y ∨ y = v := by
  refine ⟨by rw [List.length_set, a.1], fun y hy => ?_⟩
  rw [List.length_set] at hy
  rw [get_set]
  split
  · rename_i b; exact .inr (b.1 ▸ e)
  · rename_i b; exact (a.2 y hy).imp (fun d => ⟨d.1, fun z => z.elim d.2 fun z => b ⟨z.symm, z ▸ hy⟩⟩) id
theorem span_iff {u : ℕ} : u < span k w ↔ k.c * u < w := by
  unfold span; rcases c_cases k with e | e <;> rw [e] <;> omega
theorem lt_of_span {u : ℕ} (hu : u < span k w) : u < w := by
  rw [span_iff] at hu; rcases c_cases k with e | e <;> rw [e] at hu <;> omega
/-- The later places of the rows of one set, and of all sets below a number. -/
def Later₁ (k : Kind) (n w : ℕ) (ρ : ℕ → RowId) (v : ℕ) : Prop := ∃ r < n, ∃ u, 0 < u ∧ u < span k w ∧ k.rowAt (ρ r) u = v
def LaterIn (k : Kind) (j v : ℕ) : Prop := ∃ j' < j, ∃ n w ρ, (setsOf k)[j']? = some (n, w, ρ) ∧ Later₁ k n w ρ v
theorem enter_later_spec (hk : k.Valid) (a : Sited k S n w ρ) {j : Usize} (hj : (setsOf k)[j.val]? = some (n, w, ρ))
    {t : Slice Triple} {D} (ht : Table k t.val D) :
    S.enter_later j t ⦃ y => Table k y.val fun v => D v ∨ Later₁ k n w ρ v ⦄ := by
  have rows := a.rows; have few := a.rows_small hk
  have jl : j.val < 130 := (List.getElem?_eq_some_iff.1 hj).1.trans_le (sets_few hk)
  unfold mac.Placed.enter_later mac.Placed.enter_later_loop0
  refine index_loop _ (fun r (y : Slice Triple) => Table k y.val fun v => D v ∨ Later₁ k r w ρ v) _ _ _ _ (by simp)
    (ht.weaken fun v b => b.elim id fun ⟨_, b, _⟩ => absurd b (Nat.not_lt_zero _)) ?_ ?_
  · intro r it it' t1 hr e b
    rw [rows] at hr
    have sp : 0 < span k w := (span_lt (k := k) (a.size_pos hr)).1.trans_le' (Nat.zero_le _)
    simp only [mac.Placed.enter_later_loop0.body, e, bind_tc_ok]
    refine spec_bind (nats_index a.starts (by omega)) fun i hi => ?_
    have top := nats_get a.starts (i := r.val + 1) (by omega)
    have := S.starts.val[r.val + 1]!.hBounds
    rw [Nat.mul_succ] at top
    refine spec_bind (U32.add_spec (by scalar_tac)) fun i1 h1 => ?_
    step as ⟨i2, h2⟩
    refine spec_bind (nats_index a.starts (by omega)) fun i3 h3 => ?_
    have h1 : i1.val = span k w * r.val + 1 := by rw [h1, hi]; rfl
    rw [h2, Nat.mul_succ] at h3
    unfold mac.Placed.enter_later_loop0_loop0
    refine spec_bind (span_loop steps32 _ (fun o (y : Slice Triple) => Table k y.val fun v => (D v ∨ Later₁ k r w ρ v) ∨
        ∃ u, 0 < u ∧ span k w * r.val + u < o ∧ k.rowAt (ρ r) u = v)
      (fun y => Table k y.val fun v => D v ∨ Later₁ k (r.val + 1) w ρ v) _ _ _
      (b.weaken fun v z => z.elim id fun ⟨_, _, _, _⟩ => by omega) ?_ ?_) fun y hy => spec.ret ⟨y, rfl, hy⟩
    · intro o jt jt' t2 lo hi' e' b2
      have hu : o.val - span k w * r.val < span k w := by omega
      have at' := a.place_at hr hu
      rw [show span k w * r.val + (o.val - span k w * r.val) = o.val by omega] at at'
      have lane := (MoulinUnaided.Proof.Placing.row_lane hk (j := 0) (u := o.val - span k w * r.val) (a.uses r hr).1
        (by rw [(a.uses r hr).2]; exact span_iff.1 hu) ⟨by omega, fun _ => by omega⟩).1
      simp only [mac.Placed.enter_later_loop0_loop0.body, e', bind_tc_ok, Std.lift]
      refine spec_bind (index_at _ (by rw [castSize, nats_len a.places]; have := a.slot_lt hr hu; omega)) fun x hx => ?_
      rw [castSize] at hx
      have xv : (UScalar.cast .Usize x).val = k.rowAt (ρ r) (o.val - span k w * r.val) := by rw [castSize, hx, at']
      refine spec_bind (Slice.update_spec _ _ _ (show _ < t2.val.length by rw [xv, b2.1]; exact Nat.lt_mul_of_div_lt lane (by omega) |>.trans_eq (Nat.mul_comm _ _))) fun t3 h4 => spec.ret (.inl ⟨t3, rfl, ?_⟩)
      have c0 := cast32 (x := j) (by omega); have c1 := cast32 (x := r) (by omega)
      have := b2.set (v := (UScalar.cast .Usize x).val) (x := Array.make 3#usize [UScalar.cast .U32 j, UScalar.cast .U32 r, o])
        ⟨n, w, ρ, o.val - span k w * r.val, by show (setsOf k)[(UScalar.cast .U32 j).val]? = _; rw [c0, hj], by show (UScalar.cast .U32 r).val < n; omega,
          by omega, hu, by show o.val = _ * (UScalar.cast .U32 r).val + _; rw [c1]; omega,
          by show k.rowAt (ρ (UScalar.cast .U32 r).val) _ = _; rw [c1, xv]⟩
      rw [show t3.val = _ by rw [h4, Slice.set_val_eq]]
      refine this.weaken fun v z => ?_
      rcases z with z | ⟨u, u0, u1, u2⟩
      · exact .inl (.inl z)
      · by_cases q : span k w * r.val + u = o.val
        · exact .inr (by rw [xv, ← u2]; congr 1; omega)
        · exact .inl (.inr ⟨u, u0, by omega, u2⟩)
    · intro jt jt' t2 e' b2
      simp only [mac.Placed.enter_later_loop0_loop0.body, e', bind_tc_ok]
      refine spec.ret ⟨_, rfl, b2.weaken fun v z => ?_⟩
      rcases z with z | ⟨r', hr', u, u0, u1, u2⟩
      · exact .inl (.inl z)
      · by_cases q : r' = r.val
        · exact .inr ⟨u, u0, by omega, q ▸ u2⟩
        · exact .inl (.inr ⟨r', by omega, u, u0, u1, u2⟩)
  · intro it it' t1 e b
    simp only [mac.Placed.enter_later_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, rows ▸ b⟩
theorem laterAt_eq (hk : k.Valid) {r : RowId} {u : Fin r.size} (h1 : r.Uses k) (h2 : 0 < u.val) (h3 : k.c * u.val < r.size) :
    laterAt k (k.rowAt r u) = some ⟨r, u⟩ := by
  rcases e : laterAt k (k.rowAt r u) with _ | ⟨r', u'⟩
  · unfold laterAt at e
    split at e
    · cases e
    · rename_i z; exact absurd ⟨⟨r, u⟩, h1, h2, h3, rfl⟩ z
  · obtain ⟨a, -, b, d⟩ := Ord.laterAt_spec e
    dsimp only at a b d
    obtain ⟨rfl, e'⟩ := MoulinUnaided.Proof.Placing.row_inj hk a b h1 h3 d
    rw [Fin.ext e']
/-- The entry at a place names the row that the model has there. -/
structure Named (V : View) (sets : List mac.Placed) (ls : List Lab) (a : Triple) (x : Σ r : RowId, Fin r.size)
    (n w : ℕ) (ρ : ℕ → RowId) (u : ℕ) : Prop where
  set : (setsOf V.k)[a.val[0]!.val]? = some (n, w, ρ)
  row : a.val[1]!.val < n
  pos : 0 < u
  lt : u < span V.k w
  own : a.val[2]!.val = span V.k w * a.val[1]!.val + u
  eq : x = ⟨ρ a.val[1]!.val, .ofNat _ u⟩
theorem Entry.named (hk : V.k.Valid) (A : AllCarried V sets ls) {v : ℕ} {a : Triple} (e : Entry V.k v a) :
    ∃ x n w ρ u, laterAt V.k v = some x ∧ Named V sets ls a x n w ρ u := by
  obtain ⟨n, w, ρ, u, e0, e1, e2, e3, e4, e5⟩ := e
  obtain ⟨use, size⟩ := (A.get e0).2.uses _ e1
  have uv : (Fin.ofNat (ρ a.val[1]!.val).size u).val = u := Nat.mod_eq_of_lt (size ▸ lt_of_span e3)
  refine ⟨_, n, w, ρ, u, ?_, e0, e1, e2, e3, e4, rfl⟩
  rw [← e5, ← laterAt_eq hk use (by omega) (by rw [uv, size]; exact span_iff.1 e3), uv]
theorem Table.cases (hk : V.k.Valid) (A : AllCarried V sets ls) {t} (a : Table V.k t (LaterIn V.k sets.length)) {v : ℕ}
    (hv : v < t.length) : t[v]!.val[0]!.val = U32.max ∧ laterAt V.k v = none ∨
      t[v]!.val[0]!.val ≠ U32.max ∧ ∃ x n w ρ u, laterAt V.k v = some x ∧ Named V sets ls t[v]! x n w ρ u := by
  rcases a.2 v hv with ⟨b, d⟩ | b
  · refine .inl ⟨b, Option.eq_none_iff_forall_ne_some.2 fun x hx => d ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := Ord.laterAt_spec hx
    obtain ⟨n, w, ρ, r, hr, e, e'⟩ := row_in_set h1
    refine ⟨_, (A.get e).1, n, w, ρ, e, r, hr, x.2, h2, span_iff.2 ?_, by rw [e', h4]⟩
    rw [← ((A.get e).2.uses r hr).2, e']; exact h3
  · obtain ⟨x, n, w, ρ, u, d⟩ := b.named hk A
    have := (List.getElem?_eq_some_iff.1 d.2.set).1.trans_le (sets_few hk)
    exact .inr ⟨by rw [U32.max_eq]; omega, x, n, w, ρ, u, d⟩
instance : Inhabited (Σ r : RowId, Fin r.size) := ⟨⟨.tag, RowId.tag.first⟩⟩
/-- Key number i % 3 of the later place number i / 3. -/
def linkMask (k : Kind) (i : ℕ) : Mask := .key (later k)[i / 3]!.1 (later k)[i / 3]!.2 (.ofNat _ i)
theorem links_eq (k : Kind) : links k = ties (3 * (later k).length) (linkMask k) := by
  have e : later k = (List.range (later k).length).map fun i => (later k)[i]! :=
    List.ext_getElem (by simp) fun i h _ => by simp [List.getElem?_eq_getElem h]
  have len := flatMap_len (c := 3) (fun i => (List.finRange 3).map fun l => Lab.tie (.key (later k)[i]!.1 (later k)[i]!.2 l))
    (fun _ => rfl) (later k).length
  rw [links, e, List.flatMap_map, ← e]
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < 3 * (later k).length
  · rw [ties_at hi, ← Nat.div_add_mod i 3, flatMap_get _ (c := 3) (fun _ => rfl) (by omega) (by omega), Nat.div_add_mod, linkMask,
      Ord.ofNat_eq (a := i) ⟨i % 3, by omega⟩ rfl]
    simp [List.getElem?_eq_getElem (show i % 3 < (List.finRange 3).length by simp; omega)]
  · rw [List.getElem?_eq_none (by rw [len]; omega), List.getElem?_eq_none (by rw [ties_len]; omega)]
theorem key_inj {a b : RowId} {i j : ℕ} {l l' : Fin 3} (hi : i < a.size) (hj : j < b.size)
    (e : Mask.key a (.ofNat _ i) l = .key b (.ofNat _ j) l') : a = b ∧ i = j ∧ l = l' := by
  injection e with e1 e2 e3
  subst e1
  have := congrArg Fin.val (eq_of_heq e2)
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact ⟨rfl, this, e3⟩
/-- The note of the three links of one later place. -/
theorem set_link_spec (a : Carried V S n w ρ ls) {r u : ℕ} (hr : r < n) (hu : u < span V.k w) {own x : Usize}
    (ho : own.val = span V.k w * r + u) (hx : x.val = next V ls) (small : next V ls < 2 ^ 32)
    (hl : ∀ j, Lab.tie (.key (ρ r) (.ofNat _ u) j) ∉ ls) : S.set_link own x ⦃ y => Carried V y n w ρ
      (ls ++ (List.finRange 3).map fun j => .tie (.key (ρ r) (.ofNat _ u) j)) ⦄ := by
  have lt : own.val < S.links.val.length := by rw [ho, a.links]; exact a.slot_lt hr hu
  unfold mac.Placed.set_link
  step as ⟨z, back, hz, hb⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec.ret ⟨⟨a.stacked, a.rows, a.masks, a.uses, a.apart, a.starts, a.places, by simp [hb, a.links], a.carried⟩,
    fun r' hr' i hi => ?_, fun r' hr' u' hu' pos j hl' => ?_⟩
  · dsimp only
    rw [a.tie r' hr' i hi]
    by_cases e : Lab.tie (maskAt (ρ r') i) ∈ ls
    · rw [if_pos e, if_pos (List.mem_append_left _ e), spotOf_append e]
    · rw [if_neg e, if_neg fun b => (List.mem_append.1 b).elim e (by simp [maskAt])]
  · have e : (back (UScalar.cast .U32 x)).val = S.links.val.set own.val (UScalar.cast .U32 x) := by simp [hb]
    dsimp only
    rw [e, get_set]
    split
    · rename_i b
      obtain ⟨rfl, rfl⟩ := MoulinUnaided.Proof.Placing.two hu hu' (ho ▸ b.1)
      rw [cast32 (by omega), hx, spotOf, List.idxOf_append_of_notMem (hl j), next, Nat.add_assoc]
      congr 2
      fin_cases j <;> simp [List.finRange]
    · rename_i b
      have e := (List.mem_append.1 hl').resolve_right fun z => by
        obtain ⟨j', -, z⟩ := List.mem_map.1 z
        obtain ⟨e1, e2, -⟩ := key_inj ((a.uses _ hr).2 ▸ lt_of_span hu) ((a.uses _ hr').2 ▸ lt_of_span hu') (Lab.tie.inj z)
        exact b ⟨by rw [ho, a.apart _ hr _ hr' e1, e2], lt⟩
      rw [spotOf_append e]; exact a.link r' hr' u' hu' pos j e
theorem link_keys_spec (T : Told V R) (s : St V R p ls h c) {ss : Slice mac.Placed} (a : AllCarried V ss.val ls)
    (hp : ls ++ links V.k <+: plan V) (hc : c + 2 ^ 22 < 2 ^ 31) :
    mac.link_keys p ss ⦃ y => Go V R p y.1 ls (links V.k) h c (2 ^ 22) ∧ AllCarried V y.2.val (ls ++ links V.k) ⦄ := by
  have hk := T.valid
  have st := stacks_le hk; have keys := keys_val; have sv := slots_val
  have none : mac.NONE.val = U32.max := by unfold mac.NONE; simp [U32.rMax, U32.max_eq]
  obtain ⟨⟨n0, w0, ρ0⟩, e0⟩ : ∃ x, (setsOf V.k)[0]? = some x := by rcases V.k with _ | _ | _ <;> exact ⟨_, rfl⟩
  obtain ⟨pos, S0⟩ := a.get e0
  have few : ss.val.length ≤ 130 := a.length_eq ▸ sets_few hk
  have first : Slice.index_usize ss 0#usize = ok ss.val[0]! := slice_at ss (i := 0#usize) pos
  rw [links_eq] at hp ⊢
  unfold mac.link_keys mac.link_keys_loop0 mac.link_keys_loop1 mac.link_keys_loop2
  simp only [first, mac.Stacks.count, bind_tc_ok]
  have cnt : (alloc.vec.Vec.len ss.val[0]!.stacks.first).val = V.k.stacks := by simpa using nats_len S0.stacked.first
  refine spec_bind (Usize.mul_spec (by rw [cnt, sv]; scalar_tac)) fun i1 h1 => ?_
  rw [cnt, sv] at h1
  refine spec_bind (alloc.vec.from_elem_spec _ _ i1 (by
    obtain ⟨y, e1, e2⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 (Array.repeat 3#usize mac.NONE) fun _ _ => rfl)
    exact e1.trans (e2 ▸ rfl))) fun t0 ⟨ht0, _⟩ => ?_
  refine spec_bind (index_loop _ (fun j (t : alloc.vec.Vec Triple) => Table V.k t.val (LaterIn V.k j))
    (fun t : alloc.vec.Vec Triple => Table V.k t.val (LaterIn V.k ss.val.length)) _ _ _ (by simp) ⟨by rw [← h1, ht0]; simp, fun v hv => .inl ⟨?_,
      fun ⟨_, z, _⟩ => absurd z (Nat.not_lt_zero _)⟩⟩ ?_ ?_) fun t tab => ?_
  · rw [ht0] at hv ⊢
    rw [getElem!_pos (List.replicate _ _) v hv, List.getElem_replicate, ← none]; rfl
  · intro j it it' t hj e b
    have hj : j.val < ss.val.length := by simpa using hj
    obtain ⟨⟨n, w, ρ⟩, ej⟩ : ∃ x, (setsOf V.k)[j.val]? = some x := ⟨_, List.getElem?_eq_getElem (a.length_eq ▸ hj)⟩
    simp only [mac.link_keys_loop0.body, e, bind_tc_ok, slice_at ss hj, Std.lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
    refine spec_bind (enter_later_spec hk (a.get ej).2.toSited ej (D := LaterIn V.k j.val) b) fun t' b' =>
      spec.ret ⟨_, rfl, Table.weaken (by simpa using b') ?_⟩
    rintro v ⟨j', hj', n', w', ρ', e', z⟩
    by_cases q : j' = j.val
    · subst q; cases ej.symm.trans e'; exact .inr z
    · exact .inl ⟨j', by omega, n', w', ρ', e', z⟩
  · intro it it' t e b
    simp only [mac.link_keys_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by simpa using b⟩
  have len := tab.1
  refine spec_bind (index_loop _ (fun v (l : alloc.vec.Vec Usize) => (∀ x ∈ l.val, x.val < v) ∧
      l.val.map (fun x => laterAt V.k x.val) = ((List.range v).filterMap (laterAt V.k)).map some)
    (fun l => (∀ x ∈ l.val, x.val < t.val.length) ∧ l.val.map (fun x => laterAt V.k x.val) = (later V.k).map some) _ _ _ (by simp)
    ⟨nofun, rfl⟩ ?_ ?_) fun L ⟨below, names⟩ => ?_
  · rintro v it it' l hv e ⟨b1, b2⟩
    have hv : v.val < t.val.length := by simpa using hv
    have short : l.val.length ≤ v.val := by
      have := congrArg List.length b2
      rw [List.length_map, List.length_map] at this
      exact this ▸ (List.length_filterMap_le _ _).trans (by simp)
    simp only [mac.link_keys_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [vec_at t hv, bind_tc_ok]
    step as ⟨i, hi⟩
    have hi : i = t.val[v.val]!.val[0]! := by rw [hi]; simp
    rw [List.range_succ, List.filterMap_append, List.map_append, ← b2]
    rcases tab.cases hk a hv with ⟨z, z'⟩ | ⟨z, x, -, -, -, -, z', -⟩
    · rw [if_neg (by rw [hi, show t.val[v.val]!.val[0]! = mac.NONE from UScalar.eq_of_val_eq (z.trans none.symm)]; simp)]
      exact spec.ret ⟨_, rfl, fun x hx => (b1 x hx).trans (Nat.lt_succ_self _), by simp [z']⟩
    · rw [if_pos (by simp only [bne_iff_ne, ne_eq]; intro q; exact z (by rw [← hi, q, none]))]
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' hl => spec.ret ⟨_, rfl, fun y hy => ?_, by simp [hl, z']⟩
      rcases List.mem_append.1 (hl ▸ hy) with q | q
      · exact (b1 y q).trans (Nat.lt_succ_self _)
      · rw [List.mem_singleton.1 q]; omega
  · rintro it it' l e b
    simp only [mac.link_keys_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by simpa only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, len, later] using b⟩
  have count : L.val.length = (later V.k).length := by simpa using congrArg List.length names
  have most : (later V.k).length ≤ 16384 * 21 := (List.length_filterMap_le _ _).trans (by simp; omega)
  have entry (i) (hi : i < L.val.length) : L.val[i]!.val < t.val.length ∧ laterAt V.k L.val[i]!.val = some (later V.k)[i]! ∧
      ∃ n w ρ u, Named V ss.val ls t.val[L.val[i]!.val]! (later V.k)[i]! n w ρ u := by
    have lt : L.val[i]!.val < t.val.length := by rw [getElem!_pos L.val i hi]; exact below _ (List.getElem_mem hi)
    have e : laterAt V.k L.val[i]!.val = some (later V.k)[i]! := by
      have := congrArg (·[i]?) names
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (count ▸ hi), Option.map_some] at this
      rw [getElem!_pos L.val i hi, getElem!_pos (later V.k) i (count ▸ hi)]; exact Option.some.inj this
    rcases tab.cases hk a lt with ⟨-, z⟩ | ⟨-, x, n, w, ρ, u, z, z'⟩
    · rw [z] at e; cases e
    · obtain rfl := Option.some.inj (z.symm.trans e); exact ⟨lt, e, n, w, ρ, u, z'⟩
  have cells (x : Triple) : (∀ j : Usize, j.val < 3 → x.index_usize j = ok x.val[j.val]!) := fun j hj => by
    obtain ⟨y, e1, e2⟩ := spec_imp_exists (Array.index_usize_spec x j (by simpa using hj))
    rw [e1, e2, getElem!_pos x.val _ (by simpa using hj)]
  refine spec_bind (Usize.mul_spec (by scalar_tac)) fun i5 h5 => ?_
  have h5 : i5.val = 3 * (later V.k).length := by rw [h5, keys, ← count]; simp
  let own (i : ℕ) : Name := .mask (.key (later V.k)[i / 3]!.1 (later V.k)[i / 3]!.1.first (.ofNat _ i))
  have facts (i) (hi : i < 3 * (later V.k).length) := Ord.laterAt_spec (entry (i / 3) (by omega)).2.1
  refine spec_bind (index_loop _ (fun i (z : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
      nats z.1.val = (List.range i).map (fun i => V.k.address (own i)) ∧
      nats z.2.val = (List.range i).map fun i => V.k.address (.mask (linkMask V.k i)))
    (fun z => nats z.1.val = (List.range (3 * (later V.k).length)).map (fun i => V.k.address (own i)) ∧
      nats z.2.val = (List.range (3 * (later V.k).length)).map fun i => V.k.address (.mask (linkMask V.k i))) _ _ _ (by simp)
    ⟨rfl, rfl⟩ ?_ ?_) ?_
  · rintro i it it' ⟨u0, u1⟩ hi e ⟨b0, b1⟩
    rw [h5] at hi
    have l0 := nats_len b0; have l1 := nats_len b1
    dsimp only at l0 l1
    obtain ⟨lt, -, n, w, ρ, u, N⟩ := entry (i.val / 3) (by omega)
    obtain ⟨f1, -, f3, f4⟩ := facts i hi
    obtain ⟨slt, C⟩ := a.get N.set
    simp only [mac.link_keys_loop2.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    rw [keys] at hj
    rw [vec_at' L (by omega), hj, bind_tc_ok]
    step as ⟨l, hl⟩
    rw [keys] at hl
    have l3 : l.val < 3 := by omega
    have lv : Fin.ofNat 3 i.val = ⟨l.val, l3⟩ := Fin.ext hl.symm
    simp only [vec_at' t lt, cells _ 0#usize (by decide), cells _ 1#usize (by decide), Std.lift, bind_tc_ok, first]
    rw [slice_at ss (by rw [castSize]; exact slt), bind_tc_ok, castSize]
    refine spec_bind (key_spec hk C.toSited (by rw [castSize]; exact N.row) l3) fun x hx => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v0 e0 => ?_
    have lane := MoulinUnaided.Proof.Placing.row_lane hk (j := l.val) f1 f3 ⟨by omega, fun _ => by omega⟩
    rw [f4] at lane
    refine spec_bind (stack_key hk S0.stacked lane) fun y hy => ?_
    refine spec_bind (slot_spec (hy ▸ lane_small hk S0.toSited lane)) fun y' hy' => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v1 e1 =>
      spec.ret ⟨(v0, v1), rfl, nats_snoc b0 e0 ?_, nats_snoc b1 e1 ?_⟩
    · rw [hx, castSize]; simp only [own, lv]; rw [N.eq]; rfl
    · rw [hy', hy, linkMask, lv, key_address, f4]
  · rintro it it' ⟨u0, u1⟩ e b
    simp only [mac.link_keys_loop2.body, e, bind_tc_ok]
    rw [h5] at b
    exact spec.ret ⟨_, rfl, b⟩
  rintro ⟨u0, u1⟩ ⟨b0, b1⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (list_names hk s.good s.oneAt b0 (fun i hi => ⟨(facts i hi).1, Nat.pos_of_ne_zero (NeZero.ne _)⟩)
    (s.room (by omega))) ?_
  rintro ⟨w1, p1⟩ ⟨q1, n1⟩
  have g1 := s.quiet q1.quiet
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (list_names hk q1.good g1.st0.oneAt b1 (fun i hi => ⟨(facts i hi).1, (facts i hi).2.2.1⟩)
    (g1.st0.room (by omega))) ?_
  rintro ⟨w2, p2⟩ ⟨q2, n2⟩
  have g2 := g1.first0 (g1.st0.quiet q2.quiet)
  have m1 := (n1.mono q2.later).means T g2.st0
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (tie_spec T g2.st0 m1.1 m1.2 n2 hp (fun _ _ => rfl) (by omega)) ?_
  rintro ⟨o, p3⟩ ⟨g3, e1, -⟩
  have small := g3.small
  rw [ties_len] at small
  dsimp only at e1
  simp only [Std.uncurry_apply_pair]
  unfold mac.set_links mac.set_links_loop
  refine spec_bind (index_loop _ (fun i (z : Slice mac.Placed) => AllCarried V z.val (ls ++ ties (3 * i) (linkMask V.k)))
    (fun z => AllCarried V z.val (ls ++ ties (3 * (later V.k).length) (linkMask V.k))) _ _ _ (by simp) (by simpa [ties] using a) ?_ ?_)
    fun z hz => spec.ret ⟨(g2.first0 g3).weaken (by omega), hz⟩
  · intro i it it' z hi e b
    have hi : i.val < L.val.length := by simpa using hi
    obtain ⟨lt, -, n, w, ρ, u, N⟩ := entry i.val hi
    obtain ⟨slt, C⟩ := b.get N.set
    have mask (j : Fin 3) : linkMask V.k (3 * i.val + j) = .key (ρ t.val[L.val[i.val]!.val]!.val[1]!.val) (.ofNat _ u) j := by
      have := j.2
      rw [linkMask, show (3 * i.val + j) / 3 = i.val by omega, N.eq, Ord.ofNat_eq j (by omega)]
    simp only [mac.set_links_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    simp only [bind_tc_ok, slice_at L.deref (i := i) (by simpa using hi), deref_val,
      slice_at t.deref (i := L.val[i.val]!) (by simpa using lt), cells _ 0#usize (by decide), cells _ 2#usize (by decide), Std.lift]
    refine spec_bind (Slice.index_mut_usize_spec z _ (by rw [castSize]; exact slt)) ?_
    rintro ⟨x, back⟩ ⟨hx, hb⟩
    simp only [castSize] at hx
    rw [← getElem!_pos z.val _ slt] at hx
    simp only [Std.uncurry_apply_pair]
    step as ⟨i5, h5'⟩
    rw [keys] at h5'
    step as ⟨i6, h6⟩
    have nx : next V (ls ++ ties (3 * i.val) (linkMask V.k)) = next V ls + 3 * i.val := by simp [next, ties_len, Nat.add_assoc]
    refine spec_bind (set_link_spec (hx ▸ C) N.row N.lt (by rw [castSize]; exact N.own) (by omega) (by omega) fun j z => ?_)
      fun y hy => spec.ret ⟨_, rfl, ?_⟩
    · refine T.new hp (i := 3 * i.val + j) (by omega) (mask j ▸ ?_)
      exact ((List.prefix_append_right_inj ls).2 (ties_prefix (by omega) _)).subset z
    · have more : ties (3 * (i.val + 1)) (linkMask V.k) = ties (3 * i.val) (linkMask V.k) ++
          (List.finRange 3).map fun j => .tie (.key (ρ t.val[L.val[i.val]!.val]!.val[1]!.val) (.ofNat _ u) j) := by
        rw [Nat.mul_succ, ties_succ, ties_succ, ties_succ, ← funext mask]; simp [List.finRange]
      rw [more, ← List.append_assoc, show back = z.set _ from hb, Slice.set_val_eq, castSize]
      exact b.set' hk N.set hy fun l hl => let ⟨j, _, e⟩ := List.mem_map.1 hl; ⟨_, .inr ⟨_, j, e.symm⟩⟩
  · intro it it' z e b
    simp only [mac.set_links_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by simpa only [Slice.len_val, Slice.length, deref_val, count] using b⟩
end Refine.MoulinUnaided.Prog
