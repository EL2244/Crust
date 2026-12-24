import Refine.MoulinUnaided.Proof.Program.Noted
/-! # Rows whose masks carry values: mac::Placed::carry_in_row, carry_from and carry_in_rows -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable [Ext] {V : View} {R : Run} {p : program.Program} {ls ms : List Lab} {h c n w m : ℕ} {ρ : ℕ → RowId}
  {S : mac.Placed} {sets : List mac.Placed} {v : program.Wires} {X : ℕ → Lin} {k : Kind}

theorem stacks_le (hk : k.Valid) : 0 < k.stacks ∧ k.stacks ≤ 21 := by
  rcases MoulinUnaided.Proof.Placing.ten hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem Sited.rows_small (hk : k.Valid) (a : Sited k S n w ρ) : n ≤ 16384 * 21 := by
  have first (r) (hr : r < n) : k.c * 0 < (ρ r).size := (a.uses r hr).2 ▸ a.size_pos hr
  have := card_le_card_of_injOn (s := range n) (t := range (16384 * 21)) (fun r => k.rowAt (ρ r) 0)
    (fun r hr => by
      have hr := mem_range.1 (mem_coe.1 hr)
      have := (MoulinUnaided.Proof.Placing.row_lane hk (j := 0) (a.uses r hr).1 (first r hr) ⟨by omega, fun _ => by omega⟩).1
      have := stacks_le hk
      exact mem_coe.2 (mem_range.2 (by dsimp only; omega)))
    fun r hr r' hr' e =>
      have hr := mem_range.1 (mem_coe.1 hr); have hr' := mem_range.1 (mem_coe.1 hr')
      a.apart r hr r' hr' (MoulinUnaided.Proof.Placing.row_inj hk (a.uses r hr).1 (first r hr) (a.uses r' hr').1 (first r' hr') e).1
  simpa using this
theorem Sited.mask_uses (a : Sited k S n w ρ) {r : ℕ} (hr : r < n) (i : ℕ) : (Name.mask (maskAt (ρ r) i)).Uses k := (a.uses r hr).1
theorem Sited.tied (a : Sited V.k S n w ρ) {r i : ℕ} (hr : r < n) (hi : i < w) : V.tiedTo (maskAt (ρ r) i) = V.masked (ρ r) i := by
  show V.masked (ρ r) (i % _) = _
  rw [Nat.mod_eq_of_lt ((a.uses r hr).2 ▸ hi)]
theorem nats_snoc {ty : UScalarTy} {l l' : List (UScalar ty)} {x : UScalar ty} {t : ℕ} {f : ℕ → ℕ}
    (h : nats l = (List.range t).map f) (e : l' = l ++ [x]) (hx : x.val = f t) : nats l' = (List.range (t + 1)).map f := by
  rw [List.range_succ, List.map_append, ← h, e]; simp [nats, hx]
/-- A list of named slots. -/
theorem list_names (hk : V.k.Valid) (g : Good R p) (one : oneAt p = oneOf V.k) {l : alloc.vec.Vec U32} {x : ℕ → Name}
    (hl : nats l.val = (List.range m).map fun i => V.k.address (x i)) (use : ∀ i < m, (x i).Uses V.k) (room : Room p (m + 1)) :
    p.list l.deref ⦃ y => Listed R p y.2 (m + 1) ∧ Names V y.2 y.1 m x ⦄ :=
  spec_mono (list_at g (by simpa using nats_len hl) (fun i hi => by simpa using nats_get hl hi)
    (fun i hi => name_wire hk g one (use i hi)) room) fun _ h => ⟨h.1, h.2, use⟩
theorem column_spec (hk : V.k.Valid) (a : Sited V.k S n w ρ) (g : Good R p) (one : oneAt p = oneOf V.k) {first j : Usize}
    (hf : first.val + m = n) (hj : j.val < w) (room : Room p (m + 1)) :
    S.column p first j ⦃ y => Listed R p y.2 (m + 1) ∧ Names V y.2 y.1 m fun i => .mask (maskAt (ρ (first.val + i)) j) ⦄ := by
  have rows := a.rows
  have small : m < 2 ^ 31 := by unfold Room at room; omega
  unfold mac.Placed.column mac.Placed.column_loop
  step as ⟨i, hi⟩
  refine spec_bind (index_loop _ (fun t (l : alloc.vec.Vec U32) => first.val ≤ t ∧
      nats l.val = (List.range (t - first.val)).map fun i => V.k.address (.mask (maskAt (ρ (first.val + i)) j)))
    (fun l => nats l.val = (List.range m).map fun i => V.k.address (.mask (maskAt (ρ (first.val + i)) j))) _ _ _ (by omega)
    ⟨le_rfl, by simp [nats]⟩ ?_ ?_) fun l hl => list_names hk g one hl (fun i hi => a.mask_uses (by omega) _) room
  · rintro t it it' l ht e ⟨h0, h1⟩
    have := nats_len h1
    simp only [mac.Placed.column_loop.body, e, bind_tc_ok]
    refine spec_bind (mask_spec hk a (by omega) hj) fun x hx => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' h' => spec.ret ⟨l', rfl, by omega, ?_⟩
    rw [show t.val + 1 - first.val = t.val - first.val + 1 by omega]
    exact nats_snoc h1 h' (by rw [hx, show first.val + (t.val - first.val) = t.val by omega])
  · rintro it it' l e ⟨-, h1⟩
    simp only [mac.Placed.column_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by rwa [show S.rows.val - first.val = m by omega] at h1⟩

variable (T : Told V R) (s : St V R p ls h c)
include T s
/-- A mask whose tie comes later in the plan has masked nothing. -/
theorem St.fresh (hp : ls ++ ms <+: plan V) {μ : Mask} (hm : Lab.tie μ ∈ ms) : ¬ Used p (V.k.address (.mask μ)) := fun u => by
  obtain ⟨l, hl, x, hx, e⟩ := s.used _ u
  have sl : V.Shows l := T.shows (ls := []) (ms := ls ++ ms) hp (List.mem_append_left _ hl)
  have sm : V.Shows (.tie μ) := T.shows hp hm
  have nd := (List.nodup_append.1 ((plan_nodup T.valid).sublist hp.sublist)).2.2
  cases l with
  | tie ν =>
    obtain rfl := Option.some.inj hx
    cases MoulinUnaided.Proof.Placing.address_inj T.valid (x := .mask ν) (y := .mask μ) sl.1 sm.1 e
    exact nd _ hl _ hm rfl
  | Δ y =>
    obtain rfl := Option.some.inj hx
    have mk : V.k = .keygen := sl
    have := MoulinUnaided.Proof.Placing.address_inj T.valid (x := V.k.base (.inl y)) (y := .mask μ) (by rw [mk]; exact .inl rfl) sm.1 e
    rw [mk] at this; cases this
  | _ => cases hx
theorem carry_in_row_spec (a : Carried V S n w ρ ls) (pos : 0 < n) {first : Usize} (hf : first.val + m ≤ w)
    (hv : Means V R p v m X) (rdy : Rdys p v) (hX : ∀ i < m, V.masked (ρ 0) (first.val + i) = X i)
    (hp : ls ++ ties m (fun i => maskAt (ρ 0) (first.val + i)) <+: plan V) (hc : c + (3 * m + 5) < 2 ^ 31) :
    S.carry_in_row p first v ⦃ y => let ms := ties m fun i => maskAt (ρ 0) (first.val + i)
      Go V R p y.2 ls ms h c (3 * m + 5) ∧ Carried V y.1 n w ρ (ls ++ ms) ⦄ := by
  have len := hv.len; have wide := a.masks
  unfold mac.Placed.carry_in_row mac.Placed.carry_in_row_loop0 mac.Placed.carry_in_row_loop1
  refine spec_bind (len_spec _) fun _ _ => spec_bind (len_spec _) fun i1 h1 => ?_
  refine spec_bind (index_loop _ (fun t (l : alloc.vec.Vec U32) =>
      nats l.val = (List.range t).map fun i => V.k.address (.mask (maskAt (ρ 0) (first.val + i))))
    (fun l => nats l.val = (List.range m).map fun i => V.k.address (.mask (maskAt (ρ 0) (first.val + i)))) _ _ _ (by simp)
    (by simp [nats]) ?_ ?_) fun l hl => ?_
  · intro t it it' l ht e h0
    have := nats_len h0
    simp only [mac.Placed.carry_in_row_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    refine spec_bind (mask_spec T.valid a.toSited (r := 0#usize) pos (by omega)) fun x hx => ?_
    exact spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' h' => spec.ret ⟨l', rfl, nats_snoc h0 h' (hi ▸ hx)⟩
  · intro it it' l e h0
    simp only [mac.Placed.carry_in_row_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by rwa [h1, len] at h0⟩
  refine spec_bind (list_names T.valid s.good s.oneAt hl (fun i _ => a.mask_uses pos _) (s.room (by omega))) ?_
  rintro ⟨masks, p1⟩ ⟨l1, n1⟩
  have g1 := s.quiet l1.quiet
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (tie_spec T g1.st0 (hv.mono l1.later) (rdy.mono hv.valid l1.later) n1 hp
    (fun i hi => (a.tied pos (by omega)).trans (hX i hi)) (by omega)) ?_
  rintro ⟨o, p2⟩ ⟨g2, e1, -⟩
  have small := g2.small
  rw [ties_len] at small
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (len_spec _) fun i2 h2 => ?_
  refine spec_bind (index_loop _ (fun t S' => Carried V S' n w ρ (ls ++ ties t fun i => maskAt (ρ 0) (first.val + i)))
    (fun S' => Carried V S' n w ρ (ls ++ ties m fun i => maskAt (ρ 0) (first.val + i))) _ _ _ (by simp) (by simpa [ties] using a)
    ?_ ?_) fun S' hS => spec.ret ⟨(g1.first0 g2).weaken (by omega), hS⟩
  · intro t it it' S' ht e b
    dsimp only at e1
    simp only [mac.Placed.carry_in_row_loop1.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    exact spec_bind (note_step T hp (by omega) (by omega) b (r := 0#usize) pos (by omega) (by rw [hi]; rfl) (by omega))
      fun S'' b' => spec.ret ⟨_, rfl, b'⟩
  · intro it it' S' e b
    simp only [mac.Placed.carry_in_row_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by rwa [h2, len] at b⟩
theorem carry_from_spec (a : Carried V S n w ρ ls) (pos : 0 < w) {first : Usize} (hf : first.val + m = n)
    (hv : Means V R p v m X) (rdy : Rdys p v) (hX : ∀ i < m, V.masked (ρ (first.val + i)) 0 = X i)
    (hp : ls ++ ties m (fun i => maskAt (ρ (first.val + i)) 0) <+: plan V) (hc : c + (3 * m + 5) < 2 ^ 31) :
    S.carry_from p first v ⦃ y => let ms := ties m fun i => maskAt (ρ (first.val + i)) 0
      Go V R p y.2 ls ms h c (3 * m + 5) ∧ Carried V y.1 n w ρ (ls ++ ms) ⦄ := by
  have rows := a.rows
  unfold mac.Placed.carry_from mac.Placed.carry_from_loop
  refine spec_bind (column_spec T.valid a.toSited s.good s.oneAt (j := 0#usize) hf pos (s.room (by omega))) ?_
  rintro ⟨masks, p1⟩ ⟨l1, n1⟩
  have g1 := s.quiet l1.quiet
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (tie_spec T g1.st0 (hv.mono l1.later) (rdy.mono hv.valid l1.later) n1 hp
    (fun i hi => (a.tied (by omega) pos).trans (hX i hi)) (by omega)) ?_
  rintro ⟨o, p2⟩ ⟨g2, e1, -⟩
  have small := g2.small
  rw [ties_len] at small
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun t S' => first.val ≤ t ∧
      Carried V S' n w ρ (ls ++ ties (t - first.val) fun i => maskAt (ρ (first.val + i)) 0))
    (fun S' => Carried V S' n w ρ (ls ++ ties m fun i => maskAt (ρ (first.val + i)) 0)) _ _ _ (by omega)
    ⟨le_rfl, by simpa [ties] using a⟩ ?_ ?_) fun S' hS => spec.ret ⟨(g1.first0 g2).weaken (by omega), hS⟩
  · rintro t it it' S' ht e ⟨b0, b⟩
    dsimp only at e1
    have := a.rows_small T.valid
    simp only [mac.Placed.carry_from_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    refine spec_bind (note_step T hp (by omega) (by omega) b (i := 0#usize) (by omega) pos
      (by rw [show first.val + (t.val - first.val) = t.val by omega]; rfl) (by omega)) fun S'' b' => spec.ret ⟨_, rfl, by omega, ?_⟩
    rwa [show t.val + 1 - first.val = t.val - first.val + 1 by omega]
  · rintro it it' S' e ⟨-, b⟩
    simp only [mac.Placed.carry_from_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by rwa [show S.rows.val - first.val = m by omega] at b⟩
theorem carry_in_rows_spec (a : Carried V S n w ρ ls) {first : Usize} (hf : first.val + m ≤ w) (pos : 0 < m)
    {vs : Slice program.Wires} (hm : vs.val.length = m) {Y : ℕ → ℕ → Lin}
    (hv : ∀ j < m, Means V R p vs.val[j]! n (Y j) ∧ Rdys p vs.val[j]! ∧ ∀ r < n, V.masked (ρ r) (first.val + j) = Y j r)
    (hp : ls ++ ties (n * m) (fun i => maskAt (ρ (i / m)) (first.val + i % m)) <+: plan V)
    (hc : c + (4 * (n * m) + 4 * m + 2) < 2 ^ 31) :
    S.carry_in_rows p first vs ⦃ y => let ms := ties (n * m) fun i => maskAt (ρ (i / m)) (first.val + i % m)
      Go V R p y.2 ls ms h c (4 * (n * m) + 4 * m + 2) ∧ Carried V y.1 n w ρ (ls ++ ms) ⦄ := by
  have wide := a.masks; have rows := a.rows; have sz := s.size
  let ad (j r : ℕ) := V.k.address (.mask (maskAt (ρ r) (first.val + j)))
  have split (r j) (hj : j < m) : (m * r + j) / m = r ∧ (m * r + j) % m = j :=
    ⟨by rw [Nat.mul_add_div pos, Nat.div_eq_of_lt hj]; rfl, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩
  have inside (r j) (hr : r < n) (hj : j < m) : m * r + j < n * m := Nat.mul_comm r m ▸ cell_lt hr hj
  have mem (r j) (hr : r < n) (hj : j < m) : Lab.tie (maskAt (ρ r) (first.val + j)) ∈
      ties (n * m) fun i => maskAt (ρ (i / m)) (first.val + i % m) :=
    Ord.mem_ties.2 ⟨m * r + j, inside r j hr hj, by rw [(split r j hj).1, (split r j hj).2]⟩
  have apart (r j r' j') (hr : r < n) (hj : j < m) (hr' : r' < n) (hj' : j' < m) (e : ad j r = ad j' r') : r = r' ∧ j = j' := by
    have := maskAt_inj ((a.uses r hr).2 ▸ (by omega : first.val + j < w)) ((a.uses r' hr').2 ▸ (by omega : first.val + j' < w))
      (Name.mask.inj (MoulinUnaided.Proof.Placing.address_inj T.valid (a.mask_uses hr _) (a.mask_uses hr' _) e))
    exact ⟨a.apart r hr r' hr' this.1, by omega⟩
  have cost : m * (2 * n + 4) = 2 * (n * m) + 4 * m := by ring
  unfold mac.Placed.carry_in_rows mac.Placed.carry_in_rows_loop0 mac.Placed.carry_in_rows_loop1
  refine spec_bind (index_loop _ (fun t (z : program.Program × alloc.vec.Vec program.Wires) =>
      Step R p z.1 (t * (2 * n + 4)) [] {x | ∃ j < t, ∃ r < n, ad j r = x} ∧ z.2.val.length = t ∧
      ∀ j < t, Has R z.1 z.2.val[j]! n (fun r => ev V.k (Y j r) - cell (ad j r)) ∧ Rdys z.1 z.2.val[j]!)
    (fun z => Step R p z.1 (m * (2 * n + 4)) [] {x | ∃ j < m, ∃ r < n, ad j r = x} ∧ z.2.val.length = m ∧
      ∀ j < m, Has R z.1 z.2.val[j]! n (fun r => ev V.k (Y j r) - cell (ad j r)) ∧ Rdys z.1 z.2.val[j]!) _ _ _ (by simp)
    ⟨(Step.refl s.good).weaken (by simp) (Set.empty_subset _), rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_) ?_
  · rintro t it it' ⟨q, u⟩ ht e ⟨b, len, held⟩
    have ht : t.val < m := by simpa [hm] using ht
    have up : (t.val + 1) * (2 * n + 4) ≤ m * (2 * n + 4) := Nat.mul_le_mul_right _ ht
    have bs := b.size
    rw [Nat.succ_mul] at up
    dsimp only at b len held bs
    simp only [mac.Placed.carry_in_rows_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    refine spec_bind (column_spec T.valid a.toSited b.good (by unfold oneAt; rw [b.toLater.layout]; exact s.oneAt) (first := 0#usize) (m := n) (by simp) (by omega)
      (by unfold Room; omega)) ?_
    rintro ⟨masks, q1⟩ ⟨l1, n1⟩
    have s1 := l1.quiet.size
    have lay : q1.layout = p.layout := l1.later.layout.trans b.toLater.layout
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Slice.index_usize_spec vs t (show t.val < vs.val.length from hm ▸ ht)) fun x hx => ?_
    rw [← getElem!_pos vs.val _ (hm ▸ ht)] at hx
    obtain ⟨v1, v2, -⟩ := hv t ht
    have later := b.toLater.trans l1.later
    refine spec_bind (less_masks_spec l1.good (hx ▸ v1.mono later) (a := ad t) ⟨n1.wires.congr fun r _ => by simp [ad, hi],
      fun r hr => by rw [lay, s.layout.cts_eq]; exact address_below T.valid (a.mask_uses hr _), fun r hr z => ?_,
      fun r hr r' hr' z => (apart _ _ _ _ hr ht hr' ht z).1⟩ (by unfold Room; dsimp only at s1 ⊢; omega)) ?_
    · rcases l1.quiet.used _ z with z | z
      · rcases b.used _ z with z | ⟨j, hj, r', hr', z⟩
        · exact St.fresh T s hp (mem r t hr ht) z
        · have := (apart _ _ _ _ hr' (by omega) hr ht z).2; omega
      · exact z
    rintro ⟨y, q2⟩ ⟨b2, y1, y2⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun u' hu => spec.ret ⟨(q2, u'), rfl, ?_, by simp [hu, len],
      fun j hj => ?_⟩
    · refine (show Step R p q2 _ [] _ by simpa using (b.trans l1.quiet).trans b2).weaken (by rw [Nat.succ_mul t.val]; omega) ?_
      rintro x (⟨j, hj, z⟩ | ⟨r, hr, z⟩)
      exacts [⟨j, by omega, z⟩, ⟨t, by omega, r, hr, z⟩]
    · dsimp only
      by_cases z : j = t.val
      · rw [hu, z, ← len, show u.val.length = u.val.length + 0 from rfl, append_at _ _ (by simp), len]
        exact ⟨y1, y2 (hx ▸ v2.mono v1.valid later)⟩
      · rw [hu, prefix_get (List.prefix_append _ _) (by omega)]
        have l2 := l1.later.trans b2.toLater
        exact ⟨(held j (by omega)).1.mono l2, (held j (by omega)).2.mono (held j (by omega)).1.valid l2⟩
  · rintro it it' ⟨q, u⟩ e b
    simp only [mac.Placed.carry_in_rows_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by simpa only [Slice.len_val, Slice.length, hm] using b⟩
  rintro ⟨q, u⟩ ⟨b, len, held⟩
  have bs := b.size
  dsimp only at b len held bs
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (open_zipped_spec b.good (vs := u.deref) (by simpa using len) pos (n := n)
    (Y := fun j r => ev V.k (Y j r) - cell (ad j r)) (by simpa using held) (by unfold Room; omega)) ?_
  rintro ⟨o, q2⟩ ⟨b2, e1, e2⟩
  have g : Go V R p q2 ls (ties (n * m) fun i => maskAt (ρ (i / m)) (first.val + i % m)) h c (4 * (n * m) + 4 * m + 2) := by
    refine (s.step (d := m * (2 * n + 4) + (2 * (n * m) + 2)) (m := {x | ∃ j < m, ∃ r < n, ad j r = x}) ?_ ?_).weaken (by omega)
    · have := b.trans b2
      rw [List.nil_append, Set.union_empty] at this
      convert this using 1
      rw [ties, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      have hr : i / m < n := (Nat.div_lt_iff_lt_mul pos).2 hi
      have hj := Nat.mod_lt i pos
      show ev V.k (V.told (.tie _)) = _
      rw [View.told, map_sub, a.tied hr (by omega), (hv _ hj).2.2 _ hr, ev_cell (a.mask_uses hr _)]
    · rintro x ⟨j, hj, r, hr, rfl⟩
      exact ⟨_, mem r j hr hj, _, rfl, rfl⟩
  have small := g.small
  rw [ties_len] at small
  have e1 : o.first.val = next V ls := by
    have := b.count_eq s.good
    rw [← s.count, show o.first = q.count from e1, this]; rfl
  dsimp only at e2
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun r (z : mac.Placed × program.Opened) => z.2 = o ∧
      Carried V z.1 n w ρ (ls ++ ties (m * r) fun i => maskAt (ρ (i / m)) (first.val + i % m)))
    (fun S' => Carried V S' n w ρ (ls ++ ties (n * m) fun i => maskAt (ρ (i / m)) (first.val + i % m))) _ _ _ (by simp)
    ⟨rfl, by simpa [ties] using a⟩ ?_ ?_) fun S' hS => spec.ret ⟨g, hS⟩
  · rintro r it it' ⟨S1, o'⟩ hr e ⟨eo, b1⟩
    obtain rfl : o = o' := eo.symm
    have hr : r.val < n := by omega
    simp only [mac.Placed.carry_in_rows_loop1.body, e, bind_tc_ok]
    unfold mac.Placed.carry_in_rows_loop1_loop0
    refine spec_bind (index_loop _ (fun j S' => Carried V S' n w ρ (ls ++ ties (m * r.val + j) fun i => maskAt (ρ (i / m)) (first.val + i % m)))
      (fun (z : mac.Placed × program.Opened) => z.2 = o ∧
        Carried V z.1 n w ρ (ls ++ ties (m * (r.val + 1)) fun i => maskAt (ρ (i / m)) (first.val + i % m))) _ _ _ (by simp) b1 ?_ ?_) ?_
    · intro j jt jt' S2 hj e' b3
      have hj : j.val < m := by simpa [hm] using hj
      have := inside _ _ hr hj
      simp only [mac.Placed.carry_in_rows_loop1_loop0.body, e', bind_tc_ok]
      step as ⟨i, hi⟩
      refine spec_bind (Usize.mul_spec (by rw [e2]; scalar_tac)) fun i1 h1 => ?_
      rw [e2] at h1
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      exact spec_bind (note_step T hp (by omega) this b3 hr (by omega) (by rw [(split _ _ hj).1, (split _ _ hj).2, hi]) (by omega))
        fun S3 b4 => spec.ret ⟨_, rfl, b4⟩
    · intro jt jt' S2 e' b3
      simp only [mac.Placed.carry_in_rows_loop1_loop0.body, e', bind_tc_ok]
      exact spec.ret ⟨_, rfl, rfl, by simpa only [Slice.len_val, Slice.length, hm, Nat.mul_succ] using b3⟩
    · rintro ⟨S2, _⟩ ⟨rfl, b3⟩
      exact spec.ret ⟨_, rfl, rfl, b3⟩
  · rintro it it' ⟨S1, _⟩ e ⟨-, b1⟩
    simp only [mac.Placed.carry_in_rows_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by rwa [rows, Nat.mul_comm] at b1⟩
theorem convert_carry (a : Carried V S 7 1283 (fun r => .tie (.ofNat _ r)) ls) (hv : Means V R p v m X) (hm : 1280 ≤ m)
    (rdy : Rdys p v) (hX : ∀ g, ∀ i < 1280, V.masked (.tie g) i = X i) (hp : ls ++ convTies <+: plan V) (hc : c + 2 ^ 16 < 2 ^ 31) :
    convert.carry p S v ⦃ y => Go V R p y.1 ls convTies h c (2 ^ 16) ∧
      Carried V y.2 7 1283 (fun r => .tie (.ofNat _ r)) (ls ++ convTies) ⦄ := by
  have base : convert.BASE.val = 1280 := by unfold convert.BASE; rfl
  have rows := a.rows
  unfold convert.carry convert.carry_loop
  refine spec_bind (push_loop (fun (x : program.Wires) (j : ℕ) => Means V R p x 7 (fun _ => X j) ∧ Rdys p x)
    (fun u : alloc.vec.Vec program.Wires => u.val) (fun j : Fin 1280 => j.val) _ base rfl (fun i it it' u hi e hu => ?_)
    fun it it' u e => ?_) fun u hu => ?_
  · simp only [convert.carry_loop.body, e, bind_tc_ok, mac.Placed.impl.rows]
    refine spec_bind (m_at s.good.toFormed hv (by omega)) fun x hx => ?_
    refine spec_bind (repeat_spec s.good.toFormed hx.1.1 (by omega)) fun y hy => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun u' h' => spec.ret ⟨u', y, rfl, h', ?_, fun r hr => ?_⟩
    · exact rows ▸ hy.has fun _ _ => hx.1.2
    · rw [hy.wire r (hy.len ▸ hr)]; exact hx.2 rdy
  · simp only [convert.carry_loop.body, e, bind_tc_ok]; rfl
  refine spec_bind (carry_in_rows_spec T s a (first := 0#usize) (m := 1280) (by simp) (by omega) (vs := u.deref) (by simpa using hu.1)
    (Y := fun j _ => X j) (fun j hj => ?_) (by simpa [convTies] using hp) (by omega)) ?_
  · have := hu.2 ⟨j, hj⟩ hj
    exact ⟨by simpa using this.1, by simpa using this.2, fun r _ => by simpa using hX _ j hj⟩
  · rintro ⟨S', p'⟩ ⟨g, b⟩
    have e0 : (0#usize).val = 0 := rfl
    exact spec.ret ⟨by simpa only [convTies, e0, Nat.zero_add] using g.weaken (d' := 2 ^ 16) (by omega),
      by simpa only [convTies, e0, Nat.zero_add] using b⟩
end Refine.MoulinUnaided.Prog
