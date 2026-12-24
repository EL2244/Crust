import Refine.GraupelKeygen.Proof.Program.Defs
/-! # The maps of src/slots.rs on a program -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
variable [graupel_keygen.Ext] {R : Prog.Run} {p : program.Program} {x : program.Wires} {X : ℕ → Val} {n len : ℕ}
  {m : graupel_keygen.slots.Maps}
/-- The list holds n vectors that denote Z. If rdy, none waits, and if row, each lies in a row. -/
def Part (R : Prog.Run) (p : program.Program) (rdy row : Prop) (v : List program.Wires) (n len : ℕ) (Z : ℕ → ℕ → Val) : Prop :=
  v.length = n ∧ ∀ k < n, Has R p v[k]! len (Z k) ∧ (rdy → Rdys p v[k]!) ∧ (row → InRow v[k]!)
section
variable {rdy row : Prop} {v : List program.Wires} {Z Z' : ℕ → ℕ → Val} {q : program.Program} {c d : ℕ}
theorem Part.nil : Part R p rdy row [] 0 len Z := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Part.push (a : Part R p rdy row v n len Z) {w} (h : Has R p w len (Z n) ∧ (rdy → Rdys p w) ∧ (row → InRow w)) :
    Part R p rdy row (v ++ [w]) (n + 1) len Z := by
  refine ⟨by simp [a.1], fun k hk => ?_⟩
  by_cases e : k = n
  · subst e
    rw [show (v ++ [w])[k]! = w by rw [← a.1]; simp]; exact h
  · rw [prefix_get (List.prefix_append _ _) (by rw [a.1]; omega)]; exact a.2 k (by omega)
theorem Part.mono (a : Part R p rdy row v n len Z) (e : Later R p q) : Part R q rdy row v n len Z :=
  ⟨a.1, fun k hk => let b := a.2 k hk; ⟨b.1.mono e, fun r => (b.2.1 r).mono b.1.valid e, b.2.2⟩⟩
theorem Part.congr (a : Part R p rdy row v n len Z) (e : ∀ k < n, ∀ i < len, Z k i = Z' k i) : Part R p rdy row v n len Z' :=
  ⟨a.1, fun k hk => ⟨(a.2 k hk).1.congr (e k hk), (a.2 k hk).2⟩⟩
theorem mem_bang {w} (h : w ∈ v) : ∃ k < v.length, v[k]! = w := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  exact ⟨k, hk, getElem!_pos v k hk⟩
theorem bang_mem {k} (h : k < v.length) : v[k]! ∈ v := by rw [getElem!_pos v k h]; exact List.getElem_mem h
theorem Part.each (a : Part R p rdy row v n len Z) : Each R p v n len Z := ⟨a.1, fun k hk => (a.2 k hk).1⟩
theorem Part.ready (a : Part R p rdy row v n len Z) (r : rdy) : AllRdy p v := fun w hw => by
  obtain ⟨k, hk, rfl⟩ := mem_bang hw
  exact (a.2 k (a.1 ▸ hk)).2.1 r
theorem Part.rows (a : Part R p rdy row v n len Z) (r : row) : ∀ w ∈ v, InRow w := fun w hw => by
  obtain ⟨k, hk, rfl⟩ := mem_bang hw
  exact (a.2 k (a.1 ▸ hk)).2.2 r
theorem Each.part (a : Each R p v n len Z) (r : AllRdy p v) : Part R p True False v n len Z :=
  ⟨a.1, fun k hk => ⟨a.2 k hk, fun _ => r _ (bang_mem (a.1 ▸ hk)), False.elim⟩⟩
theorem quiet_trans {q'} (a : Quiet R p q c) (b : Quiet R q q' d) : Quiet R p q' (c + d) := (a.trans b).weaken le_rfl (by simp)
theorem quiet_le (a : Quiet R p q c) (h : c ≤ d) : Quiet R p q d := a.weaken h subset_rfl
theorem quiet_room {e : ℕ} (a : Quiet R p q c) (room : Room p e) (h : c + d ≤ e) : Room q d := by
  have := a.size; unfold Room at *; omega
theorem word_max : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
theorem len_lt (x : program.Wires) : x.len.val < 2 ^ 32 := by scalar_tac
end

/-- Run number k of a vector. -/
theorem cut_spec (g : Formed R p) {s : ℕ} (h : Has R p x s X) {L k : Usize} (hL : L.val = len) (pos : 0 < len)
    (le : len * k.val + len ≤ s) {β : Type} {f : program.Wires → Result β} {Q : β → Prop}
    (hf : ∀ w, Has R p w len (fun i => X (len * k.val + i)) ∧ (Rdys p x → Rdys p w) ∧ (InRow x → InRow w) → f w ⦃ y => Q y ⦄) :
    (do let i ← L * k; let i1 ← k + 1#usize; let i2 ← L * i1; let w ← program.Wires.slice x i i2; f w) ⦃ y => Q y ⦄ := by
  have big := word_max; have lt := len_lt x; have e := h.len
  have kl : k.val ≤ len * k.val := Nat.le_mul_of_pos_left _ pos
  refine spec_bind (Usize.mul_spec (by rw [hL]; omega)) fun a ha => ?_
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i hi => ?_
  have hi' : i.val = k.val + 1 := by simpa using hi
  refine spec_bind (Usize.mul_spec (by rw [hL, hi', Nat.mul_succ]; omega)) fun b hb => ?_
  have ha' : a.val = len * k.val := by rw [ha, hL]
  have hb' : b.val = len * k.val + len := by rw [hb, hL, hi', Nat.mul_succ]
  refine spec_bind (slice_spec g h.valid (by omega) (by omega)) fun w ⟨t, l, st⟩ => hf w ?_
  rw [show b.val - a.val = len by omega, ha'] at t
  refine ⟨t.has fun i hi => h.den _ (by omega), fun r i hi => ?_, fun r => ⟨l ▸ r.1, st ▸ r.2⟩⟩
  rw [t.len] at hi; rw [t.wire i hi]; exact r _ (by omega)
theorem runs_part (g : Formed R p) (h : Has R p x (n * len) X) {L : Usize} (hL : L.val = len) (pos : 0 < len) :
    graupel_keygen.slots.runs x L ⦃ v => Part R p (Rdys p x) (InRow x) v.val n len fun k i => X (len * k + i) ⦄ := by
  have big := word_max; have lt := len_lt x; have e := h.len
  have nl : n ≤ n * len := Nat.le_mul_of_pos_right _ pos
  unfold graupel_keygen.slots.runs graupel_keygen.slots.runs_loop
  refine spec_bind (len_spec _) fun i _ => spec_bind (Pl.div_is hL pos) fun _ _ => ?_
  refine spec_bind (len_spec _) fun i2 h2 => spec_bind (Pl.div_is hL pos) fun i3 h3 => ?_
  have hn : i3.val = n := by rw [h3, h2, e, Nat.mul_div_cancel _ pos]
  refine index_loop _ (fun k (v : alloc.vec.Vec program.Wires) => Part R p (Rdys p x) (InRow x) v.val k len fun k i => X (len * k + i))
    _ _ _ _ (by simp) Part.nil ?_ ?_
  · intro k it it' v hk e' a
    simp only [graupel_keygen.slots.runs_loop.body, e', bind_tc_ok]
    have : len * k.val + len ≤ n * len := by rw [← Nat.mul_succ, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    refine cut_spec g h hL pos this fun w hw => ?_
    exact spec_bind (alloc.vec.Vec.push_spec v w (by rw [a.1]; omega)) fun v' hv => spec.ret ⟨v', rfl, hv ▸ a.push hw⟩
  · intro it it' v e' a
    simp only [graupel_keygen.slots.runs_loop.body, e', bind_tc_ok]
    exact spec.ret ⟨_, rfl, hn ▸ a⟩
theorem runs_spec (g : Formed R p) (h : Has R p x (n * len) X) {L : Usize} (hL : L.val = len) (pos : 0 < len) :
    graupel_keygen.slots.runs x L ⦃ v => Each R p v.val n len (fun k i => X (len * k + i)) ∧ (Rdys p x → AllRdy p v.val) ∧
      (InRow x → ∀ w ∈ v.val, InRow w) ⦄ := spec_mono (runs_part g h hL pos) fun _ a => ⟨a.each, a.ready, a.rows⟩
theorem across_spec (g : Formed R p) {v : Slice program.Wires} {Z : ℕ → ℕ → Val} {row s} (h : Part R p True row v.val n s Z)
    {L j : Usize} (hL : L.val = len) (pos : 0 < len) (le : len * j.val + len ≤ s) :
    graupel_keygen.slots.across v L j ⦃ w => Part R p True False w.val n len fun k i => Z k (len * j.val + i) ⦄ := by
  have small : v.val.length ≤ Usize.max := v.property
  have hn : v.len.val = n := by simpa using h.1
  unfold graupel_keygen.slots.across graupel_keygen.slots.across_loop
  refine index_loop _ (fun k (w : alloc.vec.Vec program.Wires) => Part R p True False w.val k len fun k i => Z k (len * j.val + i))
    _ _ _ _ (by simp) Part.nil ?_ ?_
  · intro k it it' w hk e' a
    rw [hn] at hk
    simp only [graupel_keygen.slots.across_loop.body, e', bind_tc_ok]
    refine spec_bind (slice_read v (h.1 ▸ hk)) ?_
    rintro _ rfl
    refine cut_spec g (h.2 k hk).1 hL pos le fun y hy => ?_
    exact spec_bind (alloc.vec.Vec.push_spec w y (by rw [a.1]; have := h.1; omega)) fun w' hw =>
      spec.ret ⟨w', rfl, hw ▸ a.push ⟨hy.1, fun _ => hy.2.1 ((h.2 k hk).2.1 trivial), False.elim⟩⟩
  · intro it it' w e' a
    simp only [graupel_keygen.slots.across_loop.body, e', bind_tc_ok]
    exact spec.ret ⟨_, rfl, hn ▸ a⟩
theorem sum_blocks {M : Type} [AddCommMonoid M] (f : ℕ → M) (s : ℕ) :
    ∑ j ∈ range (256 * s), f j = ∑ b ∈ range s, ∑ k ∈ range 256, f (256 * b + k) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ s]
theorem one_block (f : ℕ → Fp) {i : ℕ} (hn : 256 ∣ n) (hi : i < n) :
    ∑ j ∈ range n, (if i / 256 = j / 256 then f (j % 256) else 0) • X j = ∑ k ∈ range 256, f k • X (256 * (i / 256) + k) := by
  obtain ⟨s, rfl⟩ := hn
  rw [sum_blocks, sum_eq_single (i / 256)]
  · refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [if_pos (by omega), show (256 * (i / 256) + k) % 256 = k by omega]
  · intro b _ ne
    refine sum_eq_zero fun k hk => ?_
    have := mem_range.1 hk
    rw [if_neg (by omega), zero_smul]
  · intro h; exact absurd (mem_range.2 (by omega)) h

variable (g : Good R p)
include g
theorem concat_each {v : Slice program.Wires} {Z : ℕ → ℕ → Val} (h : Each R p v.val n len Z) (room : Room p (n * len + 1)) :
    p.concat v ⦃ y => Quiet R p y.2 (n * len + 1) ∧ Has R y.2 y.1 (n * len) (fun i => Z (i / len) (i % len)) ∧
      (AllRdy p v.val → Rdys y.2 y.1) ⦄ := by
  let f (a : ℕ) : List ℕ := (List.range len).map (wireAt p v.val[a]!)
  have fl (a) : (f a).length = len := by simp [f]
  have ev : v.val = (List.range n).map (v.val[·]!) := List.ext_getElem (by simp [h.1]) fun i h1 _ => by
    simp only [List.getElem_map, List.getElem_range]; exact (getElem!_pos v.val i h1).symm
  have e : v.val.flatMap (wiresOf p) = (List.range n).flatMap f := by
    refine (congrArg (·.flatMap (wiresOf p)) ev).trans ?_
    simp only [List.flatMap_map]
    refine List.flatMap_congr fun a ha => ?_
    simp only [wiresOf, f, (h.2 a (List.mem_range.1 ha)).len]
  have get (i) (hi : i < n * len) : i / len < n ∧ i % len < len ∧
      (v.val.flatMap (wiresOf p))[i]! = wireAt p v.val[i / len]! (i % len) := by
    have pos : 0 < len := Nat.pos_of_ne_zero fun z => by simp [z] at hi
    have a : i / len < n := (Nat.div_lt_iff_lt_mul pos).2 hi
    have b := Nat.mod_lt i pos
    refine ⟨a, b, ?_⟩
    have := Prog.flatMap_get f fl a b
    rw [Nat.div_add_mod] at this
    rw [e, List.getElem!_eq_getElem?_getD, this]
    simp [f, b]
  refine spec_mono (concat_spec g (n := n * len) (fun w hw => ?_) (by rw [e, Prog.flatMap_len f fl, mul_comm]) room)
    fun y ⟨q, b⟩ => ⟨q, b.has fun i hi => ?_, fun r i hi => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem_bang hw
    exact (h.2 k (h.1 ▸ hk)).valid
  · obtain ⟨a, c, e⟩ := get i hi
    have t := h.2 _ a
    rw [e, q.den _ (t.valid.below _ (c.trans_eq t.len.symm)), t.den _ c]
  · rw [b.len] at hi
    obtain ⟨a, c, e⟩ := get i hi
    have t := h.2 _ a
    rw [b.wire i hi, e]
    exact q.rdy _ (t.valid.below _ (c.trans_eq t.len.symm)) (r _ (bang_mem (h.1 ▸ a)) _ (c.trans_eq t.len.symm))
theorem ntt_spec (h : Has R p x n X) (hn : 256 ∣ n) (room : Room p (n + 2)) :
    p.map x .Ntt ⦃ y => Quiet R p y.2 (n + 2) ∧ Has R y.2 y.1 n (ntt X) ∧ (Rdys p x → Rdys y.2 y.1) ⦄ :=
  spec_mono (map_spec g h (m := .Ntt) hn room) fun _ ⟨q, b, r⟩ =>
    ⟨q, b.congr fun i hi => one_block (fun k => psi ^ ((2 * (i % 256) + 1) * k)) hn hi, r⟩
theorem intt_spec (h : Has R p x n X) (hn : 256 ∣ n) (room : Room p (n + 2)) :
    p.map x .InverseNtt ⦃ y => Quiet R p y.2 (n + 2) ∧ Has R y.2 y.1 n (intt X) ∧ (Rdys p x → Rdys y.2 y.1) ⦄ :=
  spec_mono (map_spec g h (m := .InverseNtt) hn room) fun _ ⟨q, b, r⟩ =>
    ⟨q, b.congr fun i hi => one_block (fun k => (256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * k + 1) * (i % 256))) hn hi, r⟩
theorem weighted_spec {v : Slice program.Wires} {Z : ℕ → ℕ → Val} {row} (h : Part R p True row v.val n len Z) (pos : 0 < n)
    {f : Slice U64} {y : ℕ → Fp} (hf : Fps f.val n y) (room : Room p (n + len + 1)) :
    graupel_keygen.slots.weighted p v f ⦃ r => Quiet R p r.2 (n + len + 1) ∧
      Has R r.2 r.1 len (fun i => ∑ j ∈ range n, y j • Z j i) ∧ Rdys r.2 r.1 ⦄ := by
  have hn : v.len.val = n := by simpa using h.1
  have small : n < 2 ^ 31 := by unfold Room at room; omega
  unfold graupel_keygen.slots.weighted graupel_keygen.slots.weighted_loop
  refine spec_bind (index_loop _ (fun k (l : alloc.vec.Vec program.Input) => l.val.length = k ∧ ∀ j < k,
      l.val[j]!.wires = v.val[j]! ∧ Scales R p l.val[j]!.factor 0 len fun _ => y j)
    (fun l => l.val.length = n ∧ ∀ j < n, l.val[j]!.wires = v.val[j]! ∧ Scales R p l.val[j]!.factor 0 len fun _ => y j) _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_) ?_
  · rintro k it it' l hk e ⟨ll, hl⟩
    rw [hn] at hk
    simp only [graupel_keygen.slots.weighted_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_read v (h.1 ▸ hk)) ?_
    rintro _ rfl
    refine spec_bind (slice_read f (hf.1 ▸ hk)) ?_
    rintro _ rfl
    refine spec_bind (factor_number R p 0 len (hf.2 _ hk)) fun t ht => ?_
    refine spec_bind (alloc.vec.Vec.push_spec l _ (below_max (by omega))) fun l' e' => spec.ret ⟨_, rfl, by simp [e', ll], fun j hj => ?_⟩
    by_cases et : j = k.val
    · subst et
      rw [show l'.val[k.val]! = ⟨v.val[k.val]!, t⟩ by rw [e', ← ll]; simp]
      exact ⟨rfl, ht⟩
    · rw [e', prefix_get (List.prefix_append _ _) (by omega)]; exact hl j (by omega)
  · intro it it' l e a
    simp only [graupel_keygen.slots.weighted_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hn ▸ a⟩
  rintro l ⟨ll, hl⟩
  rw [← deref_val l] at ll hl
  exact spec_mono (lanes_spec g (inputs := l.deref) ll pos (F := fun j _ => y j) (Y := Z) (Nat.zero_le _)
    (fun j hj => ⟨(hl j hj).1 ▸ (h.2 j hj).1, (hl j hj).2⟩) room)
    fun r ⟨q, b, _, _, z⟩ => ⟨q, b, z (Nat.zero_le _) fun j hj => (hl j hj).1 ▸ (h.2 j hj).2.1 trivial⟩
theorem each_weighted_spec {v : Slice program.Wires} {Z : ℕ → ℕ → Val} {row} (h : Part R p True row v.val n len Z) (pos : 0 < n)
    {s : ℕ} {A : Matrix (Fin s) (Fin n) Fp} {t : alloc.vec.Vec (alloc.vec.Vec U64)} (ht : Mat t.val A)
    (room : Room p (s * (n + len + 1))) :
    graupel_keygen.slots.each_weighted p v t.deref ⦃ r => Quiet R p r.2 (s * (n + len + 1)) ∧
      Part R r.2 True False r.1.val s len fun k i => ∑ j ∈ range n, entry A k j • Z j i ⦄ := by
  rw [← deref_val t] at ht
  have hs : t.deref.len.val = s := by simpa using ht.1
  have small : s < 2 ^ 31 := by
    have : s ≤ s * (n + len + 1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold Room at room; omega
  unfold graupel_keygen.slots.each_weighted graupel_keygen.slots.each_weighted_loop
  refine index_loop _ (fun k (y : program.Program × alloc.vec.Vec program.Wires) => Quiet R p y.1 (k * (n + len + 1)) ∧
    Part R y.1 True False y.2.val k len fun k i => ∑ j ∈ range n, entry A k j • Z j i) _ _ _ _ (by simp)
    ⟨by simpa using Step.refl g, Part.nil⟩ ?_ ?_
  · rintro k it it' ⟨q, o⟩ hk e ⟨a, b⟩
    rw [hs] at hk
    dsimp only at a b
    have le : (k.val + 1) * (n + len + 1) ≤ s * (n + len + 1) := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at le
    simp only [graupel_keygen.slots.each_weighted_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (slice_read _ (ht.1 ▸ hk)) ?_
    rintro _ rfl
    refine spec_bind (weighted_spec a.good (h.mono a.toLater) pos (y := entry A k.val) (by rw [deref_val]; exact ht.2 _ hk) (quiet_room a room le))
      fun ⟨w, q'⟩ ⟨a', b', r⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (alloc.vec.Vec.push_spec o w (below_max (by rw [b.1]; omega))) fun o' e' => spec.ret ⟨_, rfl, ?_, ?_⟩
    · rw [Nat.succ_mul]; exact quiet_trans a a'
    · dsimp only; rw [e']; exact (b.mono a'.toLater).push ⟨b', fun _ => r, False.elim⟩
  · rintro it it' ⟨q, o⟩ e a
    simp only [graupel_keygen.slots.each_weighted_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hs ▸ a⟩
omit g in
theorem row_val : graupel_keygen.slots.ROW.val = 256 := by unfold graupel_keygen.slots.ROW; rfl
/-- Vector j joins run j of each of the vectors w. -/
theorem gather_spec {w : alloc.vec.Vec program.Wires} {Z : ℕ → ℕ → Val} (h : Part R p True False w.val n len Z) {b : Usize} {c : ℕ}
    (hb : b.val = c) (le : 256 * c ≤ len) {u : alloc.vec.Vec program.Wires} (hu : u.val = []) (room : Room p (c * (n * 256 + 1))) :
    graupel_keygen.slots.points_main_loop ⟨0#usize, b⟩ p w u ⦃ r => Quiet R p r.1 (c * (n * 256 + 1)) ∧
      Part R r.1 True False r.2.val c (n * 256) fun j i => Z (i / 256) (256 * j + i % 256) ⦄ := by
  have small : c < 2 ^ 31 := by
    have : c ≤ c * (n * 256 + 1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold Room at room; omega
  unfold graupel_keygen.slots.points_main_loop
  refine index_loop _ (fun k (y : program.Program × alloc.vec.Vec program.Wires) => Quiet R p y.1 (k * (n * 256 + 1)) ∧
    Part R y.1 True False y.2.val k (n * 256) fun j i => Z (i / 256) (256 * j + i % 256)) _ _ _ _ (by simp)
    ⟨by simpa using Step.refl g, by rw [hu]; exact Part.nil⟩ ?_ ?_
  · rintro k it it' ⟨q, o⟩ hk e ⟨a, t⟩
    rw [hb] at hk
    dsimp only at a t
    have le' : (k.val + 1) * (n * 256 + 1) ≤ c * (n * 256 + 1) := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at le'
    simp only [graupel_keygen.slots.points_main_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have h' := h.mono a.toLater
    rw [← deref_val w] at h'
    refine spec_bind (across_spec a.good.toFormed h' row_val (by norm_num) (by omega)) fun v hv => ?_
    rw [← deref_val v] at hv
    refine spec_bind (concat_each a.good hv.each (quiet_room a room le')) fun ⟨z, q'⟩ ⟨a', b', r⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (alloc.vec.Vec.push_spec o z (below_max (by rw [t.1]; omega))) fun o' e' => spec.ret ⟨_, rfl, ?_, ?_⟩
    · rw [Nat.succ_mul]; exact quiet_trans a a'
    · dsimp only; rw [e']; exact (t.mono a'.toLater).push ⟨b', fun _ => r (hv.ready trivial), False.elim⟩
  · rintro it it' ⟨q, o⟩ e a
    simp only [graupel_keygen.slots.points_main_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hb ▸ a⟩
omit g in
theorem gather_eq : @graupel_keygen.slots.from_points_main_loop = @graupel_keygen.slots.points_main_loop := by
  unfold graupel_keygen.slots.from_points_main_loop graupel_keygen.slots.points_main_loop
    graupel_keygen.slots.from_points_main_loop.body graupel_keygen.slots.points_main_loop.body
  rfl
omit g in
theorem Part.of_rdy {q : program.Program} {v s l Z} {a b : Prop} (h : Part R q a b v s l Z) (ha : a) : Part R q True False v s l Z :=
  ⟨h.1, fun k hk => ⟨(h.2 k hk).1, fun _ => (h.2 k hk).2.1 ha, False.elim⟩⟩

variable (hm : MapsAre m)
include hm
theorem points_small_spec (h : Has R p x 15360 X) (rdy : Rdys p x) (room : Room p (2 ^ 17)) :
    graupel_keygen.slots.points_small p m x ⦃ y => Quiet R p y.2 (2 ^ 17) ∧
      Each R y.2 y.1.val 119 256 (fun k t => smallPoints X (256 * k + t)) ∧ AllRdy y.2 y.1.val ⦄ := by
  unfold graupel_keygen.slots.points_small
  refine spec_bind (ntt_spec g h (by norm_num) (by unfold Room at *; omega)) fun ⟨s, q⟩ ⟨a, b, r⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (runs_part (n := 60) a.good.toFormed b row_val (by norm_num)) fun v hv => ?_
  have hv := hv.of_rdy (r rdy)
  rw [← deref_val v] at hv
  refine spec_mono (each_weighted_spec a.good hv (by norm_num) hm.to_points (quiet_room a room (by norm_num))) fun y ⟨a', t⟩ =>
    ⟨quiet_le (quiet_trans a a') (by norm_num), (t.congr fun k _ i hi => ?_).each, t.ready trivial⟩
  rw [smallPoints, show (256 * k + i) / 256 = k by omega, show (256 * k + i) % 256 = i by omega]
theorem from_small_spec {v : Slice program.Wires} (h : Each R p v.val 119 256 fun k t => X (256 * k + t)) (rdy : AllRdy p v.val)
    (room : Room p (2 ^ 17)) : graupel_keygen.slots.from_points_small p m v ⦃ y => Quiet R p y.2 (2 ^ 17) ∧
      Has R y.2 y.1 15360 (fromSmall X) ∧ Rdys y.2 y.1 ⦄ := by
  unfold graupel_keygen.slots.from_points_small
  refine spec_bind (each_weighted_spec g (h.part rdy) (by norm_num) hm.from_points (by unfold Room at *; omega)) fun ⟨u, q⟩ ⟨a, t⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  dsimp only at a t
  rw [← deref_val u] at t
  refine spec_bind (concat_each a.good t.each (quiet_room a room (by norm_num))) fun ⟨s, q'⟩ ⟨a', b, r⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  have a2 := quiet_trans a a'
  exact spec_mono (intt_spec a'.good b (by norm_num) (quiet_room a2 room (by norm_num))) fun y ⟨a3, b', r'⟩ =>
    ⟨quiet_le (quiet_trans a2 a3) (by norm_num), b', r' (r (t.ready trivial))⟩
theorem points_main_spec (h : Has R p x 61440 X) (rdy : Rdys p x) (room : Room p (2 ^ 19)) :
    graupel_keygen.slots.points_main p m x ⦃ y => Quiet R p y.2 (2 ^ 19) ∧
      Each R y.2 y.1.val 119 1024 (fun k t => mainPoints X (1024 * k + t)) ∧ AllRdy y.2 y.1.val ⦄ := by
  have units : graupel_keygen.slots.UNITS.val = 60 := by unfold graupel_keygen.slots.UNITS; rfl
  unfold graupel_keygen.slots.points_main
  refine spec_bind (ntt_spec g h (by norm_num) (by unfold Room at *; omega)) fun ⟨s, q⟩ ⟨a, b, r⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pl.mul_is (n := 15360) (by rw [row_val, units]) (by norm_num)) fun i hi => ?_
  refine spec_bind (runs_part (n := 4) a.good.toFormed b hi (by norm_num)) fun v hv => ?_
  have hv := hv.of_rdy (r rdy)
  rw [← deref_val v] at hv
  refine spec_bind (each_weighted_spec a.good hv (by norm_num) hm.to_parts (quiet_room a room (by norm_num))) fun ⟨w, q1⟩ ⟨a1, t1⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  have a2 := quiet_trans a a1
  refine spec_bind (gather_spec a1.good t1 units (by norm_num) rfl (quiet_room a2 room (by norm_num))) fun ⟨q2, u⟩ ⟨a3, t2⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  dsimp only at a3 t2
  have a4 := quiet_trans a2 a3
  rw [← deref_val u] at t2
  refine spec_mono (each_weighted_spec a3.good t2 (by norm_num) hm.to_points (quiet_room a4 room (by norm_num))) fun y ⟨a5, t⟩ =>
    ⟨quiet_le (quiet_trans a4 a5) (by norm_num), (t.congr fun k _ i hi => ?_).each, t.ready trivial⟩
  rw [mainPoints, show (1024 * k + i) / 1024 = k by omega, show (1024 * k + i) / 256 % 4 = i / 256 by omega,
    show (1024 * k + i) % 256 = i % 256 by omega]
  simp only [Nat.add_assoc]
theorem from_main_spec {v : Slice program.Wires} (h : Each R p v.val 119 1024 fun k t => X (1024 * k + t)) (rdy : AllRdy p v.val)
    (room : Room p (2 ^ 19)) : graupel_keygen.slots.from_points_main p m v ⦃ y => Quiet R p y.2 (2 ^ 19) ∧
      Has R y.2 y.1 61440 (fromMain X) ∧ Rdys y.2 y.1 ⦄ := by
  have parts : graupel_keygen.slots.PARTS.val = 4 := by unfold graupel_keygen.slots.PARTS; rfl
  unfold graupel_keygen.slots.from_points_main
  rw [gather_eq]
  refine spec_bind (each_weighted_spec g (h.part rdy) (by norm_num) hm.from_points (by unfold Room at *; omega)) fun ⟨u, q⟩ ⟨a, t⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (gather_spec a.good t parts (by norm_num) rfl (quiet_room a room (by norm_num))) fun ⟨q1, w⟩ ⟨a1, t1⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  dsimp only at a1 t1
  have a2 := quiet_trans a a1
  rw [← deref_val w] at t1
  refine spec_bind (each_weighted_spec a1.good t1 (by norm_num) hm.from_parts (quiet_room a2 room (by norm_num))) fun ⟨z, q2⟩ ⟨a3, t2⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  dsimp only at a3 t2
  have a4 := quiet_trans a2 a3
  rw [← deref_val z] at t2
  refine spec_bind (concat_each a3.good t2.each (quiet_room a4 room (by norm_num))) fun ⟨s, q3⟩ ⟨a5, b, r⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  have a6 := quiet_trans a4 a5
  have b' : Has R q3 s 61440 fun i => ∑ r ∈ range 4, entry fromParts (i / 15360) r •
      ∑ k ∈ range 119, entry fromPoints (i / 256 % 60) k • X (1024 * k + 256 * r + i % 256) := b.congr fun i _ => by
    rw [show i % (60 * 256) / 256 = i / 256 % 60 by omega, show i % (60 * 256) % 256 = i % 256 by omega]
    simp only [Nat.add_assoc]
  exact spec_mono (intt_spec a5.good b' (by norm_num) (quiet_room a6 room (by norm_num))) fun y ⟨a7, b2, r'⟩ =>
    ⟨quiet_le (quiet_trans a6 a7) (by norm_num), b2, r' (r (t2.ready trivial))⟩
end Refine.GraupelKeygen.Program
