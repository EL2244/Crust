import Refine.GlazeKeygen.Proof.Draws.Root
import Refine.GlazeKeygen.Proof.Draws.Lanes
/-! # Up to four draws -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo.Rp (Input column cell put_cell column_eq clone_array zeros_spec)
namespace Dw

/-- The draw on the stream f at the variances v: its verdict and its values. -/
def Drew (c : Class) (v : ℕ × ℕ) (f : Flow) (good : Bool) (out : List Short) : Prop :=
  out.length = c.polys ∧ (good = true ↔ (c.sample v f).isSome) ∧ ∀ x ∈ c.sample v f, ∀ e < 256 * c.polys, (at' out e).val = x e
theorem drew {c : Class} {v : ℕ × ℕ} {f : Flow} {blocks : List Gauss.Block} {good one two}
    (hd : Gauss.Drawn (v.1, 2 ^ 16) (v.2, 2 ^ 16) c.par.l c.par.k blocks good one two)
    (hb : ∀ n < 64 * (c.polys / 2), bytes (blocks[n]!).val = read f (136 * n) 136) : Drew c v f good (one ++ two) := by
  obtain ⟨l1, l2⟩ := hd.lengths
  have bit := Glaze.Nonce.bit_eq (f := f) (i := 0) (per := c.polys / 2) (blocks := blocks) (by simpa using hb)
  have fl := hd.flag
  have h1 := hd.one_eq
  have h2 := hd.two_eq
  rw [show c.par.l + c.par.k = c.polys from rfl, bit] at fl h1 h2
  have p : c.polys = c.par.l + c.par.k := rfl
  unfold Drew Class.sample
  dsimp only at fl h1 h2 ⊢
  refine ⟨by simp [l1, l2, p], by rw [fl]; generalize Gauss.fails _ _ _ _ _ = b; cases b <;> simp, fun x hx e he => ?_⟩
  split_ifs at hx with g
  · cases hx
  · cases hx
    dsimp only
    rw [at']
    split_ifs with a
    · rw [← h1 _ (by omega) _ (by omega), Gauss.coeff, getElem!_pos (_ ++ _) _ (by simp; omega), List.getElem_append_left (by omega),
        getElem!_pos one _ (by omega)]
    · rw [← h2 _ (by omega) _ (by omega), Gauss.coeff, getElem!_pos (_ ++ _) _ (by simp; omega), List.getElem_append_right (by omega),
        getElem!_pos two _ (by omega)]
      simp [l1]
theorem at_drop {T : Type} [Inhabited T] (v : List (Std.Array T 256#usize)) (a p e : ℕ) (he : e < 256 * p) (h : a + p ≤ v.length) :
    at' ((v.drop a).take p) e = at' v (256 * a + e) := by
  rw [at', at', show (256 * a + e) / 256 = a + e / 256 by omega, show (256 * a + e) % 256 = e % 256 by omega,
    getElem!_pos (List.take _ _) _ (by simp; omega), getElem!_pos v _ (by omega), List.getElem_take, List.getElem_drop]
/-- Writing t at place a leaves the runs before it. -/
theorem run_before {α : Type} (o t : List α) (a b p : ℕ) (h : a + t.length ≤ o.length) (hb : b + p ≤ a) :
    ((o.take a ++ t ++ o.drop (a + t.length)).drop b).take p = (o.drop b).take p := by
  rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega), List.drop_take,
    List.take_take, min_eq_left (by omega)]
theorem run_at {α : Type} (o t : List α) (a b p : ℕ) (h : a + t.length ≤ o.length) (hb : b + p ≤ t.length) :
    ((o.take a ++ t ++ o.drop (a + t.length)).drop (a + b)).take p = (t.drop b).take p := by
  rw [List.append_assoc, ← List.drop_drop, List.drop_left' (by simp; omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]
theorem polys_le {c : Class} (h : Facts c) : 11 ≤ c.polys ∧ c.polys ≤ 15 := by
  have := h.sizes.2.2.2.2.2.2; unfold Class.polys; omega
/-- The stream of the draw of the others w. -/
def flow (k : Held) (w : ℕ) : Flow :=
  cshake (if (k.grp w).card = k.c.m then "glaze/key-piece" else "glaze/key-noise") (k.salt ++ le 8 (word (k.grp w)) ++ k.root (k.grp w))
/-- The first n runs of polynomials hold the draws of the list. -/
def Each (k : Held) (a : ℕ) (L : List ℕ) (n : ℕ) (good : Bool) (out : List Short) : Prop :=
  (good = true ↔ ∀ m < n, (k.c.sample (k.c.level (a + 1)) (flow k L[m]!)).isSome) ∧
  ∀ m < n, ∃ g, Drew k.c (k.c.level (a + 1)) (flow k L[m]!) g ((out.drop (k.c.polys * m)).take k.c.polys)

variable [pingo.Keys]
theorem min_spec (x y : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize x y ⦃ r => r.val = min x.val y.val ⦄ := by
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, core.cmp.impls.PartialOrdUsize.lt, liftFun2, bind_tc_ok]
  split <;> simp_all <;> scalar_tac
theorem name_spec (hw : Words64) {s k} (h : IsSource s k) (seeds : Slice U8) (hd : Seeded seeds.val k) (w : U32) (h1 : w.val < 2 ^ (k.c.N - 1))
    (h2 : pop w.val < k.c.m) (l : Usize) (hl : l.val < 4) (x : Input) : s.name seeds w l x ⦃ y =>
      column y l.val = k.salt ++ le 8 (word (k.grp w.val)) ++ k.root (k.grp w.val) ∧ ∀ m ≠ l.val, column y m = column x m ⦄ := by
  have F := h.cls.facts
  obtain ⟨-, hT, hN, -⟩ := F.sizes
  have := h.i
  unfold draws.Source.name
  step with IsClass.n h.cls as ⟨n, en⟩
  step as ⟨n1, e1⟩
  step with IsClass.m h.cls as ⟨m, em⟩
  step as ⟨m1, e2⟩
  step with root_spec hw F h.i.2 s.sid h.names.1 s.i n1 m1 h.i.1 (by omega) (by omega) seeds hd w h1 h2 as ⟨r, er⟩
  step with name_loop x l hl s.salt r as ⟨y, c1, c2⟩
  step with with_spec s.i w (by omega) (h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) as ⟨u, eu⟩
  step as ⟨a, back, ea, eb⟩
  simp only [lift, bind_tc_ok]
  step with upd a l (UScalar.cast .U64 u) hl as ⟨a1, e3⟩
  have p (i m : ℕ) : cell (back a1) i m = if i = 8 ∧ m = l.val then (UScalar.cast .U64 u).val else cell y i m := by
    rw [eb, e3, ea]; exact put_cell y 8#usize l (by simp) hl _ i m
  refine ⟨?_, fun m hm => by rw [column_eq, column_eq]; exact List.flatMap_congr fun w _ => by rw [p, c2 w m hm]; simp [hm]⟩
  rw [column_of c1 p, h.names.2, er, (grp_facts hN h.i.2 h1).1, ← h.i.1, ← eu]; simp
theorem load_loop (hw : Words64) {s k} (h : IsSource s k) (seeds : Slice U8) (hd : Seeded seeds.val k) (others : Slice U32) (hl : others.length ≤ 4)
    (ho : ∀ w ∈ others.val, w.val < 2 ^ (k.c.N - 1) ∧ pop w.val < k.c.m) (room : draws.Room) :
    draws.Source.four_loop0 ⟨0#usize, others.len⟩ s.class s.i s.sid s.salt s.shapes s.labels seeds others room ⦃ r => r.blocks = room.blocks ∧
      ∀ l < others.length, let w := (nats others.val)[l]!; column r.input.val l = k.salt ++ le 8 (word (k.grp w)) ++ k.root (k.grp w) ⦄ := by
  unfold draws.Source.four_loop0
  refine index_loop _ (fun j (r : draws.Room) => r.blocks = room.blocks ∧ ∀ l < j, let w := (nats others.val)[l]!
    column r.input.val l = k.salt ++ le 8 (word (k.grp w)) ++ k.root (k.grp w)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' r hj e ⟨q1, q2⟩
    have hj : l.val < others.val.length := by simpa using hj
    simp only [draws.Source.four_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    step as ⟨w, ew⟩
    obtain ⟨w1, w2⟩ := ho w (ew ▸ List.getElem_mem _)
    step with name_spec hw h seeds hd w w1 w2 l (by simp at hl; omega) r.input.val as ⟨y, c1, c2⟩
    refine ⟨_, rfl, q1, fun j hj' => ?_⟩
    by_cases c : j = l.val
    · rw [c, Pingo.nats_get _ _ hj, ← ew]; exact c1
    · dsimp only; rw [c2 j c]; exact q2 j (by omega)
  · rintro it it' r e q
    simp only [draws.Source.four_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using q⟩
theorem sample_loop {x} {k : Held} (h : IsClass x k.c) {a : ℕ} {s : gauss.Shape}
    (hs : Gauss.IsShape s ((k.c.level (a + 1)).1, 2 ^ 16) ((k.c.level (a + 1)).2, 2 ^ 16) k.c.par.l k.c.par.k) (L : List ℕ) (u n p : Usize) (hu : u.val ≤ 4)
    (hn : n.val = 64 * (k.c.polys / 2)) (hp : p.val = k.c.polys) (b : Blocks) (lb : b.val.val.length = 4 * n.val)
    (hb : ∀ l < u.val, ∀ j < n.val, bytes (b.val.val[n.val * l + j]!).val = read (flow k L[l]!) (136 * j) 136) (out : Slice Short)
    (ho : k.c.polys * u.val ≤ out.val.length) : draws.Source.four_loop2 ⟨0#usize, u⟩ x b out s n p true ⦃ out' good =>
      out'.val.length = out.val.length ∧ Each k a L u.val good out'.val ⦄ := by
  have P := polys_le h.facts
  have pp : k.c.polys = k.c.par.l + k.c.par.k := rfl
  have big := usize_big
  unfold draws.Source.four_loop2
  refine index_loop _ (fun l (y : Slice Short × Bool) => y.1.val.length = out.val.length ∧ Each k a L l y.2 y.1.val) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro l it it' ⟨o, gd⟩ hl e ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3
    have m1 : k.c.polys * (l.val + 1) ≤ k.c.polys * u.val := Nat.mul_le_mul_left _ hl
    have m2 : k.c.polys * u.val ≤ 15 * 4 := Nat.mul_le_mul P.2 hu
    have m3 : (l.val + 1) * n.val ≤ 4 * n.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_succ] at m1
    rw [Nat.succ_mul] at m3
    simp only [draws.Source.four_loop2.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with Usize.mul_spec (x := p) (y := l) (by rw [hp]; omega) as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step with Usize.mul_spec (x := p) (y := i1) (by rw [hp, e1, Nat.mul_succ]; omega) as ⟨i2, e2⟩
    rw [hp] at e0
    rw [hp, e1, Nat.mul_succ] at e2
    step as ⟨t, back, t1, t2, t3⟩
    step with IsClass.parts h as ⟨i3, _, e3, _⟩
    have lt : t.val.length = k.c.polys := by simp at t2; omega
    step as ⟨one, two, back2, s1, s2, s3, s4, s5⟩
    step with Usize.mul_spec (x := l) (y := n) (by omega) as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step with Usize.mul_spec (x := i5) (y := n) (by rw [e5, Nat.succ_mul]; omega) as ⟨i6, e6⟩
    rw [e5, Nat.succ_mul] at e6
    step as ⟨bl, b1, b2⟩
    step with Gauss.sample_spec hs bl one two (by simp at b2; omega) (by simp at s1; omega) (by simp at s2; omega) as ⟨g1, one1, two1, hd⟩
    step as ⟨g2, eg⟩
    have d := drew (f := flow k L[l.val]!) hd fun j hj => by
      rw [b1, Pingo.Dr.slice_get _ _ _ _ (by omega) (by omega), ← hb l hl j (by omega), e4, mul_comm]
    have ej : (back2 (one1, two1)).val = one1.val ++ two1.val :=
      (s5 one1 two1 (by have := hd.lengths.1; simp at s1 ⊢; omega) (by have := hd.lengths.2; simp at s2 ⊢; omega)).1
    rw [← ej] at d
    have ld := d.1
    have eo : (back (back2 (one1, two1))).val = o.val.take (k.c.polys * l.val) ++ (back2 (one1, two1)).val ++
        o.val.drop (k.c.polys * l.val + (back2 (one1, two1)).val.length) := by
      rw [t3]
      erw [Slice.setSlice!_val]
      rw [Pingo.Four.setSlice_fit o.val _ i0.val (by omega), e0]
    refine ⟨_, rfl, by rw [eo]; simp; omega, ?_, fun m hm => ?_⟩
    · rw [Bool.and_eq_true, q2, eg, d.2.1, Nat.forall_lt_succ_right]
    · dsimp only
      rw [eo]
      by_cases c : m = l.val
      · have := run_at o.val (back2 (one1, two1)).val (k.c.polys * l.val) 0 k.c.polys (by omega) (by omega)
        rw [Nat.add_zero, List.drop_zero, List.take_of_length_le (l := (back2 (one1, two1)).val) (by omega)] at this
        exact ⟨g1, by rw [c, this]; exact d⟩
      · have : k.c.polys * (m + 1) ≤ k.c.polys * l.val := Nat.mul_le_mul_left _ (by omega)
        rw [run_before _ _ _ _ _ (by omega) (by rwa [Nat.mul_succ] at this)]
        exact q3 m (by omega)
  · rintro it it' ⟨o, gd⟩ e q
    simp only [draws.Source.four_loop2.body, e, bind_tc_ok]
    exact ⟨_, rfl, q⟩
theorem four_spec (hw : Words64) {s k} (h : IsSource s k) (seeds : Slice U8) (hd : Seeded seeds.val k) (a : Usize) (ha : a.val < k.c.m)
    (others : Slice U32) (ho : ∀ w ∈ nats others.val, w ∈ k.level a.val) (hl : others.length ≤ 4) (room) (hr : IsRoom room k.c)
    (out : Slice Short) (hn : k.c.polys * others.length ≤ out.length) : s.four seeds a others room out ⦃ good room' out' =>
      IsRoom room' k.c ∧ out'.length = out.length ∧ Each k a.val (nats others.val) others.length good out'.val ⦄ := by
  have F := h.cls.facts
  have P := polys_le F
  obtain ⟨-, hT, hN, hm, -⟩ := F.sizes
  obtain ⟨sh, e0, hs⟩ := h.shapes.2 a.val ha
  obtain ⟨la, lb, el, l0, l1⟩ := h.labels
  have mem (w) (hw : w ∈ nats others.val) : w < 2 ^ (k.c.N - 1) ∧ pop w = a.val := (mem_lex_range (by omega)).1 (ho w hw)
  have := h.shapes.1
  unfold draws.Source.four
  step as ⟨shape, es⟩
  obtain rfl : shape = sh := by rw [es]; exact (List.getElem?_eq_some_iff.1 e0).2
  step as ⟨i, ei⟩
  step with IsClass.m h.cls as ⟨m, em⟩
  simp only [lift, bind_tc_ok]
  obtain ⟨nm, en⟩ : ∃ nm, nm = if a.val + 1 = k.c.m then "glaze/key-piece" else "glaze/key-noise" := ⟨_, rfl⟩
  have lab : Array.index_usize s.labels (core.convert.num.FromUsizeBool.from (decide (i = m))) ⦃ y =>
      Pingo.Four.Labels y nm ∧ label nm ≠ [] ∧ (label nm).length < 32 ⦄ := by
    by_cases c : i = m
    · rw [if_pos (by rw [← ei, ← em, c])] at en
      rw [decide_eq_true c, show core.convert.num.FromUsizeBool.from true = 1#usize from rfl]
      step as ⟨y, ey⟩
      simp only [el] at ey
      exact en ▸ ⟨ey ▸ l1, by decide, by decide⟩
    · rw [if_neg (by rw [← ei, ← em]; exact fun q => c (UScalar.eq_of_val_eq q))] at en
      rw [decide_eq_false c, show core.convert.num.FromUsizeBool.from false = 0#usize from rfl]
      step as ⟨y, ey⟩
      simp only [el] at ey
      exact en ▸ ⟨ey ▸ l0, by decide, by decide⟩
  step with lab as ⟨y, y1, y2, y3⟩
  step with Gauss.blocks_spec hs as ⟨n, hn'⟩
  step with IsClass.polys h.cls as ⟨p, hp⟩
  step with load_loop hw h seeds hd others hl (fun w hw => by have := mem w.val (List.mem_map_of_mem hw); omega) room as ⟨r, r1, r2⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with Pingo.Four.labelled_spec y1 y2 y3 r.input.val as ⟨four, hf⟩
  have nn : n.val = 64 * (k.c.polys / 2) := hn'
  step with squeeze_spec hw n (by omega) r.blocks (by rw [r1, nn]; exact hr) four _ hf as ⟨z, z1, z2⟩
  have key := sample_loop h.cls hs (nats others.val) others.len n p (by simpa using hl) nn hp z z1 (fun l hl' j hj => by
    have hl' : l < others.length := by simpa using hl'
    have ln : l < (nats others.val).length := by simpa [nats] using hl'
    obtain ⟨w1, w2⟩ := mem _ (Pingo.Sto.bang_mem ln)
    rw [z2 l (by omega) j hj, flow, (grp_facts hN h.i.2 w1).2.1, w2, ← en, ← r2 l hl']; rfl) out (by simpa using hn)
  step with key as ⟨o, g, o1, o2⟩
  exact ⟨by rw [IsRoom, ← nn]; exact z1, o1, by simpa using o2⟩
end Dw

end Refine.GlazeKeygen
