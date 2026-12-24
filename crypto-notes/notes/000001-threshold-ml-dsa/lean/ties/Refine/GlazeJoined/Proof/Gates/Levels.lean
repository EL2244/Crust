import Refine.GlazeJoined.Proof.Gates.Gadgets
import Refine.MoulinUnaided.Proof.Program.Small
/-! # The levels of the comb -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.JoinedGates.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_joined Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.Joined.OnEngine
open _root_.Glaze.Game.Joined.OnEngine.Sign _root_.Glaze.Game.Joined.OnEngine.Fresh

variable [X : glaze_joined.Ext] {r : Request} {R : Prog.Run} {p p' : program.Program} {g : gates.Gates} {ls : List (Fresh × ℕ)} {h c : ℕ}
omit X in
theorem bits32 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> simp [*]
omit X in
theorem shl_is {x : Usize} {k : I32} {n : ℕ} (hk : k.val = n) (hn : n < 8) (hx : x.val < 2) : x <<< k ⦃ z => z.val = x.val * 2 ^ n ⦄ := by
  have := bits32
  refine spec_mono (Usize.ShiftLeft_IScalar_spec x k (by omega) (by omega)) fun z e => ?_
  have : 2 ^ n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hn.le
  rw [e.1, Nat.shiftLeft_eq, show IScalar.toNat k = n by simp [IScalar.toNat, hk]]
  exact Nat.mod_eq_of_lt (by have : x.val * 2 ^ n ≤ 1 * 2 ^ 8 := Nat.mul_le_mul (by omega) this; scalar_tac)
omit X in
theorem shl_one {k : Usize} (hk : k.val < 8) : 1#usize <<< k ⦃ z => z.val = 2 ^ k.val ⦄ := by
  have := bits32
  refine spec_mono (Usize.ShiftLeft_spec 1#usize k (by omega)) fun z e => ?_
  have : 2 ^ k.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hk.le
  rw [e.1, Nat.shiftLeft_eq, show (1#usize).val = 1 from rfl, one_mul]
  exact Nat.mod_eq_of_lt (by scalar_tac)
omit X in
theorem Go.refl (st : St r R p ls h c) : Go r R p p ls [] h c 0 := ⟨.refl R p, by rwa [List.append_nil]⟩
omit X in
theorem Level.push {v n F w} (a : Level r R p v n F) (b : Lanes r R p w (F n)) : Level r R p (v ++ [w]) (n + 1) F := by
  refine ⟨by simp [a.1], fun i hi => ?_⟩
  rw [Pl.bang_push, a.1]
  split_ifs with e
  exacts [e ▸ b, a.2 i (by omega)]
/-- The lines of these masks. -/
def lines (r : Request) (ms : List Fresh) : List (Fresh × ℕ) := ms.flatMap (line r)
omit X in
theorem lines_next {f : ℕ → Fresh} {n i : ℕ} (hi : i < n) (hp : ls ++ lines r ((List.range n).map f) <+: order r) :
    ls ++ lines r ((List.range i).map f) ++ line r (f i) <+: order r ∧
      lines r ((List.range i).map f) ++ line r (f i) = lines r ((List.range (i + 1)).map f) := by
  have e : lines r ((List.range i).map f) ++ line r (f i) = lines r ((List.range (i + 1)).map f) := by simp [lines, List.range_succ]
  refine ⟨?_, e⟩
  rw [List.append_assoc, e]
  obtain ⟨t, ht⟩ : List.range (i + 1) <+: List.range n := by
    rw [← min_eq_left (show i + 1 ≤ n from hi), ← List.take_range]; exact List.take_prefix _ _
  refine .trans ((List.prefix_append_right_inj _).2 ⟨lines r (t.map f), ?_⟩) hp
  rw [← ht]; simp [lines]

omit X in
theorem shl_by {x k : Usize} (hk : k.val < 8) (hx : x.val < 8) : x <<< k ⦃ z => z.val = x.val * 2 ^ k.val ⦄ := by
  have := bits32
  refine spec_mono (Usize.ShiftLeft_spec x k (by omega)) fun z e => ?_
  have : 2 ^ k.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hk.le
  rw [e.1, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by have : x.val * 2 ^ k.val ≤ 8 * 2 ^ 8 := Nat.mul_le_mul (by omega) this; scalar_tac)
omit X in
theorem leaf_facts (w : Bool) : ∀ b < 2, ∀ j < 2 * 2 ^ w.toNat, let t := Wires.fixedBy w b j
    (b * 2 ^ 3 ||| j >>> w.toNat * 2 ^ (4 + b) ||| (j &&& w.toNat) * 2 ^ 6) = t ∧ (t ||| 2 ^ (5 - b)) = t + 2 ^ (5 - b) ∧ t % 8 = 0 ∧
    (t + 2 ^ (5 - b)) % 8 = 0 ∧ t + 2 ^ (5 - b) + 8 ≤ 2 ^ (6 + w.toNat) ∧ j >>> w.toNat < 2 ∧ (j &&& w.toNat) < 2 ∧ j ≠ 2 ^ (1 + w.toNat) := by
  cases w <;> decide
/-- The mask of leaf i, with m leaves for each of the two halves. -/
def leafMask (m i : ℕ) : Fresh := twin (index (5 - i / m)) (i % m)

variable (C : Core r g) (st : St r R p ls h c) (hc : c + 2 ^ 26 < 2 ^ 31) (a : Kept r R p g)
include C st hc a
theorem leaves_spec (T : Three r R p g) (rdy : Rdys p g.triple) (next : ls ++ lines r ((List.range (4 * 2 ^ r.w.toNat)).map (leafMask (2 * 2 ^ r.w.toNat))) <+: order r) :
    g.leaves p ⦃ y => Go r R p y.2 ls (lines r ((List.range (4 * 2 ^ r.w.toNat)).map (leafMask (2 * 2 ^ r.w.toNat)))) h c (2 ^ 25) ∧
      y.1 = { g with level := y.1.level } ∧
      Level r R y.2 y.1.level.val (4 * 2 ^ r.w.toNat) fun i w => w.leaf r.w (i / (2 * 2 ^ r.w.toNat)) (i % (2 * 2 ^ r.w.toNat)) ⦄ := by
  have w1 := r.w.toNat_le; have := bits32
  have facts := leaf_facts r.w
  rw [show 4 * 2 ^ r.w.toNat = 2 * (2 * 2 ^ r.w.toNat) by ring] at next ⊢
  generalize hm : 2 * 2 ^ r.w.toNat = m at next facts ⊢
  have m4 : 0 < m ∧ m ≤ 4 := by rw [← hm]; cases r.w <;> decide
  let Q (i : ℕ) (q : program.Program) (v : alloc.vec.Vec program.Wires) : Prop :=
    Go r R p q ls (lines r ((List.range i).map (leafMask m))) h c (i * 2 ^ 22) ∧ Level r R q v.val i fun i w => w.leaf r.w (i / m) (i % m)
  unfold gates.Gates.leaves gates.Gates.leaves_loop0
  refine spec_bind (Pl.sub_is (n := r.w.toNat) C.placed.index) fun w hw => spec_bind (shl_by (by omega) (by decide)) fun _ _ => ?_
  refine spec_bind (index_loop _ (fun b (y : alloc.vec.Vec program.Wires × program.Program × alloc.vec.Vec program.Wires) => Q (b * m) y.2.1 y.2.2)
    (fun y => Q (2 * m) y.1 y.2) _ _ _ (by simp) ⟨by simpa [lines] using Go.refl st, by simp [Level, alloc.vec.Vec.with_capacity]⟩ ?_ ?_) ?_
  · rintro b it it' ⟨v, p1, l⟩ hb e hq
    have hb : b.val < 2 := hb
    simp only [gates.Gates.leaves_loop0.body, e, bind_tc_ok]
    refine spec_bind (shl_by (by omega) (by decide)) fun n hn => ?_
    replace hn : n.val = m := by rw [hn, hw, ← hm]; rfl
    refine spec_bind (Pₘ := fun y => Q ((b.val + 1) * m) y.2.1 y.2.2) ?_ fun ⟨v, p2, l⟩ hq => spec.ret ⟨_, rfl, hq⟩
    unfold gates.Gates.leaves_loop0_loop0
    refine index_loop _ (fun j (y : alloc.vec.Vec program.Wires × program.Program × alloc.vec.Vec program.Wires) => Q (b.val * m + j) y.2.1 y.2.2)
      _ _ _ _ (by simp) hq ?_ ?_
    · rintro j it it' ⟨v, p1, l⟩ hj e ⟨g1, lv⟩
      rw [hn] at hj
      have lt : b.val * m + j.val < 2 * m ∧ b.val * m + j.val < 8 := by interval_cases b.val <;> omega
      obtain ⟨n1, n2⟩ := lines_next lt.1 next
      have d1 : (b.val * m + j.val) / m = b.val := by rw [add_comm, Nat.add_mul_div_right _ _ m4.1, Nat.div_eq_of_lt hj, zero_add]
      have d2 : (b.val * m + j.val) % m = j.val := by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := facts b.val hb j.val hj
      rw [leafMask, d1, d2] at n1 n2
      dsimp only at g1 lv
      obtain ⟨z, hz⟩ : ∃ z, z = (b.val * m + j.val) * 2 ^ 22 := ⟨_, rfl⟩
      have hc' : c + z + 2 ^ 23 < 2 ^ 31 := by have := lt.2; clear * - hz this hc; omega
      rw [← hz] at g1
      simp only [gates.Gates.leaves_loop0_loop0.body, e, bind_tc_ok, Std.lift]
      refine spec_bind (shl_is (n := 3) rfl (by omega) hb) fun i5 h5 => spec_bind (Usize.ShiftRight_spec j w (by omega)) fun i6 h6 => ?_
      replace h6 : i6.val = j.val >>> r.w.toNat := hw ▸ h6.1
      refine spec_bind (Pl.add_is (n := 4 + b.val) rfl (by omega)) fun i7 h7 => spec_bind (shl_by (by omega) (by omega)) fun i8 h8 => ?_
      have h10 : (j &&& w).val = j.val &&& r.w.toNat := by rw [UScalar.val_and, hw]
      refine spec_bind (shl_is (n := 6) rfl (by omega) (by omega)) fun i11 h11 => ?_
      have ht : (i5 ||| i8 ||| i11).val = Wires.fixedBy r.w b.val j.val := by rw [UScalar.val_or, UScalar.val_or, h5, h8, h6, h7, h11, h10, f0]
      generalize i5 ||| i8 ||| i11 = t at ht ⊢
      rw [← ht] at f1 f2 f3 f4
      have C' (v) : Core r { g with level := v } := ⟨C.1, C.2, C.3, C.4⟩
      have T' {q} (l : Later R p q) : Three r R q { g with level := v } := ⟨(T.mono l).1, (T.mono l).2⟩
      refine spec_bind (form_spec (C' v) g1.st (by linarith) (a.mono g1.later) (T' g1.later) (rdy.mono T.triple.valid g1.later)
        ⟨(Nat.add_le_add_right (Nat.le_add_right ..) 8).trans f4, f2⟩) ?_
      rintro ⟨low, p2⟩ ⟨q2, h2, -⟩
      have g2 := g1.quiet q2 le_rfl
      refine spec_bind (Pl.sub_is (n := 5 - b.val) (by simp; omega)) fun s hs => spec_bind (shl_one (by omega)) fun u hu => ?_
      have eu : (t ||| u).val = t.val + 2 ^ (5 - b.val) := by rw [UScalar.val_or, hu, hs, f1]
      refine spec_bind (form_spec (C' v) g2.st (by linarith) (a.mono g2.later) (T' g2.later) (rdy.mono T.triple.valid g2.later) (eu ▸ ⟨f4, f3⟩)) ?_
      rintro ⟨high, p3⟩ ⟨q3, h3, r3⟩
      have g3 := g2.quiet q3 le_rfl
      refine spec_bind (Pl.sub_is (n := 5 - b.val) (by simp; omega)) fun s' hs' => ?_
      generalize er : alloc.slice.Slice.into_vec (Std.Array.to_slice _) = ret
      have vr : ret.val = [low, high] := er ▸ rfl
      have h3' : Lanes r R p3 high (·.carried r.n r.far r.w (twin (signOf (.Index s')) j.val)) := h3.congr fun _ _ => by
        rw [eu, signOf, hs', ht]
        interval_cases b.val <;> simp only [Wires.carried, if_neg f7]
      refine spec_bind (merge_at (C' ret) g3.st (a.mono g3.later) (by linarith) (s := .Index s') (i := 0#usize) (j := j) (F := (·.form r.w t.val))
        (by rw [signOf, hs']; exact n1) (by rw [vr]; exact ⟨show 1 < 2 by decide, by decide⟩) (by rw [vr]; exact h2.mono q3.toLater) (by rw [vr]; exact h3')
        (by rw [vr]; exact r3)) ?_
      rintro ⟨x, p4⟩ ⟨g4, h4⟩
      rw [signOf, hs'] at g4 h4
      refine spec_bind (Pl.push_is _ _ (by rw [lv.1]; omega)) fun v' e' => spec.ret ⟨(_, p4, v'), rfl, ?_, ?_⟩
      · exact n2 ▸ (g3.trans g4).weaken (by rw [hz, ← Nat.add_assoc (b.val * m), Nat.succ_mul]; omega)
      · refine e' ▸ (lv.mono (q2.toLater.trans (q3.toLater.trans g4.later))).push (h4.congr fun _ _ => ?_)
        simp only [Wires.leaf, d1, d2, ht]
    · rintro it it' ⟨v, p1, l⟩ e hq
      simp only [gates.Gates.leaves_loop0_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, by rwa [hn, ← Nat.succ_mul] at hq⟩
  · rintro it it' ⟨v, p1, l⟩ e y
    simp only [gates.Gates.leaves_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, y⟩
  rintro ⟨p1, v⟩ ⟨g1, lv⟩
  exact spec.ret ⟨g1.weaken (by omega), rfl, lv⟩
theorem third_spec (hw : r.w = true) (L : Level r R p g.level.val 8 fun i w => w.leaf r.w (i / 4) (i % 4)) (rdy : ∀ i < 8, Rdys p g.level.val[i]!)
    (next : ls ++ lines r ((List.range 4).map (twin (index 6))) <+: order r) :
    g.third p ⦃ y => Go r R p y.2 ls (lines r ((List.range 4).map (twin (index 6)))) h c (2 ^ 25) ∧ y.1 = { g with level := y.1.level } ∧
      Level r R y.2 y.1.level.val 4 fun i w => w.node r.w (i / 2) (i % 2) ⦄ := by
  unfold gates.Gates.third gates.Gates.third_loop
  refine spec_bind (index_loop _ (fun i (y : program.Program × alloc.vec.Vec program.Wires) =>
    Go r R p y.1 ls (lines r ((List.range i).map (twin (index 6)))) h c (i * 2 ^ 21) ∧ Level r R y.1 y.2.val i fun i w => w.node r.w (i / 2) (i % 2))
    (fun y => Go r R p y.1 ls (lines r ((List.range 4).map (twin (index 6)))) h c (4 * 2 ^ 21) ∧ Level r R y.1 y.2.val 4 fun i w => w.node r.w (i / 2) (i % 2))
    _ _ _ (by simp) ⟨by simpa [lines] using Go.refl st, rfl, nofun⟩ ?_ ?_) ?_
  · rintro i it it' ⟨p1, v⟩ hi e ⟨g1, lv⟩
    have hi : i.val < 4 := hi
    obtain ⟨n1, n2⟩ := lines_next hi next
    simp only [gates.Gates.third_loop.body, e, bind_tc_ok]
    refine spec_bind (Pl.mul_is (n := 2 * i.val) rfl (by omega)) fun j hj => ?_
    have hl := L.2 j.val (by omega); have hh := L.2 (j.val + 1) (by omega)
    refine spec_bind (merge_at C g1.st (a.mono g1.later) (by linarith) (s := .Index 6#usize) (i := j) (F := (·.leaf r.w (j.val / 4) (j.val % 4))) n1
      (by rw [L.1]; omega) (hl.mono g1.later)
      ((hh.mono g1.later).congr fun _ _ => ?_) ((rdy _ (by omega)).mono hh.valid g1.later)) ?_
    · rw [hj]
      generalize i.val = u at *
      interval_cases u <;> rfl
    rintro ⟨w, p2⟩ ⟨g2, h2⟩
    refine spec_bind (Pl.push_is _ _ (by rw [lv.1]; omega)) fun v' e' => spec.ret ⟨(p2, v'), rfl, ?_, ?_⟩
    · exact n2 ▸ (g1.trans g2).weaken (by omega)
    · refine e' ▸ (lv.mono g2.later).push (h2.congr fun _ _ => ?_)
      simp only [Wires.node, hw, if_true, hj]
      generalize i.val = u at *
      interval_cases u <;> rfl
  · rintro it it' ⟨p1, v⟩ e y
    simp only [gates.Gates.third_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, y⟩
  rintro ⟨p1, v⟩ ⟨g1, lv⟩
  exact spec.ret ⟨g1.weaken (by norm_num), rfl, lv⟩
theorem second_spec (L : Level r R p g.level.val 4 fun i w => w.node r.w (i / 2) (i % 2)) (rdy : ∀ i < 4, Rdys p g.level.val[i]!)
    (next : ls ++ lines r [twin (index 4) (2 ^ (1 + r.w.toNat)), twin (index 5) (2 ^ (1 + r.w.toNat))] <+: order r) :
    g.second p ⦃ y => Go r R p y.2 ls (lines r [twin (index 4) (2 ^ (1 + r.w.toNat)), twin (index 5) (2 ^ (1 + r.w.toNat))]) h c (2 ^ 25) ∧
      y.1 = { g with level := y.1.level } ∧ Level r R y.2 y.1.level.val 2 fun i w => w.side r.w i ⦄ := by
  have pw : 3 + 2 * r.w.toNat = 1 + 2 ^ (1 + r.w.toNat) := by cases r.w <;> rfl
  simp only [lines, List.flatMap_cons, List.flatMap_nil, List.append_nil] at next ⊢
  unfold gates.Gates.second
  refine spec_bind (twins_spec C.placed (s := .Index 4#usize) (by simp [signOf]; omega)) fun i hi => ?_
  refine spec_bind (Pl.sub_is (n := 2 ^ (1 + r.w.toNat)) (by rw [hi]; exact pw)) fun m hm => ?_
  rw [← hm] at next ⊢
  refine spec_bind (merge_at C st a (by omega) (s := .Index 4#usize) (i := 0#usize) (F := (·.node r.w 0 0))
    (.trans (by rw [← List.append_assoc]; exact List.prefix_append _ _) next) (by rw [L.1]; decide) (L.2 0 (by omega))
    ((L.2 1 (by omega)).congr fun _ _ => congrArg _ (if_pos hm).symm) (rdy 1 (by omega))) ?_
  rintro ⟨x, p1⟩ ⟨g1, h1⟩
  refine spec_bind (merge_at C g1.st (a.mono g1.later) (by omega) (s := .Index 5#usize) (i := 2#usize) (F := (·.node r.w 1 0)) (by rwa [List.append_assoc])
    (by rw [L.1]; decide) ((L.2 2 (by omega)).mono g1.later) (((L.2 3 (by omega)).congr fun _ _ => congrArg _ (if_pos hm).symm).mono g1.later)
    ((rdy 3 (by omega)).mono (L.2 3 (by omega)).valid g1.later)) ?_
  rintro ⟨y, p2⟩ ⟨g2, h2⟩
  simp only [Std.lift, bind_tc_ok]
  rw [hm] at h1 h2
  refine spec.ret ⟨(g1.trans g2).weaken (by norm_num), rfl, rfl, fun i hi => ?_⟩
  interval_cases i
  exacts [h1.mono g2.later, h2]
end Refine.JoinedGates.Prog
