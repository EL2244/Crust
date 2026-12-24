import Refine.GlazeEngine.Proof.Gadgets
import Refine.MoulinUnaided.Proof.Program.Small
/-! # The levels of the table, and the opening of E -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_engine Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.OnEngine
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh

variable [X : glaze_engine.Ext] {r : Request} {R : Prog.Run} {p p' : program.Program} {g : gates.Gates} {ls : List (Fresh × ℕ)} {h c : ℕ}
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

variable (C : Core r g) (st : St r R p ls h c) (hc : c + 2 ^ 26 < 2 ^ 31) (a : Roots r R p g (r.n + 7))
include C st hc a
theorem leaf_spec (T : Three r R p g) (rdy : Rdys p g.triple) {b x z : Usize} (hb : b.val < 2) (hx : x.val < 2) (hz : z.val < 2)
    (next : ls ++ line r (twin (index (5 - b.val)) (2 * x.val + z.val)) <+: order r) : g.leaf p b x z ⦃ y =>
      Go r R p y.2 ls (line r (twin (index (5 - b.val)) (2 * x.val + z.val))) h c (2 ^ 22) ∧ Lanes r R y.2 y.1 (·.leaf b.val x.val z.val) ⦄ := by
  unfold gates.Gates.leaf
  refine spec_bind (Pₘ := fun y : Usize × Usize => y.1.val = Wires.fixedBy b.val x.val z.val ∧ y.2.val = 5 - b.val) ?_ ?_
  · split
    · rename_i e
      have e : b.val = 0 := congrArg UScalar.val e
      refine spec_bind (shl_is (n := 4) rfl (by omega) hx) fun i hi => spec_bind (shl_is (n := 6) rfl (by omega) hz) fun j hj => ?_
      simp only [Std.lift, bind_tc_ok, spec_ok, UScalar.val_or, hi, hj, e]
      generalize x.val = u at *; generalize z.val = v at *
      interval_cases u <;> interval_cases v <;> exact ⟨rfl, rfl⟩
    · rename_i e
      have e : b.val = 1 := by have : b.val ≠ 0 := fun q => e (UScalar.eq_of_val_eq q); omega
      refine spec_bind (shl_is (n := 3) rfl (by omega) (by simp)) fun k hk => spec_bind (shl_is (n := 5) rfl (by omega) hx) fun i hi => ?_
      simp only [Std.lift, bind_tc_ok]
      refine spec_bind (shl_is (n := 6) rfl (by omega) hz) fun j hj => ?_
      simp only [spec_ok, UScalar.val_or, hi, hj, hk, e]
      generalize x.val = u at *; generalize z.val = v at *
      interval_cases u <;> interval_cases v <;> exact ⟨rfl, rfl⟩
  rintro ⟨t, v⟩ ⟨ht, hv⟩
  dsimp only at ht hv
  have facts : t.val < 128 ∧ t.val % 8 = 0 ∧ (t.val ||| 2 ^ v.val) = t.val + 2 ^ v.val ∧ t.val + 2 ^ v.val < 128 ∧ (t.val + 2 ^ v.val) % 8 = 0 ∧
      ∀ w : Wires, w.carried r.n r.far (twin (index v.val) (2 * x.val + z.val)) = w.form (t.val + 2 ^ v.val) := by
    rw [ht, hv]
    generalize b.val = s at *; generalize x.val = u at *; generalize z.val = v at *
    interval_cases s <;> interval_cases u <;> interval_cases v <;> exact ⟨by decide, by decide, by decide, by decide, by decide, fun _ => rfl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := facts
  refine spec_bind (form_spec C st (by omega) a T rdy ⟨f1, f2⟩) ?_
  rintro ⟨low, p1⟩ ⟨q1, h1, -⟩
  have g1 := st.quiet q1
  refine spec_bind (shl_one (by omega)) fun i hi => ?_
  simp only [Std.lift, bind_tc_ok]
  have e : (t ||| i).val = t.val + 2 ^ v.val := by rw [UScalar.val_or, hi, f3]
  refine spec_bind (form_spec C g1.st (by omega) (a.mono g1.later) (T.mono g1.later) (rdy.mono T.triple.valid g1.later) (by omega)) ?_
  rintro ⟨high, p2⟩ ⟨q2, h2, r2⟩
  have g2 := g1.trans (g1.st.quiet q2)
  refine spec_bind (Pl.mul_is (n := 2 * x.val) rfl (by omega)) fun j hj => spec_bind (Pl.add_is (n := 2 * x.val + z.val) (by rw [hj]) (by omega)) fun k hk => ?_
  rw [← hv, ← hk] at next ⊢
  refine spec_mono (merge_spec C g2.st (s := .Index v) (F := (·.form t.val)) (by omega) (a.mono g2.later) (by simpa [signOf] using next) (h1.mono q2.toLater)
    (h2.congr fun _ _ => by rw [e]; exact congrArg _ (hk ▸ (f6 _).symm)) r2) fun y ⟨g3, h3⟩ => ⟨by simpa [signOf] using (g2.trans g3).weaken (by norm_num), h3.congr fun _ _ => ?_⟩
  simp only [Wires.leaf, ← ht, ← hv, ← hk, signOf]
/-- The mask of leaf i. -/
def leafMask (i : ℕ) : Fresh := twin (index (5 - i / 4)) (2 * (i / 2 % 2) + i % 2)
theorem leaves_spec (T : Three r R p g) (rdy : Rdys p g.triple) (hc' : c + 2 ^ 27 < 2 ^ 31) (next : ls ++ lines r ((List.range 8).map leafMask) <+: order r) :
    g.leaves p ⦃ y => Go r R p y.2 ls (lines r ((List.range 8).map leafMask)) h c (2 ^ 25) ∧ y.1 = { g with level := y.1.level } ∧
      Level r R y.2 y.1.level.val 8 fun i w => w.leaf (i / 4) (i / 2 % 2) (i % 2) ⦄ := by
  unfold gates.Gates.leaves gates.Gates.leaves_loop
  refine spec_bind (index_loop _ (fun i (y : program.Program × alloc.vec.Vec program.Wires) =>
    Go r R p y.1 ls (lines r ((List.range i).map leafMask)) h c (i * 2 ^ 22) ∧ Level r R y.1 y.2.val i fun i w => w.leaf (i / 4) (i / 2 % 2) (i % 2))
    (fun y => Go r R p y.1 ls (lines r ((List.range 8).map leafMask)) h c (8 * 2 ^ 22) ∧ Level r R y.1 y.2.val 8 fun i w => w.leaf (i / 4) (i / 2 % 2) (i % 2))
    _ _ _ (by simp) ⟨by simpa [lines] using Go.refl st, rfl, nofun⟩ ?_ ?_) ?_
  · rintro i it it' ⟨p1, v⟩ hi e ⟨g1, lv⟩
    have hi : i.val < 8 := hi
    obtain ⟨n1, n2⟩ := lines_next hi next
    simp only [gates.Gates.leaves_loop.body, e, bind_tc_ok]
    refine spec_bind (Pl.div_is (d := 4) rfl (by omega)) fun b hb => spec_bind (Pl.div_is (d := 2) rfl (by omega)) fun u hu => ?_
    refine spec_bind (Pl.rem_is (d := 2) rfl (by omega)) fun x hx => spec_bind (Pl.rem_is (d := 2) rfl (by omega)) fun z hz => ?_
    rw [hu] at hx
    refine spec_bind (leaf_spec C g1.st (by omega) (a.mono g1.later) (T.mono g1.later) (rdy.mono T.triple.valid g1.later) (by omega) (by omega) (by omega)
      (by rw [hb, hx, hz]; exact n1)) ?_
    rintro ⟨w, p2⟩ ⟨g2, h2⟩
    rw [hb, hx, hz] at g2 h2
    refine spec_bind (Pl.push_is _ _ (by rw [lv.1]; omega)) fun v' e' => spec.ret ⟨(p2, v'), rfl, ?_, ?_⟩
    · exact n2 ▸ (g1.trans g2).weaken (by omega)
    · exact e' ▸ (lv.mono g2.later).push h2
  · rintro it it' ⟨p1, v⟩ e y
    simp only [gates.Gates.leaves_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, y⟩
  rintro ⟨p1, v⟩ ⟨g1, lv⟩
  exact spec.ret ⟨g1, rfl, lv⟩
theorem third_spec (L : Level r R p g.level.val 8 fun i w => w.leaf (i / 4) (i / 2 % 2) (i % 2)) (rdy : ∀ i < 8, Rdys p g.level.val[i]!)
    (next : ls ++ lines r ((List.range 4).map (twin (index 6))) <+: order r) :
    g.third p ⦃ y => Go r R p y.2 ls (lines r ((List.range 4).map (twin (index 6)))) h c (2 ^ 25) ∧ y.1 = { g with level := y.1.level } ∧
      Level r R y.2 y.1.level.val 4 fun i w => w.node (i / 2) (i % 2) ⦄ := by
  unfold gates.Gates.third gates.Gates.third_loop
  refine spec_bind (index_loop _ (fun i (y : program.Program × alloc.vec.Vec program.Wires) =>
    Go r R p y.1 ls (lines r ((List.range i).map (twin (index 6)))) h c (i * 2 ^ 21) ∧ Level r R y.1 y.2.val i fun i w => w.node (i / 2) (i % 2))
    (fun y => y.1 = g ∧ Go r R p y.2.1 ls (lines r ((List.range 4).map (twin (index 6)))) h c (4 * 2 ^ 21) ∧
      Level r R y.2.1 y.2.2.val 4 fun i w => w.node (i / 2) (i % 2))
    _ _ _ (by simp) ⟨by simpa [lines] using Go.refl st, rfl, nofun⟩ ?_ ?_) ?_
  · rintro i it it' ⟨p1, v⟩ hi e ⟨g1, lv⟩
    have hi : i.val < 4 := hi
    obtain ⟨n1, n2⟩ := lines_next hi next
    simp only [gates.Gates.third_loop.body, e, bind_tc_ok]
    refine spec_bind (Pl.mul_is (n := 2 * i.val) rfl (by omega)) fun j hj => spec_bind (Pl.vec_at _ (by rw [L.1]; omega)) ?_
    rintro _ rfl
    refine spec_bind (Pl.mul_is (n := 2 * i.val) rfl (by omega)) fun j' hj' => spec_bind (Pl.add_is (n := 2 * i.val + 1) (by rw [hj']; rfl) (by omega)) fun k hk => ?_
    refine spec_bind (Pl.vec_at _ (by rw [L.1]; omega)) ?_
    rintro _ rfl
    rw [hj, hk]
    have hl := L.2 (2 * i.val) (by omega); have hh := L.2 (2 * i.val + 1) (by omega)
    refine spec_bind (merge_spec C g1.st (s := .Index 6#usize) (F := (·.leaf (2 * i.val / 4) (2 * i.val / 2 % 2) (2 * i.val % 2))) (by omega) (a.mono g1.later) n1 (hl.mono g1.later) ((hh.mono g1.later).congr fun _ _ => ?_)
      ((rdy _ (by omega)).mono hh.valid g1.later)) ?_
    · generalize i.val = u at *
      interval_cases u <;> rfl
    rintro ⟨w, p2⟩ ⟨g2, h2⟩
    refine spec_bind (Pl.push_is _ _ (by rw [lv.1]; omega)) fun v' e' => spec.ret ⟨(p2, v'), rfl, ?_, ?_⟩
    · exact n2 ▸ (g1.trans g2).weaken (by omega)
    · refine e' ▸ (lv.mono g2.later).push (h2.congr fun _ _ => ?_)
      generalize i.val = u at *
      interval_cases u <;> rfl
  · rintro it it' ⟨p1, v⟩ e y
    simp only [gates.Gates.third_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, rfl, y⟩
  rintro ⟨_, p1, v⟩ ⟨rfl, g1, lv⟩
  exact spec.ret ⟨g1.weaken (by norm_num), rfl, lv⟩
theorem second_spec (L : Level r R p g.level.val 4 fun i w => w.node (i / 2) (i % 2)) (rdy : ∀ i < 4, Rdys p g.level.val[i]!)
    (next : ls ++ lines r [twin (index 4) 4, twin (index 5) 4] <+: order r) :
    g.second p ⦃ y => Go r R p y.2 ls (lines r [twin (index 4) 4, twin (index 5) 4]) h c (2 ^ 25) ∧ y.1 = { g with level := y.1.level } ∧
      Level r R y.2 y.1.level.val 2 fun i w => w.side i ⦄ := by
  have e : lines r [twin (index 4) 4, twin (index 5) 4] = line r (twin (index 4) 4) ++ line r (twin (index 5) 4) := by simp [lines]
  rw [e] at next ⊢
  unfold gates.Gates.second
  rw [vec_at _ (by rw [L.1]; decide), bind_tc_ok, vec_at _ (by rw [L.1]; decide), bind_tc_ok]
  refine spec_bind (merge_spec C st (s := .Index 4#usize) (F := (·.node 0 0)) (by omega) a (.trans (by rw [← List.append_assoc]; exact List.prefix_append _ _) next)
    (L.2 0 (by omega)) (L.2 1 (by omega)) (rdy 1 (by omega))) ?_
  rintro ⟨x, p1⟩ ⟨g1, h1⟩
  refine spec_bind (Pl.vec_at _ (by rw [L.1]; decide)) ?_
  rintro _ rfl
  refine spec_bind (Pl.vec_at _ (by rw [L.1]; decide)) ?_
  rintro _ rfl
  refine spec_bind (merge_spec C g1.st (s := .Index 5#usize) (F := (·.node 1 0)) (by omega) (a.mono g1.later) (by rwa [List.append_assoc])
    ((L.2 2 (by omega)).mono g1.later) ((L.2 3 (by omega)).mono g1.later) ((rdy 3 (by omega)).mono (L.2 3 (by omega)).valid g1.later)) ?_
  rintro ⟨y, p2⟩ ⟨g2, h2⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec.ret ⟨(g1.trans g2).weaken (by norm_num), rfl, rfl, fun i hi => ?_⟩
  interval_cases i
  exacts [h1.mono g2.later, h2]
theorem root_spec (L : Level r R p g.level.val 2 fun i w => w.side i) (rdy : ∀ i < 2, Rdys p g.level.val[i]!)
    (next : ls ++ lines r [twin (index 3) 0] <+: order r) :
    g.root p ⦃ y => Go r R p y.2 ls (lines r [twin (index 3) 0]) h c (2 ^ 25) ∧ y.1 = { g with level := y.1.level } ∧
      Level r R y.2 y.1.level.val 1 fun _ w => w.side 0 + w.times (index 3) 0 ⦄ := by
  have e : lines r [twin (index 3) 0] = line r (twin (index 3) 0) := by simp [lines]
  rw [e] at next ⊢
  unfold gates.Gates.root
  rw [vec_at _ (by rw [L.1]; decide), bind_tc_ok, vec_at _ (by rw [L.1]; decide), bind_tc_ok]
  refine spec_bind (merge_spec C st (s := .Index 3#usize) (F := (·.side 0)) (by omega) a next (L.2 0 (by omega))
    ((L.2 1 (by omega)).congr fun _ _ => by simp only [signOf]; rfl) (rdy 1 (by omega))) ?_
  rintro ⟨x, p1⟩ ⟨g1, h1⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec.ret ⟨g1.weaken (by norm_num), rfl, rfl, fun i hi => ?_⟩
  interval_cases i
  exact h1
omit a in
theorem open_e_spec (ch : Lanes r R p g.chain (·.chain r.n r.far (r.n - 2))) (rc : Rdys p g.chain)
    (L : Level r R p g.level.val 1 fun _ w => w.side 0 + w.times (index 3) 0) (rdy : Rdys p g.level.val[0]!) (next : ls ++ line r (mask 0) <+: order r) :
    g.open_e p ⦃ y => Go r R p y.2 ls (line r (mask 0)) h c (2 ^ 20) ∧ y.1 = { g with tie := y.1.tie, e := y.1.e } ∧
      Lanes r R y.2 y.1.e (·.E r.n r.far) ∧ y.1.tie.first.val = number r (mask 0, 0) ⦄ := by
  have fit := C.placed.fits
  have A := few fit
  have sz := st.size
  obtain ⟨u, eu, hu⟩ := spec_imp_exists (unit_spec (X := X))
  unfold gates.Gates.open_e
  have pull {α : Type} (k : moulin_core.field.Fp → Result α) : (do
      let i ← glaze.params.UNITS_PER_LN2; let j ← lift (UScalar.hcast .I64 i); let f ← moulin_core.field.Fp.from_i64 j; k f) = k u := by
    rw [← bind_tc_ok u k, ← eu]; simp only [bind_assoc]
  rw [pull, vec_at _ (by rw [L.1]; decide), bind_tc_ok]
  refine spec_bind (combine_spec st.good ch (L.2 0 (by omega)) hu fp_one (by unfold Prog.Room; omega)) ?_
  rintro ⟨e, p1⟩ ⟨q1, h1, r1⟩
  have h1 : Lanes r R p1 e (·.E r.n r.far) := h1.congr fun _ _ => by simp only [Wires.E, map_add (val r) (_ • _), map_smul, one_smul]
  have s1 := (st.quiet q1).st
  have lt (k) (hk : k < r.A) : addr r k (mask 0) < 16384 * cts r := addr_lt fit hk (by simp [Fresh.Used])
  have top := fit.2.2.1
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U32 => nats v.val = (List.range r.A).map (addr r · (mask 0))) ?_ fun v hv => ?_
  · unfold gates.Gates.open_e_loop
    refine index_loop _ (fun i (v : alloc.vec.Vec U32) => nats v.val = (List.range i).map (addr r · (mask 0))) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' v hk e hv
      have hk : k.val < r.A := C.placed.attempts ▸ hk
      simp only [gates.Gates.open_e_loop.body, e, bind_tc_ok]
      refine spec_bind (mask_spec C.placed hk (v := 0#usize) (by decide)) ?_
      rintro ⟨x, b⟩ ⟨hx, -⟩
      have := lt _ hk
      refine spec_bind (slot_spec (by dsimp only at hx; rw [hx]; show addr r k.val (mask 0) < _; omega)) fun w hw => ?_
      exact spec_bind (Pl.push_is _ _ (by rw [Pl.nats_len hv]; omega)) fun v' e' => spec.ret ⟨v', rfl, e' ▸ Pl.nats_push hv (hw.trans hx)⟩
    · intro it it' v e hv
      simp only [gates.Gates.open_e_loop.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, C.placed.attempts ▸ hv⟩
  have lv := Pl.nats_len hv
  have dv : v.deref.val = v.val := by simp
  have one := (s1.good.den_base le_rfl).2.2
  rw [s1.one, oneOf] at one
  have z1 := s1.size
  refine spec_bind (list_spec s1.good (l := v.deref) (fun w hw => ?_) (by rw [dv, lv]; unfold Prog.Room; omega)) ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (dv ▸ hw)
    have := Pl.nats_at hv (lv ▸ hi); have := lt i (lv ▸ hi)
    rw [getElem!_pos v.val i hi] at *; omega
  rintro ⟨m, p2⟩ ⟨q2, h2⟩
  rw [dv, lv] at q2 h2
  have g2 := (st.quiet q1).trans (s1.quiet q2)
  have s2 := g2.st
  simp only [List.append_nil] at s2 g2
  have z2 := s2.size
  have un : Unused p2 m r.A (addr r · (mask 0)) := by
    refine ⟨h2.congr fun i hi => Pl.nats_at hv hi, fun i hi => by rw [s2.layout.cts_eq]; exact lt i hi, fun i hi u => ?_, fun i hi j hj e => ?_⟩
    · obtain ⟨y, hy, e⟩ := s2.used _ u
      exact (line_at (V := 0) fit next hi).2.2.2 y hy e.symm
    · exact (addr_inj fit hi hj (by simp [Fresh.Used]) (by simp [Fresh.Used]) e).1
  refine spec_bind (open_masked_spec s2.good (h1.mono q2.toLater) ((r1 rc rdy).mono h1.valid q2.toLater) un (by unfold Prog.Room; omega)) ?_
  rintro ⟨o, p3⟩ ⟨q3, o1, -⟩
  have e3 : ((List.range r.A).map fun k => val r ((wires r R.vals k).E r.n r.far) - cell (addr r k (mask 0))) =
      (line r (mask 0)).map (val r ∘ masked r R.vals) := by
    rw [line, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    rw [← val_x (V := R.vals) fit (List.mem_range.1 hk) (by simp [Fresh.Used]), ← map_sub]; rfl
  rw [e3] at q3
  have g3 := s2.step q3
  refine spec.ret ⟨⟨g2.later.trans g3.later, ?_⟩, rfl, h1.mono (q2.toLater.trans q3.toLater), ?_⟩
  · exact { g3.st with size := g3.st.size.trans (by omega) }
  · show o.first.val = _
    rw [show o.first = _ from o1, s2.count, (line_at (V := 0) fit next fit.1).1, Nat.add_zero]
end Refine.GlazeEngine.Prog
