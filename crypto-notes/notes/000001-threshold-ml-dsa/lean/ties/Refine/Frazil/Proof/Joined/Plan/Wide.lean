import Refine.Frazil.Proof.Joined.Plan.Gates
import Refine.Frazil.Proof.Joined.Depth.Named
/-! # Joins, products with public vectors, and pieces -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
open frazil.batch (Builder)
open Refine.Frazil.Batch (call gates lanesOf)
open Refine.Frazil.Tables (slice)
open Depth (wdepth)
set_option maxRecDepth 8000
variable {c c' : Program} {n k K : ℕ}

/-- The reply of an open place on bits, which stands after round r. -/
def Opn (c : Program) (e : Public) (k r : ℕ) : Prop := Told c.plan e .Bit k r ∧ (shown c.plan e.val).ready.val = r ∧ ∃ s ∈ c.plan.steps.val, s.round.val = r
theorem Goes.opn {e r} (g : Goes c c') (h : Opn c e k r) : Opn c' e k r :=
  ⟨g.grows.told h.1, by rw [shown, (prefix_get g.grows.publics h.1.1.1).2]; exact h.2.1, h.2.2.imp fun _ t => ⟨g.grows.steps.subset t.1, t.2⟩⟩
/-- A source of bits that all holders but j know. -/
def Piece (c : Program) (w : Wire) (k j : ℕ) : Prop := Live c w .Bit k 0 ∧ Sourced c.plan w ∧ ∀ i < c.plan.terms.n.val, i ≠ j → Knows c.plan w.val i
theorem Goes.piece {w j} (g : Goes c c') (h : Piece c w k j) : Piece c' w k j :=
  ⟨g.live h.1, g.grows.sourced h.2.1, fun i hi e => by rw [Knows, (g.grows.node _ h.1.1.1).2.1]; exact h.2.2 i (g.1.fixed.1 ▸ hi) e⟩
/-- The runs of a join, as the engine reads them. -/
abbrev joined (l : List (Wire × ℕ × ℕ)) : List (Wire × Usize × Usize) := l.map fun x => (x.1, Script.word x.2.1, Script.word x.2.2)
theorem joined_facts {l : List (Wire × ℕ × ℕ)} {s : List (ℕ × ℕ × ℕ)} {M : ℕ} (hM : M < 2 ^ 32)
    (h : List.Forall₂ (fun x y => ∃ j ≤ M, Live c x.1 .Bit j y.1 ∧ x.2.1 + x.2.2 ≤ j) l s) :
    (∀ x ∈ joined l, (Has c x.1.val ∧ x.2.1.val < cap) ∧ (node c.plan x.1.val).ring = .Bit ∧ x.2.1.val + x.2.2.val ≤ (node c.plan x.1.val).count.val) ∧
    (joined l).map (·.2.2.val) = l.map (·.2.2) ∧ (joined l).map (fun x => (Build.wire c x.1).ready.val) = s.map (·.1) := by
  induction h with
  | nil => exact ⟨by simp, rfl, rfl⟩
  | @cons x y _ _ a _ ih =>
    obtain ⟨j, hj, a, b⟩ := a
    have v1 : (Script.word x.2.1).val = x.2.1 := wval (by omega)
    have v2 : (Script.word x.2.2).val = x.2.2 := wval (by omega)
    refine ⟨fun z hz => (List.mem_cons.1 hz).elim (fun e => ?_) (ih.1 z), congrArg₂ List.cons v2 ih.2.1, congrArg₂ List.cons a.2.2 ih.2.2⟩
    rw [e]
    exact ⟨⟨a.1, by rw [v1, cap]; omega⟩, a.2.1.2.1, by rw [v1, v2, a.2.1.2.2]; exact b⟩
theorem holders_less {m j i : ℕ} (hm : m ≤ 31) (hi : i < m) (hj : j < 32) (e : i ≠ j) : (Build.set (2 ^ m - 1) &&& ~~~Script.set (2 ^ j)).val.testBit i := by
  have lt : 2 ^ m - 1 < 2 ^ 32 := by have := Nat.pow_le_pow_right (n := 2) (by norm_num) hm; omega
  show (BitVec.ofNat 32 (2 ^ m - 1) &&& ~~~BitVec.ofNat 32 (2 ^ j)).toNat.testBit i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  simp [hi, Ne.symm e, show i < 32 by omega]

variable (E : Engine) (W : Words64) (h : St c n)
include E W h
theorem concat_eq {l s M} (hM : M < 2 ^ 32) (hl : List.Forall₂ (fun x y => ∃ j ≤ M, Live c x.1 .Bit j y.1 ∧ x.2.1 + x.2.2 ≤ j) l s) (len : l.length ≤ 64)
    (e : (l.map (·.2.2)).sum = k) (hk : k + 70 ≤ K) (hn : n + K < 2 ^ 31) : let a := Build.concat (joined l) c
    Program.concat c (slice (joined l)) = ok a ∧ (∃ x, Adds c a.2 [x] [] [] ∧ x.ready.val = wdepth.join s ∧ (∃ v, x.op = .Concat v) ∧
      x.ring = .Bit ∧ x.slot = Build.slotOf c .Bit ∧ x.sealed = false) ∧
    St a.2 (n + K) ∧ Go [] c a.2 ∧ Live a.2 a.1 .Bit k (wdepth.join s) ∧ a.1 = word c.plan.nodes.val.length := by
  obtain ⟨f1, f2, f3⟩ := joined_facts hM hl
  have v : (slice (joined l)).val = joined l := slice_val (by simp; omega)
  have le := h.lengths
  have ok : (Call.concat (joined l)).Ok c := fun x hx => (f1 x hx).1
  have ck : (Call.concat (joined l)).cost c ≤ K := by simp only [Call.cost, f2, e, List.length_map]; omega
  have r : Build.most ((joined l).map fun x => (Build.wire c x.1).ready.val) ≤ n / 512 := most_le fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := h.ready_le (f1 y hy).1.1.1; unfold Build.wire; omega
  have vr := wval (r.trans_lt (by omega : n / 512 < 2 ^ 32))
  have A : Adds c (Build.concat (joined l) c).2 [_] [] [] :=
    ⟨snoc_val (v := c.plan.nodes) (by omega), by simp; rfl, by simp; rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  obtain ⟨s', g⟩ := h.next E ok ck hn A (by simp; omega)
    ⟨fun y hy => by rw [List.mem_singleton.1 hy]; exact (congrArg (· * 512) vr).trans_le (by omega), by simp⟩ (by simp)
  have rd := vr.trans (congrArg Build.most f3)
  obtain ⟨x, -⟩ := live_of (Adds.last (t := []) h (by omega) A (by simp) (by simp) rfl) (k := k) (by show (word _).val = _; rw [f2, e, wval (by omega)]) rd
  exact ⟨by rw [(made E W c).concat _ (v.symm ▸ h.may ok ck hn), v], ⟨_, A, rd, ⟨_, rfl⟩, rfl, rfl, rfl⟩, s', A.pure g (by simp), x, rfl⟩
theorem times_eq {a e r u} (ha : Live c a .Bit k r) (he : Opn c e k u) (hk : 4 ≤ K) (hn : n + K < 2 ^ 31) : let y := Build.and a e c
    Program.and c a e = ok y ∧ (∃ x, Adds c y.2 [x] [] [] ∧ x.ready.val = max r u ∧ x.op = .And a e ∧ x.ring = .Bit ∧ x.slot = Build.slotOf c .Bit ∧ x.sealed = false) ∧
    St y.2 (n + K) ∧ Go [] c y.2 ∧ Live y.2 y.1 .Bit k (max r u) ∧ y.1 = word c.plan.nodes.val.length := by
  have le := h.lengths
  have ok : (Call.and a e).Ok c := ⟨ha.1, he.1.1.1⟩
  have ck : (Call.and a e).cost c ≤ K := by simp only [Call.cost]; omega
  have r1 := h.ready_le ha.1.1
  have r2 := h.rounds.2 _ (bang_mem he.1.1.1)
  have q1 := ha.2.2
  have q2 : (c.plan.publics.val[e.val]!).ready.val = u := he.2.1
  have vr : (word (max (Build.wire c a).ready.val (shown c.plan e.val).ready.val)).val = max r u := by
    rw [he.2.1, show (Build.wire c a).ready.val = r from q1, wval (by omega)]
  have A : Adds c (Build.and a e c).2 [_] [] [] := ⟨snoc_val (v := c.plan.nodes) (by omega), by simp; rfl, by simp; rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  obtain ⟨s', g⟩ := h.next E ok ck hn A (by simp; omega) (by simp only [List.mem_singleton, forall_eq, vr]; simp; omega) (by simp)
  obtain ⟨x, -⟩ := live_of (Adds.last (t := []) h (by omega) A (by simp) (by simp) rfl) he.1.1.2.2.1 vr
  exact ⟨(made E W c).times _ _ (h.may ok ck hn), ⟨_, A, vr, rfl, rfl, rfl, rfl⟩, s', A.pure g (by simp), x, rfl⟩
theorem piece_eq {j : ℕ} (hj : j < 32) (hk : 2 * k + 8 ≤ K) (hn : n + K < 2 ^ 31) : let a := Build.source (.One (Script.set (2 ^ j))) .Bit (word k) c
    Program.source c (.One (Script.set (2 ^ j))) .Bit (Script.word k) = ok a ∧ St a.2 (n + K) ∧ Go [] c a.2 ∧ Piece a.2 a.1 k j := by
  have v : (word k).val = k := wval (by omega)
  have ok : (Call.source (.One (Script.set (2 ^ j))) .Bit (word k)).Ok c := .inl (.inl rfl)
  have ck : (Call.source (.One (Script.set (2 ^ j))) .Bit (word k)).cost c ≤ K := by simp only [Call.cost, v, Build.room]; omega
  obtain ⟨e, r, i, sl, A, a, b⟩ := drawn_on h (by omega) .Source (.One (Script.set (2 ^ j))) .Bit (word k) false (¬ Build.Inner .Bit)
  obtain ⟨s, g⟩ := h.next E ok ck hn A (by simp; omega) (by simp) (by simp)
  have last := Adds.last (t := []) h (by omega) A (by simp) (by simp) e
  obtain ⟨x, y⟩ := live_of last v (r := 0) rfl
  obtain ⟨_, -, d⟩ := h.built
  exact ⟨(made E W c).source _ _ _ (h.may ok ck hn), s, A.pure g (by simp), x, ⟨y.1, r, i, y.2, a, b⟩,
    fun i hi ne => by rw [Knows]; erw [last.2]; exact holders_less d.sound.terms.2.2.1 hi hj ne⟩
theorem open_bits {x r} (hx : Live c x .Bit k r) (U : ℕ) (hk : 3 * k + 600 ≤ K) (hn : n + K < 2 ^ 31) :
    Script.opens (Script.linear x) U 0 c ⦃ u c' => St c' (n + K) ∧ Go [] c c' ∧ Opn c' u k (r + 1) ⦄ := by
  have v : (Script.vec ([] : List (Wire × Wire))).val = [] := vec_val (by simp)
  obtain ⟨a, e⟩ := form_facts (v := Script.vec []) (x := some x) (q := []) (.inr rfl) (v.symm ▸ .nil) (.some hx)
  have pr : price c ⟨Script.vec [], some x, none⟩ .Bit k 0 ≤ K := by simp [price, v, starWires, Build.room]; omega
  obtain ⟨-, -, s3, -, -, -, ck, -⟩ := sends_facts h a .Open (Build.set U) pr hn
  have ok : (Call.open ⟨Script.vec [], some x, none⟩ (Build.set U) (word 0)).Ok c := ⟨a.some, a.has⟩
  have q := opens_go E W h a U 0 pr hn
  have eq : Script.opens ⟨Script.vec [], some x, none⟩ U 0 c = _ := (made E W c).opens _ _ _ (h.may ok ck hn)
  have rd : max (readyOf c ⟨Script.vec [], some x, none⟩) 0 + 1 = r + 1 := by rw [Nat.max_zero, e]; simp [depth, most]
  rw [eq, spec_ok] at q
  have le := h.lengths
  refine of_eq eq ⟨q.1, q.2.1, rd ▸ q.2.2.1, ?_,
    { Build.sends c .Open ⟨Script.vec [], some x, none⟩ (Build.set U) (word 0) with «public» := some (word c.plan.publics.val.length) },
    (congrArg (_ ∈ ·) (snoc_val (v := c.plan.steps) (by omega))).mpr (List.mem_append_right _ (.head _)), s3.trans rd⟩
  have pv : (Build.open ⟨Script.vec [], some x, none⟩ (Build.set U) (word 0) c).2.plan.publics.val = c.plan.publics.val ++ [_] :=
    snoc_val (v := c.plan.publics) (by omega)
  show (shown _ (word c.plan.publics.val.length).val).ready.val = _
  rw [wval (by omega), shown]
  erw [pv]
  simpa using s3.trans rd

omit h
/-- The gates on k lanes, at a price U that may lie above theirs. -/
theorem steady_le {U : ℕ} (hU : k + 1024 ≤ U) : Steady gates BSt BGo (Bits k) U :=
  have S := steady E W k
  ⟨S.refl, S.trans, S.mono, S.lasts, fun one h hn a b d => spec_mono (S.sum one h (by omega) a b d) fun ⟨_, _⟩ t => ⟨t.1.mono (by omega), t.2⟩,
    fun {_ _ p _ _ _} h hn a b d => have := Nat.mul_le_mul_left (p.length + 4) hU
      spec_mono (S.keep h (by omega) a b d) fun ⟨_, _⟩ t => ⟨t.1.mono (by omega), t.2⟩⟩
theorem lanes_ok {M U N : ℕ} (D : ℕ) (hU : M + 1024 = U) (hn : n + N * U < 2 ^ 31) :
    Depth.Lanes lanesOf (fun b j => BSt b (n + j * U)) BGo Bits (fun k b e => Opn b.program e k) M N D := by
  have room {a b : ℕ} (e : a + b ≤ N) : n + a * U + b * U < 2 ^ 31 ∧ n + a * U + b * U = n + (a + b) * U := by
    have := Nat.mul_le_mul_right U e
    rw [Nat.add_mul] at *; omega
  refine ⟨fun k _ kM => law ((steady_le E W (by omega)).to D) n N hn, fun g => g.goes.opn, fun {k b j l s} h e _ kM len sum hl => ?_,
    fun {k b j x r} h e _ kM hx _ => ?_, fun {k b j x r e u} h a _ kM hx he => ?_⟩
  · obtain ⟨r1, r2⟩ := room e
    obtain ⟨q, -, t⟩ := concat_eq E W h (by omega) hl len sum (K := 2 * U) (by omega) r1
    exact spec_mono (call_spec (f := fun _ c => Program.concat c (slice (joined l))) (P := fun w c => St c _ ∧ Go [] b.program c ∧ Live c w .Bit k _)
      (of_eq q ⟨t.1, t.2.1, t.2.2.1⟩)) fun ⟨_, _⟩ t => ⟨t.1.mono r2.le, t.2⟩
  · obtain ⟨r1, r2⟩ := room e
    exact spec_mono (call_spec (f := fun all => Script.opens (Script.linear x) all) (open_bits E W h hx b.all.val (K := 5 * U) (by omega) r1))
      fun ⟨_, _⟩ t => ⟨t.1.mono r2.le, t.2⟩
  · obtain ⟨r1, r2⟩ := room a
    obtain ⟨q, -, t⟩ := times_eq E W h hx he (K := 1 * U) (by omega) r1
    exact spec_mono (call_spec (f := fun _ c => Program.and c x e) (P := fun w c => St c _ ∧ Go [] b.program c ∧ Live c w .Bit k _)
      (of_eq q ⟨t.1, t.2.1, t.2.2.1⟩)) fun ⟨_, _⟩ t => ⟨t.1.mono r2.le, t.2⟩

end Refine.Frazil.Joined
