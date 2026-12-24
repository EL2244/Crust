-- Split by tools-kernel/intree.py.
import NistP.Routines.Doubles.Link
import NistP.Routines.Doubles.Checks
import NistP.Cert.Field.Cores384
import Isa.RealizableSound
import NistP.Routines.Doubles.Stage.Tree
import NistP.Routines.Doubles.Stage.Start
import NistP.Routines.Doubles.Stage.Step
import NistP.Routines.Doubles.Stage.Finish
import NistP.Routines.Doubles.Stage.Words
import NistP.Routines.Doubles.Stage.Point
import NistP.Routines.Doubles.Stage.Enter
import NistP.Routines.Doubles.Stage.Double
import NistP.Routines.Doubles.Stage.Tables
import NistP.Routines.Doubles.Stage.Columns
import NistP.Routines.Doubles.MainData
/-! # P-384 in doubles: [k]G and [k]P for public numbers -/
set_option maxRecDepth 100000
namespace NistP.Routines.Doubles
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Arith NistP.Arith.Glue NistP.Word Isa.Word NistP.Cores NistP.Cores.P384Avx2 NistP.Shell

theorem fn_eq (i : ℕ) (f : Fn) (h : table[i]? = some (some f)) : calls.fn i = f.eval calls := funext fun x => (implements i f h x).1
theorem pre_of {i f x} (e : table[i]? = some (some f)) (h : f.Pre calls x) : calls.pre i x := (implements i f e x).2.2 h
theorem impl {i f} (h : table[i]? = some (some f)) : Impl calls i f := ⟨fun x => (implements i f h x).1, fun x => (implements i f h x).2.1⟩

theorem pick_ok (c : ℕ) (h : c < 6 := by decide) : pickOk c (picks.getD c default) = true ∧ loadsOk (picks.getD c default) 16 (places c) = true :=
  Bool.and_eq_true_iff.1 (List.all_eq_true.1 picks_ok c (List.mem_range.2 h))

theorem others_meet (k : Side) (id : ℕ) (g : Stage) (h : (stages k)[id]? = some g) (n : id ≠ 0 ∧ id ≠ 7) : Meets params384.p g.i g.o (g.src.fn calls) (rel id) := by
  rcases id with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | id <;> cases h <;> simp only [Src.fn]
  · exact absurd rfl n.1
  · rw [fn_eq _ code.leaves.fn rfl]
    exact leaves_meets (fun q hq => beq_iff_eq.1 entries_ok ▸ List.all_eq_true.1 leaves_ok q (List.mem_range.2 hq)) _
  · rw [fn_eq _ code.tree.fn rfl]; exact tree.refines.meets
  · rw [fn_eq _ code.start.fn rfl]; exact start.refines.meets
  · rw [fn_eq _ code.step.fn rfl]; exact step.refines.meets
  · rw [fn_eq _ code.finish.fn rfl]; exact finish.refines.meets
  · rw [fn_eq _ code.words.fn rfl]; exact words.refines.meets
  · exact absurd rfl n.2
  · rw [fn_eq _ code.point.fn rfl]; exact point.refines.meets
  · rw [fn_eq _ code.enter.fn rfl]; exact enter.refines.meets
  · rw [fn_eq _ code.double.fn rfl]; exact double.refines.meets
  · rw [fn_eq _ code.tables.fn rfl]; exact tables.refines.meets
  · rw [fn_eq _ code.columns.fn rfl]; exact columns.refines.meets
  · rw [fn_eq _ code.pick0.fn rfl]; exact pick_meets (by decide) (pick_ok 0).1 _
  · rw [fn_eq _ code.pick1.fn rfl]; exact pick_meets (by decide) (pick_ok 1).1 _
  · rw [fn_eq _ code.pick2.fn rfl]; exact pick_meets (by decide) (pick_ok 2).1 _
  · rw [fn_eq _ code.pick3.fn rfl]; exact pick_meets (by decide) (pick_ok 3).1 _
  · rw [fn_eq _ code.pick4.fn rfl]; exact pick_meets (by decide) (pick_ok 4).1 _
  · rw [fn_eq _ code.pick5.fn rfl]; exact pick_meets (by decide) (pick_ok 5).1 _

theorem stages_meet (id : ℕ) (g : Stage) (h : (stages kSide)[id]? = some g) : Meets params384.p g.i g.o (g.src.fn calls) (rel id) := by
  have k := signs_ok
  simp only [Bool.and_eq_true] at k
  by_cases a : id = 0
  · subst a; cases h; simp only [Src.fn]; rw [fn_eq _ code.addk.fn rfl]; exact addk_meets k.1.1.1 _
  by_cases b : id = 7
  · subst b; cases h; simp only [Src.fn]; rw [fn_eq _ code.signs.fn rfl]; exact signs_meets k.1.1.2 _
  exact others_meet _ id g h ⟨a, b⟩

/-- Whatever the arguments are, only zeros and normal numbers occur, and the look-ups stay in their tables. -/
theorem always {i f cert} (h : checkPre params384.p (stages anySide) i f cert = true) (x : List W) (hx : i.InRange x) : f.Pre calls x := by
  have k := signs_ok
  simp only [Bool.and_eq_true, flat] at k
  refine checkPre_sound (R := fun _ _ _ => True) h (fun id g h => ?_) ?_ x hx
  · by_cases a : id = 0 ∨ id = 7
    · rcases a with rfl | rfl <;> cases h <;> exact fun _ _ => ⟨words_free _, trivial⟩
    · exact (others_meet _ id g h (not_or.1 a)).mono fun _ _ _ _ _ => trivial
  · intro g hg c hc y hy
    simp only [stages, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hc
    · exact pre_of (f := code.addk.fn) rfl (pre_of_noAssert k.1.2.1 k.1.2.2 (fun _ h => absurd h (Nat.not_lt_zero _)) y)
    · exact pre_of rfl (loads_pre leaves_in _ y)
    · exact pre_of rfl (tree.refines y hy).1
    · exact pre_of rfl (start.refines y hy).1
    · exact pre_of rfl (step.refines y hy).1
    · exact pre_of rfl (finish.refines y hy).1
    · exact pre_of rfl (words.refines y hy).1
    · exact pre_of (f := code.signs.fn) rfl (pre_of_noAssert k.2.1 k.2.2 (fun _ h => absurd h (Nat.not_lt_zero _)) y)
    · exact pre_of rfl (point.refines y hy).1
    · exact pre_of rfl (enter.refines y hy).1
    · exact pre_of rfl (double.refines y hy).1
    · exact pre_of rfl (tables.refines y hy).1
    · exact pre_of rfl (columns.refines y hy).1
    · exact pre_of (f := code.pick0.fn) rfl (loads_pre (pick_ok 0).2 _ y)
    · exact pre_of (f := code.pick1.fn) rfl (loads_pre (pick_ok 1).2 _ y)
    · exact pre_of (f := code.pick2.fn) rfl (loads_pre (pick_ok 2).2 _ y)
    · exact pre_of (f := code.pick3.fn) rfl (loads_pre (pick_ok 3).2 _ y)
    · exact pre_of (f := code.pick4.fn) rfl (loads_pre (pick_ok 4).2 _ y)
    · exact pre_of (f := code.pick5.fn) rfl (loads_pre (pick_ok 5).2 _ y)

theorem coreBase : CoreBase P384 fmt384 (code.base8.fn.eval calls) := by
  intro x hx
  obtain ⟨h1, h2⟩ := base.meets stages_meet x hx
  obtain ⟨k1, k2, k3⟩ := kSide_val hx
  have := base_link (Side.length_res ..) h2 (k3 ▸ k1) (k3 ▸ k2)
  exact ⟨h1, this⟩

theorem coreMul : CoreMul P384 fmt384 (code.times8.fn.eval calls) := by
  intro x hx
  obtain ⟨h1, h2⟩ := times.meets stages_meet x hx
  have hk := (sum_runs [(64, 0, 6, ⟨1, P384.n - 1⟩), (64, 6, 6, ⟨0, P384.p - 1⟩), (64, 12, 6, ⟨0, P384.p - 1⟩)] (by decide +kernel)).1 hx.2.1 _ (List.mem_cons_self ..)
  simp only at hk
  have e : (((mulIn params384.p params384.n fmt384).res params384.p x).getD 0 0).val = val 64 (sub x 0 6) := by
    rw [Side.res_runs [(64, 0, 6), (64, 6, 6), (64, 12, 6)] (by decide +kernel), List.map, List.getD_cons_zero]
    exact ZMod.val_cast_of_lt (lt_trans (show val 64 (sub x 0 6) < P384.n by omega) P384.n_lt_p)
  exact ⟨h1, fun P hP => times_link (Side.length_res ..) h2 (by rw [e]; omega) (by rw [e]; show _ < P384.n; omega) hP⟩

theorem opened {env c g n i} (v : Use.Valid env prog calls ⟨i, c, n, 18⟩) (e : table[i]? = some (some g)) (pre : ∀ x, g.Pre calls x) {f} (k : f = g) :
    Valid env prog c (fun x => f.eval calls (x.take n)) fun _ => True := by
  obtain ⟨T, v⟩ := v
  exact ⟨T, fun β x s u L p _ => by have := v β x s u L p (pre_of e (pre _)); rwa [fn_eq i g e, ← k] at this⟩

/-- STATUS: called with MXCSR = 0x1fbf, the routines return, touch their buffers, constants and 23,872 bytes of stack only, take steps that depend on
arguments and addresses alone, and meet zeros and normal doubles only. For 1 ≤ k < n they write Jacobian coordinates of [k]G, and of [k]P for a finite point
P in canonical coordinates. The result overlaps no argument. They lose rbx, rbp and r13, and clear nothing. -/
theorem routines : Open "Lfastp384_open_base" [48] P384.CoreBaseJac ∧ Open "Lfastp384_open_times" [48, 96] P384.CoreMulJac := by
  obtain ⟨k1, k2⟩ := Bool.and_eq_true_iff.1 contracts_ok
  have e1 : code.base8.fn = code.base24.fn := beq_iff_eq.1 (Bool.and_eq_true_iff.1 k1).2
  have e2 : code.times8.fn = code.times24.fn := beq_iff_eq.1 (Bool.and_eq_true_iff.1 k2).2
  have p1 (x) := always base_pre_ok x ⟨by simp [anySide, kSide], by simp [anySide], by simp [anySide, kSide], by simp [anySide, kSide]⟩
  have p2 (x) := always times_pre_ok x ⟨by simp [anyIn], by simp [anyIn], by simp [anyIn, mulIn], by simp [anyIn, mulIn]⟩
  refine ⟨⟨by decide +kernel, _, P384.coreBase coreBase, fun env hl => either k1 (opened (i := code.base8.id) ?_ rfl p1 rfl) (opened (i := code.base24.id) ?_ rfl (e1 ▸ p1) e1)⟩,
    by decide +kernel, _, P384.coreMul coreMul, fun env hl => either k2 (opened (i := code.times8.id) ?_ rfl p2 rfl) (opened (i := code.times24.id) ?_ rfl (e2 ▸ p2) e2)⟩
  · apply code.base8.valid_use hl <;> exact impl rfl
  · apply code.base24.valid_use hl <;> exact impl rfl
  · apply code.times8.valid_use hl <;> exact impl rfl
  · apply code.times24.valid_use hl <;> exact impl rfl

/-- STATUS: the premises can be met. -/
theorem met : ∀ c ∈ [contract "Lfastp384_open_base" [48], contract "Lfastp384_open_times" [48, 96]], ∃ env β, Loaded env prog ∧ Layout env prog c β ∧ ∀ x, ∃ s, c.Pre env prog β x s :=
  List.forall_mem_cons.2 ⟨Isa.Witness.realizable_met (Bool.and_eq_true_iff.1 realizable_ok).1, List.forall_mem_singleton.2 (Isa.Witness.realizable_met (Bool.and_eq_true_iff.1 realizable_ok).2)⟩

end NistP.Routines.Doubles
