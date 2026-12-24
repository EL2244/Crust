import Refine.SeedEngineFirm.Statement.Program
import Refine.SeedEngineFirm.Proof.Plans.Reads
import Refine.SeedEngine.Proof.Full.Base
import Refine.SeedEngine.Proof.Program.Simple
/-! # The three starts, append and reveal -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Local
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set vec snoc most card need told bare one addShown word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx push_eq last_eq need_eq need_true need_congr ext' ext'')
open Plans (each_loop last_mem ite_spec word_max vec_max)
variable {c : Program}

theorem default_eq : firm.Firm.Insts.CoreDefaultDefault.default =
    ok ⟨0#usize, vec [], false, vec [], vec [], vec [], vec [], 0#usize, (0#usize, 0#usize)⟩ := by
  unfold firm.Firm.Insts.CoreDefaultDefault.default
  simp only [core.default.DefaultBool.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, Pair.Insts.CoreDefaultDefault.default,
    bind_tc_ok, Build.Code.new_eq]
  rfl
/-- The firm part, and the program with a new one. -/
theorem extra_eq {F : firm.Firm} (h : c.plan.firm = some F) : firm.Program.extra c = ok (F, fun G => onFirm (fun _ => G) c) := by
  unfold firm.Program.extra onFirm
  simp [default_eq, core.option.Option.get_or_insert, h, unc]
theorem onFirm_congr {F : firm.Firm} (h : c.plan.firm = some F) {f g : firm.Firm → firm.Firm} (e : f F = g F) : onFirm f c = onFirm g c := by
  simp only [onFirm, h, Option.map_some, e]
theorem onFirm_same {F : firm.Firm} (h : c.plan.firm = some F) : onFirm (fun _ => F) c = c := by
  simp only [onFirm, h, Option.map_some]; rw [← h]
theorem bits_sum {l : List ℕ} (h : l.Pairwise (· < ·)) (j : ℕ) : (l.map (2 ^ ·)).sum.testBit j ↔ j ∈ l := by
  induction l using List.reverseRecOn generalizing j with
  | nil => simp
  | append_singleton l x ih =>
    obtain ⟨a, -, b⟩ := List.pairwise_append.1 h
    have : (l.map (2 ^ ·)).sum < 2 ^ x := Nat.lt_pow_two_of_testBit _ fun i hi => Bool.eq_false_iff.2 fun e => by
      have := b i ((ih a i).1 e) x (by simp); omega
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.add_comm, ← Nat.mul_one (2 ^ x),
      Nat.two_pow_add_eq_or_of_lt this, Nat.mul_one]
    rw [Nat.testBit_or, Bool.or_eq_true, ih a, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_append, List.mem_singleton, or_comm, eq_comm]
theorem flag_shift (b : Bool) (j : Usize) (hj : j.val < 32) {β : Type} {f : U32 → Result β} {post : β → Prop}
    (h : ∀ x : U32, (∀ i, x.val.testBit i ↔ b = true ∧ i = j.val) → f x ⦃ post ⦄) : (UScalar.cast_fromBool .U32 b <<< j : Result U32) >>= f ⦃ post ⦄ := by
  step as ⟨x, hx⟩
  refine h x fun i => ?_
  rw [hx, U32.size, U32.numBits]
  cases b
  · simp
  · rw [UScalar.cast_fromBool_val_eq, Bool.toNat_true, Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by exact hj))]
    simp [Nat.testBit_two_pow, eq_comm]
theorem narrow_eq (t : keys.Terms) (U : U32) (run : Bool) (n : Usize) (hn : n.val = (listed U.val).length) :
    firm.Program.firm_among_loop t ⟨0#usize, n⟩ run (vec ((listed U.val).map word)) 0#u32 =
      ok (if run then U else set (((listed U.val).take (t.f.val + 1)).map (2 ^ ·)).sum) := by
  have l := listed_le U.val
  have v : (vec ((listed U.val).map word)).val = (listed U.val).map word := vec_val (by simp; omega)
  unfold firm.Program.firm_among_loop
  refine eq_ok (each_loop (listed U.val) _ (fun k (x : U32) => ∀ j, x.val.testBit j ↔ j ∈ k.take (if run then 32 else t.f.val + 1)) _ _ _ hn (by simp)
    (fun i it it' s k x hi hx hk sub e hs => ?_) fun it it' s e hs => ?_)
  · have lt := (mem_listed.1 (last_mem sub)).1
    simp only [firm.Program.firm_among_loop.body, e, bind_tc_ok, unc, lift, idx _ i (by rw [v]; simpa using hi), v]
    rw [show ((listed U.val).map word)[i.val]! = word x by simp [← hx, hi]]
    refine flag_shift _ _ (by rw [word_val (by omega)]; omega) fun y hy => (spec_ok _).2 ⟨_, rfl, fun j => ?_⟩
    rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hs, hy, word_val (by omega), List.take_append, List.mem_append, hk]
    refine or_congr_right ?_
    cases run
    · simp only [Bool.false_or, decide_eq_true_eq, UScalar.le_equiv, Bool.false_eq_true, if_false]
      by_cases q : i.val ≤ t.f.val
      · rw [List.take_of_length_le (by simp; omega)]; simp [q]
      · rw [show t.f.val + 1 - i.val = 0 by omega]; simp [q]
    · rw [if_pos rfl, List.take_of_length_le (by simp; omega)]; simp
  · simp only [firm.Program.firm_among_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    cases run
    · refine Build.set_eq (Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 ?_)
      rw [hs, bits_sum ((listed_sorted _).sublist (List.take_sublist ..))]; rfl
    · refine UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 ?_)
      rw [hs, if_pos rfl, List.take_of_length_le l, mem_listed]
      refine and_iff_right_of_imp fun e => by_contra fun q => ?_
      rw [Nat.testBit_lt_two_pow ((show U.val < 2 ^ 32 from U.hBounds).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at e
      cases e
theorem among_eq (W : Words64) {t : keys.Terms} (h : Valid t) (U : U32) (run : Bool) : firm.Program.firm_among t U run = ok (among t U run) := by
  have := h.2.1; have := h.2.2.1
  have l := listed_le U.val
  have cw := Build.Code.card_word U
  have m3 : 3#usize * t.f = ok (word (3 * t.f.val)) := Build.Code.mul_wide W _ _ (by simp; omega)
  have m2 : 2#usize * t.f = ok (word (2 * t.f.val)) := Build.Code.mul_wide W _ _ (by simp; omega)
  have v3 : (word (3 * t.f.val)).val = 3 * t.f.val := word_val (by omega)
  have v2 : (word (2 * t.f.val)).val = 2 * t.f.val := word_val (by omega)
  unfold firm.Program.firm_among
  simp only [Build.Code.count_eq, lift, bind_tc_ok, Build.Code.cast_card, Build.Code.valid_eq W h, if_true, m3, m2, Full.Code.members_eq,
    narrow_eq t U run _ (show (vec ((listed U.val).map word)).len.val = _ by simp [vec_val (show ((listed U.val).map word).length < _ by simp; omega)]),
    Build.Code.new_eq' W _ _ h, default_eq, Build.Code.larger_eq]
  refine eq_ok (spec_bind (Pₘ := fun b : Bool => b = true ↔ t.n.val = 3 * t.f.val + 1 ∧ t.slots.val = t.f.val + 1 ∧ U.val < 2 ^ t.n.val) ?_ fun b hb => ?_)
  · have := umax W
    step as ⟨a, ha⟩
    refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 (by simp; scalar_tac)
    step as ⟨d, hd⟩
    refine ite_spec (fun e => ?_) fun e => (spec_ok _).2 (by simp; scalar_tac)
    step as ⟨x, hx⟩
    rw [decide_eq_true_eq, UScalar.eq_equiv, hx, Nat.shiftRight_eq_div_pow]
    simp [c, e, ha, hd, v3, Nat.div_eq_zero_iff]
  refine spec_bind (Pₘ := fun r : Bool => r = !decide (t.n.val = 3 * t.f.val + 1 ∧ t.slots.val = t.f.val + 1 ∧ U.val < 2 ^ t.n.val ∧ 2 * t.f.val < card U))
    ?_ ?_
  · refine ite_spec (fun c => (spec_ok _).2 ?_) fun c => (spec_ok _).2 ?_
    · obtain ⟨a1, a2, a3⟩ := hb.1 c
      simp only [UScalar.le_equiv, cw, v2, a2, a3, true_and, ← a1]
      by_cases q : 2 * t.f.val < card U
      · simp [q]
      · simp [q]; omega
    · rw [decide_eq_false fun q => c (hb.2 ⟨q.1, q.2.1, q.2.2.1⟩)]; rfl
  rintro _ rfl
  have : (core.num.Usize.saturating_sub (word (card U)) (word (2 * t.f.val))).val = card U - 2 * t.f.val := by
    have := Build.Code.card_le U
    simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, cw, v2]
    refine Eq.trans ?_ (word_val (show card U - 2 * t.f.val < _ by omega))
    simp [word]
  simp only [spec_ok, among, this, UScalar.le_equiv, cw, v3]
  cases run <;> rfl
theorem noted_eq (l1 : c.plan.steps.val.length + 1 < 2 ^ 32) (l2 : c.plan.publics.val.length + 1 < 2 ^ 32) (hs : c.plan.seals = none) (j : Usize)
    (hj : j.val < 32) (ring : Ring) (count round : Usize) :
    Program.noted c j ring count round = ok (told (bare round (.Note j) ring count (one j)) c) := by
  unfold Program.noted
  simp only [need_eq, bind_tc_ok, Build.Code.mod32, Build.Code.shl_eq]
  rw [need_true c (by simpa using hj), Full.Code.step_eq' l1 (by simp [hs]), bind_tc_ok]
  simp only [unc]
  rw [Build.Code.shown_eq' (by exact l2), bind_tc_ok]
  simp only [unc, Build.addShown_steps, Build.addStep_steps, Build.addStep_fst, Build.Code.idxMut_last _ _ l1, bind_tc_ok]
  rfl

theorem _root_.Refine.SeedEngineFirm.Builder.starts_holds : Starts := by
  intro W t U h
  refine ⟨?_, among_eq W h U true, ?_⟩
  swap
  · unfold firm.Program.firm_audit
    rw [among_eq W h, bind_tc_ok, extra_eq rfl, bind_tc_ok]; rfl
  have l := listed_le U.val
  have v : (vec ((listed U.val).map word)).val = (listed U.val).map word := vec_val (by simp; omega)
  unfold firm.Program.firm firm.Program.firm_loop batch
  rw [among_eq W h, bind_tc_ok, Full.Code.members_eq, bind_tc_ok]
  refine eq_ok (each_loop (listed U.val) _ (fun k (x : Program) =>
    let a := k.mapM (m := Build.Makes) (fun j => told (bare 1#usize (.Note (word j)) .Bit 512#usize (one (word j)))) (among t U false)
    x = onFirm ({ · with locks := vec (a.1.map (·.1)) }) a.2 ∧ a.1.length = k.length ∧ a.2.plan.steps.val.length = k.length ∧
      a.2.plan.publics.val.length = k.length ∧ a.2.plan.seals = none ∧ a.2.plan.firm = (among t U false).plan.firm) _ _ _ (by simp [v])
    ⟨rfl, rfl, congrArg List.length Build.vec_nil, congrArg List.length Build.vec_nil, rfl, rfl⟩ ?_ fun it it' s e hs => ?_)
  · rintro i it it' s k x hi hx hk sub e ⟨rfl, h1, h2, h3, h4, h5⟩
    have lt := (mem_listed.1 (last_mem sub)).1
    simp only [Build.mapM_snoc]
    generalize k.mapM (m := Build.Makes) _ _ = a at *
    simp only [firm.Program.firm_loop.body, e, bind_tc_ok, unc, idx _ i (by rw [v]; simpa using hi), v]
    rw [show ((listed U.val).map word)[i.val]! = word x by simp [← hx, hi], noted_eq (by show a.2.plan.steps.val.length + 1 < _; omega)
      (by show a.2.plan.publics.val.length + 1 < _; omega) (by exact h4) _ (by rw [word_val (by omega)]; omega), bind_tc_ok, firm.LOCK]
    simp only [unc]
    rw [extra_eq (by exact congrArg (Option.map _) h5), bind_tc_ok]
    have vv : (vec (a.1.map (·.1))).val = a.1.map (·.1) := vec_val (by simp; omega)
    simp only [unc, push_eq (vec (a.1.map (·.1))) _ (by rw [vv]; simp; omega), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simp [h1], by rw [Build.told_steps, snoc_val _ (by omega)]; simp [h2],
      by rw [Build.told_publics, snoc_val _ (by omega)]; simp [h3], Build.enrolled_none h4, h5⟩
    rw [snoc, vv, show ∀ s f d, (told s (onFirm f d)).2 = onFirm f (told s d).2 from fun _ _ _ => rfl, List.map_append]
    simp only [onFirm, show ∀ s, (told s a.2).2.plan.firm = _ from fun _ => h5]
    rfl
  · simp only [firm.Program.firm_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs.1⟩

theorem append_eq (h : c.plan.firm.isSome) (r k : Usize) : firm.Program.append c r k = ok (append r k c) := by
  obtain ⟨F, hF⟩ := Option.isSome_iff_exists.1 h
  have ne : Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqUsize core.cmp.PartialEqUsize F.appended (0#usize, 0#usize) =
      ok (decide (F.appended ≠ (0#usize, 0#usize))) := by
    refine eq_ok (spec_mono (Pair.Insts.CoreCmpPartialEqPair.ne_spec _ _ _ _ _ _ rfl rfl) fun b hb => ?_)
    rw [hb, Bool.eq_iff_iff]; simp [Prod.ext_iff, core.cmp.impls.PartialEqUsize.ne, imp_iff_not_or]
  have fin (b : Bool) (hb : b = true ↔ c.plan.run ∧ 0 < r.val ∧ 0 < k.val) : (do
      let c1 ← Program.need c b
      let (f, back) ← firm.Program.extra c1
      let b ← Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqUsize core.cmp.PartialEqUsize f.appended (0#usize, 0#usize)
      let c2 := back f
      let (f1, back1) ← firm.Program.extra { c2 with refused := (c2.refused || b) }
      ok (back1 { f1 with appended := (r, k) })) = ok (append r k c) := by
    rw [need_eq, bind_tc_ok, extra_eq (c := need c _) hF, bind_tc_ok]
    simp only [unc, ne, bind_tc_ok, onFirm_same (c := need c _) hF]
    rw [extra_eq (by exact hF), bind_tc_ok]
    refine congrArg ok (ext' ?_ rfl rfl rfl rfl rfl ?_)
    · simp only [append, onFirm, Build.need_plan, hF, Option.map_some]
    · simp only [append, onFirm, Build.need, hb, hF, Option.mem_def, Option.some.injEq, forall_eq', Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      tauto
  unfold firm.Program.append
  split
  · split
    · exact fin _ (by simp_all)
    · exact fin _ (by simp_all)
  · exact fin _ (by simp_all)
theorem reveal_eq (k : Usize) (h : ∀ x ∈ tallies c.plan, x.commit.val + 1 < 2 ^ 32) :
    firm.Program.reveal c k = ok (word (((tallies c.plan)[k.val]?).elim 0 (·.commit.val + 1))) := by
  unfold firm.Program.reveal
  unfold tallies at *
  cases e : c.plan.firm with
  | none => exact congrArg ok (word_eq rfl)
  | some F =>
    simp only [e, Option.elim_some, UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length] at h ⊢
    split <;> rename_i q
    · rw [idx _ _ q, bind_tc_ok, getElem!_pos F.tallies.val _ q, Build.Code.add_eq _ _ (h _ (List.getElem_mem q)), List.getElem?_eq_getElem q]; rfl
    · rw [List.getElem?_eq_none (by omega)]; exact congrArg ok (word_eq rfl)

end Refine.SeedEngineFirm.Builder.Local
