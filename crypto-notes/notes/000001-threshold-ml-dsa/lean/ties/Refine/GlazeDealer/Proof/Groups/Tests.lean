import Refine.GlazeDealer.Statement.Groups
import Refine.Glaze.Proof.Wide
import Refine.Glaze.Proof.Pins
import Refine.Glaze.Proof.Steer.Base
import Refine.Glaze.Proof.Link.Ring
import Refine.GlazeProof.Proof.Known
/-! # The search for a row, and the tests on the parts of a group -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Mldsa (par)

theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y} (h : x >>= f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all [bind_tc_ok]
theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h
theorem arr_eq {T : Type} [DecidableEq T] (inst : core.cmp.PartialEq T T) (h : ∀ x y, inst.ne x y ⦃ b => b = true ↔ ¬ x = y ⦄) {N : Usize}
    (a b : Std.Array T N) : core.array.equality.PartialEqArray.eq inst a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec inst a.to_slice b.to_slice h)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
theorem i64s_eq {N : Usize} (a b : Std.Array I64 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 a b = ok (decide (a = b)) := arr_eq core.cmp.PartialEqI64 (fun x y => by simp) a b
theorem usizes_eq {N : Usize} (a b : Std.Array Usize N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a b = ok (decide (a = b)) := arr_eq core.cmp.PartialEqUsize (fun x y => by simp) a b
theorem vec_eq {T : Type} [DecidableEq T] [DecidableEq (Vec T)] (inst : core.cmp.PartialEq T T) (h : ∀ x y, inst.eq x y = ok (decide (x = y))) (a b : Vec T) :
    alloc.vec.partial_eq.PartialEqVec.eq inst a b = ok (decide (a = b)) := by
  have key : ∀ u v : List T, u.length = v.length →
      List.allM (fun x : T × T => match x with | (x0, x1) => inst.eq x0 x1) (u.zip v) = ok (decide (u = v)) := by
    intro u
    induction u with
    | nil => intro v e; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v e
      cases v with
      | nil => simp at e
      | cons y v =>
        have := ih v (by simpa using e)
        by_cases c : x = y
        · simpa [c, h] using this
        · simp [c, h, pure]
  have same : a = b ↔ a.val = b.val := ⟨fun e => e ▸ rfl, fun e => by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; exact congrArg _ ((Slice.eq_iff a b).2 e)⟩
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · rw [key _ _ ‹_›]; simp [same]
  · have : ¬ a = b := fun e => ‹¬ _› (by rw [e])
    simp [this]
theorem format_eq (a b : params.Format) : params.Format.Insts.CoreCmpPartialEqFormat.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [params.Format.Insts.CoreCmpPartialEqFormat.eq, read_discriminant, params.Format.read_discriminant]
theorem format_ne (a b : params.Format) : core.cmp.PartialEq.ne.trait_default params.Format.Insts.CoreCmpPartialEqFormat a b =
    ok (decide (a ≠ b)) := by
  rw [ne_of_eq params.Format.Insts.CoreCmpPartialEqFormat (format_eq a b)]; simp
theorem make_inj {T : Type} {N : Usize} {u v : List T} {hu hv} : Array.make N u hu = Array.make N v hv ↔ u = v :=
  ⟨fun e => by simpa [Array.make] using congrArg (·.val) e, fun e => by subst e; rfl⟩

/-! ## params::find -/

/-- What the search reads of a row. -/
def Fit (f : params.Format) (t n s : Usize) (w : Std.Array I64 2#usize) (c : U32) (r : params.Row) : Prop :=
  r.format = f ∧ r.t = t ∧ r.n = n ∧ r.signers = s ∧ r.widths = w ∧ r.cell_bits = c
/-- o is a row of L that has P, or none if there is none. -/
def Pick (P : params.Row → Prop) (L : List params.Row) (o : Option params.Row) : Prop :=
  (∀ r ∈ o, r ∈ L ∧ P r) ∧ (o = none → ∀ r ∈ L, ¬ P r)
theorem find_in_spec (rows : Slice params.Row) (f t n s w c h) (L found) (h0 : Pick (Fit f t n s w c) L found) :
    params.find_in rows f (Array.make 3#usize [t, n, s] h) w c found ⦃ o => Pick (Fit f t n s w c) (L ++ rows.val) o ⦄ := by
  unfold params.find_in params.find_in_loop
  refine index_loop _ (fun k o => Pick (Fit f t n s w c) (L ++ rows.val.take k) o) _ _ _ _ (Nat.zero_le _) (by simpa using h0) ?_ ?_
  · intro i it it' o hi en ho
    have hi : i.val < rows.val.length := by simpa using hi
    simp only [params.find_in_loop.body, en, bind_tc_ok]
    step as ⟨x, ex⟩
    have tk : L ++ rows.val.take (i.val + 1) = (L ++ rows.val.take i.val) ++ [x] := by
      rw [List.take_succ_eq_append_getElem hi, List.append_assoc, ex]
    have keep (c' : ¬ Fit f t n s w c x) : Pick (Fit f t n s w c) (L ++ rows.val.take (i.val + 1)) o := by
      rw [tk]
      exact ⟨fun r hr => ⟨List.mem_append_left _ (ho.1 r hr).1, (ho.1 r hr).2⟩, fun e r hr =>
        (List.mem_append.1 hr).elim (ho.2 e r) fun z => List.mem_singleton.1 z ▸ c'⟩
    simp only [format_eq, usizes_eq, i64s_eq, make_inj, bind_tc_ok, decide_eq_true_eq, List.cons.injEq, and_true]
    split_ifs with c1 c2 c3 c4
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [tk]
      exact ⟨fun r hr => by cases hr; exact ⟨by simp, c1, c2.1, c2.2.1, c2.2.2, c3, c4⟩, nofun⟩
    · exact (spec_ok _).2 ⟨_, rfl, keep fun z => c4 z.2.2.2.2.2⟩
    · exact (spec_ok _).2 ⟨_, rfl, keep fun z => c3 z.2.2.2.2.1⟩
    · exact (spec_ok _).2 ⟨_, rfl, keep fun z => c2 ⟨z.2.1, z.2.2.1, z.2.2.2.1⟩⟩
    · exact (spec_ok _).2 ⟨_, rfl, keep fun z => c1 z.1⟩
  · intro it it' o en ho
    simp only [params.find_in_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at ho⟩
def tagOf : params.Format → ℕ | .MlDsa65 => 0 | .MlDsa87 => 1
def keyed (c : params.Format × List ℤ × ℕ × List ℤ) : ℕ × List ℤ × ℕ × List ℤ := (tagOf c.1, c.2.1, c.2.2.1, c.2.2.2.take 3)
/-- The search gives the one row of the crate that fits. -/
theorem find_any (f t n s w c) : params.find f t n s w c ⦃ o => ∀ r, o = some r ↔ IsRow r ∧ Fit f t n s w c r ⦄ := by
  obtain ⟨t1, t2, t3⟩ := tabled
  obtain ⟨a, ea, ta⟩ := spec_imp_exists t1
  obtain ⟨b, eb, tb⟩ := spec_imp_exists t2
  obtain ⟨g, eg, tg⟩ := spec_imp_exists t3
  have is (r) : IsRow r ↔ r ∈ a.val ++ b.val ++ g.val := by
    simp only [IsRow, ea, eb, eg, ok.injEq, exists_eq_left', List.mem_append, or_assoc]
  have nd : ((a.val ++ b.val ++ g.val).map fun r => keyed (printed r)).Nodup := by
    rw [show (fun r => keyed (printed r)) = keyed ∘ printed from rfl, ← List.map_map, List.map_append (f := printed), List.map_append (f := printed), ta, tb, tg]
    decide +kernel
  have one {x y} (hx : IsRow x) (hy : IsRow y) (fx : Fit f t n s w c x) (fy : Fit f t n s w c y) : x = y :=
    List.inj_on_of_nodup_map nd ((is x).1 hx) ((is y).1 hy) (by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := fx
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := fy
      simp [keyed, printed, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6])
  unfold params.find
  simp only [ea, eb, eg, lift, bind_tc_ok]
  refine spec_bind (find_in_spec _ f t n s w c _ [] none ⟨nofun, fun _ => nofun⟩) fun o1 h1 => ?_
  refine spec_bind (find_in_spec _ f t n s w c _ _ o1 h1) fun o2 h2 => ?_
  refine spec_mono (find_in_spec _ f t n s w c _ _ o2 h2) fun o h r => ?_
  simp only [List.nil_append, Array.val_to_slice] at h
  refine ⟨fun e => ⟨(is r).2 (h.1 r e).1, (h.1 r e).2⟩, fun ⟨hr, fr⟩ => ?_⟩
  cases o with
  | none => exact (h.2 rfl r ((is r).1 hr) fr).elim
  | some x => exact congrArg some (one ((is x).2 (h.1 x rfl).1) hr (h.1 x rfl).2 fr)
theorem find_spec (r : params.Row) : params.find r.format r.t r.n r.signers r.widths r.cell_bits ⦃ o => ∀ s, o = some s ↔
    IsRow s ∧ s.format = r.format ∧ s.t = r.t ∧ s.n = r.n ∧ s.signers = r.signers ∧ s.widths = r.widths ∧ s.cell_bits = r.cell_bits ⦄ :=
  find_any ..
theorem alike_spec (a b : params.Row) (h : Fit b.format b.t b.n b.signers b.widths b.cell_bits a) :
    dealer.alike a b ⦃ y => y = true ↔ a = b ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have cast (x y : U8) : UScalar.cast .Usize x = UScalar.cast .Usize y ↔ x = y :=
    ⟨fun e => UScalar.eq_of_val_eq (by have := congrArg (·.val) e; simpa using this), fun e => e ▸ rfl⟩
  unfold dealer.alike
  simp only [usizes_eq, i64s_eq, make_inj, lift, bind_tc_ok, decide_eq_true_eq, List.cons.injEq, and_true, cast]
  cases a; cases b
  split_ifs with c
  · simp_all
  · simp_all

theorem tabled_spec (r : params.Row) : dealer.tabled r ⦃ b => b = true ↔ IsRow r ⦄ := by
  unfold dealer.tabled
  step with find_spec r as ⟨o, ho⟩
  cases o with
  | none => exact (spec_ok _).2 ⟨nofun, fun z => by simpa using (ho r).2 ⟨z, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | some x =>
    obtain ⟨hx, fx⟩ := (ho x).1 rfl
    exact spec_mono (alike_spec x r fx) fun b eb => eb.trans ⟨fun e => e ▸ hx,
      fun z => Option.some.inj ((ho r).2 ⟨z, rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩
theorem tabled_yes {r} (h : IsRow r) : dealer.tabled r = ok true :=
  let ⟨_, e, b⟩ := spec_imp_exists (tabled_spec r); b.2 h ▸ e
theorem tabled_no {r} (h : ¬ IsRow r) : dealer.tabled r = ok false :=
  let ⟨_, e, b⟩ := spec_imp_exists (tabled_spec r); (Bool.eq_false_iff.2 fun c => h (b.1 c)) ▸ e

/-! ## The tests of group -/

theorem proved_spec (π : Params) : dealer.proved π ⦃ b => b = true ↔ Proved π ⦄ := Argument.known_spec π
theorem recentred_eq (r : params.Row) : params.Row.recentred r = ok (decide (r.t.val < r.n.val ∧ 13 ≤ r.t.val)) := by
  unfold params.Row.recentred
  split_ifs with c
  · have : r.t.val < r.n.val := by scalar_tac
    simp [this]
  · have : ¬ r.t.val < r.n.val := by scalar_tac
    simp [this]
/-- The call within says whether all coefficients of x lie in [-c, c]. -/
theorem within_spec (x : Slice Ints) (c : I64) (hc : 0 ≤ c.val) :
    dealer.within x c ⦃ b => b = true ↔ ∀ a ∈ x.val, ∀ v ∈ ip a, |v| ≤ c.val ⦄ := by
  have hN : ring.N.val = 256 := by simp [ring.N]
  unfold dealer.within dealer.within_loop0
  refine spec_mono (all_loop _ (fun j => ∀ i < 256, |((x.val[j]!).val[i]!).val| ≤ c.val) _ _ _ (by simp) ?_ ?_) fun b hb => hb.trans ?_
  · intro j it it' s _ hj e
    have hj : j.val < x.val.length := by simpa using hj
    simp only [dealer.within_loop0.body, e, bind_tc_ok]
    have inner : dealer.within_loop0_loop0 ⟨0#usize, ring.N⟩ x c s j ⦃ z => z = true ↔ s = true ∧
        ∀ i, (0#usize).val ≤ i → i < ring.N.val → |((x.val[j.val]!).val[i]!).val| ≤ c.val ⦄ := by
      unfold dealer.within_loop0_loop0
      refine all_loop _ _ _ _ _ (by simp) ?_ ?_
      · intro i it it' z _ hi e
        have hi : i.val < 256 := hN ▸ hi
        simp only [dealer.within_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨m, em⟩
        step as ⟨a, ea⟩
        step as ⟨v, ev⟩
        have get : ((x.val[j.val]!).val[i.val]!).val = v.val := by
          rw [getElem!_pos x.val j.val hj, ← ea, getElem!_pos a.val i.val (by simpa using hi), ev]
        rw [get, abs_le]
        split
        · step as ⟨a', ea'⟩
          step as ⟨v', ev'⟩
          obtain rfl : a' = a := ea'.trans ea.symm
          obtain rfl : v' = v := ev'.trans ev.symm
          refine ⟨_, rfl, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]; scalar_tac
        · simp only [bind_tc_ok, spec_ok]
          refine ⟨_, rfl, ?_⟩
          simp only [Bool.and_false, Bool.false_eq_true, false_iff]; scalar_tac
      · intro it it' z e
        simp [dealer.within_loop0_loop0.body, e]
    step with inner as ⟨z, ez⟩
    exact ⟨_, rfl, by simpa [hN] using ez⟩
  · intro it it' s e
    simp [dealer.within_loop0.body, e]
  · simp only [true_and, show (0#usize).val = 0 from rfl, Nat.zero_le, forall_const, Slice.len_val]
    refine ⟨fun h a ha v hv => ?_, fun h j hj i hi => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem hv
      rw [ip_get, ← getElem!_pos x.val j hj]; exact h j hj i hi
    · rw [← ip_get _ i hi]
      exact h _ (by rw [getElem!_pos x.val j hj]; exact List.getElem_mem _) _ (Vector.getElem_mem hi)
theorem centre_fits_spec (r : params.Row) (u : Option (Slice Ints)) : dealer.centre_fits r u ⦃ b => b = true ↔
    ((u.map (·.val)).isSome ↔ r.t.val < r.n.val ∧ 13 ≤ r.t.val) ∧ ∀ x ∈ u.map (·.val), x.length = polys r ∧ ∀ a ∈ x, Small 36 (ip a) ⦄ := by
  unfold dealer.centre_fits
  cases u with
  | none => simp [recentred_eq]; omega
  | some x =>
    have k8 : (par (setOf r.format)).k ≤ 8 ∧ (par (setOf r.format)).l ≤ 7 := by cases r.format <;> decide
    simp only [recentred_eq, bind_tc_ok, decide_eq_true_eq]
    split_ifs with c
    · step as ⟨l, el⟩
      step as ⟨k, ek⟩
      step as ⟨s, es⟩
      have e : x.len = s ↔ x.val.length = polys r := by simp [UScalar.eq_equiv, es, el, ek, polys]
      split_ifs with c1
      · step as ⟨a, ea⟩
        step as ⟨b, eb⟩
        have : b.val = 2 ^ 36 - 1 := by rw [eb, ea]; simp only [I64.size, I64.numBits]; decide
        refine spec_mono (within_spec x b (by omega)) fun z ez => ez.trans ?_
        simp only [c, e.1 c1, this, Small, Option.map_some, Option.isSome_some, and_self, true_and, Option.mem_def, Option.some.injEq,
          forall_eq', Int.le_sub_one_iff]
      · simp [← e, c1]
    · simp [c]
theorem key_fits_spec (r : params.Row) (p : fips.Public) (h : p.format = r.format → (par (setOf r.format)).k ≤ p.t1.length) :
    dealer.key_fits r p ⦃ b => b = true ↔ p.format = r.format ∧ Low r.format p ⦄ := by
  unfold dealer.key_fits Low
  step as ⟨k, ek⟩
  simp only [format_eq, bind_tc_ok, decide_eq_true_eq]
  split_ifs with c c1 c2
  · step as ⟨a, ea⟩
    have : a.val = 2 ^ 12 := by rw [ea]; simp only [I64.size, I64.numBits]; decide
    refine spec_mono (within_spec _ a (by omega)) fun z ez => ez.trans ?_
    have l : (par (setOf r.format)).k ≤ p.t0.length := by scalar_tac
    simp [c, l, this]
  · exact (spec_ok _).2 ⟨nofun, fun z => absurd z.2.1 (by scalar_tac)⟩
  · exact absurd (h c) (by scalar_tac)
  · simp [c]
theorem Low.small {f p} (h : Low f p) : (par (setOf f)).k ≤ p.t0.length ∧ ∀ x ∈ p.t0.val, Small 13 (ip x) :=
  ⟨h.1, fun x hx v hv => (h.2 x hx v hv).trans_lt (by norm_num)⟩
theorem tables_fit_spec (r p x) : dealer.tables_fit r p x ⦃ b => b = true ↔ Tables r p x ⦄ := by
  unfold dealer.tables_fit
  cases x with
  | none => simp [params.Row.centred, Tables, IScalar.eq_equiv]
  | some i =>
    have rows (a b : Vec Ints) := vec_eq (Array.Insts.CoreCmpPartialEqArray 256#usize core.cmp.PartialEqI64) i64s_eq a b
    simp only [array_eq, rows, bind_tc_ok, decide_eq_true_eq, Tables]
    split_ifs with c1 c2 <;> simp [*]

/-! ## What install keeps -/

theorem clone_rows (v : Vec Ints) : alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize core.clone.CloneI64) v = ok v := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneArray 256#usize core.clone.CloneI64).clone)
    (s := v.slice) fun x _ => Steer.clone_array _ (fun _ => rfl) x)
  unfold alloc.vec.CloneVec.clone
  rw [e, bind_tc_ok]
theorem build_t0 {p h c o T} (e : steer.Table.build p h c o = ok T) : T.t0 = p.t0 := by
  unfold steer.Table.build at e
  simp only [clone_rows, bind_tc_ok] at e
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨⟨_, _⟩, -, e⟩ := bind_ok e
  simp only [uncurry_apply_pair] at e
  obtain ⟨⟨_, _, _, _⟩, -, e⟩ := bind_ok e
  simp only [uncurry_apply_pair] at e
  iterate 16 obtain ⟨_, -, e⟩ := bind_ok e
  rw [← ok_inj e]
theorem install_keeps [Ext] {p l n b kept x} (e : centred.install p l n b kept = ok (.Ok x)) :
    x.row = n ∧ x.tr = p.tr ∧ x.table.t0 = p.t0 := by
  have stop {α ε : Type} (r) (y : α) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α
      (core.convert.FromSame ε) r ≠ ok (.Ok y) := by
    cases r with
    | Ok z => cases z
    | Err z => simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  unfold centred.install at e
  iterate 2 obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨cf, -, e⟩ := bind_ok e
  cases cf with
  | Break r => exact (stop _ _ e).elim
  | Continue f =>
  iterate 2 obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨cf, -, e⟩ := bind_ok e
  cases cf with
  | Break r => exact (stop _ _ e).elim
  | Continue r =>
  obtain ⟨_, -, e⟩ := bind_ok e
  split at e
  swap; · simp at e
  iterate 2 obtain ⟨_, -, e⟩ := bind_ok e
  split at e
  swap; · simp at e
  obtain ⟨_, -, e⟩ := bind_ok e
  split at e
  · simp at e
  iterate 2 obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨T, eT, e⟩ := bind_ok e
  obtain ⟨o, -, e⟩ := bind_ok e
  cases o with
  | some pd =>
    obtain ⟨_, -, e⟩ := bind_ok e
    cases ok_inj e
    unfold steer.Table.impl.centred at eT
    iterate 2 obtain ⟨_, -, eT⟩ := bind_ok eT
    obtain ⟨⟨_, _⟩, -, eT⟩ := bind_ok eT
    simp only [uncurry_apply_pair] at eT
    exact ⟨rfl, rfl, (build_t0 eT :)⟩
  | none =>
    obtain ⟨⟨_, _⟩, -, e⟩ := bind_ok e
    simp only [uncurry_apply_pair] at e
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨cf, -, e⟩ := bind_ok e
    cases cf with
    | Break r => exact (stop _ _ e).elim
    | Continue y =>
      obtain ⟨_, _⟩ := y
      simp only [clone_rows, steer.Table.set_t0, bind_tc_ok, uncurry_apply_pair] at e
      obtain ⟨_, -, e⟩ := bind_ok e
      cases ok_inj e
      exact ⟨rfl, rfl, rfl⟩

end Refine.Glaze.Dealer
