import Refine.GlazeJoined.Proof.Gates.Levels
import Refine.GlazeJoined.Proof.Gates.Start
/-! # The stages -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.JoinedGates.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_joined Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.Joined.OnEngine
open _root_.Glaze.Game.Joined.OnEngine.Sign _root_.Glaze.Game.Joined.OnEngine.Fresh

variable [X : glaze_joined.Ext] {r : Request} {R : Prog.Run} {p : program.Program} {g : gates.Gates} {s : ℕ}
/-- The masks of the comb in round s, from round 1 on. -/
def table (w : Bool) (s : ℕ) : List Fresh :=
  if s = 1 then (List.range (4 * 2 ^ w.toNat)).map (leafMask (2 * 2 ^ w.toNat))
  else if s = 2 + w.toNat then [twin (index 4) (2 ^ (1 + w.toNat)), twin (index 5) (2 ^ (1 + w.toNat))]
  else if s = 3 + w.toNat then [twin (index 3) 0] else if s = 2 then (List.range 4).map (twin (index 6)) else []
omit X in
theorem round_parts (hs : 1 ≤ s) : round r s = (if s + 3 ≤ r.n then line r (twin (bit (r.n - 3 - s)) 0) else []) ++ lines r (table r.w s) := by
  rw [round_eq, Glaze.Game.Joined.OnEngine.opens, List.flatMap_append, lines]
  refine congrArg₂ _ (by split_ifs <;> simp) (congrArg _ ?_)
  rcases s with _ | _ | _ | _ | _ | s
  · omega
  all_goals cases r.w <;> first | rfl | simp [table]
theorem table_step {ls h c} (C : Core r g) (st : St r R p ls h c) (hc : c + 2 ^ 27 < 2 ^ 31) (a : Kept r R p g) {i w : Usize} (hi : 1 ≤ i.val)
    (hw : w.val = r.w.toNat) (T : i.val = 1 → Three r R p g ∧ Rdys p g.triple) (L : Levels r R p i.val g.level.val)
    (rdy : 2 ≤ i.val → ∀ j < g.level.val.length, Rdys p g.level.val[j]!) (next : ls ++ lines r (table r.w i.val) <+: order r) :
    (if i = 1#usize then g.leaves p else do
      let i3 ← 2#usize + w
      if i = i3 then g.second p else do
        let i4 ← 3#usize + w
        if i = i4 then do
          let (x, q) ← g.merge p 0#usize (place.Sign.Index 3#usize) 0#usize
          let y ← lift (Std.Array.to_slice (Array.make 1#usize [x] : Std.Array program.Wires 1#usize))
          ok ({ g with level := alloc.slice.Slice.into_vec y }, q)
        else if i = 2#usize then g.third p else ok (g, p)) ⦃ y => Go r R p y.2 ls (lines r (table r.w i.val)) h c (2 ^ 25) ∧
        y.1 = { g with level := y.1.level } ∧ Levels r R y.2 (i.val + 1) y.1.level.val ⦄ := by
  have w1 := r.w.toNat_le
  unfold table at next ⊢
  refine Pl.ite_spec (fun e => ?_) fun e => ?_
  · have e : i.val = 1 := congrArg UScalar.val e
    rw [if_pos e] at next ⊢
    refine spec_mono (leaves_spec C st (by omega) a (T e).1 (T e).2 next) fun y ⟨b, d, l⟩ => ⟨b, d, fun q => ?_, fun q => ?_, by omega, by omega⟩
    · rwa [show r.w.toNat = 1 by rw [q.2]; rfl] at l
    · have : r.w = false := Bool.toNat_eq_zero.1 (by omega)
      simpa only [this, Wires.node, Bool.toNat_false, pow_zero, mul_one, Bool.false_eq_true, if_false] using l
  have e1 : i.val ≠ 1 := fun q => e (UScalar.eq_of_val_eq q)
  rw [if_neg e1] at next ⊢
  refine spec_bind (Pl.add_is (n := 2 + r.w.toNat) (by rw [hw]; rfl) (by omega)) fun i3 h3 => Pl.ite_spec (fun e => ?_) fun e => ?_
  · have e : i.val = 2 + r.w.toNat := (congrArg UScalar.val e).trans h3
    rw [if_pos e] at next ⊢
    exact spec_mono (second_spec C st (by omega) a (L.2.1 e) (fun j hj => rdy (by omega) j ((L.2.1 e).1 ▸ hj)) next) fun y ⟨b, d, l⟩ =>
      ⟨b, d, by omega, by omega, fun _ => l, by omega⟩
  have e2 : i.val ≠ 2 + r.w.toNat := fun q => e (UScalar.eq_of_val_eq (q.trans h3.symm))
  rw [if_neg e2] at next ⊢
  refine spec_bind (Pl.add_is (n := 3 + r.w.toNat) (by rw [hw]; rfl) (by omega)) fun i4 h4 => Pl.ite_spec (fun e => ?_) fun e => ?_
  · have e : i.val = 3 + r.w.toNat := (congrArg UScalar.val e).trans h4
    have l := L.2.2.1 e
    rw [if_pos e] at next ⊢
    simp only [lines, List.flatMap_singleton] at next ⊢
    refine spec_bind (merge_at C st a (by omega) (s := .Index 3#usize) (F := (·.side r.w 0)) next (by rw [l.1]; decide) (l.2 0 (by omega))
      ((l.2 1 (by omega)).congr fun _ _ => by simp only [signOf]; rfl) (rdy (by omega) 1 (by rw [l.1]; decide))) ?_
    rintro ⟨x, p1⟩ ⟨g1, h1⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec.ret ⟨g1.weaken (by norm_num), rfl, by omega, by omega, by omega, fun _ => ⟨rfl, fun j hj => ?_⟩⟩
    interval_cases j
    exact h1
  have e3 : i.val ≠ 3 + r.w.toNat := fun q => e (UScalar.eq_of_val_eq (q.trans h4.symm))
  rw [if_neg e3] at next ⊢
  refine Pl.ite_spec (fun e => ?_) fun e => ?_
  · have e : i.val = 2 := congrArg UScalar.val e
    have hw : r.w = true := Bool.toNat_eq_one.1 (by omega)
    rw [if_pos e] at next ⊢
    exact spec_mono (third_spec C st (by omega) a hw (L.1 ⟨e, hw⟩) (fun j hj => rdy (by omega) j ((L.1 ⟨e, hw⟩).1 ▸ hj)) next) fun y ⟨b, d, l⟩ =>
      ⟨b, d, by omega, fun _ => l, by omega, by omega⟩
  · have e4 : i.val ≠ 2 := fun q => e (UScalar.eq_of_val_eq q)
    rw [if_neg e4]
    exact spec.ret ⟨(Go.refl st).weaken (by omega), rfl, by omega, by omega, by omega, fun _ => L.2.2.2 (by omega)⟩

omit X in
theorem rounds_le (C : Core r g) : 4 + r.w.toNat ≤ r.R ∧ r.n ≤ r.R + 2 ∧ r.R ≤ 21 := by
  have := C.short; have := r.w.toNat_le; unfold Request.R; omega
/-- The head of a stage that is due. -/
theorem stage_head (C : Core r g) (es : g.stage.val = s) (hs : s ≤ r.R) {Q} {rest : Usize → Usize → Result _}
    {stop : core.result.Result core.convert.Infallible error.Abort → Result (core.result.Result Bool error.Abort × gates.Gates × program.Program)}
    (h : ∀ w i : Usize, w.val = r.w.toNat → i.val = s + 1 → rest w i ⦃ Q ⦄) : (do
      let wide ← g.place.index - 6#usize
      let i ← g.rounds
      let x ← error.check .OutOfTurn (g.stage <= i)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch x
      match cf with
      | .Continue _ => do let i1 ← g.stage + 1#usize; rest wide i1
      | .Break residual => stop residual) ⦃ Q ⦄ := by
  have := rounds_le C
  refine spec_bind (Pl.sub_is (n := r.w.toNat) C.placed.index) fun w hw => spec_bind (rounds_spec C) fun i hi => ?_
  rw [decide_eq_true (show g.stage ≤ i from show g.stage.val ≤ i.val by omega)]
  simp only [error.check, ct.open, bind_tc_ok, if_true, core.result.Result.Insts.CoreOpsTry.branch]
  exact spec_bind (Pl.add_is (n := s + 1) (by rw [es]; rfl) (by omega)) fun j hj => h w j hw hj
/-- Stage s opens its round. Stage 0 first tests the squares. -/
theorem stage_spec (hs : s < r.R) (st : St r R p (before r s) (before r s).length (cost s)) (idle : p.waiting.val = []) (inv : Inv r R p s g) :
    gates.Gates.impl.stage g p ⦃ y => if s = 0 ∧ ¬ Rooted r R.vals then y.1 = .Err .OpenedValue else y.1 = .Ok true ∧
      Go r R p y.2.2 (before r s) (round r s) (before r s).length (cost s) (2 ^ 26) ∧ Inv r R y.2.2 (s + 1) y.2.1 ⦄ := by
  have C := inv.core
  have n3 := C.placed.fits.2.1; have n23 := C.short; have top := rounds_le C; have es := inv.stage; have w1 := r.w.toNat_le
  unfold gates.Gates.impl.stage
  refine stage_head C es hs.le fun w i hw hi => ?_
  have C' : Core r { g with stage := i } := ⟨C.placed, C.short, C.far, C.coefficients⟩
  split
  · rename_i e
    obtain rfl : s = 0 := inv.stage ▸ congrArg UScalar.val e
    refine spec_bind (start_spec C' st ⟨(inv.roots rfl).lengths, (inv.roots rfl).each⟩) ?_
    rintro ⟨x, g1, p1⟩ h
    by_cases sq : Rooted r R.vals
    · rw [if_pos sq] at h
      obtain ⟨rfl, go, c1, e1, a1, ch, T⟩ : x = _ ∧ _ := h
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      refine spec_bind (rounds_spec c1) fun j hj => spec.ret ?_
      rw [if_neg (by simp [sq])]
      exact ⟨congrArg _ (decide_eq_true (show g.stage.val < j.val by omega)), go, c1, (congrArg UScalar.val e1).trans hi, nofun, fun _ => a1, fun _ => ch,
        fun _ => T, by omega, by omega, by omega, by omega⟩
    · rw [if_neg sq] at h
      obtain rfl : x = _ := h
      simp [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, sq,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  rename_i e
  have one : 1 ≤ s := by have : g.stage.val ≠ 0 := fun q => e (UScalar.eq_of_val_eq q); omega
  have cs : cost s + 2 ^ 29 < 2 ^ 31 := by unfold cost; omega
  have a := inv.kept one
  have ch := inv.chain one
  have ready (w : program.Wires) : Rdys p w := fun _ _ => rdy_of_none idle _
  have whole : before r s ++ round r s <+: order r := before_succ ▸ before_prefix (by omega)
  rw [round_parts one, ← List.append_assoc] at whole
  refine spec_bind (rounds_spec C') fun j hj => ?_
  rw [if_neg fun q : g.stage = j => by have := congrArg UScalar.val q; omega]
  refine spec_bind (Pₘ := fun y : gates.Gates × program.Program => Go r R p y.2 (before r s) (round r s) (before r s).length (cost s) (2 ^ 26) ∧
    Inv r R y.2 (s + 1) y.1) ?_ fun ⟨g2, p2⟩ ⟨go, iv⟩ => spec_bind (rounds_spec iv.core) fun k hk => spec.ret ?_
  swap
  · rw [if_neg (by omega)]
    exact ⟨congrArg _ (decide_eq_true (show g.stage.val < k.val by omega)), go, iv⟩
  refine spec_bind (chain_step_at C' st a (by omega) (d := s) ⟨ch.next, ch.value⟩ (fun _ => ready _) (.trans (List.prefix_append _ _) whole)) ?_
  rintro ⟨g1, p1⟩ ⟨go1, ch1, e1⟩
  dsimp only at go1 ch1 e1
  have L := inv.levels
  have lv : g1.level = g.level := by rw [e1]
  have C1 : Core r g1 := e1 ▸ ⟨C.placed, C.short, C.far, C.coefficients⟩
  have a1 : Kept r R p1 g1 := e1 ▸ a.mono go1.later
  have valid (j) (hj : j < g.level.val.length) (h2 : 2 ≤ s) : Valid p g.level.val[j]! := by
    obtain q | q | q | q : s = 2 ∧ r.w = true ∨ s = 2 + r.w.toNat ∨ s = 3 + r.w.toNat ∨ 4 + r.w.toNat ≤ s := by cases r.w <;> simp <;> omega
    exacts [((L.1 q).2 j ((L.1 q).1 ▸ hj)).valid, ((L.2.1 q).2 j ((L.2.1 q).1 ▸ hj)).valid,
      ((L.2.2.1 q).2 j ((L.2.2.1 q).1 ▸ hj)).valid, ((L.2.2.2 q).2 j ((L.2.2.2 q).1 ▸ hj)).valid]
  refine spec_mono (table_step C1 go1.st (by omega) a1 (i := g.stage) (by omega) hw (fun q => ?_) (es ▸ lv ▸ L.mono go1.later)
    (fun q j hj => lv ▸ (ready _).mono (valid j (lv ▸ hj) (by omega)) go1.later) (by rw [es]; exact whole)) ?_
  · have T := inv.three (es ▸ q)
    exact e1 ▸ ⟨Three.mono ⟨T.pairs, T.triple⟩ go1.later, (ready _).mono T.triple.valid go1.later⟩
  rintro ⟨g2, p2⟩ ⟨go2, e2, L2⟩
  dsimp only at go2 e2 L2
  rw [es] at go2 L2
  rw [round_parts one]
  exact ⟨(go1.trans go2).weaken (by norm_num), e2 ▸ ⟨C1.placed, C1.short, C1.far, C1.coefficients⟩, by rw [e2, e1]; exact hi, by omega,
    fun _ => e2 ▸ a1.mono go2.later, fun _ => e2 ▸ ⟨ch1.next, ch1.value.mono go2.later⟩, by omega, L2⟩
/-- The last call forms E and opens nothing. -/
theorem stage_last {ls h} (st : St r R p ls h (cost r.R)) (idle : p.waiting.val = []) (inv : Inv r R p r.R g) :
    gates.Gates.impl.stage g p ⦃ y => y.1 = .Ok false ∧ Quiet R p y.2.2 (2 ^ 18) ∧ Core r y.2.1 ∧
      Lanes r R y.2.2 y.2.1.e (·.E r.n r.far r.w) ∧ Rdys y.2.2 y.2.1.e ⦄ := by
  have C := inv.core
  have n3 := C.placed.fits.2.1; have top := rounds_le C; have es := inv.stage; have := few C.placed.fits
  have v := (inv.chain (by omega)).value
  have L := inv.levels.2.2.2 top.1
  have ready (w : program.Wires) : Rdys p w := fun _ _ => rdy_of_none idle _
  rw [min_eq_right (by omega)] at v
  unfold gates.Gates.impl.stage
  refine stage_head C es le_rfl fun w i hw hi => ?_
  have C' (e) : Core r { g with stage := i, e := e } := ⟨C.placed, C.short, C.far, C.coefficients⟩
  rw [if_neg fun q : g.stage = 0#usize => by have := congrArg UScalar.val q; simp at this; omega]
  refine spec_bind (rounds_spec (C' g.e)) fun j hj => ?_
  rw [if_pos (UScalar.eq_of_val_eq (es.trans hj.symm))]
  simp only [Std.lift, bind_tc_ok, bind_assoc]
  refine spec_bind units_spec fun _ hu => spec_bind (unit_word hu) fun u hu => spec_bind (Pl.vec_at _ (by rw [L.1]; decide)) ?_
  rintro _ rfl
  refine spec_bind (combine_spec st.good v (L.2 0 (by omega)) hu fp_one (st.room (by unfold cost; omega))) ?_
  rintro ⟨e, p1⟩ ⟨q1, h1, r1⟩
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  refine spec_bind (rounds_spec (C' e)) fun k hk => spec.ret ⟨congrArg _ (decide_eq_false (show ¬ g.stage.val < k.val by omega)),
    q1.weaken (by omega) le_rfl, C' e, h1.congr fun _ _ => ?_, r1 (ready _) (ready _)⟩
  simp only [Wires.E, map_add (val r) (_ • _), map_smul, one_smul]
end Refine.JoinedGates.Prog
