import Refine.MoulinMajorityFull.Proof.KeyRunEarlyCommitTail
import Refine.MoulinMajorityFull.Proof.LinkK1Data
import Refine.MoulinMajorityFull.Proof.ReshareJoinLine
open Common Moulin
open _root_.Rust MoulinMajority moulin_majority_full.engine moulin_majority_full.engine.gauss moulin_majority_full.engine.widths
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Classical Shared.Games Moulin.Proof
variable {G : Setup}

section
variable [X : Rust.Ext]

def wideCode (link2 : link.Link) : Result (core.result.Result (secret.Secret (alloc.vec.Vec I128)) End × link.Link) := do
  let (r1, l) ← link.line.Line.fresh link2.line hash.FOR_WIDE
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let d ← DrawKey.fresh val
    let (r2, l1) ← link.line.Line.filled l d
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let l2 ← WIDE_MASK
      let l3 ← core.hint.black_box l2
      let i ← moved.WIDE
      let wide ← gauss.wide val1 (Rust.toStr "wide") 0#usize l3 i
      core.mem.drop val1
      ok (core.result.Result.Ok wide, { link2 with line := l1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (secret.Secret (alloc.vec.Vec I128)) (core.convert.FromSame End) residual
      ok (r3, { link2 with line := l1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (secret.Secret (alloc.vec.Vec I128)) (core.convert.FromSame End) residual
    ok (r2, { link2 with line := l })

theorem commit_wide_eq (x : link.Link) : key.commit_wide x = (do
    let (r, link2) ← link.Link.commit x
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => wideCode link2
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (secret.Secret (alloc.vec.Vec I128)) (core.convert.FromSame End) residual
      ok (r1, link2)) := rfl
end

section
variable [X : Rust.Ext]
theorem code_filled {l l2 : Line} (hb : link.line.Line.bare l = false) {z : Bytes} (key : DrawKey)
    (hk : bytes (show alloc.vec.Vec U8 from key).val = (X.toTables.source z).read 0 64) {a : Option Answer}
    (hf : l.filled (keyEmpty X.toTables z) = (a, l2)) :
    link.line.Line.filled l key = ok (if a = some (.sound true) then .Ok key else .Err .Source, l2) := by
  have hl : (show alloc.vec.Vec U8 from key).val.length = 64 := by
    have := congrArg List.length hk; simpa [bytes, Stream.read] using this
  obtain ⟨b, eb, hbv⟩ := spec_imp_exists (Draw.empty_spec key hl)
  have hbk : b = keyEmpty X.toTables z := by
    unfold keyEmpty
    rw [← hk]
    cases b <;> simp_all
  subst hbk
  unfold link.line.Line.filled
  simp only [hb, Bool.false_eq_true, if_false, eb, bind_tc_ok, hf]
  split <;> simp_all <;> rfl
end

section
variable [X : Rust.Ext]
theorem wide_draw_ok (key : DrawKey) (word : Str) (law : Gaussian) (hl : Draw.chainOf law = (13, 0))
    (cnt : Usize) (hc : cnt.val = 1301) :
    gauss.wide key word 0#usize law cnt ⦃ v => WideOk (show alloc.vec.Vec I128 from v).val ⦄ := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj hl
  have hw : (Draw.weightsOf law).sum * 155 < 2 ^ 62 := by rw [Draw.weightsOf, h1, h2]; decide +kernel
  refine spec_mono (Draw.wide_spec key word 0#usize law cnt (by simp) (by omega) hw (by omega)) fun v hv => ?_
  intro a ha
  have hm : a.val ∈ ints (show alloc.vec.Vec I128 from v).val := List.mem_map_of_mem ha
  rw [hv] at hm
  obtain ⟨i, hi, e⟩ := List.mem_map.1 hm
  have hi' : i < 2 ^ 16 := by have := List.mem_range.1 hi; omega
  have hb : |a.val| ≤ (Sampler.weights 13 0).sum * 155 := by
    rw [← e, ← Draw.gaOf_eq (fun j _ => reads_nth _) (by rw [hl]; norm_num) hi', hl]
    exact Draw.gaOf_le _ _ _
  have hs : ((Sampler.weights 13 0).sum * 155 : ℤ) ≤ 2 ^ 62 - Moulin.P := by decide +kernel
  have hP : (0 : ℤ) < (Moulin.P : ℤ) := by have : (0 : ℕ) < Moulin.P := by decide +kernel
                                           exact_mod_cast this
  constructor <;> [linarith [abs_le.1 hb]; linarith [abs_le.1 hb]]
end

section
variable [X : Rust.Ext]

def WideOut (y : Landing G) (H : Here G) (x2 : link.Link) (r : core.result.Result (secret.Secret (alloc.vec.Vec I128)) End)
    (x' : link.Link) (v : (Broadcast G × (Party G → Vals)) × Here G) : Prop :=
  ∃ wide z, r = .Ok wide ∧ x' = { x2 with line := x'.line } ∧ v = ((y.r, y.lst), tail22State X.toTables y H z) ∧
    ShortLine x'.line ∧ (show alloc.vec.Vec I128 from wide).val.length = 1301 ∧ WideOk (show alloc.vec.Vec I128 from wide).val ∧
    ∀ n, (tail22State X.toTables y H z).wide n = (((ints (show alloc.vec.Vec I128 from wide).val).getD n 0 : ℤ) : Twin)

theorem wide_tail_meets {ρ : ℕ} (y : Landing G) (H : Here G) (hn : y.n = 22) (hk : H.l.task = .keygen ρ) (x2 : link.Link)
    (hb : link.line.Line.bare x2.line = false) (hsh : ShortLine x2.line) :
    Meets X.toTables (·.line) endKind (wideCode x2) ((Here.takeTail X.K y).run H) x2.line (WideOut y H x2) := by
  unfold Meets
  intro _
  rcases hf : Line.fresh x2.line 3 with ⟨a, l1⟩
  have hh1 : link.line.Line.bare l1 = false := by
    have e : (Line.fresh x2.line 3).2 = l1 := by rw [hf]
    rw [← e]
    exact onHost_not_bare hb
  by_cases ha : ∃ z, a = some (.fresh (some z))
  · obtain ⟨z, rfl⟩ := ha
    have ec1 : link.line.Line.fresh x2.line hash.FOR_WIDE = ok (.Ok (hash.opened 136#usize (X.calls.g (label "source") z)), l1) := by
      simp only [link.line.Line.fresh, hb, Bool.false_eq_true, if_false, for_wide, hf]
      rfl
    obtain ⟨key, ekey, hkey⟩ := spec_imp_exists (draws_fresh_reads (source_reads (X := X) z))
    rcases hfl : Line.filled l1 (keyEmpty X.toTables z) with ⟨b, l2⟩
    have ec2 := code_filled hh1 key hkey hfl
    by_cases hb : b = some (.sound true)
    · subst hb
      rw [show exec X.toTables ((Here.takeTail X.K y).run H).run x2.line = _ from (tail22_ends X.K y H hn hk hf hfl).1]
      obtain ⟨law, elaw, hlaw⟩ := spec_imp_exists Draw.wide_dist_spec
      obtain ⟨cnt, ecnt, hcnt⟩ := spec_imp_exists moved_wide_spec
      obtain ⟨wide, ewide, hwl, hwv⟩ := spec_imp_exists (Draw.wide_wideOf key (Rust.toStr "wide")
        (spells_toStr "wide" (by decide +kernel)) law hlaw cnt hcnt)
      have hsh2 : ShortLine l2 := by
        have e1 : (Line.fresh x2.line 3).2 = l1 := by rw [hf]
        have e2 : (Line.filled l1 (keyEmpty X.toTables z)).2 = l2 := by rw [hfl]
        rw [← e2]
        exact shortLine_onHost (e1 ▸ shortLine_fresh (pu := 3) x2.line hsh) _ _
      obtain ⟨w2, ew2, hok2⟩ := spec_imp_exists (wide_draw_ok key (Rust.toStr "wide") law hlaw cnt hcnt)
      have e2 : wide = w2 := by rw [ewide] at ew2; simpa using ew2
      subst e2
      refine ⟨.Ok wide, { x2 with line := l2 }, ?_, rfl, wide, z, rfl, rfl, rfl, hsh2, hwl, hok2, fun n => ?_⟩
      · have hc : wideCode x2 ⦃ p => p = (.Ok wide, { x2 with line := l2 }) ⦄ := by
          unfold wideCode
          step with (show link.line.Line.fresh x2.line hash.FOR_WIDE ⦃ p => p = (.Ok (hash.opened 136#usize
              (Rust.Ext.calls.g (label "source") z)), l1) ⦄ by rw [ec1]; exact (spec_ok _).2 rfl) as ⟨r1, l, e1⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ekey]
          step with (show link.line.Line.filled l key ⦃ p => p = (.Ok key, l2) ⦄ by
            rw [ec2]; exact (spec_ok _).2 (by rw [if_pos rfl])) as ⟨r2, l', e2⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, elaw, core.hint.black_box, ecnt, ewide,
            core.mem.drop]
          exact (spec_ok _).2 rfl
        obtain ⟨p, ep, rfl⟩ := spec_imp_exists hc
        exact ep
      · rw [← hwv n]
        have hk' : bytes (show alloc.vec.Vec U8 from key).val = (X.toTables.source z).read 0 64 := hkey
        simp only [tail22State]
        congr 1
        funext j
        rw [hk']
        rfl
    · have hc : wideCode x2 ⦃ p => p = (.Err .Source, { x2 with line := l2 }) ⦄ := by
        unfold wideCode
        step with (show link.line.Line.fresh x2.line hash.FOR_WIDE ⦃ p => p = (.Ok (hash.opened 136#usize
            (Rust.Ext.calls.g (label "source") z)), l1) ⦄ by rw [ec1]; exact (spec_ok _).2 rfl) as ⟨r1, l, e1⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, ekey]
        step with (show link.line.Line.filled l key ⦃ p => p = (.Err .Source, l2) ⦄ by
          rw [ec2]; exact (spec_ok _).2 (by rw [if_neg hb])) as ⟨r2, l', e2⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        exact (spec_ok _).2 rfl
      obtain ⟨p, ep, rfl⟩ := spec_imp_exists hc
      by_cases hb2 : b = some (.sound false)
      · subst hb2
        rw [show exec X.toTables ((Here.takeTail X.K y).run H).run x2.line = _ from (tail22_unsound X.K y H hn hk hf hfl).1]
        exact ⟨_, _, ep, rfl, rfl⟩
      · have hns : ∀ c, b ≠ some (.sound c) := fun c e => by cases c <;> simp_all
        rw [show exec X.toTables ((Here.takeTail X.K y).run H).run x2.line = _ from
          tail22_stop_filled X.K y H hn hk hf hfl hns]
        exact fun _ => ⟨_, _, ep, rfl, .source, rfl⟩
  · have hc : ∀ l1', Line.fresh x2.line 3 = (a, l1') →
        wideCode x2 ⦃ p => p = (.Err .Source, { x2 with line := l1' }) ⦄ := by
      intro l1' hf'
      have ha' : ∀ z, a ≠ some (.fresh (some z)) := fun z e => ha ⟨z, e⟩
      unfold wideCode
      step with (show link.line.Line.fresh x2.line hash.FOR_WIDE ⦃ p => p = (.Err .Source, l1') ⦄ by
        rw [show link.line.Line.fresh x2.line hash.FOR_WIDE = ok (.Err .Source, l1') by
          simp only [link.line.Line.fresh, hb, Bool.false_eq_true, if_false, for_wide, hf']
          rfl]
        exact (spec_ok _).2 rfl) as ⟨r1, l, e1⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (spec_ok _).2 rfl
    obtain ⟨p, ep, rfl⟩ := spec_imp_exists (hc l1 hf)
    by_cases hn0 : a = some (.fresh none)
    · subst hn0
      rw [show exec X.toTables ((Here.takeTail X.K y).run H).run x2.line = _ from (tail22_none X.K y H hn hk hf).1]
      exact ⟨_, _, ep, rfl, rfl⟩
    · have hst : ∀ w, a ≠ some (.fresh w) := fun w e => by
        rcases w with _ | w
        · exact hn0 e
        · exact ha ⟨w, e⟩
      rw [show exec X.toTables ((Here.takeTail X.K y).run H).run x2.line = _ from
        tail22_stop_fresh X.K y H hn hk hf hst]
      exact fun _ => ⟨_, _, ep, rfl, .source, rfl⟩
end

end Refine.MoulinMajorityFull
