import Refine.MoulinMajorityFull.Proof.KeyMakingBridge
import Refine.MoulinMajorityFull.Proof.KeyMakingFiveLoops
import Refine.MoulinMajorityFull.Proof.KeyMakingLateEleven
import Refine.MoulinMajorityFull.Proof.KeyRunOnFour
import Refine.MoulinMajorityFull.Proof.KeyRunOnLateTen
open Common Moulin MoulinMajority moulin_majority_full.prep
open moulin_majority_full.key moulin_majority_full.params moulin_majority_full.prep moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable {G : Setup}

def testsRest {R : Type} (prepRunningInst : prep.Running R) (party5 : R) (program13 : program.Program)
    (tests : circuit.Comparisons) (o : alloc.vec.Vec field.Fp) (fourth : key.Fourth) (tied half : program.Masked) («class» : Params) :
    Result ((core.result.Result key.Outputs End) × R × program.Program) := do
  let (r8, party6, program14, tests1) ←
    levels prepRunningInst party5 program13 tests 1#usize
      false
  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
  match cf8 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    afterEleven prepRunningInst party6 program14 tests1 o fourth tied half «class»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r9 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
    ok (r9, party6, program14)

theorem afterTen_eq {R : Type} (prepRunningInst : prep.Running R) (party4 : R) (program10 : program.Program)
    (val : Aeneas.Std.Array Usize 2#usize) (fourth : key.Fourth) (tied half : program.Masked) (primed sum_of_squares : program.Wires)
    («class» : Params) : afterTen prepRunningInst party4 program10 val fourth tied half primed sum_of_squares «class» = (do
  let s3 := alloc.vec.Vec.deref fourth.candidates
  let (shown1, program11) ←
    round11 program10 primed sum_of_squares s3 val
  let (r7, party5, program12) ←
    prep.reveal prepRunningInst party4 program11
  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
  match cf7 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s4 ← Program.revealed program12 shown1
    let o ←
      alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s4
    let s5 := alloc.vec.Vec.deref o
    let (tests, program13) ←
      key.pushes program12 fourth val s5 «class»
    testsRest prepRunningInst party5 program13 tests o fourth tied half «class»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r8 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
    ok (r8, party5, program12)) := by
  rfl

theorem caps_of_reads {cls : Params} {k : Proof.Class} (h : ClassReads cls k) :
    (cls.caps.val[0]!).val = k.row.cap0 ∧ (cls.caps.val[1]!).val = k.row.cap1 ∧ k.row.cap0 < Moulin.P ∧ k.row.cap1 < Moulin.P := by
  obtain ⟨-, -, -, -, -, h0, h1, -⟩ := h
  unfold at2 at h0 h1
  have e0 : cls.caps.val[0]! = cls.caps.val.get ⟨0, by simp [cls.caps.property]⟩ := by
    rw [getElem!_pos _ _ (by simp [cls.caps.property])]; rfl
  have e1 : cls.caps.val[1]! = cls.caps.val.get ⟨1, by simp [cls.caps.property]⟩ := by
    rw [getElem!_pos _ _ (by simp [cls.caps.property])]; rfl
  refine ⟨by rw [e0]; exact h0, by rw [e1]; exact h1, ?_, ?_⟩ <;> cases k <;> simp [Class.row, Moulin.P]

variable [X : MoulinMajority.Rust.Ext] {Self S : Type}

theorem eleven_meets (I : prep.Running Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown) (nOf : S → ℕ)
    {t : MoulinMajority.Task G} {i : Party G} (hL : ShowLaws p Rel nOf t i Flight Out Shown)
    (hfl : t.rounds.getD 10 [] = [.sum t.dealers [(false, 2)]]) {o : PartyState G}
    {x : Self} {s : S} (hx : Rel x s) (hn : nOf s = 11) (ho : p.own s = o)
    {c : program.Program} {m : Prog} (hc : Prog.Is c m) (hfolm : i ∈ t.dealers → m.follows = false) (hf : m.Fine (ptsG t i o)) (hw : ∀ w, m.wait w = false)
    {fourth : key.Fourth} {tied half : program.Masked} {e : ℕ → Fp} {tv hv : Ys → ℕ → Fp} {pv : ℕ → Ys → ℕ → Fp} (hfx : FourthAt m fourth e pv)
    {primed sum : program.Wires} {sv : Ys → Fp}
    (hpr : m.Has (wv primed) 128 (fun ys i => ((t.row.sc1 : Fp) ^ 2)⁻¹ * gmOf (hv ys) i)) (hpl : (wv primed).listed = 0)
    (hsm : m.Has (wv sum) 1 (fun ys _ => sv ys)) (hsl : (wv sum).listed = 0)
    {val : Aeneas.Std.Array Usize 2#usize} {y : Ys → ℕ → ℕ → Fp}
    (hval : ∀ v, ∀ u < 2, (foundOf (zOf tv hv sv pv y (m.path v))).getD u 0 = (val.val[u]!).val ∧ (val.val[u]!).val < 6)
    {cls : Params} (hcls : ClassReads cls (G.params t.committee))
    (hfit : m.Fits 184) (hq : m.count + 2 < 2 ^ 31 ∧ m.products < 2 ^ 32)
    {e11 : PreCommit G (MoulinMajority.Outputs Affine × List OpenedRelation × ℕ)}
    (hA : ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p (keptTw t i o).p
      (fun ys => keyTestC t.row (candsOf e (zOf tv hv sv pv y ys)) (xOf t.row (zOf tv hv sv pv y ys))
        >>= makingEnd (ptsG t i o true) (zOf tv hv sv pv y ys)) e11 m 11)
    {Rf : core.result.Result key.Outputs End → Self × program.Program → Last (MoulinMajority.Outputs Affine × List OpenedRelation × ℕ) × S → Prop}
    (hok : ∀ x' s' c12 c13 m11 (sums : List Fp) m13 (tests : circuit.Comparisons) (ow : alloc.vec.Vec field.Fp) (ov : ℕ → Fp) e',
      Rel x' s' → nOf s' = 12 → p.own s' = o → Ext c c12 → m.Grows m11 8 → m11.count = m.count + 2 →
      m11.products = m.products → m11.taken = m.taken → sums.length = 2 → (m11.land sums).Fine (ptsG t i o) →
      Added (ptsG t i o) c12 (m11.land sums) c13 m13 176 →
      Fps ow.val 2 ov → (∀ u < 2, ov u = sums.getD u 0) →
      (∀ ys, m13.SegsAt ys (segsOf tests) (testSegs e (fun u => (val.val[u]!).val) pv ov
        (fun u => if u = 0 then t.row.cap0 else t.row.cap1) ys 4)) → m13.SegsFree (segsOf tests) →
      ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p (keptTw t i o).p
        (fun ys => keyTestRest t.row (candsOf e (zOf tv hv sv pv y ys)) (below 2 (after m.count ys))
          >>= makingEnd (ptsG t i o true) (zOf tv hv sv pv y ys)) e' (m11.land sums) 12 →
      Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (testsRest I x' c13 tests ow fourth tied half cls)
        ((earlyP p e').run s') (line x') Rf) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind
      (afterTen I x c val fourth tied half primed sum cls) ((earlyP p e11).run s) (line x) Rf := by
  have hp : ptsG t i o false = rd' (plainTw t i o).p := rfl
  have hk : ptsG t i o true = rd' (keptTw t i o).p := rfl
  have ha : ∀ u < 2, (val.val[u]!).val < 6 := fun u hu => (hval 0 u hu).2
  rw [afterTen_eq]
  refine Check.meets_step (round11_spec hc hf hw hfx hpr hpl hsm hsl val ha (hfit.mono (by norm_num)) hq t.row)
    fun z hz => ?_
  obtain ⟨shown1, c11⟩ := z
  obtain ⟨m11, hW, hpl11, hcnt11, hprod11, htk11, hst11⟩ := hz
  let Kc : core.result.Result Unit End → Self × program.Program →
      Result (core.result.Result key.Outputs End × Self × program.Program) := fun r L => do
    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf7 with
    | core.ops.control_flow.ControlFlow.Continue _ => do
      let s4 ← Program.revealed L.2 shown1
      let ow ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s4
      let s5 := alloc.vec.Vec.deref ow
      let z ← key.pushes L.2 fourth val s5 cls
      testsRest I L.1 z.2 z.1 ow fourth tied half cls
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r8 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
      ok (r8, L.1, L.2)
  show Meets _ _ _ (prep.reveal I x c11 >>= fun z => Kc z.1 z.2) _ _ _
  have hkt : ∀ (C : ℕ → MoulinMajority.Num Fp) (X : ℕ → Fp), (keyTestC t.row C X).Flies := fun C X => by
    rw [keyTestC_eq]
    refine (Program.Flies.bind ?_ _).1
    unfold MoulinMajority.reveal
    exact (Program.flies_map _ _).2 trivial
  refine show_step hI hL.toShowParty hp hk hx ho hn hW.is hA
    (Q' := fun ys => keyTestRest t.row (candsOf e (zOf tv hv sv pv y ys)) (below 2 (after m.count ys))
      >>= makingEnd (ptsG t i o true) (zOf tv hv sv pv y ys))
    (fun v => Steps.bind (keyTest_steps t.row
      (fun u hu => candsOf_eq e (tv (m.path v)) _ (fun j => pv j (m.path v)) (y (m.path v)) (fun u => (val.val[u]!).val)
        (hval v) u hu)
      (fun u hu => by simp only [xOf, zOf, smul_eq_mul]) (hst11 (m.path v))) (hkt _ _) _)
    (fun v => (Program.Flies.bind (hkt _ _) _).1)
    (by
      have hw11 : m11.waiting = 2 := by
        simp only [Prog.waiting, hcnt11, hW.grows.same.2.2.2.2, hA.2.1]; omega
      rw [hw11]; exact hfl)
    (fun hd => hW.grows.same.1.trans (hfolm hd)) (by norm_num)
    ⟨hW.grows.same.2.2.2.1, hW.grows.same.2.2.2.2⟩
    (fun y' σ hyn hσ hσo => hL.quiet y' σ hyn (by omega) (by omega)) ?_ ?_
  · intro x' c'' s' e' sums hR hn' ho' hsl his hext hA'
    have hlen11 : m11.values.length = m.count := by rw [hW.grows.same.2.2.2.2]; exact hA.2.1
    have hsl2 : sums.length = 2 := by rw [hsl]; simp only [Prog.waiting, Prog.count] at hcnt11 hlen11 ⊢; omega
    have hMv : (m11.land sums).values = m.values ++ sums := by simp [Prog.land, hW.grows.same.2.2.2.2]
    have hMl : m.values.length = m.count := hA.2.1
    have hfine : (m11.land sums).Fine (ptsG t i o) :=
      hW.fine.land (by show m11.values.length + sums.length = m11.count; rw [hlen11, hsl2, hcnt11])
    simp only [Kc, prep_branch_ok, bind_tc_ok]
    refine Check.meets_step (Prog.shown_spec his shown1 (by rw [hpl11.1, hpl11.2]; omega)
      (by rw [hpl11.2, hMv, List.length_append, hsl2, hMl])) fun sv2 hsv => ?_
    rw [to_vec_fp, bind_tc_ok]
    have hsv' : sv2.val.map fpOf = sums := by
      rw [hsv.1, hMv, hpl11.1, hpl11.2, ← hMl, List.drop_left, show m.values.length + 2 - m.values.length = 2 by omega,
        List.take_of_length_le (by omega)]
    have h2 : sv2.val.length = 2 := by rw [← List.length_map (f := fpOf), hsv', hsl2]
    have hF0 : Fps sv2.val 2 (fun u => sums.getD u 0) := by
      have := fps_of_ok sv2.val hsv.2
      rw [hsv', h2] at this
      exact this
    have hd : (alloc.vec.Vec.deref (⟨sv2⟩ : alloc.vec.Vec field.Fp)).val = sv2.val := Slice.from_val ..
    have hF : Fps (alloc.vec.Vec.deref (⟨sv2⟩ : alloc.vec.Vec field.Fp)).val 2 (fun u => sums.getD u 0) := by
      rw [hd]; exact hF0
    have hfit11 : (m11.land sums).Fits 176 := by
      have g := hW.grows
      have := g.wires.2; have := g.lists.2; have := hfit.1; have := hfit.2
      exact ⟨by show m11.wires + 176 < _; omega, by show m11.lists.length + 176 < _; omega⟩
    refine Check.meets_step (pushes_spec his hfine ((hfx.grows hW.grows).land sums) (fun _ => rfl) val ha _
      (fun u => sums.getD u 0) hF cls t.row (caps_of_reads hcls) hfit11) fun z hz => ?_
    obtain ⟨tests, c13⟩ := z
    obtain ⟨m13, hAdd, hSeg, hFree⟩ := hz
    exact hok x' s' c'' c13 m11 sums m13 tests ⟨sv2⟩ (fun u => sums.getD u 0) e' hR hn' ho' (hW.ext.trans hext)
      hW.grows hcnt11 hprod11 htk11 hsl2 hfine hAdd hF0 (fun _ _ => rfl) hSeg hFree hA'
  · intro e' L'
    simp [Kc]

end Refine.MoulinMajorityFull.Key
