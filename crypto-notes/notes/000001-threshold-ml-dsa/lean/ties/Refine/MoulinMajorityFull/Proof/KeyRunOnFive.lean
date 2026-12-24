import Refine.MoulinMajorityFull.Proof.KeyMakingFive
import Refine.MoulinMajorityFull.Proof.KeyRunOnFiveBase
import Refine.MoulinMajorityFull.Proof.KeyRunOnFour
import Refine.MoulinMajorityFull.Proof.KeyRunOnLateTen
open Common Moulin MoulinMajority moulin_majority_full.prep
open moulin_majority_full.key moulin_majority_full.link.received moulin_majority_full.params moulin_majority_full.prep
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable {G : Setup}

attribute [local irreducible] Program.Flies

variable [X : MoulinMajority.Rust.Ext] {Self S : Type}

theorem five_meets (I : prep.Running Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown) (nOf : S → ℕ)
    {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G}
    (hL : ShowLaws p Rel nOf t i Flight Out Shown) {o : PartyState G} {E : ℕ → Fp}
    {x : Self} {s : S} (hx : Rel x s) (hn : nOf s = 5) (ho : p.own s = o)
    {c : program.Program} {m : Prog} (hc : Prog.Is c m) (hf : m.Fine (ptsG t i o)) (hw : ∀ w, m.wait w = false)
    {fourth : key.Fourth} {sq : Ys → ℕ → Fp} {pv : ℕ → Ys → ℕ → Fp} (hfx : FourthAt m fourth E pv)
    (hsx : SourcesAt m fourth (after 33 (ptsG t i o true)) E sq)
    (htf : m.taken false = 36748) (htt : m.taken true = 5665) (hco : m.count = 36748) (hpr : m.products = 36748)
    (hkl : m.kept.length ≤ 30984) (hde : m.dealt = sizesDealt dealt.Sizes.KEY) (hwi : m.wires ≤ 147283) (hli : m.lists.length ≤ 100000)
    (hfol : i ∈ t.dealers → m.follows = false) {cls : Params}
    {Rf : core.result.Result key.Outputs End → Self × program.Program → Last (MoulinMajority.Outputs Affine × List OpenedRelation × ℕ) × S → Prop}
    (hok : ∀ x' s' c' (m' : Prog) (bounds : circuit.Comparisons) (cubes : alloc.vec.Vec field.Fp) (y : ℕ → Fp)
      (K : Ys → List (List (Fp × Fp))) (e' : PreCommit G (MoulinMajority.Outputs Affine × List OpenedRelation × ℕ)),
      Rel x' s' → nOf s' = 6 → p.own s' = o → Prog.Is c' m' → m'.Fine (ptsG t i o) → (∀ w, m'.wait w = false) →
      FourthAt m' fourth E pv → SourcesAt m' fourth (after 33 (ptsG t i o true)) E sq →
      Fps (alloc.vec.Vec.deref cubes).val 5632 y → (∀ u < 5632, y u ≠ 0) →
      (∀ ys, m'.SegsAt ys (segsOf bounds) (K ys)) → m'.SegsFree (segsOf bounds) →
      (segsOf bounds).map (·.length) = List.replicate 6 11 →
      m'.taken false = 36874 → m'.taken true = 5665 → m'.count = 42506 → m'.products = 42506 → m'.kept.length ≤ 30984 →
      m'.dealt = sizesDealt dealt.Sizes.KEY → m'.wires ≤ 148283 → m'.lists.length ≤ 101000 → (i ∈ t.dealers → m'.follows = false) →
      ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p (keptTw t i o).p
        (fun ys => after5 t.row (ptsG t i o true) E (sq ys) y (fun j => pv j ys) fun j => (K ys).getD j []) e' m' 6 →
      Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (afterCubes I x' c' bounds fourth cubes cls) ((earlyP p e').run s') (line x') Rf)
    {e5 : PreCommit G (MoulinMajority.Outputs Affine × List OpenedRelation × ℕ)}
    (hA : ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p (keptTw t i o).p
      (fun ys => after4 t.row (ptsG t i o true) E (sq ys) (fun j => pv j ys)) e5 m 5) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (afterFour I x c fourth cls) ((earlyP p e5).run s) (line x) Rf := by
  subst htask
  unfold afterFour
  refine Check.meets_step (round5_spec hc hf hw hfx hsx (by simp only [PreTake, htf, hde, key_dealt]; norm_num)
    (by simp only [Fits]; omega) (by rw [hco, hpr]; norm_num)) fun z hz => ?_
  obtain ⟨⟨cubes, bounds⟩, c7⟩ := z
  obtain ⟨m7, m6, K, hW, h7tf, h7tt, h7c, h7p, h7k, hpl, hlen, hst⟩ := hz
  dsimp only at hpl hlen hst
  refine Check.meets_step afresh_spec fun _ _ => ?_
  let Kc : core.result.Result Unit End → Self × program.Program →
      Result (core.result.Result key.Outputs End × Self × program.Program) := fun r L => do
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue _ => do
      let s ← program.Program.revealed L.2 cubes
      let cubes1 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s
      let s1 := alloc.vec.Vec.deref cubes1
      let b ← key.none_zero s1
      let r4 ← circuit.check_bits b
      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf4 with
      | core.ops.control_flow.ControlFlow.Continue _ => afterCubes I L.1 L.2 bounds fourth cubes1 cls
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Outputs (core.convert.FromSame End) residual
        ok (r3, L.1, L.2)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
      ok (r3, L.1, L.2)
  show Meets _ _ _ (prep.reveal I x c7 >>= fun z => Kc z.1 z.2) _ _ _
  have g := hW.grows
  have hMl : m.values.length = m.count := hA.2.1
  have hw7 : m7.waiting = 5758 := by simp only [Prog.waiting, h7c, g.same.2.2.2.2, hMl]; omega
  refine show_step hI hL.toShowParty (pts := ptsG (Task.keygen (G := G) ρ) i o) (ptsG_plain ..) (ptsG_kept ..) hx ho hn hW.is hA
    (Q' := fun ys => after5 (Task.keygen (G := G) ρ).row (ptsG (Task.keygen (G := G) ρ) i o true) E (sq ys) (below 5632 (after m.count ys)) (fun j => pv j ys)
      fun j => (K ys).getD j []) (fun v => ?_) (fun v => after4_stage_sends _ _ _ _ _) (by rw [hw7]; simp [Task.rounds])
    (fun hd => g.same.1.trans (hfol hd)) (by norm_num) ⟨g.same.2.2.2.1, g.same.2.2.2.2⟩
    (fun y σ hyn h1 h2 => hL.quiet y σ hyn (by omega) (by omega)) ?_ ?_
  · obtain ⟨sg, st, hr⟩ := hst (m.path v)
    replace hr := hr 4
    rw [← map_getD_range6 _ [] (mergeRounds 5) (by simp : ((List.range 6).map fun i => (candNum E i (pv i (m.path v))).segments Moulin.P).length = 6),
      ← map_getD_range6 _ [] (mergeRounds 4) (six_send sg hlen (by norm_num)).1] at hr
    exact step5 _ _ _ _ _ _ _ _ (fun j hj => by rw [getD_map_range _ _ _ hj, segments_eq]) st hr fun j hj => by
      rw [getD_map_range _ _ _ hj]; exact rounds_sends_two (by simp [Num.segments, candNum])
  · intro x' c'' s' e' sums hR hn' ho' hsl his hext hA'
    rw [hw7] at hsl
    have hMv : (m7.land sums).values = m.values ++ sums := by simp [Prog.land, g.same.2.2.2.2]
    simp only [Kc, prep_branch_ok, bind_tc_ok]
    refine Check.meets_step (Prog.shown_spec his cubes (by rw [hpl.1, hpl.2]; omega)
      (by rw [hpl.2, hMv, List.length_append, hsl, hMl]; omega)) fun sv hsv => ?_
    rw [to_vec_fp, bind_tc_ok]
    have hsv' : sv.val.map fpOf = sums.take 5632 := by
      rw [hsv.1, hMv, hpl.1, hpl.2, ← hMl, List.drop_left, Nat.add_sub_cancel_left]
    obtain ⟨y, hy⟩ : ∃ y : ℕ → Fp, y = fun u => (sums.take 5632).getD u 0 := ⟨_, rfl⟩
    have hF : Fps (alloc.vec.Vec.deref (⟨sv⟩ : alloc.vec.Vec field.Fp)).val 5632 y := by
      have h6 : sv.val.length = 5632 := by rw [← List.length_map (f := fpOf), hsv', List.length_take, hsl]; rfl
      have := fps_of_ok sv.val hsv.2
      rw [hsv', h6, ← hy] at this
      have hd : (alloc.vec.Vec.deref (⟨sv⟩ : alloc.vec.Vec field.Fp)).val = sv.val := Slice.from_val ..
      rw [hd]
      exact this
    have hyv (v) : below 5632 (after m.count ((m7.land sums).path v)) = y := by
      funext u
      rw [hy, below]
      split_ifs with hu
      · simp only [after, Prog.path, hMv, List.length_append, hMl, hsl]
        rw [if_pos (by omega), List.getD_append_right _ _ _ _ (by omega), hMl, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hu]
      · exact (List.getD_eq_default _ _ (by rw [List.length_take]; omega)).symm
    replace hA' := ShowsAt.congr (Q' := fun ys => after5 (Task.keygen (G := G) ρ).row (ptsG (Task.keygen (G := G) ρ) i o true) E (sq ys) y (fun j => pv j ys)
      fun j => (K ys).getD j []) hA' fun v => by rw [hyv v]
    refine Check.meets_step (none_zero_spec _ 5632 _ hF) fun b hb => ?_
    refine Check.meets_step (t7_spec b) fun r5 hr5 => ?_
    subst hr5
    by_cases h0 : ∀ u < 5632, y u ≠ 0
    · rw [if_pos (hb.2 h0)]
      simp only [prep_branch_ok, bind_tc_ok]
      have := g.wires.2; have := g.lists.2
      exact hok x' s' c'' _ bounds _ y K e' hR hn' ho' his
        (hW.fine.land (by show m7.values.length + sums.length = m7.count; rw [g.same.2.2.2.2, hMl, hsl, h7c])) (fun _ => rfl)
        ((hfx.grows g).land sums) ((hsx.grows g).land sums) hF h0 (fun ys => ((hst ys).1.land sums).1) ((hst 0).1.land sums).2 hlen
        (by show m7.taken false = _; rw [h7tf, htf]) (by show m7.taken true = _; rw [h7tt, htt])
        (by show m7.count = _; rw [h7c, hco]) (by show m7.products = _; rw [h7p, hpr]) (by show m7.kept.length ≤ _; rw [h7k]; exact hkl)
        (by show m7.dealt = _; rw [g.same.2.2.1, hde]) (by show m7.wires ≤ _; omega) (by show m7.lists.length ≤ _; omega)
        (fun hd => g.same.1.trans (hfol hd)) hA'
    · rw [if_neg (fun q => h0 (hb.1 q))]
      simp only [prep_branch_err, bind_tc_ok, prep_residual_err]
      have : e' = .fail := ShowsAt.fail hA' (after5_fail _ _ _ _ _ _ _ h0)
      subst this
      exact Check.meets_fail (by intro h; cases h) _ _
  · intro err L'
    simp [Kc]

theorem six_meets (I : prep.Running Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown) (nOf : S → ℕ)
    {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G}
    (hL : ShowLaws p Rel nOf t i Flight Out Shown) {o : PartyState G} {E : ℕ → Fp}
    {x : Self} {s : S} (hx : Rel x s) (hn : nOf s = 6) (ho : p.own s = o)
    {c : program.Program} {m : Prog} (hc : Prog.Is c m) (hf : m.Fine (ptsG t i o)) (hw : ∀ w, m.wait w = false)
    {fourth : key.Fourth} {sq : Ys → ℕ → Fp} {pv : ℕ → Ys → ℕ → Fp} (hfx : FourthAt m fourth E pv)
    (hsx : SourcesAt m fourth (after 33 (ptsG t i o true)) E sq) {cubes : alloc.vec.Vec field.Fp} {y : ℕ → Fp}
    (hF : Fps (alloc.vec.Vec.deref cubes).val 5632 y) (h0 : ∀ u < 5632, y u ≠ 0)
    {bounds : circuit.Comparisons} {K : Ys → List (List (Fp × Fp))} (hK : ∀ ys, m.SegsAt ys (segsOf bounds) (K ys))
    (hfree : m.SegsFree (segsOf bounds)) (hlen : (segsOf bounds).map (·.length) = List.replicate 6 11)
    (htf : m.taken false = 36874) (htt : m.taken true = 5665) (hco : m.count = 42506) (hpr : m.products = 42506)
    (hkl : m.kept.length ≤ 30984) (hde : m.dealt = sizesDealt dealt.Sizes.KEY) (hwi : m.wires ≤ 148283) (hli : m.lists.length ≤ 101000)
    (hfol : i ∈ t.dealers → m.follows = false) {cls : Params} (hcls : ClassReads cls (G.params t.committee))
    {Rf : core.result.Result key.Outputs End → Self × program.Program → Last (MoulinMajority.Outputs Affine × List OpenedRelation × ℕ) × S → Prop}
    (hok : ∀ x' s' c' (m' : Prog) (bounds' : circuit.Comparisons) (tied half : program.Masked) (tv hv : Ys → ℕ → Fp)
      (K' : Ys → List (List (Fp × Fp))) (e' : PreCommit G (MoulinMajority.Outputs Affine × List OpenedRelation × ℕ)),
      Rel x' s' → nOf s' = 7 → p.own s' = o → Prog.Is c' m' → m'.Fine (ptsG t i o) → (∀ w, m'.wait w = false) →
      FourthAt m' fourth E pv → m'.Has (wv half.values) 128 hv → (wv half.values).listed = 0 →
      (∀ ys k, k < 4352 → tv ys k = ptsG t i o true (5665 + k) + ys (42506 + k)) →
      (∀ ys k, k < 128 → hv ys k = ptsG t i o true (10017 + k) + ys (46858 + k)) →
      IsMasked c' tied (wv tied.values, (5665, 10017), (42506, 46858)) →
      IsMasked c' half (wv half.values, (10017, 10145), (46858, 46986)) →
      (∀ ys, m'.SegsAt ys (segsOf bounds') (K' ys)) → m'.SegsFree (segsOf bounds') →
      (segsOf bounds').map (·.length) = List.replicate 6 6 →
      m'.taken false = 36934 → m'.taken true = 10145 → m'.count = 47046 → m'.products = 43974 →
      m'.dealt = sizesDealt dealt.Sizes.KEY → m'.wires ≤ 248283 → m'.lists.length ≤ 201000 → (i ∈ t.dealers → m'.follows = false) →
      ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p (keptTw t i o).p
        (fun ys => after6 t.row (ptsG t i o true) E (tv ys) (hv ys) (fun j => pv j ys) fun j => (K' ys).getD j []) e' m' 7 →
      Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (afterSix I x' c' bounds' fourth tied half cls) ((earlyP p e').run s') (line x') Rf)
    {e6 : PreCommit G (MoulinMajority.Outputs Affine × List OpenedRelation × ℕ)}
    (hA : ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p (keptTw t i o).p
      (fun ys => after5 t.row (ptsG t i o true) E (sq ys) y (fun j => pv j ys) fun j => (K ys).getD j []) e6 m 6) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (afterCubes I x c bounds fourth cubes cls) ((earlyP p e6).run s) (line x) Rf := by
  subst htask
  obtain ⟨-, rs, rr⟩ := six_sizes hlen
  unfold afterCubes
  refine Check.meets_step (round6_spec hc hf hw hsx _ hF h0 cls _ (scalesOf_reads hcls) (scales_small hcls) bounds hK hfree
    (by rw [rs]; rfl) (by rw [rr]; decide) (by simp only [PreTake, htf, hde, key_dealt]; norm_num)
    (by simp only [PreTake, htt, hde, key_dealt]; norm_num) (by omega) (by simp only [Fits]; omega)
    (by rw [hco, hpr]; norm_num)) fun z hz => ?_
  obtain ⟨⟨tied, half⟩, c7, b1⟩ := z
  obtain ⟨m7, m5, m6, tv, hv, K', hW, h7tf, h7tt, h7c, h7p, htv, hhv, hh, hhl, hmt, hmh, hln, hst⟩ := hz
  dsimp only at hW hh hhl hmt hmh hln hst
  have hlen' := six_halved hlen hln
  refine Check.meets_step afresh_spec fun _ _ => ?_
  let Kc : core.result.Result Unit End → Self × program.Program →
      Result (core.result.Result key.Outputs End × Self × program.Program) := fun r L => do
    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf5 with
    | core.ops.control_flow.ControlFlow.Continue _ => afterSix I L.1 L.2 b1 fourth tied half cls
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
      ok (r3, L.1, L.2)
  show Meets _ _ _ (prep.reveal I x c7 >>= fun z => Kc z.1 z.2) _ _ _
  have g := hW.grows
  have hMl : m.values.length = m.count := hA.2.1
  have hw7 : m7.waiting = 4540 := by simp only [Prog.waiting, h7c, g.same.2.2.2.2, hMl]; omega
  refine show_step hI hL.toShowParty (pts := ptsG (Task.keygen (G := G) ρ) i o) (ptsG_plain ..) (ptsG_kept ..) hx ho hn hW.is hA
    (Q' := fun ys => after6 (Task.keygen (G := G) ρ).row (ptsG (Task.keygen (G := G) ρ) i o true) E (tv ys) (hv ys) (fun j => pv j ys) fun j => (K' ys).getD j [])
    (fun v => ?_) (fun v => ?_) (by rw [hw7]; simp [Task.rounds])
    (fun hd => g.same.1.trans (hfol hd)) (by norm_num) ⟨g.same.2.2.2.1, g.same.2.2.2.2⟩
    (fun y σ hyn h1 h2 => hL.quiet y σ hyn (by omega) (by omega)) ?_ ?_
  · obtain ⟨sg, st, sm, hr⟩ := hst (m.path v)
    obtain ⟨l6, fl⟩ := six_send (hK (m.path v)) hlen (by norm_num)
    replace hr := hr 3
    rw [← map_getD_range6 _ [] (mergeRounds 4) l6, ← map_getD_range6 _ [] (mergeRounds 3) (six_send sg hlen' (by norm_num)).1] at hr
    exact step6 _ _ _ _ _ _ _ _ _ _ h0 st sm hr (fl 3)
  · show (after5 _ _ _ _ _ _ _).Flies
    rw [after5_eq _ _ _ _ _ _ _ h0]
    exact (keyAnd_sends (Program.live_par (steps_one.1 (hst (m.path v)).2.1).1 (steps_one.1 (hst (m.path v)).2.2.1).1)
      ((six_send (hK (m.path v)) hlen (by norm_num)).2 3)).2
  · intro x' c'' s' e' sums hR hn' ho' hsl his hext hA'
    rw [hw7] at hsl
    simp only [Kc, prep_branch_ok, bind_tc_ok]
    have := g.wires.2; have := g.lists.2
    rw [htt, hco] at htv hhv hmt hmh
    exact hok x' s' c'' _ b1 tied half tv hv K' e' hR hn' ho' his
      (hW.fine.land (by show m7.values.length + sums.length = m7.count; rw [g.same.2.2.2.2, hMl, hsl, h7c])) (fun _ => rfl)
      ((hfx.grows g).land sums) (hh.land sums) hhl htv hhv ⟨hmt.1.ext hext, hmt.2⟩ ⟨hmh.1.ext hext, hmh.2⟩
      (fun ys => ((hst ys).1.land sums).1) ((hst 0).1.land sums).2 hlen'
      (by show m7.taken false = _; rw [h7tf, htf]) (by show m7.taken true = _; rw [h7tt, htt])
      (by show m7.count = _; rw [h7c, hco]) (by show m7.products = _; rw [h7p, hpr])
      (by show m7.dealt = _; rw [g.same.2.2.1, hde]) (by show m7.wires ≤ _; omega) (by show m7.lists.length ≤ _; omega)
      (fun hd => g.same.1.trans (hfol hd)) hA'
  · intro err L'
    simp [Kc]

theorem seven_meets (I : prep.Running Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown) (nOf : S → ℕ)
    {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G}
    (hL : ShowLaws p Rel nOf t i Flight Out Shown) {o : PartyState G} {E : ℕ → Fp}
    {x : Self} {s : S} (hx : Rel x s) (hn : nOf s = 7) (ho : p.own s = o)
    {c : program.Program} {m : Prog} (hc : Prog.Is c m) (hf : m.Fine (ptsG t i o)) (hw : ∀ w, m.wait w = false)
    {fourth : key.Fourth} {tied half : program.Masked} {tv hv : Ys → ℕ → Fp} {pv : ℕ → Ys → ℕ → Fp} (hfx : FourthAt m fourth E pv)
    (hh : m.Has (wv half.values) 128 hv) (hhl : (wv half.values).listed = 0)
    {bounds : circuit.Comparisons} {K7 : Ys → List (List (Fp × Fp))} (hK : ∀ ys, m.SegsAt ys (segsOf bounds) (K7 ys))
    (hfree : m.SegsFree (segsOf bounds)) (hlen7 : (segsOf bounds).map (·.length) = List.replicate 6 6)
    (htf : m.taken false = 36934) (htt : m.taken true = 10145) (hco : m.count = 47046) (hpr : m.products = 43974)
    (hde : m.dealt = sizesDealt dealt.Sizes.KEY) (hwi : m.wires ≤ 248283) (hli : m.lists.length ≤ 201000)
    (hfol : i ∈ t.dealers → m.follows = false) {cls : Params} (hcls : ClassReads cls (G.params t.committee))
    {Rf : core.result.Result key.Outputs End → Self × program.Program → Last (MoulinMajority.Outputs Affine × List OpenedRelation × ℕ) × S → Prop}
    (hok : ∀ x' s' c' (m' : Prog) (bounds : circuit.Comparisons) (primed sum : program.Wires) (sv : Ys → Fp)
      (K : Ys → List (List (Fp × Fp))) (e' : PreCommit G (MoulinMajority.Outputs Affine × List OpenedRelation × ℕ)),
      Rel x' s' → nOf s' = 10 → p.own s' = o → Prog.Is c' m' → Ext c c' → m'.Fine (ptsG t i o) → (∀ w, m'.wait w = false) →
      FourthAt m' fourth E pv →
      m'.Has (wv primed) 128 (fun ys i => ((t.row.sc1 : Fp) ^ 2)⁻¹ * gmOf (hv ys) i) → (wv primed).listed = 0 →
      m'.Has (wv sum) 1 (fun ys _ => sv ys) → (wv sum).listed = 0 →
      (∀ ys, m'.SegsAt ys (segsOf bounds) (K ys)) → m'.SegsFree (segsOf bounds) →
      (segsOf bounds).map (·.length) = List.replicate 6 1 →
      m'.taken false = 36983 → m'.taken true = 10145 → m'.count = 47095 → m'.products = 44149 →
      m'.dealt = sizesDealt dealt.Sizes.KEY → m'.Fits 100000 → (i ∈ t.dealers → m'.follows = false) →
      ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p (keptTw t i o).p
        (bStage t.row (ptsG t i o true) E tv hv pv sv 0 K) e' m' 10 →
      Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (afterFive I x' c' bounds fourth tied half primed sum cls)
        ((earlyP p e').run s') (line x') Rf)
    {e5 : PreCommit G (MoulinMajority.Outputs Affine × List OpenedRelation × ℕ)}
    (hA : ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p
      (keptTw t i o).p (fun ys => after6 t.row (ptsG t i o true) E (tv ys) (hv ys) (fun j => pv j ys) fun j => (K7 ys).getD j []) e5 m 7) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (afterSix I x c bounds fourth tied half cls)
      ((earlyP p e5).run s) (line x) Rf := by
  subst htask
  have tp : m.PreTake false 1 := by simp only [PreTake, htf, hde, key_dealt]; norm_num
  have hu : m.first false + m.taken false ∉ m.used := by
    have := hf.unused false (m.taken false) le_rfl (by rw [htf, hde, key_dealt]; norm_num)
    simpa using this
  have fit : m.Fits 1000 := by simp only [Fits]; omega
  unfold afterSix
  refine Check.meets_step (round7_spec hc hf hw hh hhl cls _ (scalesOf_reads hcls) (scales_small hcls) tp hu fit
    (by rw [hco, hpr]; norm_num)) fun z hz => ?_
  obtain ⟨⟨primed, sum⟩, c7⟩ := z
  obtain ⟨m7, sv, hW7, h7tf, h7tt, h7c, h7p, hpr7, hpl7, hsm7, hsl7, hst7⟩ := hz
  have g7 := hW7.grows
  have hK7 := fun ys => (hK ys).grows g7
  have hfree7 : m7.SegsFree (segsOf bounds) := fun l hl => (hfree l hl).grows g7
  obtain ⟨hrl7, hrs7, hrr7⟩ := six_sizes hlen7
  rw [clog_6] at hrl7
  replace hrs7 : roundSize (segsOf bounds) = 30 := hrs7
  replace hrr7 : roundRoom (segsOf bounds) = 138 := hrr7
  let Kc : core.result.Result Unit End → Self × program.Program × circuit.Comparisons →
      Result (core.result.Result key.Outputs End × Self × program.Program) := fun r L => do
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue _ => afterFive I L.1 L.2.1 L.2.2 fourth tied half primed sum cls
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r4 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
      ok (r4, L.1, L.2.1)
  have hafresh : key.afresh = ok () := by
    obtain ⟨u, e, -⟩ := spec_imp_exists afresh_spec
    cases u; exact e
  simp only [hafresh, bind_tc_ok]
  show Meets _ _ _ (levels I x c7 bounds 0#usize true >>= fun z => Kc z.1 z.2) _ _ _
  unfold levels levels_loop
  rw [loop]
  unfold levels_loop.body
  simp only [std_bind_eq, bind_assoc_eq]
  refine Check.meets_step (rounds_spec bounds) fun ri hri => ?_
  have hri5 : ri.val = 3 := by rw [hri, hrl7]
  rw [if_pos (by scalar_tac)]
  simp only [bind_assoc_eq]
  have ht1 : m7.PreTake false (roundSize (segsOf bounds)) := by
    simp only [PreTake, hrs7, h7tf, htf, g7.same.2.2.1, hde, key_dealt]; norm_num
  have hfit1 : m7.Fits (roundRoom (segsOf bounds)) := by
    rw [hrr7]; have := g7.wires.2; have := g7.lists.2; simp only [Fits] at *; omega
  have hsp1 : m7.Spare (roundSize (segsOf bounds)) := by
    rw [hrs7]; simp only [Spare, h7c, hco, h7p, hpr]; norm_num
  refine Check.meets_step (round_spec hW7.is hW7.fine bounds hK7 hfree7 ht1 hfit1 hsp1) ?_
  rintro ⟨cmp1, c8⟩ ⟨m8, hW8, hT8, hlen8, K8, hK8⟩
  have hfr : (if true = true then (do key.afresh; ok true) else ok false) = ok true := by simp [hafresh]
  simp only [hfr, bind_tc_ok, uncurry_apply_pair, bind_assoc_eq]
  have hfr' : (if True then (do key.afresh; ok true) else ok false : Result Bool) = ok true := by simp [hafresh]
  simp only [hfr', bind_tc_ok]
  have g8 := hW8.grows
  have hlen1 : (segsOf cmp1).map (·.length) = List.replicate 6 3 := six_halved hlen7 hlen8
  have hs1 : ∀ ys, Steps (ptsG (Task.keygen (G := G) ρ) i o) ys m m8
      [after6 (Task.keygen (G := G) ρ).row (ptsG (Task.keygen (G := G) ρ) i o true) E (tv ys) (hv ys) (fun j => pv j ys) fun j => (K7 ys).getD j []]
      [bStage (Task.keygen (G := G) ρ).row (ptsG (Task.keygen (G := G) ρ) i o true) E tv hv pv sv 2 K8 ys] := by
    intro ys
    unfold bStage
    obtain ⟨l6, fl⟩ := six_send (hK ys) hlen7 (by norm_num)
    have hr := (hK8 ys).2 2
    rw [← map_getD_range6 _ [] (mergeRounds 3) l6, ← map_getD_range6 _ [] (mergeRounds 2) (six_send (hK8 ys).1 hlen1 (by norm_num)).1] at hr
    exact step7 _ _ _ _ _ _ _ _ _ (hst7 ys) hr (fl 2)
  refine show_step_gen hI hL.toShowParty (pts := ptsG (Task.keygen (G := G) ρ) i o) (ptsG_plain ..) (ptsG_kept ..)
    hx ho hn hW8.is (Q' := bStage (Task.keygen (G := G) ρ).row (ptsG (Task.keygen (G := G) ρ) i o true) E tv hv pv sv 2 K8) hA hs1
    (fun ys => (keyAnd_sends (Program.live_par (by exact trivial) (steps_one.1 (hst7 ys)).1)
      ((six_send (hK ys) hlen7 (by norm_num)).2 2)).2)
    (by
      have hw8 : m8.waiting = 31 := by
        simp only [Prog.waiting]
        have e1 : m8.count = m7.count + 30 := by have := hT8.2.2.1; rw [hrs7] at this; exact this
        rw [e1, h7c, g8.same.2.2.2.2, g7.same.2.2.2.2, hA.2.1, hco]
      rw [hw8]; simp [Task.rounds])
    (fun hd => by rw [g8.same.1, g7.same.1]; exact hfol hd) (by norm_num)
    ⟨g8.same.2.2.2.1.trans g7.same.2.2.2.1, g8.same.2.2.2.2.trans g7.same.2.2.2.2⟩
    (fun y σ hyn h1 h2 => hL.quiet y σ hyn (by omega) (by omega)) (line' := fun z : Self × program.Program => line z.1) ?_ ?_
  · intro x' c'' s' e' sums hx' hn' ho' hsl hc'' hext hA'
    simp only [uncurry_apply_pair, prep_branch_ok, bind_tc_ok]
    change Meets _ _ _ (levels I x' c'' cmp1 0#usize true >>= fun z => Kc z.1 z.2) _ _ _
    have hsh := hW8.fine.shown
    have hpre8 : m8.PreLand sums := by simp [Prog.PreLand, hsl, Prog.waiting]; omega
    have hseg8 := fun ys => (hK8 ys).1.land sums
    have hrl1 : roundsLeft (segsOf cmp1) = 2 := (six_sizes hlen1).1.trans clog_3
    have hN1 : (segsOf cmp1).length = 6 := by
      rw [← List.length_map (f := fun l : List (ℕ × ℕ) => l.length), hlen1]; simp
    have hEq1 : ∀ l ∈ segsOf cmp1, ∀ l' ∈ segsOf cmp1, l.length = l'.length := by
      intro l hl l' hl'
      have a : l.length ∈ (segsOf cmp1).map (·.length) := List.mem_map_of_mem hl
      have b : l'.length ∈ (segsOf cmp1).map (·.length) := List.mem_map_of_mem hl'
      rw [hlen1] at a b; rw [List.eq_of_mem_replicate a, List.eq_of_mem_replicate b]
    have hsize : roundsSize (roundsLeft (segsOf cmp1) - (0#usize).val) ((segsOf cmp1).map (·.length)) = 18 := by
      rw [hrl1, hlen1]; simp [roundsSize, halved, joinCount]
    have hroom : roundsRoom (roundsLeft (segsOf cmp1) - (0#usize).val) ((segsOf cmp1).map (·.length)) = 84 := by
      rw [hrl1, hlen1]; simp [roundsRoom, halved, joinCount]
    obtain ⟨t8f, t8t, t8c, t8p⟩ := hT8
    rw [hrs7] at t8f t8c t8p
    refine rounds_meets hI hL.toShowParty (pts := ptsG (Task.keygen (G := G) ρ) i o) (ptsG_plain ..) (ptsG_kept ..)
      (bStage (Task.keygen (G := G) ρ).row (ptsG (Task.keygen (G := G) ρ) i o true) E tv hv pv sv) 0#usize true 6 ?_ ?_ hx' ho' hn' hc'' (hW8.fine.land hpre8) (fun _ _ => rfl) (fun ys => (hseg8 ys).1) (hseg8 0).2 hN1
      hEq1 ?_ (fun hd => by show m8.follows = false; rw [g8.same.1, g7.same.1]; exact hfol hd) (by rw [hrl1]; simp)
      (by simp) ?_ ?_ ?_ (by rw [hrl1]; exact hA') ?_ ?_ ?_
    · intro k K K' ys mm mm' _ hKl hK'l _ htwo hst
      unfold bStage
      exact stepRound (k := k) _ _ _ _ _ _ _ _ (by rw [map_getD_range6 _ [] _ hKl, map_getD_range6 _ [] _ hK'l]; exact hst k)
        fun j hj => rounds_sends_two (htwo _ (getD_mem_of [] (by rw [hKl]; exact hj)))
    · intro k K ys _ hKl _ htwo
      unfold bStage
      exact afterRounds_sends _ _ _ _ _ _ _ fun j hj => rounds_sends_two (htwo _ (getD_mem_of [] (by rw [hKl]; exact hj)))
    · intro j hj
      rw [hrl1] at hj
      rw [hlen1]
      simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero] at hj
      interval_cases j <;> simp [Task.rounds, halved, joinCount]
    · rw [hsize]
      show m8.taken false + 18 ≤ m8.dealt false
      rw [t8f, h7tf, htf, g8.same.2.2.1, g7.same.2.2.1, hde, key_dealt]; norm_num
    · rw [hroom]
      show m8.wires + 84 < 2 ^ 32 - 1 ∧ m8.lists.length + 84 < 2 ^ 32
      have := g8.wires.2; have := g7.wires.2; have := g8.lists.2; have := g7.lists.2
      rw [hrr7] at *; omega
    · rw [hsize]
      show m8.claims.length + 18 < 2 ^ 31 ∧ (m8.claims.map (·.pairs.length)).sum + 18 < 2 ^ 32
      have e1 : m8.claims.length = m8.count := rfl
      have e2 : (m8.claims.map (·.pairs.length)).sum = m8.products := rfl
      rw [e1, e2, t8c, t8p, h7c, h7p, hco, hpr]; norm_num
    · intro y σ hyn h1 h2 h3
      rw [hrl1] at h2
      exact hL.quiet y σ hyn (by omega) (by omega)
    · intro x3 s3 c3 m3 cmp3 K3 e3 hx3 hn3 ho3 hc3 hext3 hf3 hw3 hrl3 hK3 hfree3 htf3 htt3 hcnt3 hpr3 hwl3 hwr3 hls3 hlp3
        hvp3 hsg3 hval3 hkp3 hdl3 hfo3 hA3
      simp only [Kc, prep_branch_ok, bind_tc_ok]
      have hk7 : Keeps m7 m3 := (Keeps.of_grows g8).trans ((Keeps.land m8 sums).trans ⟨hwl3, hlp3, hval3⟩)
      have hk0 : Keeps m m3 := (Keeps.of_grows g7).trans hk7
      rw [hsize] at htf3 hcnt3 hpr3
      rw [hroom] at hwr3 hls3
      have h0 : (0#usize).val = 0 := rfl
      rw [hrl1, h0] at hn3 hA3 hsg3
      norm_num at hn3 hA3
      refine hok x3 s3 c3 m3 cmp3 primed sum sv K3 e3 hx3 hn3 ho3 hc3
        (((hW7.ext.trans hW8.ext).trans hext).trans hext3) hf3 hw3 (hfx.keep hk0 hw3) (hpr7.keep hk7) hpl7 (hsm7.keep hk7) hsl7
        hK3 hfree3 (by rw [hsg3, hlen1]; simp [halved, Function.iterate_succ_apply', List.map_replicate]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA3
      · rw [htf3]; show m8.taken false + 18 = _; rw [t8f, h7tf, htf]
      · rw [htt3]; show m8.taken true = _; rw [t8t, h7tt, htt]
      · rw [hcnt3]; show m8.claims.length + 18 = _
        rw [show m8.claims.length = m8.count from rfl, t8c, h7c, hco]
      · rw [hpr3]; show (m8.claims.map (·.pairs.length)).sum + 18 = _
        rw [show (m8.claims.map (·.pairs.length)).sum = m8.products from rfl, t8p, h7p, hpr]
      · rw [hdl3]; show m8.dealt = _; rw [g8.same.2.2.1, g7.same.2.2.1, hde]
      · have := g8.wires.2; have := g7.wires.2; have := g8.lists.2; have := g7.lists.2
        rw [hrr7] at *
        show m3.wires + 100000 < 2 ^ 32 - 1 ∧ m3.lists.length + 100000 < 2 ^ 32
        have e1 : (m8.land sums).wires = m8.wires := rfl
        have e2 : (m8.land sums).lists = m8.lists := rfl
        rw [e1] at hwr3; rw [e2] at hls3
        omega
      · intro hd
        rw [hfo3]; show m8.follows = false; rw [g8.same.1, g7.same.1]; exact hfol hd
    · intro err z
      exact ⟨(z.1, z.2.1), by simp [Kc, prep_branch_err, prep_residual_err], rfl⟩
  · intro err z
    rcases z with ⟨z1, z2⟩
    refine ⟨(z1, z2), ?_, rfl⟩
    simp [prep_branch_err, prep_residual_err, Kc]

end Refine.MoulinMajorityFull.Key
