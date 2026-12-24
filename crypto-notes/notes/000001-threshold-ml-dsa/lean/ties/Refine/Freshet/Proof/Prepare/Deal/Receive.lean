import Refine.Freshet.Proof.Prepare.Deal.Parts
/-! # deal.rs: the test of a dealing -/
noncomputable section
namespace Refine.Freshet.Prepare.Deals
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open ControlFlow
open Refine.RangeKeys (vidx srange sto sfrom vto vfrom vpush vext aext dext vfill zmut zref znew uadd umul copy32 extend32 q_val
  small_cast8 small_cast32 fq_length fq_append fq_take fq_drop fq_cut bytes_cut cut_length rowsOf_row range_map_get list_ext!
  push_loop lagrange_spec blend_spec lagrange_len blend_length pack_length put_values_spec)

variable [X : Ext]
omit X in
theorem claimed_spec (v base : Slice U32) (l : Usize) {n : ℕ} (hv : Red v.val) (hb : Red base.val) (hl : l.val < 256)
    (h1 : 1 ≤ base.val.length) (h64 : base.val.length ≤ 64) (h : v.val.length = n * base.val.length) : deal.claimed v base l ⦃ r =>
      Red r.val ∧ r.val.length = n ∧ fq r.val = claimed (fq v.val) (fq base.val) n l.val ⦄ := by
  have hm := v.property
  have big := usize_big
  unfold deal.claimed deal.claimed_loop
  simp only [lift, bind_tc_ok]
  step as ⟨each, e⟩
  replace e : each.val = n := by rw [e, Slice.len_val, Slice.len_val, Slice.length, Slice.length, h, Nat.mul_div_cancel _ h1]
  apply spec_bind (push_loop _ (fun j (y : alloc.vec.Vec U32) => y.val = cut v.val (n * j) n) base.len _ rfl ?_ ?_)
  · rintro rows ⟨l1, l2⟩
    replace l1 : rows.val.length = base.val.length := l1
    have er : rowsOf rows.val = (List.range base.val.length).map fun j => cut (fq v.val) (n * j) n :=
      list_ext! (by simp [rowsOf, l1]) fun j hj => by
        rw [rowsOf_length, l1] at hj
        rw [rowsOf_row, l2 j hj, range_map_get _ hj, fq_cut]
    rw [← bind_pure (range_keys.share.lagrange _ _ >>= _), bind_assoc_eq]
    refine blend_at rows.deref base l each (m := n) (fun y hy => ?_) hb hl h64 ⟨by rw [deref_val, rowsOf_length, l1], fun r hr => ?_⟩ e
      fun r r1 r2 r3 => (spec_ok _).2 ⟨r1, r2, by rw [r3, deref_val, er, claimed, fq_length]⟩
    · rw [deref_val] at hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rw [← getElem!_pos rows.val j hj, l2 j (hj.trans_eq l1)]
      exact hv.cut _ _
    · rw [deref_val, er] at hr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
      have : n * (j + 1) ≤ n * base.val.length := Nat.mul_le_mul_left _ (List.mem_range.1 hj)
      rw [cut_length, fq_length, h]
      rw [Nat.mul_succ] at this
      omega
  · intro j it it' x hj hn hx
    replace hj : j.val < base.val.length := hj
    have k1 : n * (j.val + 1) ≤ n * base.val.length := Nat.mul_le_mul_left _ hj
    have k2 : n * (j.val + 1) = n * j.val + n := Nat.mul_succ _ _
    unfold deal.claimed_loop.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (umul _ _ (by rw [e]; omega)); intro p ep
    apply spec_bind (uadd _ _ (by scalar_tac)); intro j1 ej
    replace ej : j1.val = j.val + 1 := ej
    apply spec_bind (umul _ _ (by rw [e, ej]; omega)); intro p' ep'
    rw [e] at ep
    rw [e, ej] at ep'
    apply spec_bind (srange v p p' n (by omega) (by omega)); rintro s ⟨s1, -⟩
    apply spec_bind (copy32 s); intro y ey
    apply spec_bind (vpush _ _ (by omega)); rintro x' ⟨ex, -⟩
    exact (spec_ok _).2 ⟨y, x', by rw [ey, s1, ep], ex, rfl⟩
  · intro it it' x hn
    unfold deal.claimed_loop.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

/-- The tests of both degrees and of the root on the points v. -/
theorem tested (U : At X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (sid : A64) (i l : Usize) (header : Slice U8)
    (secret : A32) (v e : alloc.vec.Vec U32) (hi : i.val ∈ g.s.parties) (hl : l.val ∈ g.s.parties) (hh : header.val.length = g.headerLen)
    (hv : Red v.val) (lv : v.val.length = (shapeOf x).low g + (shapeOf x).high g) (he : Red e.val) (le : e.val.length = 26) :
    (do let a ← shape.Shape.low x grp
        let i9 ← shape.Group.scores_at grp
        let s7 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) header { «end» := i9 }
        let (low, high) ← deal.test_weights grp x sid (UScalar.cast .U8 i) s7
        let s8 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) v { «end» := a }
        let found ← values.masked_scores s8 shape.CHUNK shape.LOW_TESTS low.deref (alloc.vec.Vec.new U32)
        let s10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) v { start := a }
        let i10 ← shape.Group.width grp
        let found1 ← values.masked_scores s10 i10 shape.HIGH_TESTS high.deref found
        let a3 ← label.link sid (UScalar.cast .U8 i) (UScalar.cast .U8 l) secret
        let a5 ← label.sieve sid (UScalar.cast .U8 i) (UScalar.cast .U8 l) secret
        let s12 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) v { start := a }
        let v7 ← deal.leaves grp x a5 s12
        let rt ← label.root v7.deref
        let i15 ← shape.Group.roots_at grp
        let i16 ← l - 1#usize
        let i17 ← shape.LEAF_LEN * i16
        let place ← i15 + i17
        let b1 ← values.same found1.deref e.deref
        if b1 then do
          let i18 ← place + shape.LEAF_LEN
          let s17 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) header ⟨place, i18⟩
          let b2 ← range_keys.wire.equal rt.to_slice s17
          if b2 then do
            let s18 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) v { «end» := a }
            let v9 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s18
            let s19 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) v { start := a }
            let v11 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s19
            ok (core.result.Result.Ok (({ low := v9, high := v11 } : deal.Points), a3, a5))
          else ok (core.result.Result.Err Abort.Dealers)
        else ok (core.result.Result.Err Abort.Dealers)) ⦃ r =>
      let low := (fq v.val).take ((shapeOf x).low g); let high := (fq v.val).drop ((shapeOf x).low g)
      let w := testWeights O g (shapeOf x) (bytes sid.val) i.val ((bytes header.val).take g.scoresAt)
      let k := sieve O (bytes sid.val) i.val l.val (bytes secret.val)
      Gives id (fun y => (⟨fq y.1.low.val, fq y.1.high.val, bytes y.2.1.val, bytes y.2.2.val⟩ : Received))
        (fun y => Red y.1.low.val ∧ Red y.1.high.val ∧ y.1.low.val.length = (shapeOf x).low g ∧ y.1.high.val.length = (shapeOf x).high g) r
        (if maskedScores low 128 16 w.1 ++ maskedScores high g.s.width 10 w.2 = fq e.val ∧
            root O (leaves O g (shapeOf x) k high) = cut (bytes header.val) (g.rootsAt + 48 * (l.val - 1)) 48
          then .ok ⟨low, high, link O (bytes sid.val) i.val l.val (bytes secret.val), k⟩ else .error .Dealers) ⦄ := by
  have hG := U.group
  have hw := U.wide
  have hX := U.runs
  have hW : 2 ^ 62 ≤ Usize.max := hw
  have h128 := hG.setting.ok.2
  have i1 := mem_parties.1 hi
  have l1 := mem_parties.1 hl
  have ci := small_cast8 i (by omega)
  have cl := small_cast8 l (by omega)
  obtain ⟨-, c1, c2, c3, -, c4, -⟩ := deal_sizes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, s1, s2, -⟩ := hx.sizes hG.setting.ok
  obtain ⟨-, s0, -, s3, s4⟩ := g.sizes hG.setting.ok
  have k1 : 16 ≤ (shapeOf x).low g := Nat.le_add_left _ _
  have k2 : 10 ≤ (shapeOf x).high g := Nat.le_add_left _ _
  have k3 : g.scoresAt = g.rootsAt + 48 * g.s.n := rfl
  have k4 : g.scoresAt ≤ g.headerLen := Nat.le_add_right _ _
  apply spec_bind (low_spec hw hG hx); intro a ea
  apply spec_bind (scores_at_spec hG); intro n en
  apply spec_bind (sto _ _ (by omega)); rintro front ⟨f1, f2⟩
  apply spec_bind (test_weights_spec U hx sid _ front (by rw [Short]; omega))
  rintro ⟨low, high⟩ ⟨w1, w2, w3, w4, w5, w6⟩
  simp only [uncurry_apply_pair]
  rw [ci, f1, bytes_take, en] at w3 w4
  have hlow := vto v a (by omega)
  have hhigh := vfrom v a (by omega)
  rw [ea] at hlow hhigh
  apply spec_bind hlow; rintro p ⟨p1, p2⟩
  apply spec_bind (masked_scores_spec hw p _ _ low.deref (alloc.vec.Vec.new U32) (p1 ▸ hv.take _) (by rwa [deref_val]) Refine.RangeKeys.Red.nil (by omega)
    (by omega) (by omega) (by omega) (by simp) (by rw [deref_val, p2, c1, c2, w5]))
  rintro y ⟨y1, y2, y3⟩
  apply spec_bind hhigh; rintro p' ⟨p3, p4⟩
  replace p4 : p'.val.length = (shapeOf x).high g := by omega
  replace y2 : y.val.length = 16 := by simpa [c2] using y2
  apply spec_bind (width_spec hG); intro wd ew
  apply spec_bind (masked_scores_spec hw p' _ _ high.deref y (p3 ▸ hv.drop _) (by rwa [deref_val]) y1 (by omega)
    (by omega) (by omega) (by omega) (by omega) (by rw [deref_val, p4, ew, c3, w6]))
  rintro z ⟨z1, z2, z3⟩
  rw [y3, deref_val, deref_val, p1, p3, c1, c2, c3, ew, w3, w4, fq_take, fq_drop, Refine.RangeKeys.new_val, Refine.RangeKeys.fq_nil,
    List.nil_append] at z3
  apply spec_bind (label_link_spec hX hw sid _ _ secret); intro a3 e3
  apply spec_bind (label_sieve_spec hX hw sid _ _ secret); intro a5 e5
  rw [ci, cl] at e3 e5
  apply spec_bind hhigh; rintro p'' ⟨p5, p6⟩
  apply spec_bind (leaves_spec U hx a5 p'' (p5 ▸ hv.drop _) (by omega)); rintro lv ⟨t1, -⟩
  apply spec_bind (label_root_spec hX hw lv.deref); intro rt er
  rw [deref_val, t1, e5, p5, fq_drop] at er
  apply spec_bind (roots_at_spec hG); intro m em
  step as ⟨j, ej, _⟩
  apply spec_bind (umul _ _ (by rw [c4]; omega)); intro j1 ej1
  rw [c4] at ej1
  apply spec_bind (uadd _ _ (by omega)); intro pl epl
  apply spec_bind (same_spec z.deref e.deref (by rwa [deref_val]) (by rwa [deref_val]) (by rw [deref_val, deref_val]; omega))
  intro b1 h1
  rw [deref_val, deref_val, List.take_of_length_le (by rw [fq_length]; omega), z3] at h1
  split
  · apply spec_bind (uadd _ _ (by omega)); intro j2 ej2
    apply spec_bind (srange header pl j2 48 (by omega) (by omega)); rintro s ⟨u1, -⟩
    apply spec_bind (Refine.RangeKeys.equal_spec hX.range _ s); intro b2 h2
    rw [to_slice_val, er, u1, bytes_cut, epl, em, ej1, ej] at h2
    split
    · apply spec_bind hlow; rintro t ⟨t2, t3⟩
      apply spec_bind (copy32 t); intro v9 e9
      apply spec_bind hhigh; rintro t' ⟨t4, t5⟩
      apply spec_bind (copy32 t'); intro v11 e11
      refine (spec_ok _).2 ⟨?_, by rw [e9, t2]; exact hv.take _, by rw [e11, t4]; exact hv.drop _, by rw [e9, t3],
        by rw [e11]; omega⟩
      dsimp only
      rw [if_pos ⟨h1.1 ‹_›, h2.1 ‹_›⟩, e9, e11, t2, t4, fq_take, fq_drop, e3, e5]
    · exact (spec_ok _).2 (if_neg fun k => ‹¬ b2 = true› (h2.2 k.2))
  · exact (spec_ok _).2 (if_neg fun k => ‹¬ b1 = true› (h1.2 k.1))

omit X in
theorem receive_eq {sid header pc seed : Bytes} {i l : ℕ} {v : Vals} (h : readVals (header.drop g.scoresAt) g.scores = .ok v) :
    receive O g sh sid i l header pc seed =
      let secret := O.decaps seed (pc.take 1568); let y := stream O sid i l secret (sh.low g + sh.high g)
      (if g.Streams i l then .ok y else (readVals (pc.drop 1568) (sh.low g + sh.high g)).map (addVals y)).bind fun all =>
        let low := all.take (sh.low g); let high := all.drop (sh.low g)
        let w := testWeights O g sh sid i (header.take g.scoresAt)
        if maskedScores low 128 16 w.1 ++ maskedScores high g.s.width 10 w.2 = claimed (v.take (16 * (g.s.f + 1))) (g.lowBase i) 16 l ++
            claimed (v.drop (16 * (g.s.f + 1))) (g.highBase i) 10 l ∧
          root O (leaves O g sh (sieve O sid i l secret) high) = cut header (g.rootsAt + 48 * (l - 1)) 48
        then .ok ⟨low, high, link O sid i l secret, sieve O sid i l secret⟩ else .error .Dealers := by
  rw [receive, h]
  by_cases c : g.Streams i l <;> simp only [c, if_true, if_false, Bind.bind, Except.bind] <;> rfl

@[step] theorem _root_.Refine.Freshet.Prepare.receive_spec
    (U : At X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (sid : A64) (i l : Usize) (header pc : Slice U8)
    (seed : A64) (hi : i.val ∈ g.s.parties) (hl : l.val ∈ g.s.parties) (hh : header.val.length = g.headerLen) (hp : 1568 ≤ pc.val.length) :
    deal.receive grp x sid i l header pc seed ⦃ r =>
      Gives id (fun y => (⟨fq y.1.low.val, fq y.1.high.val, bytes y.2.1.val, bytes y.2.2.val⟩ : Received))
        (fun y => Red y.1.low.val ∧ Red y.1.high.val ∧ y.1.low.val.length = (shapeOf x).low g ∧ y.1.high.val.length = (shapeOf x).high g) r
        (receive O g (shapeOf x) (bytes sid.val) i.val l.val (bytes header.val) (bytes pc.val) (bytes seed.val)) ⦄ := by
  have hG := U.group
  have hw := U.wide
  have hX := U.runs
  have hW : 2 ^ 62 ≤ Usize.max := hw
  have h128 := hG.setting.ok.2
  have hs := hG.setting.ok.sizes
  have hf := hG.setting.f
  have i1 := mem_parties.1 hi
  have l1 := mem_parties.1 hl
  obtain ⟨-, -, c2, -, c4, -⟩ := deal_sizes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, s1, s2, -⟩ := hx.sizes hG.setting.ok
  obtain ⟨s0, -⟩ := g.sizes hG.setting.ok
  have k3 : g.scores = 16 * (g.s.f + 1) + 10 * (g.s.degree + 1) := rfl
  have k4 : g.scoresAt ≤ g.headerLen := Nat.le_add_right _ _
  unfold deal.receive
  apply spec_bind (scores_at_spec hG); intro n en
  apply spec_bind (sfrom _ _ (by omega)); rintro s ⟨t1, -⟩
  apply spec_bind (scores_spec hG); intro m em
  apply spec_bind (read_vals_spec s m (by omega)); intro r hr
  rw [t1, bytes_drop, en, em] at hr
  cases r with
  | Err k =>
    rw [receive, show readVals _ _ = Except.error k from hr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 rfl
  | Ok v =>
    obtain ⟨r1, r2, r3⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, znew, zref, zmut,
      uncurry_apply_pair]
    apply spec_bind (uadd _ _ (by scalar_tac)); intro f1 e1
    apply spec_bind (umul _ _ (by scalar_tac)); intro c ec
    replace ec : c.val = 16 * (g.s.f + 1) := by rw [ec, c2, e1, hf]; rfl
    apply spec_bind (vto _ _ (by omega)); rintro p ⟨p1, p2⟩
    apply spec_bind (low_base_spec hG i hi); rintro b ⟨b1, -, b2, b3⟩
    apply spec_bind (claimed_spec p b.deref l (n := 16) (p1 ▸ r2.take _) (by rwa [deref_val]) (by omega) (by rw [deref_val]; omega)
      (by rw [deref_val]; omega) (by rw [deref_val]; omega))
    rintro y ⟨y1, y2, y3⟩
    apply spec_bind (vfrom _ _ (by omega)); rintro p' ⟨p3, p4⟩
    apply spec_bind (high_base_spec hG i hi); rintro b' ⟨b4, b5, b6⟩
    apply spec_bind (claimed_spec p' b'.deref l (n := 10) (p3 ▸ r2.drop _) (by rwa [deref_val]) (by omega) (by rw [deref_val]; omega)
      (by rw [deref_val]; omega) (by rw [deref_val]; omega))
    rintro z ⟨z1, z2, z3⟩
    apply spec_bind (extend32 y z.deref (by rw [deref_val]; omega)); intro e ee
    rw [deref_val] at ee
    have e1 : Red e.val := ee ▸ y1.append z1
    have e2 : e.val.length = 26 := by rw [ee, List.length_append, y2, z2]
    have e3 := congrArg fq ee
    rw [fq_append, y3, z3, deref_val, deref_val, b2, b5, p1, p3, fq_take, fq_drop, ec] at e3
    apply spec_bind (sto _ _ (by omega)); rintro ct ⟨u1, -⟩
    apply spec_bind (hX.decaps seed ct); intro k ek
    rw [u1, c4, bytes_take] at ek
    apply spec_bind (low_spec hw hG hx); intro n1 a1
    apply spec_bind (high_spec hw hG hx); intro n2 a2
    apply spec_bind (uadd _ _ (by omega)); intro cnt a3
    rw [a1, a2] at a3
    apply spec_bind (label_stream_spec hX hw sid _ _ k cnt); rintro st ⟨q1, q2, q3⟩
    rw [small_cast8 i (by omega), small_cast8 l (by omega), a3] at q3
    apply spec_bind (streams_spec hG i l hi hl); intro bs hb
    rw [receive_eq r1, ← ek, ← e3]
    dsimp only
    rw [← q3]
    split
    · rw [if_pos (hb.1 ‹_›)]
      exact tested U hx sid i l header k st e hi hl hh q1 (q2.trans a3) e1 e2
    rw [if_neg fun c => ‹¬ _› (hb.2 c)]
    apply spec_bind (sfrom _ _ (by omega)); rintro t ⟨t2, -⟩
    apply spec_bind (read_vals_spec t cnt (by omega)); intro r' hr'
    rw [t2, c4, bytes_drop, a3] at hr'
    cases r' with
    | Err k =>
      rw [show readVals _ _ = Except.error k from hr']
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (spec_ok _).2 rfl
    | Ok item =>
      obtain ⟨o1, o2, o3⟩ := hr'
      simp only [bind_tc_ok]
      apply spec_bind (Refine.RangeKeys.add_values_spec st.slice item.deref q1 (by rwa [deref_val])
        (by rw [deref_val, o3, ← a3]; exact q2.le))
      rintro w ⟨w1, w2, w3⟩
      rw [deref_val] at w3
      rw [o1]
      have w4 : addVals (fq st.val) (fq item.val) = fq w.val := w3.symm
      simp only [Except.map, Except.bind, w4]
      exact tested U hx sid i l header k ⟨w⟩ e hi hl hh w1 (w2.trans (q2.trans a3)) e1 e2

end Refine.Freshet.Prepare.Deals
