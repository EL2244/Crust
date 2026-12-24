import Refine.Serac.Proof.Sign.Base
/-! # A stage -/
noncomputable section
namespace Refine.Serac.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine serac Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Refine.NunatakCores (Pads keyBytes shifted IsPair block deg slotE slotOf slotF byPlace)
open Refine.NunatakCores.Proof.Sign hiding pads Ready others_lt others_spec pads_spec padQ shift_spec terms_spec opened_spec add_planes_spec plane_spec digits_spec wbit zero_loop packed_spec core_val
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

theorem bit_one (x : U32) (j : Usize) (hj : j.val < 32) :
    (do let a ← x >>> j; lift (a &&& 1#u32)) ⦃ b => (b = 1#u32 ↔ x.val.testBit j.val = true) ⦄ := by
  step as ⟨a, ha⟩
  simp only [lift, spec_ok]
  rw [UScalar.eq_equiv, UScalar.val_and, ha, Nat.testBit, Nat.and_comm]; simp
/-- Block number i of a list of blocks. -/
theorem part_at {o : Slice (Usize × Usize × U32)} {ps : List Part} (ho : o.val.map part = ps) (i : Usize) (hi : i.val < ps.length) :
    Slice.index_usize o i ⦃ x => part x = ps[i.val] ⦄ := by
  subst ho
  exact spec_mono (Slice.index_usize_spec o i (by simpa using hi)) fun x e => by rw [e, List.getElem_map]

theorem opens_spec (parts : Slice (Usize × Usize × U32)) (me : Usize) (h : me.val < 32) :
    sign.opens parts me ⦃ r => r.val.map part = (parts.val.map part).filter (·.2.2.testBit me.val) ⦄ := by
  have big := parts.property
  unfold sign.opens sign.opens_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec _) => r.val.length ≤ k ∧ r.val.map part = ((parts.val.map part).take k).filter (·.2.2.testBit me.val))
    _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < (parts.val.map part).length := by simpa using hi
    simp only [sign.opens_loop.body, e, bind_tc_ok]
    refine spec_bind (part_at rfl i hi) ?_
    rintro ⟨a, n, O⟩ ex
    simp only [uncurry_apply_pair, ← bind_assoc (O >>> me)]
    refine spec_bind (bit_one O me h) fun b hb => ?_
    rw [List.take_succ_eq_append_getElem hi, List.filter_append, ← h2, ← ex]
    split
    · rename_i c
      refine spec_bind (part_at rfl i hi) fun t et => spec_bind (alloc.vec.Vec.push_spec r t (by simp at hi; omega)) fun w hw => ?_
      exact (spec_ok _).2 ⟨_, rfl, by rw [hw]; simpa using h1, by rw [hw, List.map_append, List.map_singleton, et, ← ex]; simp [part, hb.1 c]⟩
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [part, mt hb.2 c]⟩
  · rintro it it' r e ⟨-, h2⟩
    simp only [sign.opens_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h2⟩

theorem shift_spec {sh : key.Share} (c : Mldsa.Poly) (x : attempts.Block) (rest : Slice U32) {n : ℕ} (hb : block sh.group.profile.cores = 256 * n)
    (hs : sh.s2.val.length = 6 ∧ AllRed sh.s2.val 6) (hc : Mldsa.Red c) (hx : x.points.val.length = 256 * n ∧ Red x.points.val)
    (hn : x.stage.val * n + n ≤ 6) (hr : rest.val.length = 256 * n) :
    sign.shift sh c x rest ⦃ r => nats r.val = (restOf sh (rq c) x).map ZMod.val ⦄ := by
  have big := @usize_big
  unfold sign.shift sign.transform restOf
  rw [hb, Nat.mul_div_cancel_left _ (by norm_num)]
  step as ⟨m, em⟩
  have em : m.val = n := by rw [em]; simp [hx.1]
  refine spec_bind (Mldsa.ntt_spec c hc) fun ch ⟨rc, ec⟩ => ?_
  generalize hg : shifted x.points.val (rq c) (sh.s2.val.drop (x.stage.val * n)) (-16) 1 = g
  have lg : g.length = 256 * n := by rw [← hg, shifted_length, hx.1]
  unfold sign.shift_loop0
  refine index_loop _ (fun k (o : Slice U32) => o.val.length = 256 * n ∧ ∀ j < 256 * k, IsQ o.val[j]! g[j]!) _ _ _ _ (by simp) ⟨hr, by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    simp only [sign.shift_loop0.body, e, bind_tc_ok]
    have : x.stage.val * m.val = x.stage.val * n := by rw [em]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (vec_at sh.s2 i3 (by omega)) fun u eu => ?_
    rw [← getElem!_pos sh.s2.val i3.val (by omega)] at eu
    refine spec_bind (Mldsa.multiply_out_spec ch u rc (eu ▸ hs.2.2 _ (by omega))) fun pr ⟨rp, ep⟩ => ?_
    unfold sign.shift_loop0_loop0
    refine spec_bind (index_loop _ (fun k (o : Slice U32) => o.val.length = 256 * n ∧ ∀ j < 256 * i.val + k, IsQ o.val[j]! g[j]!)
      (fun o => o.val.length = 256 * n ∧ ∀ j < 256 * (i.val + 1), IsQ o.val[j]! g[j]!) _ _ _ (by simp) ⟨h1, h2⟩ ?_ ?_) fun o' ho' =>
      spec_bind (wipe_array _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => (spec_ok _).2 ⟨_, rfl, ho'⟩
    · rintro j it it' o hj e ⟨h1, h2⟩
      have hj : j.val < 256 := hj
      simp only [sign.shift_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (Usize.mul_spec (by simp; omega)) fun i1 e1 => spec_bind (Usize.add_spec (by simp at e1; omega)) fun i2' e2' => ?_
      have e2' : i2'.val = 256 * i.val + j.val := by simp at e1; omega
      refine spec_bind (vec_at x.points i2' (by omega)) fun y0 ex => spec_bind (Pₘ := fun r => IsQ r (-16)) ?_ fun f hf => ?_
      · unfold mldsa.ring.Q
        refine spec_mono (U32.sub_spec (by decide)) fun f ef => ⟨by rw [ef.1]; decide, by rw [res, ef.1]; decide +kernel⟩
      rw [← getElem!_pos x.points.val i2'.val (by omega)] at ex
      refine spec_bind (Residue.at_spec pr j hj) fun y ey => spec_bind (mulQ_spec f y hf (Residue.isQ_self (ey ▸ rp _ hj))) fun z hz => ?_
      refine spec_bind (addQ_spec y0 z (Residue.isQ_self (ex ▸ Residue.red_get hx.2 _)) hz) fun t ht => ?_
      refine spec_bind (Usize.mul_spec (by simp; omega)) fun i8 e8 => spec_bind (Usize.add_spec (by simp at e8; omega)) fun i9 e9 => ?_
      have e9 : i9.val = 256 * i.val + j.val := by simp at e8; omega
      refine spec_bind (Slice.update_spec o i9 t (by simp; omega)) fun s hb => (spec_ok _).2 ⟨_, rfl, by simp [hb, h1], fun m hm => ?_⟩
      by_cases c' : m = i9.val
      · have e : g[m]! = res y0 + (-16) * res y := by
          have e1 : (rq pr)[j.val]! = res y := ey ▸ rq_at pr hj
          have e4 : (sh.s2.val.drop (x.stage.val * n))[i.val]! = u := by
            rw [eu, e3, e2, this]; simp [List.getElem!_eq_getElem?_getD]
          rw [← hg, shifted_get (by omega), show m / 256 = i.val by omega, show m % 256 = j.val by omega, e4, ← ec, ← ep, e1, one_mul, ex,
            show i2'.val = m by omega]
        rw [e, hb, c']
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (show i9.val < o.val.length by omega)] using ht
      · have := h2 m (by omega)
        rw [hb]
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c')] using this
    · rintro it it' o e h
      simp only [sign.shift_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it it' o e ⟨h1, h2⟩
    simp only [sign.shift_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hold_of (by rw [h1, lg]) fun j hj => h2 j (by omega)⟩

theorem weigh_spec (o : Slice (Usize × Usize × U32)) (me : Usize) (rest : Slice U32) {ps : List Part} {x : List SeedEngine.Fq}
    (ho : o.val.map part = ps) (hme : me.val < 32) (hr : nats rest.val = x.map ZMod.val) (hl : x.length ≤ 1536) (hn : ps.length ≤ 17)
    (hp : ∀ p ∈ ps, p.1 + p.2.1 ≤ x.length) : sign.weigh o me rest ⦃ r => nats r.val =
      ((ps.map fun p => ((x.drop p.1).take p.2.1).map (weight pointQ 0 p.2.2 me.val * ·)).flatten).map ZMod.val ⦄ := by
  have big := @usize_big
  have lr := hold_length hr
  have lo : o.val.length = ps.length := by rw [← ho, List.length_map]
  unfold sign.weigh sign.weigh_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length ≤ 1536 * k ∧ nats r.val =
    (((ps.take k).map fun p => ((x.drop p.1).take p.2.1).map (weight pointQ 0 p.2.2 me.val * ·)).flatten).map ZMod.val)
    _ _ _ _ (by simp) ⟨by simp, by simp [nats]⟩ ?_ ?_
  · rintro b it it' r hb e ⟨h1, h2⟩
    have hb : b.val < ps.length := by simpa [lo] using hb
    have fits := hp _ (List.getElem_mem hb)
    simp only [sign.weigh_loop0.body, e, bind_tc_ok]
    obtain ⟨⟨a, n, O⟩, et, ex⟩ := spec_imp_exists (part_at ho b hb)
    rw [← ex] at fits
    simp only [et, bind_tc_ok, uncurry_apply_pair, part] at fits ⊢
    refine spec_bind (lagrangeQ_spec O me hme) fun w hw => spec_bind (Usize.add_spec (by omega)) fun z ez => ?_
    unfold sign.weigh_loop0_loop0
    refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32) => a.val ≤ k ∧ s.val.length = r.val.length + (k - a.val) ∧ nats s.val = nats r.val ++
      (((x.drop a.val).take (k - a.val)).map (weight pointQ 0 O.val me.val * ·)).map ZMod.val) (fun s => s.val.length = r.val.length + n.val ∧
      nats s.val = nats r.val ++ (((x.drop a.val).take n.val).map (weight pointQ 0 O.val me.val * ·)).map ZMod.val)
      _ _ _ (by omega) ⟨le_rfl, by simp, by simp⟩ ?_ ?_) fun s hs => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    · rintro l it it' s hl e ⟨g0, g1, g2⟩
      simp only [sign.weigh_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (Residue.slice_at_spec rest l (by omega)) fun y ey => spec_bind (mulQ_spec w y hw (ey ▸ hold_get hr (by omega))) fun t ht => ?_
      refine spec_bind (alloc.vec.Vec.push_spec s t (by omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, by omega, by rw [hu]; simp; omega, ?_⟩
      rw [hu, show l.val + 1 - a.val = l.val - a.val + 1 by omega, List.take_succ_eq_append_getElem (by simp; omega), List.map_append, List.map_append,
        ← List.append_assoc, ← g2, List.getElem_drop, ← getElem!_pos x _ (by omega), show a.val + (l.val - a.val) = l.val by omega, List.map_singleton, ← ht.2]
      simp [nats, res, ZMod.val_cast_of_lt ht.1]
    · rintro it it' s e ⟨-, g⟩
      simp only [sign.weigh_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [show z.val - a.val = n.val by omega] at g⟩
    rw [hs.2, h2, List.take_succ_eq_append_getElem hb, ← ex]; simp [part]
  · rintro it it' r e ⟨-, h2⟩
    simp only [sign.weigh_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lo])] at h2⟩

theorem mapM_draws {α β : Type} {f : α → Draws β} {a l i r j} (e : (a :: l).mapM f i = some (r, j)) :
    ∃ b i' r', f a i = some (b, i') ∧ l.mapM f i' = some (r', j) ∧ r = b :: r' := by
  rw [List.mapM_cons] at e
  obtain ⟨⟨b, i'⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨r', j'⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  exact ⟨b, i', r', e1, e2, rfl⟩
/-- The pad with signer l on one block. -/
def padBlock (P : Pads) (s l : ℕ) (x : Part × List SeedEngine.Fq) : Draws (List SeedEngine.Fq) :=
  if x.1.2.2.testBit l then padQ (P.tape "serac/stage" s l) (P.sign l) x.2 else pure x.2

theorem pad_stage_spec {st sh layer n} (h : Ready st sh layer n) (L : view.Limits) (o : Slice (Usize × Usize × U32)) (s l : Usize)
    (values : Slice U32) {ps : List Part} {v w : List (List SeedEngine.Fq)} {j} (ho : o.val.map part = ps) (hs : s.val < 256) (hl : l.val < n)
    (hv : nats values.val = v.flatten.map ZMod.val) (lv : v.map List.length = ps.map (·.2.1))
    (e : (ps.zip v).mapM (padBlock (pads st sh layer) s.val l.val) 0 = some (w, j)) :
    sign.Step.pad_stage st sh layer L o s l values ⦃ r => nats r.val = w.flatten.map ZMod.val ∧ w.map List.length = ps.map (·.2.1) ⦄ := by
  have := h.small
  have lo : o.val.length = ps.length := by rw [← ho, List.length_map]
  have lp : v.length = ps.length := by simpa using congrArg List.length lv
  unfold sign.Step.pad_stage sign.Step.pad_stage_loop
  refine spec_bind (pads_spec h l s _ (by constructor <;> decide +kernel) hl hs) fun t ht => ?_
  refine index_loop _ (fun k (z : key.Share × Slice U32 × mldsa.keccak.Stream × Usize) => z.1 = sh ∧ ∃ (pre post : List (List SeedEngine.Fq)) (i : ℕ),
    pre.map List.length = (ps.take k).map (·.2.1) ∧ z.2.2.2.val = pre.flatten.length ∧ Gives z.2.2.1 ((pads st sh layer).tape "serac/stage" s.val l.val) i ∧
    nats z.2.1.val = (pre.flatten ++ (v.drop k).flatten).map ZMod.val ∧
    ((ps.zip v).drop k).mapM (padBlock (pads st sh layer) s.val l.val) i = some (post, j) ∧ w = pre ++ post) _ _ _ _ (by simp)
    ⟨rfl, [], w, 0, by simp, rfl, ht, by simpa using hv, e, rfl⟩ ?_ ?_
  · rintro k it it' ⟨sh', y, u, a⟩ hk en ⟨es, pre, post, i, g1, g2, g3, g4, g5, g6⟩
    obtain rfl : sh = sh' := es.symm
    have hk : k.val < ps.length := by simpa [lo] using hk
    dsimp only at g2 g3 g4
    rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_zip] at g5
    obtain ⟨b, i', post', eb, g7, rfl⟩ := mapM_draws g5
    clear g5
    rw [List.drop_eq_getElem_cons (show k.val < v.length by omega), List.flatten_cons] at g4
    have lk : v[k.val].length = ps[k.val].2.1 := by
      have := List.getElem_of_eq lv (i := k.val) (by simp; omega)
      rwa [List.getElem_map, List.getElem_map] at this
    have ly := hold_length g4
    have big := y.property
    simp only [List.length_append] at ly
    simp only [sign.Step.pad_stage_loop.body, en, bind_tc_ok, rule.PADS_GO_ON]
    refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
    obtain ⟨⟨f, m, O⟩, et, ex⟩ := spec_imp_exists (part_at ho k hk)
    rw [← ex] at lk eb
    simp only [holds_eq, if_true, et, bind_tc_ok, uncurry_apply_pair, ← bind_assoc (O >>> l)]
    have lk : v[k.val].length = m.val := lk
    refine spec_bind (bit_one O l (by omega)) fun c hc => ?_
    refine spec_bind (Pₘ := fun z : key.Share × Slice U32 × mldsa.keccak.Stream => z.1 = sh ∧ b.length = m.val ∧
      Gives z.2.2 ((pads st sh layer).tape "serac/stage" s.val l.val) i' ∧
      nats z.2.1.val = (pre.flatten ++ (b ++ (v.drop (k.val + 1)).flatten)).map ZMod.val) ?_ ?_
    · split
      · rename_i c1
        rw [padBlock, if_pos (by exact hc.1 c1), ← sign_eq] at eb
        refine spec_bind (Usize.add_spec (by omega)) fun z ez => ?_
        step as ⟨s3, back, p1, p2, p3⟩
        have q1 : nats s3.val = v[k.val].map ZMod.val := by
          rw [p1, List.slice, nats, List.map_take, List.map_drop, ← nats, g4, g2, ← List.map_drop, ← List.map_take, List.drop_left,
            show z.val - pre.flatten.length = v[k.val].length by omega, List.take_left]
        refine spec_bind (pad_spec s3 u _ g3 q1 eb) ?_
        rintro ⟨s4, s5⟩ ⟨q2, q3⟩
        have lb : b.length = v[k.val].length := padQ_length eb
        have l4 := hold_length q2
        refine (spec_ok _).2 ⟨rfl, by omega, q3, ?_⟩
        dsimp only at q2 l4 ⊢
        rw [p3, show (y.setSlice! a.val s4.val).val = y.val.setSlice! a.val s4.val by simp, List.setSlice!, min_eq_left (by omega), List.take_length, nats, List.map_append, List.map_append, List.map_take, List.map_drop,
          ← nats, ← nats, g4, q2, g2, ← List.map_take, ← List.map_drop, List.take_left, l4, lb, ← List.drop_drop, List.drop_left, List.drop_left]
        simp
      · rename_i c1
        rw [padBlock, if_neg (by exact mt hc.2 c1)] at eb
        cases eb
        exact (spec_ok _).2 ⟨rfl, lk, g3, g4⟩
    rintro ⟨_, y', u'⟩ ⟨rfl, lb, q1, q2⟩
    refine spec_bind (Usize.add_spec (by omega)) fun z ez => (spec_ok _).2 ⟨_, rfl, rfl, pre ++ [b], post', i', ?_, by rw [List.flatten_append, List.length_append]; simp only [List.flatten_singleton]; omega, q1, by simpa using q2, g7, by simp [g6]⟩
    rw [List.take_succ_eq_append_getElem hk, ← ex]; simp [g1, lb, part]
  · rintro it it' ⟨_, y, u, a⟩ en ⟨rfl, pre, post, i, g1, -, -, g4, g5, rfl⟩
    rw [List.drop_eq_nil_of_le (by simp [lo])] at g5
    cases g5
    simp only [sign.Step.pad_stage_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by rwa [List.take_of_length_le (by simp [lo]), ← List.append_nil pre] at g1⟩
    rw [List.drop_eq_nil_of_le (show v.length ≤ o.len.val by simp [lo, lp])] at g4
    simpa using g4

theorem stage_spec (W : Words64) {st sh layer L} (h : Signer sh layer L st.signers.val) (v : view.View) (x : attempts.Block) (rest : Slice U32)
    (out : alloc.vec.Vec U8) {b : Bytes} (hv : FitView sh.group.profile st.signers.val v) (hx : FitBlock sh.group.profile x)
    (hr : rest.val.length = block sh.group.profile.cores) (ho : out.val.length < 2 ^ 60)
    (e : stageMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) x.stage.val (restOf sh (rq v.c) x) = some b) :
    sign.Step.stage st sh layer L v x rest out ⦃ r o => nats r.val = (restOf sh (rq v.c) x).map ZMod.val ∧ bytes o.val = bytes out.val ++ b ⦄ := by
  have row := h.share.group.row
  have rd := h.ready
  have := rd.small; have := rd.me; have hst := hx.stage; have := row.stages
  obtain ⟨b1, ⟨n, b2⟩, -, b4, -⟩ := row.cores.block_eq
  have six : stages sh.group.profile * n = 6 := by rw [b2] at b1; nlinarith
  obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 e
  clear e
  change List.foldlM (fun v l => (((own sh st.signers.val).zip v).mapM (padBlock (pads st sh layer) x.stage.val l)).run' 0) _ _ = _ at ey
  unfold sign.Step.stage
  refine spec_bind (shift_spec v.c x rest b2 h.share.s2 hv.c.1 (b2 ▸ hx.points) (by rw [← six, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hst)
    (b2 ▸ hr)) fun r1 h1 => spec_bind (opens_spec _ sh.me (by omega)) fun o eo => spec_bind (others_spec rd L) fun ot eot => ?_
  rw [deref_val, hv.parts, ← own] at eo
  generalize hg : restOf sh (rq v.c) x = g at h1 ey
  have lg : g.length = block sh.group.profile.cores := by rw [← hg, restOf, shifted_length, hx.points.1]
  have fits : ∀ p ∈ own sh st.signers.val, p.1 + p.2.1 ≤ g.length := fun p hp => lg ▸ blocks_within row p (List.mem_of_mem_filter hp)
  have few : (own sh st.signers.val).length ≤ 17 := (List.length_filter_le ..).trans (blocks_length row)
  refine spec_bind (weigh_spec _ sh.me r1 (by rw [deref_val]; exact eo) (by omega) h1 (by omega) few fits) fun w hw => ?_
  have lo : ot.val.length = (pads st sh layer).others.length := by rw [← eot, nats_length]
  unfold sign.Step.stage_loop
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32) => ∃ z : List (List SeedEngine.Fq), nats s.val = z.flatten.map ZMod.val ∧
    z.map List.length = (own sh st.signers.val).map (·.2.1) ∧ ((pads st sh layer).others.drop k).foldlM
      (fun v l => (((own sh st.signers.val).zip v).mapM (padBlock (pads st sh layer) x.stage.val l)).run' 0) z = some y)
    (fun s => nats s.val = y.flatten.map ZMod.val ∧ y.map List.length = (own sh st.signers.val).map (·.2.1)) _ _ _ (by simp)
    ⟨_, hw, ?_, ey⟩ ?_ ?_) fun s ⟨hs, ls⟩ => ?_
  · rw [List.map_map]
    exact List.map_congr_left fun p hp => by have := fits p hp; simp; omega
  · rintro j it it' s hj e ⟨z, g1, g2, ez⟩
    have hj : j.val < (pads st sh layer).others.length := by simpa [lo] using hj
    rw [List.drop_eq_getElem_cons hj, List.foldlM_cons] at ez
    obtain ⟨z', ez', ez⟩ := Option.bind_eq_some_iff.1 ez
    obtain ⟨⟨z'', t⟩, ew, rfl⟩ := Option.map_eq_some_iff.1 ez'
    simp only [sign.Step.stage_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (at_list eot j hj) fun l el => ?_
    refine spec_bind (pad_stage_spec rd L _ x.stage l _ (by rw [deref_val]; exact eo) (by omega) (el ▸ others_lt rd _ (List.getElem_mem _)) g1 g2
      (el ▸ ew)) fun r hr => (spec_ok _).2 ⟨_, rfl, _, hr.1, hr.2, ez⟩
  · rintro it it' s e ⟨z, g1, g2, ez⟩
    rw [List.drop_eq_nil_of_le (by simp [lo])] at ez
    cases ez
    simp only [sign.Step.stage_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g2⟩
  have lz := hold_length hs
  have : y.flatten.length ≤ 17 * 1536 := by
    rw [List.length_flatten, ls]
    refine (List.sum_le_card_nsmul _ 1536 fun a ha => ?_).trans (by simp; omega)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    have := fits p hp; omega
  refine spec_bind (put_values_spec W out _ _ ho (by simp; omega) (by simp)
    fun a ha => (hold_red hs a (by simpa using ha)).trans (by decide)) fun r hr =>
      spec_bind (wipe_vec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => (spec_ok _).2 ⟨h1, ?_⟩
  rw [hr, deref_val, hs]; rfl

end Refine.Serac.Proof.Sign
