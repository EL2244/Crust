import Refine.RangeKeys.Proof.SignerRespond
/-! # Round 3 of signing -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (Within Words modB modQ sums signs)
variable {O : Oracles} {g : Group} {grp : shape.Group} {x : signer.Signer}

theorem charge_spec [X : Ext] (U : Under X O grp g) (x : signer.Signer) (hx : SignerGood g x) (v : Usize) (ops : Slice U8)
    (hv : v.val < x.nonces.val.length) (hs : (x.nonces.val[v.val]'hv).stage = .Held) (hl : 51 * (g.f + 1) ≤ ops.val.length) :
    signer.Signer.charge x grp v ops ⦃ r y => Gives id id (fun _ => True) r (charge O g v.val (bytes ops.val) (signerOf x)).1 ∧
      signerOf y = (charge O g v.val (bytes ops.val) (signerOf x)).2 ∧ SignerGood g y ∧
      y.nonces.val.length = x.nonces.val.length ⦄ := by
  have hX := U.runs
  obtain ⟨-, -, -, -, -, b1, b2, -⟩ := group_sizes U.group.ok
  have hb : grp.row.w_bits.val = g.b := by rw [U.group.row]; rfl
  have hB : grp.row.budget.val < 2 ^ 20 := by rw [U.group.row]; exact U.group.ok.2.2.2.2.2.2.1.2.2.2.2.1
  obtain ⟨⟨o1, o2, o3, o4⟩, r1, r2⟩ := nonce_ok_of hx hv
  have hget := nonces_get x hv
  generalize hn : x.nonces.val[v.val]'hv = n at *
  have l1 : n.share.val.length = 1280 := by simpa [nonceOf] using o3 (by simp [nonceOf, hs])
  have l2 : n.sum.val.length = 192 * g.b := by simpa [nonceOf] using o4 (.inr hs)
  obtain ⟨g1, g2, g3, ⟨g4, g5, g6⟩, g7⟩ := id hx
  unfold signer.Signer.charge
  step as ⟨n0, hn0⟩
  obtain rfl : n0 = n := hn0.trans hn
  step with Refine.Nilas.get_vector_spec n0.sum.deref 0#usize grp.row.w_bits (by omega) (by omega) (by simp [hb, l2])
    as ⟨sum, s1, s2⟩
  rw [hb] at s1 s2
  have hsum : modB g.b 6 sum.val = padFrom g.b (nonceOf n0).sum := funext fun i => by
    simp [modB, padFrom, nonceOf, s2 i.val i.isLt]
  step with layout_open_spec U x.layout g4 x.session.sid v ops sum _ hb (by omega) hl s1 as ⟨ds, w0, w1, w2⟩
  rw [hsum] at w2
  have w2 : (signerOf x).layout.opened O (signerOf x).session.sid v.val (bytes ops.val) (padFrom g.b (nonceOf n0).sum) =
    (bytes ds.val, modB g.b 6 w0.val) := w2.symm
  step as ⟨b, hb0⟩
  split
  swap
  · have c : ¬ (SeedsFit (bytes ops.val) ∧ dig O "range-keys/group" (bytes ds.val) = (nonceOf n0).digests) :=
      fun c => ‹¬ b = true› (hb0.2 c.1)
    exact (spec_ok _).2 ⟨by simp only [charge, hget, w2, if_pos c]; rfl, by simp only [charge, hget, w2, if_pos c], hx, rfl⟩
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step as ⟨n1, hn1⟩
  obtain rfl : n1 = n0 := hn1.trans hn
  step as ⟨b1, hb1⟩
  rw [to_slice_val, to_slice_val, ha, deref_val] at hb1
  split
  swap
  · have c : ¬ (SeedsFit (bytes ops.val) ∧ dig O "range-keys/group" (bytes ds.val) = (nonceOf n1).digests) :=
      fun c => ‹¬ b1 = true› (hb1.2 c.2)
    exact (spec_ok _).2 ⟨by simp only [charge, hget, w2, if_pos c]; rfl, by simp only [charge, hget, w2, if_pos c], hx, rfl⟩
  have c1 : ¬ ¬ (SeedsFit (bytes ops.val) ∧ dig O "range-keys/group" (bytes ds.val) = (nonceOf n1).digests) :=
    fun c => c ⟨hb0.1 ‹_›, hb1.1 ‹_›⟩
  step with Refine.Nilas.dec_vector_spec w0 grp.row.w_bits (by omega) (hb ▸ w1) as ⟨w, w3, w4⟩
  step as ⟨n2, hn2⟩
  obtain rfl : n2 = n1 := hn2.trans hn
  step with challenge_spec U w0 w n2.mu w1 w3 (hb ▸ w4) as ⟨y, y1, y2, y3, y4, y5⟩
  have hc : (challenge O g (nonceOf n2).mu (modB g.b 6 w0.val)).2 = signs y.c := by
    have := congrArg Found.c y1
    simp only [foundOf] at this
    exact this.symm
  apply spec_bind (Refine.Nilas.spend_spec x.ledger y.c 0#u32 grp.row.budget hB (by simp) (by rw [U.group.row]; exact g7))
  rintro ⟨b2, l⟩ ⟨f1, f2⟩
  simp only [Refine.Nilas.Fits, Refine.Nilas.charge_eq, U.group.row] at f1 f2
  have f1 : b2 = true ↔ ∀ j, (signerOf x).ledger j + ShortLived.charge (signs y.c) j ≤ g.row.budget.val * 2 ^ 32 := by
    simpa [signerOf] using f1
  simp only [uncurry_apply_pair]
  split
  swap
  · have c := fun c => ‹¬ b2 = true› (f1.2 c)
    rw [if_neg ‹_›] at f2
    refine (spec_ok _).2 ⟨by simp only [charge, hget, w2, hc, if_neg c1, if_pos c]; rfl, ?_, ⟨g1, g2, g3, ⟨g4, g5, g6⟩, f2 ▸ g7⟩, rfl⟩
    simp only [charge, hget, w2, hc, if_neg c1, if_pos c]
    simp only [signerOf, f2]
  have c2 := f1.1 ‹_›
  rw [if_pos ‹_›] at f2
  step as ⟨n3, k1, hn3, hk1⟩
  obtain rfl : n3 = n2 := hn3.trans hn
  have ⟨e4, eb⟩ : n3.share.deref_mut.1.val = n3.share.val ∧ ∀ t, (n3.share.deref_mut.2 t).val = t.val := ⟨rfl, fun _ => rfl⟩
  generalize n3.share.deref_mut = p at e4 eb ⊢
  obtain ⟨s4, back⟩ := p
  simp only [uncurry_apply_pair] at e4 eb ⊢
  step with respond_spec s4 y.c x.share.deref (signs y.c) (e4 ▸ r1) (e4 ▸ l1) y4 (hc ▸ y5) (by simpa using g2) (by simpa using g3)
    as ⟨z, z1, z2, z3⟩
  step as ⟨n4, k2, hn4, hk2⟩
  · simpa [hk1] using hv
  step as ⟨n5, k3, hn5, hk3⟩
  · simpa [hk2, hk1] using hv
  let e : signer.Nonce := { n3 with stage := .Charged, share := back z, sum := alloc.vec.Vec.new U8 }
  have hset : (k3 { n5 with sum := alloc.vec.Vec.new U8 }).val = x.nonces.val.set v.val e := by
    simp [hk3, hn5, hk2, hn4, hk1, e]
  have hgood := good_set hx e ⟨⟨by simp [nonceOf, e, eb, z2], o2, by simp [nonceOf, e], by simp [nonceOf, e]⟩, eb z ▸ z1, r2⟩ _ hset
  refine ⟨by simp only [charge, hget, w2, hc, if_neg c1, if_neg (not_not.2 c2)]; exact ⟨rfl, trivial⟩, ?_,
    ⟨g1, g2, g3, hgood.2.2.2.1, fun j => ?_⟩, by simp [hset]⟩
  · simp only [charge, hget, w2, hc, if_neg c1, if_neg (not_not.2 c2)]
    have := put_eq x v.val e _ hset
    have e5 : nonceOf e = { nonceOf n3 with
        stage := .Charged, share := List.ofFn (vec5 (nonceOf n3).share + scale (signs y.c) (signerOf x).share), sum := [] } := by
      simp only [nonceOf, e, eb, z3, e4, deref_val]; rfl
    rw [← e5, ← this]
    simp only [signerOf, f2]
  · show sums l j ≤ _
    rw [f2]; exact c2 j

theorem unknown_spec (x : signer.Signer) (v : Usize) (hv : v.val < x.nonces.val.length) (h : v.val ≤ 8192) :
    signer.Signer.unknown_below x v ⦃ r => r.val = (signerOf x).unknown v.val ∧ r.val ≤ 8192 ⦄ := by
  unfold signer.Signer.unknown_below signer.Signer.unknown_below_loop
  refine spec_mono (fold_loop _ (fun c : U64 => c.val) (fun acc u => acc + if (signerOf x).nonces[u]!.stage ≠ .Charged then 1 else 0)
    (fun j c => c.val ≤ j) 0#usize v 0#u64 (by simp) (by simp) ?_ ?_) ?_
  · intro u it it' c _ hu e hc
    unfold signer.Signer.unknown_below_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨n, hn⟩
    rw [ne_of_eq signer.Stage.Insts.CoreCmpPartialEqStage (stage_eq _ _), nonces_get x (hu.trans hv), ← hn]
    simp only [bind_tc_ok]
    split
    · rename_i c
      have : (nonceOf n).stage ≠ .Charged := by simpa [nonceOf] using c
      step as ⟨c1, hc1⟩
      exact ⟨_, rfl, by rw [if_pos this, hc1], by omega⟩
    · rename_i c
      have : ¬ (nonceOf n).stage ≠ .Charged := by simpa [nonceOf] using c
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg this, add_zero], by omega⟩
  · intro it it' c e
    unfold signer.Signer.unknown_below_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨h1, h2⟩
    rw [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, foldl_count] at h1
    exact ⟨by rw [h1, Signer.unknown]; simp, by omega⟩

/-- The end of the round: the share, or nothing. -/
def replyCode (y : signer.Signer) (grp : shape.Group) (req : Slice U8) (v : Usize) :
    Result (core.result.Result (alloc.vec.Vec U8) range_keys.Abort × signer.Signer) := do
  let i ← Slice.index_usize req 4#usize
  if i = 1#u8 then
    let i9 ← signer.Signer.unknown_below y v
    let i10 ← nilas.suite.WORST * i9
    let i11 ← nilas.ledger.Ledger.headroom y.ledger grp.row.budget
    let i12 ← lift (UScalar.cast .U64 i11)
    if i10 > i12 then ok (.Err .Budget, y) else
      let n ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Nonce) y.nonces v
      let reply ← wire.put_values (alloc.vec.Vec.new U8) n.share.deref
      ok (.Ok reply, y)
  else ok (.Ok (alloc.vec.Vec.new U8), y)
theorem reply_spec (h : GroupIs grp g) (y : signer.Signer) (hy : SignerGood g y) (req : Slice U8) (v : Usize)
    (hv : v.val < y.nonces.val.length) (hl : 5 ≤ req.val.length) : replyCode y grp req v ⦃ r z => z = y ∧ Replies id r
      (if (bytes req.val)[4]! ≠ 1 then .ok []
        else if (g.row.budget.val * 2 ^ 32 - Finset.univ.sup (signerOf y).ledger) / 2 ^ 32 < 2402 * (signerOf y).unknown v.val
        then .error .Budget else .ok (pack (signerOf y).nonces[v.val]!.share)) ⦄ := by
  have big := usize_big
  have hn : y.nonces.val.length ≤ 8192 := by rw [hy.2.2.2.1.2.1]; exact hy.2.2.2.1.1.2.2.1
  have hW : nilas.suite.WORST.val = 2402 := by simp [nilas.suite.WORST]
  unfold replyCode
  step as ⟨i, hi⟩
  have hi' : (bytes req.val)[4]! = byte i := by rw [bytes_get, hi, getElem!_pos req.val 4 (by omega)]
  split
  swap
  · have c : (bytes req.val)[4]! ≠ 1 := fun c => ‹¬ i = 1#u8› (UScalar.eq_of_val_eq (congrArg Fin.val (hi' ▸ c)))
    exact (spec_ok _).2 ⟨rfl, by rw [if_pos c]; exact ⟨rfl, trivial⟩⟩
  have c : ¬ (bytes req.val)[4]! ≠ 1 := by rw [hi', ‹i = 1#u8›]; decide
  rw [if_neg c]
  step with unknown_spec y v hv (by omega) as ⟨u, u1, u2⟩
  step as ⟨a, ha⟩
  step with Refine.Nilas.headroom_spec y.ledger grp.row.budget (by rw [h.row]; exact hy.2.2.2.2) as ⟨m, hm⟩
  rw [h.row] at hm
  have hm : (g.row.budget.val * 2 ^ 32 - Finset.univ.sup (signerOf y).ledger) / 2 ^ 32 = m.val := hm.symm
  simp only [lift, bind_tc_ok]
  rw [hm, ← u1]
  split
  · exact (spec_ok _).2 ⟨rfl, by rw [if_pos (by scalar_tac)]; rfl⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨n, hn⟩
  obtain ⟨⟨o1, -⟩, r1, -⟩ := nonce_ok_of hy hv
  rw [← hn] at o1 r1
  have o1 : n.share.val.length ≤ 1280 := by simpa [nonceOf] using o1
  step with put_values_spec (alloc.vec.Vec.new U8) n.share.deref (by rwa [deref_val]) (by simp [packedLen]; omega) as ⟨r, hr⟩
  refine ⟨?_, trivial⟩
  show _ = Except.ok (bytes r.val)
  rw [hr, nonces_get y hv, ← hn]
  simp [nonceOf]

/-- The round after its tests of length. -/
def restCode [X : Ext] (x : signer.Signer) (grp : shape.Group) (req : Slice U8) (v e : Usize) :
    Result (core.result.Result (alloc.vec.Vec U8) range_keys.Abort × signer.Signer) := do
  let i ← Slice.index_usize req 4#usize
  if i > 1#u8 then ok (.Err .Malformed, x) else
    let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) req { start := e }
    let (r2, y) ← signer.Signer.hold x grp v s
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | .Continue _ =>
      let n ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice signer.Nonce) y.nonces v
      let b ← signer.Stage.Insts.CoreCmpPartialEqStage.eq n.stage .Held
      if b then
        let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) req ⟨5#usize, e⟩
        let (r3, z) ← signer.Signer.charge y grp v s1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | .Continue _ => replyCode z grp req v
        | .Break residual =>
          let r4 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec U8) (core.convert.FromSame range_keys.Abort) residual
          ok (r4, z)
      else replyCode y grp req v
    | .Break residual =>
      let r3 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec U8) (core.convert.FromSame range_keys.Abort) residual
      ok (r3, y)
theorem rest_spec [X : Ext] (U : Under X O grp g) (x : signer.Signer) (hg : SignerGood g x) (req : Slice U8) (v e : Usize)
    (h1 : (signerOf x).session.on g = .ok ()) (h2 : index (bytes req.val) = .ok v.val) (he : e.val = 5 + 51 * (g.f + 1))
    (hl : req.val.length = e.val ∨ req.val.length = e.val + 32 * g.n) :
    restCode x grp req v e ⦃ r y => Does g (answer O g (bytes req.val)) x r y ⦄ := by
  have l5 : 5 ≤ req.val.length := by omega
  have l6 : e.val ≤ req.val.length := by omega
  unfold restCode
  step as ⟨i, hi⟩
  have hi' : (bytes req.val)[4]!.val = i.val := by rw [bytes_get, hi, getElem!_pos req.val 4 (by omega)]; rfl
  split
  · have c : ((bytes req.val).length ≠ 5 + 51 * (g.f + 1) ∧ (bytes req.val).length ≠ 5 + 51 * (g.f + 1) + 32 * g.n) ∨
      1 < (bytes req.val)[4]!.val := .inr (by scalar_tac)
    exact (spec_ok _).2 (refuses (by simp only [answer, step_bind, step_get, step_need, h1, h2, if_pos c]) fun _ => hg)
  have c1 : ¬ (((bytes req.val).length ≠ 5 + 51 * (g.f + 1) ∧ (bytes req.val).length ≠ 5 + 51 * (g.f + 1) + 32 * g.n) ∨
      1 < (bytes req.val)[4]!.val) := by rw [bytes_length, hi']; scalar_tac
  step as ⟨s, hs, hsl⟩
  step with hold_spec U x hg v s as ⟨r2, y, hr2, hy, hgy, hns, hlen, hvl⟩
  rw [show bytes s.val = (bytes req.val).drop (5 + 51 * (g.f + 1)) by simp [hs, bytes_drop, he]] at hr2 hy
  rcases h3 : hold O g v.val ((bytes req.val).drop (5 + 51 * (g.f + 1))) (signerOf x) with ⟨r3, Y⟩
  rw [h3] at hr2 hy
  obtain rfl : signerOf y = Y := hy
  rcases r2 with u2 | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    obtain rfl : r3 = .error k := hr2
    exact (spec_ok _).2 (refuses (by simp only [answer, step_bind, step_get, step_need, h1, h2, if_neg c1, h3]) fun _ => hgy)
  obtain rfl : r3 = .ok () := hr2.1
  have hv : v.val < y.nonces.val.length := hlen ▸ hvl _ rfl
  simp only [branch_ok, bind_tc_ok]
  step as ⟨n, hn⟩
  have hget : (signerOf y).nonces[v.val]!.stage = n.stage := by rw [nonces_get y hv, hn]; rfl
  simp only [stage_eq, bind_tc_ok]
  split
  swap
  · have c : ¬ n.stage = .Held := fun e => ‹¬ decide _ = true› (decide_eq_true e)
    refine spec_mono (reply_spec U.group y hgy req v hv (by omega)) ?_
    rintro ⟨r, z⟩ ⟨rfl, h⟩
    exact does_of (by simp only [answer, step_bind, step_get, step_need, step_pure, h1, h2, if_neg c1, h3, hget, if_neg c])
      h rfl fun _ => hgy
  have c : n.stage = .Held := of_decide_eq_true ‹_›
  step as ⟨s1, hs1, hsl1⟩
  step with charge_spec U y hgy v s1 hv (hn ▸ c) (by show _ ≤ s1.length; rw [hsl1, he]; omega) as ⟨r3, z, hr3, hz, hgz, hlz⟩
  rw [show bytes s1.val = cut (bytes req.val) 5 (5 + 51 * (g.f + 1) - 5) by rw [hs1, slice_eq_cut, bytes_cut, he]] at hr3 hz
  rcases h4 : charge O g v.val (cut (bytes req.val) 5 (5 + 51 * (g.f + 1) - 5)) (signerOf y) with ⟨r4, Z⟩
  rw [h4] at hr3 hz
  obtain rfl : signerOf z = Z := hz
  rcases r3 with u3 | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    obtain rfl : r4 = .error k := hr3
    exact (spec_ok _).2 (refuses (by
      simp only [answer, step_bind, step_get, step_need, h1, h2, if_neg c1, h3, hget, if_pos c, h4]) fun _ => hgz)
  obtain rfl : r4 = .ok () := hr3.1
  simp only [branch_ok, bind_tc_ok]
  refine spec_mono (reply_spec U.group z hgz req v (hlz ▸ hv) (by omega)) ?_
  rintro ⟨r, w⟩ ⟨rfl, h⟩
  exact does_of (by simp only [answer, step_bind, step_get, step_need, h1, h2, if_neg c1, h3, hget, if_pos c, h4])
    h rfl fun _ => hgz

theorem answer_spec [X : Ext] (U : Under X O grp g) (x : signer.Signer) (hx : Own g x.session.group (SignerGood g x))
    (req : Slice U8) : signer.Signer.answer x grp req ⦃ r y => Does g (answer O g (bytes req.val)) x r y ⦄ := by
  have big := usize_big
  obtain ⟨-, a2, -, -, a5, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have hf := U.group.f
  have tl : shape.TAG_LEN = 32#usize := by unfold shape.TAG_LEN; rfl
  unfold signer.Signer.answer
  step with session_on_spec U.group as ⟨r, hr⟩
  rcases r with u | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    have h1 : (signerOf x).session.on g = .error k := hr
    exact (spec_ok _).2 (refuses (by simp only [answer, step_bind, step_get, step_need, h1]) hx)
  have h1 : (signerOf x).session.on g = .ok () := hr.1
  have hg := hx hr.2
  rw [branch_ok, bind_tc_ok]
  dsimp only
  step with index_spec as ⟨r1, h2⟩
  rcases r1 with v | k
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (refuses (by simp only [answer, step_bind, step_get, step_need, h1, h2]) hx)
  obtain ⟨h2, h4, h5⟩ := h2
  rw [branch_ok, bind_tc_ok, tl]
  dsimp only
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  rw [hi, hi1, hf] at hi2
  step as ⟨e, he⟩
  split
  swap
  · exact rest_spec U x hg req v e h1 h2 (by omega) (.inl (by scalar_tac))
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  split
  swap
  · exact rest_spec U x hg req v e h1 h2 (by omega) (.inr (by scalar_tac))
  have c : ((bytes req.val).length ≠ 5 + 51 * (g.f + 1) ∧ (bytes req.val).length ≠ 5 + 51 * (g.f + 1) + 32 * g.n) ∨
      1 < (bytes req.val)[4]!.val := .inl (by rw [bytes_length]; scalar_tac)
  exact (spec_ok _).2 (refuses (by simp only [answer, step_bind, step_get, step_need, h1, h2, if_pos c]) hx)

end Refine.RangeKeys
