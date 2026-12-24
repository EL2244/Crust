import Refine.NunatakCores.Proof.Batch.Deal.Base
/-! # Pieces of masks -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : seed_engine.run.Run} {x x' : Party}

theorem lend' (v : alloc.vec.Vec U32) : lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ u, (back u).val = u.val ⦄ := by
  simp only [lift, alloc.vec.Vec.deref_mut, spec_ok]
  exact ⟨rfl, fun _ => rfl⟩
theorem deref_list {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem enter_loop (L : Live r x) (v : alloc.vec.Vec Usize) (d) {l : List ℕ} (hd : Left d.val v.val.length 0 l)
    (h : each v.val.length x (fun x e => enter x (nats v.val)[e]! e l) = .ok x') :
    batch.piece_in_loop0 ⟨0#usize, v.len⟩ r v d ⦃ r' => Live r' x' ∧ Still x x' ⦄ := by
  unfold batch.piece_in_loop0
  refine each_loop _ (fun e s a => Live s.1 a ∧ Still x a ∧ Left s.2.val v.val.length e l) _ v.len _ h ⟨L, .refl _, hd⟩ ?_ ?_
  · rintro e it it' ⟨s, d⟩ a a' he nx ⟨h1, h2, h3⟩ ea
    have ld := h3.1
    have he : e.val < v.val.length := he
    simp only [batch.piece_in_loop0.body, nx, bind_tc_ok, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default] at ld ⊢
    step as ⟨w, ew⟩
    have : e.val < d.val.length := by omega
    step as ⟨z, back, ez, eb⟩
    rw [nats_at _ _ he, ← ew] at ea
    step with enter_spec h1 w z ea (ez ▸ h3.2 _ this le_rfl) as ⟨s', hs'⟩
    refine ⟨_, rfl, hs', h2.trans (enter_still ea), ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    exact h3.set (by omega) _
  · rintro it it' ⟨s, d⟩ nx ⟨h1, h2, -⟩
    simp only [batch.piece_in_loop0.body, nx, bind_tc_ok]
    exact ⟨_, rfl, h1, h2⟩
theorem random_loop (L : Live r x) (v : alloc.vec.Vec Usize) (odd : U32) (part : zeroize.Zeroizing (alloc.vec.Vec U32)) {rows : List (List ℕ)}
    (hv : v.val.length ≤ 5) (ho : odd.val ≤ 63) (hl : part.val.val.length < 2 ^ 32) (hm : ∀ a ∈ nats part.val.val, a ≤ 2 ^ 16)
    (h : (nats v.val).mapM (known x · part.val.val.length) = .ok rows) :
    batch.piece_in_loop1 ⟨0#usize, v.len⟩ r v odd part ⦃ z => nats z.val.val = weighed odd.val rows (nats part.val.val) ∧
      ∀ row ∈ rows, ∀ i : ℕ, row[i]! ≤ 1 ⦄ := by
  obtain ⟨lr, er⟩ := mapM_ok h
  have lr : rows.length = v.val.length := by simpa [nats] using lr
  unfold batch.piece_in_loop1
  refine index_loop _ (fun e z => nats z.val.val = weighed odd.val (rows.take e) (nats part.val.val) ∧ ∀ row ∈ rows.take e, ∀ i : ℕ, row[i]! ≤ 1)
    _ _ v.len _ (by simp) ⟨by simp [weighed_nil], by simp⟩ ?_ ?_
  · rintro e it it' z he nx ⟨h1, h2⟩
    have he : e.val < v.val.length := he
    have ek := er e.val (by simpa [nats] using he)
    rw [nats_at _ _ he] at ek
    simp only [batch.piece_in_loop1.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, alloc.vec.Vec.deref_mut]
    step as ⟨w, ew⟩
    subst ew
    step with known_spec L _ ek as ⟨s, s1, s2⟩
    step as ⟨g, eg, _⟩
    have le : (rows.take e.val).length = e.val := by simp; omega
    have p5 : 2 ^ (e.val + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    have p4 : odd.val * 2 ^ (e.val + 1) ≤ 63 * 2 ^ 5 := Nat.mul_le_mul ho p5
    have eg' : g.val = odd.val * 2 ^ (rows.take e.val).length := by
      rw [eg, le, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      rw [pow_succ, ← Nat.mul_assoc] at p4
      simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega
    step with add_row L.W (k := 2 ^ 16) _ s g h1 s1 (by simpa [nats] using s2) (by simpa [nats] using hl) eg' h2 hm (by rw [le]; omega) as ⟨u, eu⟩
    refine ⟨_, rfl, ?_, fun row hr => ?_⟩
    · rw [take_succ' _ _ (by omega)]; exact eu
    · rw [take_succ' _ _ (by omega)] at hr
      rcases List.mem_append.1 hr with a | a
      · exact h2 row a
      · rw [List.mem_singleton.1 a]; exact s1.le_one
  · rintro it it' z nx ⟨h1, h2⟩
    simp only [batch.piece_in_loop1.body, nx, bind_tc_ok]
    rw [show v.len.val = rows.length from lr.symm, List.take_length] at h1 h2
    exact ⟨_, rfl, h1, h2⟩
theorem piece_in_spec {p : Profile} (hp : Row p) (L : Live r x) (a : Piece) (v : alloc.vec.Vec (Usize × Usize)) (n : Usize) (bits sum : Slice U32)
    {side s c k : ℕ} {rows : List (List ℕ)} (hs : s < p.slots.val) (hn : n.val = size p side) (hv : pairs v = runs p (size p side) s)
    (ha : a.inputs.val.length ≤ 32 ∧ a.random.val.length ≤ 5 ∧ a.odd.val ≤ 63) (h1 : bits.val.length < 2 ^ 20) (h2 : sum.val.length < 2 ^ 20)
    (hc : sum.val.length / size p side * placesIn p side s = c) (hm : ∀ a ∈ nats sum.val, a ≤ k) (hk : k ≤ 2 ^ 16)
    (e1 : each a.inputs.val.length x (fun x i => enter x (nats a.inputs.val)[i]! i (toSlot p (size p side) s (nats bits.val))) = .ok x')
    (e2 : (nats a.random.val).mapM (known x' · c) = .ok rows) :
    batch.piece_in r a v n bits sum ⦃ r' z => Live r' x' ∧ Still x x' ∧ nats z.val =
      fromSlot p (size p side) s (weighed a.odd.val rows (toSlot p (size p side) s (nats sum.val))) (nats sum.val) ∧
      ∀ b ∈ nats z.val, b ≤ k + 63 * 2 ^ 5 ⦄ := by
  have few (l : List U32) (h : l.length < 2 ^ 20) : (toSlot p (size p side) s l).length < 2 ^ 32 := by
    have := Nat.mul_le_mul (Nat.div_le_self l.length (size p side)) (inSlot_length p (size p side) s)
    have := Nat.mul_le_mul h.le (size_pos hp side).2
    rw [toSlot_length]; omega
  unfold batch.piece_in
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with gather_slot L.W hp hs bits n v hn hv (by omega) as ⟨u, eu⟩
  step with planes_spec L.W u.deref a.inputs.len (by simpa [alloc.vec.Vec.deref, eu] using few _ h1) ha.1 as ⟨d, d1, d2⟩
  step with enter_loop L a.inputs d (.of d1 (by rw [← nats_toSlot, ← eu]; simpa [alloc.vec.Vec.deref, nats] using d2)) e1 as ⟨r', l1, l2⟩
  step with gather_slot L.W hp hs sum n v hn hv (by omega) as ⟨t, et⟩
  have lt : t.val.length = c := by rw [et, toSlot_length, ← hc, placesIn]
  have mt : ∀ b ∈ nats t.val, b ≤ k := by rw [et, nats_toSlot]; exact toSlot_all (Nat.zero_le _) hm
  step with random_loop l1 a.random a.odd ⟨t⟩ ha.2.1 ha.2.2 (et ▸ few _ h2) (fun b h => (mt b h).trans hk) (lt ▸ e2) as ⟨z, z1, z2⟩
  have lz : z.val.val.length = c := by
    have := congrArg List.length z1
    rw [weighed_length] at this; simpa [nats, lt] using this
  step with scatter_slot L.W hp hs sum z.val.deref n v hn hv (by omega) (by simp [alloc.vec.Vec.deref, lz, hc]) as ⟨o, eo⟩
  have eo' : nats o.val = fromSlot p (size p side) s (weighed a.odd.val rows (toSlot p (size p side) s (nats sum.val))) (nats sum.val) := by
    rw [eo, nats_fromSlot, ← nats_toSlot, ← et, ← z1]; simp [alloc.vec.Vec.deref]
  refine ⟨l1, l2, eo', ?_⟩
  rw [eo', ← nats_toSlot, ← et]
  refine fromSlot_all (Nat.zero_le _) (fun b h => (hm b h).trans (Nat.le_add_right ..)) fun b h => ?_
  have := weighed_le z2 mt b h
  have lr : rows.length ≤ 5 := by have := (mapM_ok e2).1; simp only [nats, List.length_map] at this; omega
  have := Nat.mul_le_mul ha.2.2 (Nat.pow_le_pow_right (show 0 < 2 by decide) lr)
  omega
theorem draw_loop (W : Words64) (sh : key.Share) (count side places : Usize) (rid : Array U8 64#usize) (odd : U32) (sum bits)
    (hc : count.val ≤ 64) (hp : places.val ≤ 1536) (ho : odd.val ∈ [9, 27, 45, 63]) (h0 : sum.val = [] ∧ bits.val.val = []) {l : List (List ℕ)}
    (h : (List.range count.val).mapM (fun k => smalls (pieceTape sh (bytes rid.val) k side.val)
      odd.val places.val) = some l) :
    batch.piece_loop0 ⟨0#usize, count⟩ sh.group.profile sh.group.holders sh.group.kid sh.group.pk sh.group.tr sh.group.a sh.group.t sh.me
      sh.s1 sh.s2 sh.tag sh.bit_tag sh.tags sh.bit_tags sh.sigmas sh.own sh.origin sh.setup side sum rid places bits odd
      ⦃ a b => nats a.val = l.flatten ∧ nats b.val.val = l.flatten.map (entered odd.val) ∧ l.flatten.length = count.val * places.val ∧
        ∀ a ∈ l.flatten, a < odd.val ⦄ := by
  have key : ∀ (n : ℕ) (f : ℕ → Option (List ℕ)) (l), (List.range n).mapM f = some l → l.length = n ∧ ∀ k < n, f k = some l[k]! := by
    intro n f
    induction n with
    | zero => rintro _ ⟨⟩; simp
    | succ n ih =>
      intro l h
      simp only [List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨a, ea, _, ⟨b, eb, _, rfl, rfl⟩, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih a ea
      refine ⟨by simp [h1], fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
      · rw [h2 k c, getElem!_pos a k (by omega), getElem!_pos _ k (by simp; omega), List.getElem_append_left]
      · rw [eb, getElem!_pos _ k (by simp; omega), List.getElem_append_right (by omega)]; simp
  obtain ⟨ll, el⟩ := key _ _ _ h
  unfold batch.piece_loop0
  refine index_loop _ (fun k s => nats s.1.val = (l.take k).flatten ∧ nats s.2.val.val = (l.take k).flatten.map (entered odd.val) ∧
    (l.take k).flatten.length = k * places.val ∧ ∀ a ∈ (l.take k).flatten, a < odd.val) _ _ count _ (by simp) (by simp [h0, nats]) ?_ ?_
  · rintro k it it' ⟨a, b⟩ hk nx ⟨h1, h2, h3, h4⟩
    simp only [batch.piece_loop0.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut] at h1 h2 ⊢
    have la := congrArg List.length h1
    have lb := congrArg List.length h2
    have := Nat.mul_le_mul (hk.le.trans hc) hp
    simp only [nats, List.length_map] at la lb
    step with stream_spec sh rid k side as ⟨s, es⟩
    step with draw_spec W s _ odd places a b.val es ho hp (by omega) (by omega) (el k.val hk) as ⟨a', b', e1, e2⟩
    have sm := smalls_lt (el k.val hk)
    refine ⟨_, rfl, ?_⟩
    rw [take_succ' l _ (by omega)]
    simp only [List.flatten_append, List.flatten_singleton, List.map_append, List.length_append, List.mem_append]
    exact ⟨by rw [e1, h1], by rw [e2, h2], by rw [h3, sm.1, Nat.succ_mul], fun a ha => ha.elim (h4 a) (sm.2 a)⟩
  · rintro it it' ⟨a, b⟩ nx h
    simp only [batch.piece_loop0.body, nx, bind_tc_ok]
    rw [← ll, List.take_length] at h
    exact ⟨_, rfl, h.1, h.2.1, ll ▸ h.2.2.1, h.2.2.2⟩
theorem widths : ∀ w ∈ [288, 180, 126, 72, 144, 18, 27, 9], twos w ≤ 5 ∧ (List.range 32).findIdx w.testBit = twos w ∧
    w / 2 ^ twos w ∈ [9, 27, 45, 63] ∧ Nat.clog 2 (w / 2 ^ twos w) ≤ 32 := by decide
theorem piece_spec (hs : FitShare sh) (L : Live r x) (h : Lays sh.group.profile y.order y.layout.roles.preparers y.layout x.plan)
    (j side : Usize) (sum : alloc.vec.Vec U32) (hj : j.val < T sh.group.profile) (hd : side.val < 2) (he : sh.group.profile.form = .Exact)
    (h0 : sum.val = []) {v : List ℕ} (e : piece sh sh.group.profile y j.val side.val x = .ok (x', v)) :
    batch.piece r sh y.layout j side sum ⦃ r' z => Live r' x' ∧ Still x x' ∧ nats z.val = v ∧ ∀ a ∈ v, a < 2 ^ 16 ⦄ := by
  have W := L.W
  have hp := h.row
  obtain ⟨f1, f2, f3, -⟩ := h.from_length
  simp only [piece, bind_ok, draws_ok, drawPiece, Option.map_eq_some_iff] at e
  obtain ⟨_, ⟨l, el, rfl⟩, e⟩ := e
  have hw : width sh.group.profile (2 * side.val) ∈ [288, 180, 126, 72, 144, 18, 27, 9] := by
    obtain ⟨-, a, -, b, -⟩ := hp.exact he
    rcases (show side.val = 0 ∨ side.val = 1 by omega) with t | t <;> simp only [t] <;> simp at a b ⊢ <;> omega
  obtain ⟨w1, w2, w3, w4⟩ := widths _ hw
  have bl := hp.block_eq
  unfold batch.piece
  step with rid_spec L as ⟨rid, er⟩
  have : (if side = 0#usize then ok (profile.NONCE, profile.NONCE) else do
      let i ← Profile.block sh.group.profile; ok (profile.CORE, i)) ⦃ a b => a.val = (if side.val = 0 then 1280 else 1536) ∧
        b.val = size sh.group.profile side.val ⦄ := by
    split
    · rename_i t; simp [t, size, profile.NONCE]
    · rename_i t
      have t : side.val ≠ 0 := fun c => t (by scalar_tac)
      step as ⟨i, ei⟩
      simp [t, size, profile.CORE, ei]
  step with this as ⟨places, each', ep, ee⟩
  have pl : places.val ≤ 1536 := by rw [ep]; split <;> omega
  have := Nat.mul_le_mul (f1.le.trans f3) pl
  step as ⟨i, ei⟩
  simp only [zeroize.Zeroizing.new, lift, core.num.U32.trailing_zeros, bind_tc_ok]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have e2' : i2.val = width sh.group.profile (2 * side.val) := by
    rw [width, nats_at _ _ (by have := sh.group.profile.masks.property; scalar_tac), e2]; simp only [e1]
  have e3 : (UScalar.cast .U32 i2).val = width sh.group.profile (2 * side.val) := by
    rw [UScalar.cast_val_eq, e2', Nat.mod_eq_of_lt]; simp at hw ⊢; omega
  have e4 : (⟨BitVec.ofNat 32 ((List.range 32).findIdx (UScalar.cast .U32 i2).val.testBit)⟩ : U32).val = twos (width sh.group.profile (2 * side.val)) := by
    rw [u32_mk_val _ (by rw [e3, w2]; scalar_tac), e3, w2]
  step as ⟨odd, eo, _⟩
  rw [e4, e3, Nat.shiftRight_eq_div_pow] at eo
  step with draw_loop W sh y.layout.from.len side places rid odd sum ⟨alloc.vec.Vec.with_capacity U32 i⟩ (by simp; omega) pl (eo ▸ w3) ⟨h0, rfl⟩
    (by rw [er, eo, ep]; simpa [f1] using el) as ⟨a, bits, a1, a2, a3, a4⟩
  have a3 : l.flatten.length = attempts y.order * places.val := by simpa [f1] using a3
  have sl := hp.slots_le
  have fl := hp.f_le
  unfold batch.piece_loop1
  refine each_loop _ (fun s c d => Live c.1 d.1 ∧ Still x d.1 ∧ nats c.2.val = d.2 ∧ d.2.length = l.flatten.length ∧
    ∀ a ∈ d.2, a ≤ 63 + s * (63 * 2 ^ 5)) _ sh.group.profile.slots _ e ⟨L, .refl _, a1, rfl, fun a ha => ?_⟩ ?_ ?_
  · have := a4 a ha; simp at w3; omega
  · rintro s it it' ⟨c, t⟩ ⟨d, u⟩ ⟨d', u'⟩ hs' nx ⟨h1, h2, h3, h4, h5⟩ ea
    have lo := h.lower hs'
    have ls := h.slots.1
    obtain ⟨M, eM⟩ := Option.isSome_iff_exists.1 (lo.masks.1.2 he)
    obtain ⟨m1, m2, -⟩ := lo.masks.2 M eM
    have es : y.layout.slots.val[s.val] = slot y.layout s.val := by rw [slot, getElem!_pos]
    simp only [eM, bind_ok, pure_ok, Prod.mk.injEq] at ea h1 h2 h3 h4 h5
    obtain ⟨_, e5, rows, e6, rfl, rfl⟩ := ea
    simp only [batch.piece_loop1.body, nx, bind_tc_ok]
    step as ⟨S, eS⟩
    rw [es] at eS
    subst eS
    simp only [eM, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    have : batch.piece_of M j side ⦃ a => a = (if side.val = 0 then M.pieces.val[j.val]!.1 else M.pieces.val[j.val]!.2) ∧
        Pieced x.plan (signer y.layout.roles j.val) (width sh.group.profile (2 * side.val)) (lanes sh.group.profile y.order side.val s.val) a ⦄ := by
      unfold batch.piece_of
      have m := m2 j.val (by omega)
      rw [getElem!_pos _ _ (by omega)]
      split
      · rename_i t
        step as ⟨a, b, e⟩
        have : a = M.pieces.val[j.val].1 := by rw [← e]
        simp only [t, this]; exact ⟨rfl, m.1⟩
      · rename_i t
        have t : side.val = 1 := by have : side.val ≠ 0 := fun c => t (by scalar_tac); omega
        step as ⟨a, b, e⟩
        have : b = M.pieces.val[j.val].2 := by rw [← e]
        simp only [t, this]; exact ⟨rfl, m.2⟩
    step with this as ⟨P, eP, pc⟩
    rw [← eP] at e5 e6
    step as ⟨S, eS⟩
    rw [es] at eS
    subst eS
    step as ⟨rs, ers⟩
    have hr := (Lower.runs_at lo hd).1
    rw [getElem!_pos _ _ (by scalar_tac), ← ers] at hr
    have lu : t.val.length = attempts y.order * places.val := by rw [← a3, ← h4, ← h3]; simp [nats]
    have lb : bits.val.val.length = attempts y.order * places.val := by
      simpa only [nats, List.length_map, a3] using congrArg List.length a2
    have := Nat.mul_le_mul f3 pl
    have := Nat.mul_le_mul_right (63 * 2 ^ 5) (show s.val ≤ 8 by omega)
    step with lend' t as ⟨t', back, et, eb⟩
    rw [← et] at h3 lu
    have hc : t'.val.length / size sh.group.profile side.val * placesIn sh.group.profile side.val s.val =
        lanes sh.group.profile y.order side.val s.val := by
      simp only [lu, ep, lanes, size]
      congr 1
      split
      · simp
      · rw [← bl.1, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)]
    step with piece_in_spec hp h1 P rs each' bits.val.deref t' (c := lanes sh.group.profile y.order side.val s.val)
      (k := 63 + s.val * (63 * 2 ^ 5)) hs' ee hr ⟨by rw [pc.inputs.1, pc.odd]; exact w4, by rw [pc.random.1]; exact w1,
        by rw [pc.odd]; simp at w3; omega⟩ (by rw [deref_list]; omega) (by omega) hc (h3 ▸ h5) (by omega)
      (by rw [deref_list, a2, eo]; exact e5) e6 as ⟨c', z, z1, z2, z3, z4⟩
    rw [pc.odd, h3] at z3
    refine ⟨_, rfl, z1, h2.trans z2, by rw [eb, z3], by rw [fromSlot_length, h4], ?_⟩
    rw [← z3, Nat.succ_mul, ← Nat.add_assoc]; exact z4
  · rintro it it' ⟨c, t⟩ nx ⟨h1, h2, h3, -, h5⟩
    simp only [batch.piece_loop1.body, nx, bind_tc_ok]
    have := Nat.mul_le_mul_right (63 * 2 ^ 5) (show sh.group.profile.slots.val ≤ 9 by omega)
    exact ⟨_, rfl, h1, h2, h3, fun a ha => by have := h5 a ha; omega⟩

end Refine.NunatakCores.Prep
