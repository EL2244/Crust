import Refine.Ogive.Proof.Blocks.Take
/-! # Open -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}
open Desk (vec_at vec_at_mut remove_at rel_get rel_set rel_erase rel_concat vec_part vec_index slice_index vec_index_mut nats_part part_get get_set)
open Blocks
variable {x : keeper.Keeper} {K : Keeper}

theorem gate_spec (hX : Computes φ) (h : IsKeeper x K) (l giver : U16) (hl : l.val ∈ K.s.g.τ.parties) (ct : Array U8 64#usize) :
    block.gate x.s l giver ct ⦃ r => bytes r.val = K.gate φ l.val giver.val (bytes ct.val) ⦄ := by
  unfold block.gate
  simp only [lift, bind_tc_ok]
  refine spec_bind (signer_key_spec h.s l hl) fun k hk => spec_mono (f_spec hX _ (by decide) _ _ _ _) fun r hr => ?_
  rw [hr, hk, purposes.2.2.2.2.1, Keeper.gate]; simp
/-- The reply of Open on the parties l, from the seed sd. -/
def gated (φ : Fns) (K : Keeper) (ct sd : Bytes) (l : List ℕ) : Bytes :=
  l.foldl (fun z l => xor z (K.gate φ l l ct)) sd ++ l.flatMap fun l => K.gate φ l K.s.i ct
theorem gate_length (l giver ct) : (K.gate φ l giver ct).length = 48 := F_length _ _ _ _ (by decide)
theorem locked_length {ct sd : Bytes} (h : sd.length = 48) (l : List ℕ) : (l.foldl (fun z l => xor z (K.gate φ l l ct)) sd).length = 48 := by
  induction l generalizing sd with
  | nil => exact h
  | cons a l ih => exact ih (by rw [xor_length, h, gate_length]; rfl)
omit X in
theorem partners_lt {τ : Terms} {p : ℕ} (hp : p < τ.width) : (partners τ.form p).length ≤ 2 ∧ ∀ m ∈ partners τ.form p, m < τ.width := by
  unfold partners
  rcases τ.width_cases with ⟨c, w⟩ | ⟨c, w⟩
  · rw [if_pos c]; simp; omega
  · have : p ^^^ 1 < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by decide)
    rw [if_neg c, w]; simpa
/-- The loop of Open over the partners, run to its end, gives gated on their places. -/
theorem gates_loop (hX : Computes φ) (h : IsKeeper x K) {p : pool.Pool} {a : Pool} (hp : IsPool K.s.g.τ p a) (ct : Array U8 64#usize)
    (others : alloc.vec.Vec Usize) (ho : nats others.val = partners K.s.g.τ.form a.p) (v : alloc.vec.Vec U8) (lv : v.val.length = 48)
    (body : Span → alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (hb : ∀ it z, body it z = (do
      let (o, it1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (done z)
      | some m => do
        let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) others m
        let l ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U16) p.places i
        let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) z { «end» := params.SEED }
        let w1 ← block.gate x.s l l ct
        let s4 ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) w1 ()
        let s5 ← wipe.xor s s4
        let w2 ← block.gate x.s l x.s.i ct
        let s6 ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) w2 ()
        let z' ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (back s5) s6
        ok (cont (it1, z')))) :
    loop (fun (it, z) => body it z) (⟨0#usize, others.len⟩, v) ⦃ r =>
      bytes r.val = gated φ K (bytes ct.val) (bytes v.val) ((partners K.s.g.τ.form a.p).map (a.places[·]!)) ⦄ := by
  have big := usize_big
  have seed := consts.2.2.1
  obtain ⟨w1, w2, w3⟩ := hp.width
  obtain ⟨q1, q2⟩ := partners_lt w2
  have lo : others.val.length = (partners K.s.g.τ.form a.p).length := by rw [← ho, nats_length]
  generalize hL : (partners K.s.g.τ.form a.p).map (a.places[·]!) = L
  have lL : L.length = others.val.length := by rw [← hL, List.length_map, lo]
  refine index_loop _ (fun i (z : alloc.vec.Vec U8) => z.val.length = 48 + 48 * i ∧
    bytes z.val = gated φ K (bytes ct.val) (bytes v.val) (L.take i)) _ _ _ _ (by simp) ⟨by simp [lv], by simp [gated]⟩ ?_ ?_
  · rintro i it it' z hi e ⟨lz, ez⟩
    have hi : i.val < others.val.length := by simpa using hi
    simp only [hb, e, bind_tc_ok, uncurry_apply_pair, full]
    refine spec_bind (vec_index others i hi) fun m hm => ?_
    have em : m.val = (partners K.s.g.τ.form a.p)[i.val]! := by rw [hm, ← nats_get, ho]
    have lt : m.val < K.s.g.τ.width := em ▸ q2 _ (by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _)
    refine spec_bind (vec_index p.places m (by omega)) fun l hl => ?_
    have el : l.val = a.places[m.val]! := by rw [hl, ← nats_get, hp.places.1]
    have eL : L.take (i.val + 1) = L.take i.val ++ [l.val] := by
      rw [List.take_succ_eq_append_getElem (by omega), el, em]; simp only [← hL, List.getElem_map]; rw [getElem!_pos _ i.val]
    step as ⟨s, back, s1, s2, s3⟩
    refine spec_bind (gate_spec hX h l l (el ▸ hp.party lt) ct) fun g1 e1 => spec_bind (xor_spec _ _ (by simp; scalar_tac)) fun t ⟨t1, t2⟩ =>
      spec_bind (gate_spec hX h l x.s.i (el ▸ hp.party lt) ct) fun g2 e2 => ?_
    have lt48 : t.val.length = 48 := by scalar_tac
    have eb : (back t).val = t.val ++ z.val.drop 48 := by
      rw [s3 t, List.setSlice!, lt48]; simp [List.take_of_length_le lt48.le, Nat.min_eq_left (show 48 ≤ z.val.length by omega)]
    refine spec_bind (extend_spec _ _ (by simp [eb]; omega)) fun z' hz' => (spec_ok _).2 ⟨z', rfl, by simp [hz', eb]; omega, ?_⟩
    have lk := locked_length (φ := φ) (K := K) (ct := bytes ct.val) (sd := bytes v.val) (by simpa using lv) (L.take i.val)
    rw [hz', eb, bytes_append, bytes_append, t2, s1, to_slice_val, to_slice_val, e1, e2, h.s.party.1, eL, gated, List.foldl_append,
      List.flatMap_append, bytes_drop, ez, gated, List.drop_left' lk, slice_part, bytes_part, ez, gated, part, List.drop_zero,
      List.take_left' (by rw [lk]; scalar_tac)]
    simp
  · rintro it it' z e ⟨-, ez⟩
    simp only [hb, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨z, rfl, by rw [ez, List.take_of_length_le (by simp [lL])]⟩
theorem takes_link_spec {g : group.Group} {G : Group} (h : IsGroup g G) {p : pool.Pool} {a : Pool} (hp : IsPool G.τ p a) :
    block.takes_link g p = ok (decide (G.τ.form ≠ .three ∧ a.link = none)) := by
  unfold block.takes_link
  rw [form_ne, bind_tc_ok, h.terms.form, ← hp.link.1]
  by_cases c : G.τ.form = .three <;> cases p.link <;> simp [c, core.option.Option.is_none]
theorem link_len_spec {g : group.Group} {G : Group} (h : IsGroup g G) :
    block.link_len g ⦃ n => n.val = if G.τ.form = .three then 0 else 32 ⦄ := by
  unfold block.link_len
  rw [form_eq, bind_tc_ok, h.terms.form, form_three]
  by_cases c : G.τ.form = .three <;> simp [c]
theorem fits_link_spec {g : group.Group} {G : Group} (h : IsGroup g G) {p : pool.Pool} {a : Pool} (hp : IsPool G.τ p a) (s : Slice U8) :
    block.fits_link g p s ⦃ r => r = true ↔ G.τ.form = .three ∨ (G.τ.form ≠ .three ∧ a.link = none) ∨ bytes s.val = a.taken ⦄ := by
  unfold block.fits_link
  rw [form_eq, bind_tc_ok, h.terms.form, form_three, takes_link_spec h hp]
  by_cases c : G.τ.form = .three
  · simp [c]
  by_cases d : a.link = none
  · simp [c, d]
  simp only [c, d, decide_false, and_false, Bool.false_eq_true, if_false, bind_tc_ok, lift, false_or]
  refine spec_mono (same_spec _ _) fun r hr => ?_
  rw [hr, to_slice_val, hp.names.2.2.2.2, decide_eq_true_eq]
theorem keeper_open_spec (hX : Computes φ) (h : IsKeeper x K) (b : Slice U8) :
    block.Keeper.open x b ⦃ r x' => Moves IsKeeper Same (K.open φ (bytes b.val)) r x' ⦄ := by
  have big := usize_big
  unfold block.Keeper.open Keeper.open
  refine on_block h b _ _ fun rd id a k x K z y n hrd c eh h hz e1 e2 r16 rl hn => ?_
  have cnt := hz.names.2.2.1
  have cc := hz.count
  have hg := h.s.group
  have hb := Row.h_bounds hg.terms.row.1
  simp only [eh]
  split
  · rename_i c
    rw [need_neg (fun u => by simp [UScalar.eq_equiv] at c; omega)]; exact (spec_ok _).2 ⟨rfl, h⟩
  rename_i ck
  have ek : k.val = y.count := by simp [UScalar.eq_equiv] at ck; omega
  have eo : core.option.Option.is_some z.opened = true ↔ y.opened ≠ none := by
    rw [← hz.opened.1]; cases z.opened <;> simp [core.option.Option.is_some]
  split
  · rename_i c
    rw [need_neg (fun u => eo.1 c u.2)]; exact (spec_ok _).2 ⟨rfl, h⟩
  rename_i co
  rw [need_pos ⟨ek, by_contra fun u => co (eo.2 u)⟩, step_ok]
  refine spec_bind (pools_index h n hn) fun p ⟨hp, pi⟩ => ?_
  generalize ey : K.pools[n.val]! = u at hp pi ⊢
  have ⟨w1, w2, w3⟩ := hp.width
  have w4 : K.s.g.τ.width ≤ 4 := by rcases K.s.g.τ.width_cases with c | c <;> omega
  have hm : 2 * k.val * K.s.g.τ.row.h ≤ 128 * 960 := Nat.mul_le_mul (by omega) hb.2.1
  generalize eT : (if K.s.g.τ.form = .three then 0 else 32) = T
  have no (c : ¬ b.length = 19 + 64 * u.places.length + 2 * k.val * K.s.g.τ.row.h + T) :
      ¬ (bytes b.val).length = 19 + 64 * u.places.length + 2 * k.val * K.s.g.τ.row.h + T := by simpa using c
  step as ⟨m1, em1⟩
  have em1 : m1.val = 64 * u.places.length := by scalar_tac
  by_cases c1 : 19 + m1.val ≤ b.length
  swap
  · rw [take_err hrd b m1 c c1, need_neg (no (by omega))]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  refine spec_bind (take_ok hrd b m1 c1) ?_
  rintro ⟨_, rd1⟩ ⟨⟨cms, rfl, ec⟩, hr1⟩
  simp only [bind_tc_ok, uncurry_apply_pair, branch_ok]
  step as ⟨k2, ek2⟩
  refine spec_bind (half_len_spec hg.terms.row) fun len hlen => ?_
  step as ⟨m2, em2⟩
  · rw [ek2, hlen]; omega
  rw [ek2, hlen] at em2
  by_cases c2 : 19 + m1.val + m2.val ≤ b.length
  swap
  · rw [take_err hr1 b m2 c1 c2, need_neg (no (by omega))]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  refine spec_bind (take_ok hr1 b m2 c2) ?_
  rintro ⟨_, rd2⟩ ⟨⟨sum, rfl, es⟩, hr2⟩
  simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, takes_link_spec hg hp]
  have lc : cms.val.length = 64 * K.s.g.τ.width := by rw [ec, part_length _ c1]; omega
  have ec' : part (bytes b.val) 19 (64 * u.places.length) = bytes cms.val := by rw [ec, bytes_part, em1]
  have es' : part (bytes b.val) (19 + 64 * u.places.length) (2 * k.val * K.s.g.τ.row.h) = bytes sum.val := by rw [es, bytes_part, em1, em2]
  rw [ec', es']
  have pl := partners_lt w2
  have seed := consts.2.2.1
  have ep := hp.places.2.2.1
  refine spec_bind (link_len_spec hg) fun T' eT' => ?_
  rw [eT] at eT'
  by_cases c3 : 19 + m1.val + m2.val + T'.val ≤ b.length
  swap
  · rw [take_err hr2 b _ c2 c3, need_neg (no (by scalar_tac))]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  refine spec_bind (take_ok hr2 b _ c3) ?_
  rintro ⟨_, rd3⟩ ⟨⟨lk, rfl, el⟩, hr3⟩
  simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, done_eq hr3]
  by_cases c4 : 19 + m1.val + m2.val + T'.val = b.length
  swap
  · rw [if_neg c4, need_neg (no (by scalar_tac))]
    simp only [bind_tc_ok, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rw [if_pos c4, need_pos (by rw [bytes_length]; scalar_tac), step_ok]
  have el' : (bytes b.val).drop (19 + 64 * u.places.length + 2 * k.val * K.s.g.τ.row.h) = bytes lk.val := by
    rw [el, part, List.take_of_length_le (by simp; scalar_tac), bytes_drop, em1, em2]
  have lT : lk.val.length = T := by rw [el, part_length _ c3]; exact eT'
  rw [el']
  simp only [bind_tc_ok, branch_ok, lift]
  step as ⟨j1, f1⟩
  step as ⟨j2, f2⟩
  step as ⟨j3, f3⟩
  refine spec_bind (vec_part cms j1 j3 64 (by scalar_tac) (by scalar_tac)) fun s hs => spec_bind (same_spec _ _) fun same hsame => ?_
  rw [hs, bytes_part, to_slice_val, hz.names.2.2.2.2, f1, ep] at hsame
  split
  swap
  · rename_i c
    rw [need_neg fun v => c (hsame ▸ decide_eq_true v)]; exact (spec_ok _).2 ⟨rfl, h⟩
  rename_i cs
  rw [need_pos (of_decide_eq_true (hsame ▸ cs)), step_ok]
  refine spec_bind (fits_link_spec hg hp _) fun fits hfits => ?_
  rw [deref_val] at hfits
  split
  swap
  · rename_i c
    rw [need_neg fun v => c (hfits.2 v)]; exact (spec_ok _).2 ⟨rfl, h⟩
  rename_i cf
  rw [need_pos (hfits.1 cf), step_ok]
  refine spec_bind (read_sums_spec hg _ k (by omega)) fun r hr => ?_
  rw [deref_val] at hr
  rcases hr.cases with ⟨vals, l, rfl, er, rfl⟩ | ⟨w, rfl, er⟩
  swap
  · rw [er]
    simp only [bind_tc_ok, branch_err, residual_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rw [er, step_ok]
  have ⟨v1, v2⟩ := readSums_ok hg.terms.row.1 er
  simp only [bind_tc_ok, branch_ok, wiped_new, full]
  refine spec_bind (content_spec hX hg _ _ _ k _ _ (by omega)) fun d hd => spec_bind (partners_spec _ _ (by omega)) fun others ho => ?_
  rw [deref_val, deref_val, hp.names.2.1, hp.set.2.1, ← e2] at hd
  rw [hg.terms.form, ep] at ho
  have lo : others.val.length ≤ 2 := by rw [← nats_length, ho]; exact pl.1
  step as ⟨i1, g1⟩
  step as ⟨i2, g2⟩
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun v hv => ?_
  have ev : v.val = z.sd.val := by simpa using hv
  refine spec_bind (gates_loop hX h hp d others ho v (by simp [ev]) (block.Keeper.open_loop.body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    p.places d others) fun _ _ => rfl) fun out hout => ?_
  rw [ev, hz.names.2.2.2.1] at hout
  have hz' : IsBlock K.s.g.τ { z with opened := some (cms, vals, d) } { y with opened := some (bytes cms.val, nats vals.val, bytes d.val) } :=
    { hz with opened := ⟨rfl, by rintro _ ⟨⟩; exact ⟨by simpa using lc, ek ▸ v1, v2⟩⟩ }
  have lb := h.blocks.1.length_eq
  rw [← hd]
  refine spec_bind (Pₘ := fun w => IsKeeper { x with pools := w } { K with pools := (if K.s.g.τ.form ≠ .three ∧ u.link = none then
    K.pools.set n.val { u with link := some (xor (linkPad φ K.s u u.mate) (bytes lk.val)), taken := bytes lk.val } else K.pools) }) ?_ fun v3 h3 => ?_
  swap
  · refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun bl hbl => spec_bind (to_vec_spec _) fun o ho' => (spec_ok _).2 ⟨?_, ?_⟩
    · show bytes o.val = _
      rw [ho', deref_val, hout]; rfl
    · exact h3.pushBlock hz' r16 rl hbl
  by_cases ct : K.s.g.τ.form ≠ .three ∧ u.link = none
  swap
  · rw [if_neg (by simpa only [decide_eq_true_eq] using ct), if_neg ct]
    exact (spec_ok _).2 h
  rw [if_pos (decide_eq_true ct), if_pos ct]
  have ll : lk.val.length = 32 := by rw [lT, ← eT, if_neg ct.1]
  refine spec_bind (mate_spec hp ct.1) fun mate ⟨hmate, _⟩ => spec_bind (link_pad_spec hX h.s hp ct.1 mate) fun key hkey => ?_
  simp only [full_mut, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (xor_spec _ _ (by simp [ll])) fun t ⟨t1, t2⟩ => spec_bind (pools_mut h n hn) ?_
  rintro ⟨p1, back⟩ ⟨hp1, -, hback⟩
  rw [ey] at hp1
  simp only [uncurry_apply_pair]
  have et : bytes (key.from_slice t).val = xor (linkPad φ K.s u u.mate) (bytes lk.val) := by
    rw [Array.from_slice_val _ _ (by simpa using t1), t2, to_slice_val, deref_val, hkey, hmate]
  have lp := h.pools.1.length_eq
  rw [← alloc.vec.Vec.index_mut_slice_index]
  refine spec_bind (Desk.vec_at_mut _ n (by rw [hback, List.length_set]; omega)) ?_
  rintro ⟨p2, back2⟩ ⟨e3, hback2⟩
  obtain rfl : { p1 with link := some (key.from_slice t) } = p2 := by
    rw [hback, List.getElem?_set_self (by omega)] at e3; exact Option.some.inj e3
  simp only [uncurry_apply_pair, Array.to_slice_mut]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [ll])) fun s1 es1 => (spec_ok _).2 ?_
  refine h.setPool n.val (p := { p1 with link := some (key.from_slice t), taken := p1.taken.from_slice s1 })
    (a := { u with link := some (xor (linkPad φ K.s u u.mate) (bytes lk.val)), taken := bytes lk.val }) ?_ pi
    (v := back2 { p1 with link := some (key.from_slice t), taken := p1.taken.from_slice s1 }) ?_
  · refine { hp1 with names := ⟨hp1.names.1, hp1.names.2.1, hp1.names.2.2.1, hp1.names.2.2.2.1, ?_⟩
                      link := ⟨congrArg some et, fun c => absurd c ct.1⟩ }
    rw [Array.from_slice_val _ _ (by simp [es1, ll]), es1, deref_val]
  · rw [hback2, hback, List.set_set]
end Refine.Ogive
