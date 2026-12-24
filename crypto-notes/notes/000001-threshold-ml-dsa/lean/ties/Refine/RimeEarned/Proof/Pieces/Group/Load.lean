import Refine.RimeEarned.Proof.Pieces.Group.Record
import Refine.RimeEarned.Proof.Pieces.Shares
/-! # CheckRecord, boxes and Load -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Rec
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {dx : describe.Description} {d : Description}

theorem all_certify_spec (C : Computes φ) (h : IsDescription φ dx d) (kid) (sigs : Slice U8) (hl : sigs.val.length = 4627 * d.ρ.N) :
    pieces.record.all_certify dx kid sigs ⦃ b => b = true ↔
      ∀ j ∈ d.parties, d.Verifies φ (bytes kid.val) 8 j [] (part (bytes sigs.val) (4627 * (j - 1)) 4627) ⦄ := by
  have := signature_val; have := h.row.n; have := h.row.counted.N; have := usize_big
  unfold pieces.record.all_certify pieces.record.all_certify_loop
  refine spec_mono (all_loop _ (fun a => d.Verifies φ (bytes kid.val) 8 (a + 1) [] (part (bytes sigs.val) (4627 * a) 4627)) _ _ true
    (by simp) ?_ ?_) fun b hb => ?_
  · intro a it it' fine _ ha e
    simp only [pieces.record.all_certify_loop.body, e, bind_tc_ok]
    step as ⟨i43, h43⟩
    step as ⟨i44, h44⟩
    step as ⟨i45, h45⟩
    have h43 : i43.val = 4627 * a.val := by rw [h43, signature_val]
    have h45 : i45.val = 4627 * a.val + 4627 := by rw [h45, signature_val, h44]; omega
    step as ⟨sig, hs, _⟩
    cases fine
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    · simp only [if_true, lift, bind_tc_ok]
      have c : (UScalar.cast .U16 a).val = a.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
      step as ⟨j, hj⟩
      refine spec_bind (signed_spec C h kid 8#u8 j (by omega) _ sig) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hb, hs, slice_eq_part _ _ _ 4627 (by omega), bytes_part, h43, hj, c]
      simp [Std.Array.empty]
  · intro it it' fine e
    simp [pieces.record.all_certify_loop.body, e]
  · rw [hb, Description.parties]
    simp only [true_and, List.mem_range'_1]
    refine ⟨fun c j hj => ?_, fun c a _ ha => by simpa using c (a + 1) (by omega)⟩
    have := c (j - 1) (by simp) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
theorem check_spec (C : Computes φ) (h : IsDescription φ dx d) (record : Slice U8) (view₁) (sigs : Slice U8) :
    pieces.record.check dx record view₁ sigs ⦃ (Gives IsGroup ·
      (d.check φ (bytes record.val) (bytes view₁.val) (bytes sigs.val))) ⦄ := by
  have := signature_val; have := h.row.n; have := h.row.counted.N; have := usize_big
  have lb : 68 ≤ dx.bytes.val.length := by have := h.laid.len; omega
  have pl := places h.row.1
  unfold pieces.record.check
  refine spec_bind (record_len_spec h.row) fun i1 h1 => ?_
  split
  · next c =>
    have c : record.val.length ≠ i1.val := by scalar_tac
    rw [Description.check, need_neg (by rw [bytes_length]; omega)]; exact (spec_ok _).2 rfl
  next c1 =>
  have c1 : record.val.length = i1.val := by scalar_tac
  step as ⟨i3, h3⟩
  have h3 : i3.val = 4627 * d.ρ.N := by rw [h3, signature_val, h.row.n]
  split
  · next c =>
    have c : sigs.val.length ≠ i3.val := by scalar_tac
    rw [Description.check, need_neg (by rw [bytes_length, bytes_length]; omega)]; exact (spec_ok _).2 rfl
  next c2 =>
  have c2 : sigs.val.length = i3.val := by scalar_tac
  rw [Description.check, need_pos (by rw [bytes_length, bytes_length]; omega), ok_bind]
  refine spec_bind (origin_at_spec h.row) fun i8 h8 => ?_
  step as ⟨i4, h4⟩
  step as ⟨s, hs, _⟩
  step as ⟨i5, h5⟩
  step as ⟨s1, hs1, _⟩
  step as ⟨b, hb⟩
  rw [hs, hs1, h4, h5, List.slice_zero_j, List.slice_zero_j, ← bytes_inj, bytes_take, bytes_take, h.bytes] at hb
  cases b
  · rw [need_neg fun c => by simpa using hb.2 c.1]; exact (spec_ok _).2 rfl
  simp only [if_true]
  step as ⟨i7, h7⟩
  step as ⟨s2, hs2, _⟩
  simp only [lift, bind_tc_ok]
  step as ⟨b1, hb1⟩
  rw [hs2, slice_eq_part _ _ _ 64 (by omega), h8, to_slice_val, ← bytes_inj, bytes_part, h.did] at hb1
  cases b1
  · rw [need_neg fun c => by simpa using hb1.2 c.2]; exact (spec_ok _).2 rfl
  rw [need_pos ⟨hb.1 rfl, hb1.1 rfl⟩, ok_bind]
  simp only [if_true]
  refine spec_bind (identifier_spec C h view₁ record (by show _ ≤ record.val.length; omega)) fun a ha => ?_
  refine spec_bind (all_certify_spec C h a sigs (by omega)) fun b2 hb2 => ?_
  rw [ha] at hb2
  cases b2
  · rw [need_neg (by simpa using hb2)]; exact (spec_ok _).2 rfl
  · rw [need_pos (hb2.1 rfl), ok_bind]
    exact read_spec C h record (c1.trans h1)
omit [rime_earned.Ext] in
theorem check_row {record view₁ sigs g} (h : d.check φ record view₁ sigs = .ok g) : g.ρ = d.ρ := by
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  exact group_row h
omit [rime_earned.Ext] in
theorem index_full {T : Type} {N : Usize} (z : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) z () = ok z.to_slice := rfl
theorem mac_spec (C : Computes φ) (h : IsGroup gx g) (seed) (i : U16) (view₁) (seeds : Slice U8) (hs : seeds.length ≤ 2 ^ 20) :
    pieces.load.mac seed i gx view₁ seeds ⦃ a => bytes a.val = mac φ (bytes seed.val) i.val g (bytes view₁.val) (bytes seeds.val) ⦄ := by
  have := usize_big
  have l (a : Array U8 64#usize) : a.to_slice.length = 64 := by simp
  have := l seed; have := l gx.did; have := l gx.gid; have := l view₁
  unfold pieces.load.mac
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_spec _ "mac" (by decide) (by decide)) fun f ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by omega)) fun f ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by omega)) fun f ⟨h2, l2⟩ => ?_
  refine spec_bind (part_spec h2 _ (by omega)) fun f ⟨h3, l3⟩ => ?_
  refine spec_bind (part_spec h3 _ (by omega)) fun f ⟨h4, l4⟩ => ?_
  refine spec_bind (part_spec h4 _ (by omega)) fun f ⟨h5, l5⟩ => ?_
  refine spec_bind (part_spec h5 _ (by omega)) fun f ⟨h6, _⟩ => ?_
  refine spec_mono (secret_spec C h6 _) fun a e => ?_
  simp only [to_slice_val, h.names.1, h.names.2.1] at e
  exact e
theorem close_box_spec (C : Computes φ) (h : IsGroup gx g) (seed) (i : U16) (view₁) (seeds : Slice U8) (hs : seeds.length ≤ 2 ^ 20) :
    pieces.load.close_box seed i gx view₁ seeds ⦃ r => r.length = seeds.length + 64 ∧
      Same r (closeBox φ (bytes seed.val) i.val g (bytes view₁.val) (bytes seeds.val)) ⦄ := by
  have := usize_big
  have ls : seed.to_slice.length = 64 := by simp
  unfold pieces.load.close_box
  refine spec_bind (mac_spec C h seed i view₁ seeds hs) fun m hm => ?_
  have lm : m.to_slice.length = 64 := by simp
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, index_full]
  refine spec_bind (h_spec _ "box" (by decide) (by decide)) fun f ⟨g0, m0⟩ => ?_
  refine spec_bind (part_spec g0 _ (by omega)) fun f ⟨g1, m1⟩ => ?_
  refine spec_bind (part_spec g1 _ (by omega)) fun f ⟨g2, m2⟩ => ?_
  refine spec_bind (stream_spec C g2 _) fun p ⟨hp, lp⟩ => ?_
  refine spec_bind (xor_spec p.slice seeds (lp.trans (by simp))) fun s ⟨hx, ls'⟩ => ?_
  have l7 : s.length = seeds.length := ls'.trans (lp.trans (by simp))
  refine spec_bind (join_spec _ _ (by simp only [Slice.length, deref_val, vec_mk_val] at *; omega)) fun r hr => ?_
  refine spec_mono (wiped_spec _ r) fun r' e => ?_
  subst e
  simp only [to_slice_val, deref_val, vec_mk_val] at hr hp
  refine ⟨by show r'.val.length = _; rw [hr, List.length_append, m.property]; exact congrArg (· + 64) l7, ?_⟩
  rw [Same, hr, bytes_append, hx, show bytes p.slice.val = _ from hp, hm, closeBox, bytes_length]
  rfl
theorem open_box_spec (C : Computes φ) (h : IsGroup gx g) (seed) (i : U16) (view₁) (box : Slice U8) {n : ℕ} (hn : n ≤ 2 ^ 20)
    (hl : box.val.length = n + 64) : pieces.load.open_box seed i gx view₁ box ⦃ (Gives (fun v z => Same v z ∧ v.val.length = n) · (do
      let m := (bytes box.val).drop n; let seeds := xorBytes (φ.H "box" [bytes seed.val, m] n) ((bytes box.val).take n)
      need (mac φ (bytes seed.val) i.val g (bytes view₁.val) seeds = m) .fault; pure seeds)) ⦄ := by
  have := usize_big
  have ls : seed.to_slice.length = 64 := by simp
  unfold pieces.load.open_box
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, index_full]
  step as ⟨len, hlen⟩
  have el : len.val = n := by simp at hlen; omega
  refine spec_bind (h_spec _ "box" (by decide) (by decide)) fun f ⟨g0, m0⟩ => ?_
  refine spec_bind (part_spec g0 _ (by omega)) fun f ⟨g1, m1⟩ => ?_
  step as ⟨s2, e2, l2⟩
  have lb : box.length = n + 64 := hl
  refine spec_bind (part_spec g1 _ (by omega)) fun f ⟨g2, m2⟩ => ?_
  refine spec_bind (stream_spec C g2 _) fun p ⟨hp, lp⟩ => ?_
  step as ⟨s4, e4, l4⟩
  refine spec_bind (xor_spec p.slice s4 (by rw [l4]; exact lp)) fun s ⟨hs, ls'⟩ => ?_
  have l7 : s.length = len.val := ls'.trans lp
  have l8 : (alloc.vec.Vec.deref ⟨s⟩).length = len.val := by simpa using l7
  refine spec_bind (mac_spec C h seed i view₁ _ (by omega)) fun w hw => ?_
  step as ⟨s11, h11, _⟩
  step as ⟨b, hb⟩
  simp only [to_slice_val, deref_val, vec_mk_val] at hw hp hb
  have es : bytes s.val = xorBytes (φ.H "box" [bytes seed.val, (bytes box.val).drop n] n) ((bytes box.val).take n) := by
    rw [hs, show bytes p.slice.val = _ from hp, e2, e4, List.slice_zero_j, bytes_drop, bytes_take, el]; rfl
  rw [← bytes_inj, hw, h11, bytes_drop, el] at hb
  simp only [← es]
  cases b
  · rw [need_neg (by simpa using hb)]; exact (spec_ok _).2 rfl
  · rw [need_pos (hb.1 rfl)]; exact (spec_ok _).2 ⟨rfl, l7.trans el⟩
omit [rime_earned.Ext] in
theorem load_eq (φ : Fns) (seed description store signatures : Bytes) : load φ seed description store signatures = (do
    let d ← describe φ description; let i ← d.partyOf φ seed
    let n := d.recordLen; let len := 32 * (d.ρ.held i).length
    need (store.length = n + 64 + len + 64 + 64) .malformed
    let view₁ := part store n 64; let g ← d.check φ (store.take n) view₁ signatures
    let seeds ← (do
      let m := part store (n + 64 + len) 64; let seeds := xorBytes (φ.H "box" [seed, m] len) (part store (n + 64) len)
      need (mac φ seed i g view₁ seeds = m) .fault; pure seeds)
    let s ← shares φ g.ρ g.gid (part store d.saltAt 64) i seeds
    need (s.drawn φ g.ρ i seed g.gid = store.drop (n + 64 + len + 64)) .fault
    pure (signer g i s)) := by
  simp only [load, bind_assoc, pure_bind]
omit [rime_earned.Ext] in
theorem try_need {α γ δ : Type} {β : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {r : Res α} {p : Prop} {w z}
    (h : Gives P r (need p w >>= fun _ => pure z))
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res γ)}
    {g : β → Except Why δ} (hb : ∀ e, f (.Break (.Err e)) = ok (.Err e)) (hk : ∀ a, P a z → f (.Continue a) ⦃ (Gives Q · (g z)) ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ (Gives Q · (need p w >>= fun _ => Except.pure z >>= g)) ⦄ := by
  have := try_gives (g := g) h hb fun a b hp e => by
    obtain ⟨_, -, e⟩ := of_bind e
    cases e; exact hk a hp
  rwa [bind_assoc] at this
theorem salt_spec (h : IsRow x d.ρ) (b : Slice U8) (hb : d.saltAt + 64 ≤ b.val.length) :
    pieces.record.salt x b ⦃ a => bytes a.val = part (bytes b.val) d.saltAt 64 ⦄ := by
  unfold pieces.record.salt
  refine spec_bind (salt_at_spec h) fun i hi => spec_mono (digest_at_spec b i (by show _ ≤ b.val.length; omega)) fun a e => ?_
  rw [e, bytes_part, hi]
theorem load_spec (C : Computes φ) (s) (b store sigs : Slice U8) : pieces.load.load s b store sigs
    ⦃ (Gives IsSigner · (load φ (bytes s.val) (bytes b.val) (bytes store.val) (bytes sigs.val))) ⦄ := by
  have := usize_big
  rw [load_eq]
  unfold pieces.load.load
  refine spec_bind (read_description_spec C b) fun r hr => try_gives hr (fun _ => leave _) fun dx d h ed => ?_
  obtain ⟨lb, eb⟩ := digest_in ed
  rw [bytes_length] at lb
  refine spec_bind (party_of_spec C h s) fun r hr => try_gives hr (fun _ => leave _) fun i j ⟨ei, i1, iN⟩ _ => ?_
  subst ei
  dsimp only
  have cn := h.row.counted
  have := cn.N
  have := cn.holders.2 i.val
  have pl := places h.row.1
  refine spec_bind (record_len_spec h.row) fun a ha => ?_
  step as ⟨i2, h2⟩
  refine spec_bind (held_spec h.row ⟨i1, iN⟩) fun n lh => ?_
  step as ⟨i3, h3⟩
  rw [lh] at h3
  step as ⟨i4, h4⟩
  split
  · next c =>
    have c : store.val.length ≠ i4.val := by scalar_tac
    rw [need_neg (by rw [bytes_length]; omega)]; exact (spec_ok _).2 rfl
  next c =>
  have c : store.val.length = i4.val := by scalar_tac
  rw [need_pos (by rw [bytes_length]; omega), ok_bind]
  refine spec_bind (digest_at_spec store a (by show _ ≤ store.val.length; omega)) fun first hf => ?_
  step as ⟨s1, e1, _⟩
  have hf : bytes first.val = part (bytes store.val) d.recordLen 64 := by rw [hf, bytes_part, ha]
  have e1 : bytes s1.val = (bytes store.val).take d.recordLen := by rw [e1, List.slice_zero_j, bytes_take, ha]
  refine spec_bind (check_spec C h s1 first sigs) fun r hr => ?_
  rw [hf, e1] at hr
  refine try_gives hr (fun _ => leave _) fun gx g hg eg => ?_
  have er := check_row eg
  have gi : bytes gx.gid.val = g.gid := hg.names.2.1
  dsimp only
  step as ⟨i5, h5⟩
  step as ⟨i7, h7⟩
  have h7 : i7.val = store.val.length - 64 := by simpa using h7
  step as ⟨s2, e2, l2⟩
  have e2 : s2.val = part store.val (d.recordLen + 64) (i3.val + 64) := by rw [e2, slice_eq_part _ _ _ (i3.val + 64) (by omega), h5, ha]
  refine spec_bind (open_box_spec C hg s i first s2 (n := i3.val) (by omega) (by rw [e2]; exact part_len _ _ _ (by omega))) fun r hr => ?_
  have t1 : (bytes s2.val).drop i3.val = part (bytes store.val) (d.recordLen + 64 + i3.val) 64 := by
    rw [e2, bytes_part]; simp [part, List.drop_take]
  have t2 : (bytes s2.val).take i3.val = part (bytes store.val) (d.recordLen + 64) i3.val := by
    rw [e2, bytes_part]; simp [part, List.take_take]
  rw [t1, t2, hf, h3] at hr
  dsimp only at hr
  generalize xorBytes _ _ = seeds at hr ⊢
  refine try_need hr (fun _ => leave _) fun sv ⟨hs, ls⟩ => ?_
  have hk : g.ρ.kind = .pieces := er ▸ h.row.kind
  refine spec_bind (salt_spec h.row store (by omega)) fun salt es => ?_
  refine spec_bind (shares_spec C (.of hg.row hk) salt i (by rw [er]; omega) s _ (by rw [er]; simpa using ls)) fun r hr => ?_
  rw [gi, es, deref_val, hs] at hr
  refine try_gives hr (fun _ => leave _) fun ⟨sx, w⟩ z ⟨hz, hw⟩ _ => ?_
  dsimp only at hz hw ⊢
  refine spec_bind (Pₘ := (· = w.to_slice)) ((spec_ok _).2 rfl) fun s3 e3 => ?_
  subst e3
  step as ⟨i9, h9⟩
  have h9 : i9.val = d.recordLen + 64 + 32 * (d.ρ.held i.val).length + 64 := by simp at h9; omega
  step as ⟨s5, e5, _⟩
  step as ⟨t, ht⟩
  rw [to_slice_val, ← bytes_inj, hw, e5, bytes_drop, h9] at ht
  cases t
  · rw [need_neg (by simpa using ht)]; exact (spec_ok _).2 rfl
  rw [need_pos (ht.1 rfl), if_pos rfl]
  refine spec_bind (digest_spec C hg.row) fun a ha' => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i10, h10⟩
  step as ⟨u, eu, _⟩
  step as ⟨b1, hb⟩
  rw [eu, slice_eq_part _ _ _ 64 (by omega), to_slice_val, ← bytes_inj, bytes_part, ha', er] at hb
  rw [if_pos (hb.2 eb.symm)]
  exact (spec_ok _).2 (signer_spec hg hk i hz)
end Refine.RimeEarned.Pieces.Rec
