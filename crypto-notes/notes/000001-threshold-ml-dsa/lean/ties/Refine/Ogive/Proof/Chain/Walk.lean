import Refine.Ogive.Proof.Chain.Slots
/-! # One place of a Flags request -/
noncomputable section
namespace Refine.Ogive.Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Rime.Tie (slice_index array_index vec_index)
variable [X : ogive.Ext] {φ : Fns}

/-- The state of the loop holds the walk z. -/
structure IsWalk (τ : Terms) (l : Listing) (s : ℕ) (c : chain.Chain) (out : alloc.vec.Vec U8) (used : Array U8 1#usize) (z : Walk) : Prop where
  chain : IsChain τ c ⟨z.ch, l.chain.far, z.places⟩
  out : bytes out.val = z.out ∧ out.val.length = (s + 7) / 8 + 32 * s + 1600 * l.slots
  used : (used.val[0]!).val = z.used ∧ z.used ≤ l.slots
omit X in
theorem tail_mut (a : Array U8 33#usize) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a { start := 1#usize } ⦃ s back => s.val = a.val.drop 1 ∧
      ∀ s' : Slice U8, s'.val.length = 32 → (back s').val = a.val.take 1 ++ s'.val ⦄ := by
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut]
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec _ _ (by simp)) ?_
  rintro ⟨s, back⟩ ⟨h1, -, h2⟩
  refine (spec_ok _).2 ⟨by simpa using h1, fun s' hs => ?_⟩
  have e : (back s').val = a.val.take 1 ++ s'.val := by rw [h2]; simp [List.setSlice!, hs, List.take_of_length_le hs.le]
  show (a.from_slice (back s')).val = _
  rw [Array.from_slice_val _ _ (by simp [e, hs]), e]
omit X in
theorem tail_at (a : Array U8 33#usize) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a { start := 1#usize } ⦃ s => s.val = a.val.drop 1 ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ a.to_slice (by simp)) fun s hs => by simpa using hs.1
omit X in
theorem marks_val (a b : U8) : (do let x ← Array.update (Array.repeat 2#usize 0#u8) 0#usize a; Array.update x 1#usize b)
    ⦃ r => nats r.val = [a.val, b.val] ⦄ := by
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  simp [hy, hx, nats, List.replicate]
/-- The keys that the next chain value reads. -/
theorem misses_spec (b : U8) (flag : Bool) (hb : b.val = flag.toNat) (misses : Array U8 64#usize) (m : U8) (hm : Mask m (flag = true)) :
    chain.choose (~~~m) (Array.repeat 64#usize 0#u8).to_slice misses.to_slice ⦃ s =>
      bytes (misses.from_slice s).val = if flag then bytes misses.val else zeros 64 ⦄ := by
  refine spec_mono (choose_spec _ hm.not _ _ (by simp)) fun s hs => ?_
  rw [Array.from_slice_val _ _ (by rw [hs]; split_ifs <;> simp), hs]
  cases flag
  · simp only [Bool.false_eq_true, not_false_eq_true, if_true, if_false, to_slice_val, Array.repeat_val]; exact bytes_zeros 64
  · simp

theorem walk_step (hX : Computes φ) {xg g xp p} {y : list.List} {l : Listing} (hg : IsGroup xg g) (hp : IsPool g.τ xp p)
    (link : Array U8 32#usize) (hl : Mid g.τ y l) (h2 : l.chain.far.length = 2) {s : ℕ} (hs : s ≤ 64) (keys slots : Usize)
    (hk : keys.val = (s + 7) / 8) (hsl : slots.val = (s + 7) / 8 + 32 * s) (m : Usize) (hm : m.val < s) (it it')
    (e : nextOf it = ok (some m, it')) (c picks out used) {z : Walk} (hz : IsWalk g.τ l s c out used z) (few : z.places.length < 2 ^ 10)
    {k : Usize} {pick : group.Pick} {P : Pick} {rest} (hpk : picks.val = (k, pick) :: rest) (hkl : k.val < l.attempts.length)
    (hP : IsPick g.τ pick P) :
    chain.bodies_loop1.body xg xp xg.terms.form xg.terms.row xg.terms.t xg.terms.n xg.terms.team xg.terms.blocks xg.did xg.gid xg.sid xg.ids xg.images xg.a
      xg.pk xg.tr xg.public xg.steering xg.sampler xg.scale xg.trials
      xp.gid xp.i xp.pid xp.set xp.places xp.at xp.toss xp.links xp.shares xp.attempts xp.next
      xp.common xp.kits xp.counter xp.link xp.taken
      link y.name y.pool y.d1 y.mu y.slots y.attempts y.step y.coin y.opened y.done y.stage keys slots it c picks out used ⦃ r => ∃ c' picks' out' used',
      r = cont (it', c', picks', out', used') ∧ picks'.val = rest ∧
      IsWalk g.τ l s c' out' used' (walk φ g p (bytes link.val) l s z ((k.val, P), m.val)) ⦄ := by
  have big := usize_big
  have w8 : y.slots.val = l.slots ∧ l.slots ≤ 8 := hl.slots
  have ha : List.Forall₂ (IsAttempt g.τ) y.attempts.val l.attempts := hl.attempts.1
  have h64 : l.attempts.length ≤ 64 := hl.attempts.2
  have hd : bytes y.opened.val = l.opened := hl.names.2.2.2.2.2.1
  have hf := hg.terms.form
  obtain ⟨⟨hch, hfar, hpl⟩, ⟨ho, lo⟩, hu, hu'⟩ := hz
  have lp := hpl.length_eq
  dsimp only at hch hfar hpl lp
  unfold chain.bodies_loop1.body
  simp only [e, bind_tc_ok, lift, full, full_mut, wiped_new]
  refine spec_bind (remove_spec' _ picks 0#usize (by simp [hpk])) ?_
  rintro ⟨⟨k', pick'⟩, picks'⟩ ⟨h1, hrest⟩
  simp only [hpk, show (0#usize).val = 0 from rfl, List.getElem_cons_zero, Prod.mk.injEq, List.eraseIdx_cons_zero] at h1 hrest
  obtain ⟨rfl, rfl⟩ := h1
  refine spec_bind (flag_spec (y := { y with chain := c }) hg hp ha k' hkl hP) fun b hb =>
    spec_bind (array_index _ _ (by simp)) fun u eu => spec_bind (shr7 _) fun i14 h14 => ?_
  replace eu : u.val = z.used := by rw [eu]; exact hu
  rw [sub8, eu, cast8 _ (by omega), w8.1] at h14
  replace h14 := h14.trans (sent_cases ⟨z.used, by omega⟩ ⟨l.slots, by omega⟩)
  unfold walk
  dsimp only at h14 ⊢
  generalize flagAt g p l k'.val P.c = flag at hb ⊢
  have es : (core.convert.num.FromU8Bool.from (decide (y.slots = 0#usize)) ||| i14).val =
      (decide (l.slots = 0 ∨ z.used < l.slots)).toNat := by
    rw [UScalar.val_or, h14]
    by_cases c0 : l.slots = 0
    · have : y.slots = 0#usize := by scalar_tac
      simp [this, c0, core.convert.num.FromU8Bool.from]
    · have : ¬ y.slots = 0#usize := by scalar_tac
      by_cases c1 : z.used < l.slots <;> simp [this, c0, c1, core.convert.num.FromU8Bool.from]
  generalize core.convert.num.FromU8Bool.from (decide (y.slots = 0#usize)) ||| i14 = sent at es ⊢
  have hs1 : 0 < l.slots → (decide (l.slots = 0 ∨ z.used < l.slots) = true ↔ z.used < l.slots) := fun h => by simp; omega
  generalize decide (l.slots = 0 ∨ z.used < l.slots) = on at es hs1 ⊢
  have es' : sent.val = if on = true then 1 else 0 := by rw [es]; cases on <;> rfl
  have hb' : b.val = if flag = true then 1 else 0 := by rw [hb]; cases flag <;> rfl
  refine spec_bind (body_pad_spec hX _ _ _ _ (by simp)) fun pad hpad => spec_bind (tail_mut pad) ?_
  rintro ⟨t, back⟩ ⟨ht, hback⟩
  refine spec_bind (chain_key_spec hX _ _ _ _ _ (by omega)) fun ky hky => spec_bind (xor_spec _ _ (by simp [ht])) fun t' ⟨lt', ht'⟩ => ?_
  have lt : t'.val.length = 32 := by simp only [Slice.length, ht] at lt'; simpa using lt'
  have e14 := hback t' lt
  generalize back t' = body at e14 ⊢
  rw [hch, hp.set.1, to_slice_val, hp.names.2.2.2.2, hf] at hpad
  rw [ht, bytes_drop, hpad, to_slice_val, hky, hf, hd, hb] at ht'
  refine spec_bind (array_index _ _ (by simp)) fun x0 hx0 => spec_bind (urem8 _) fun j hj => ?_
  have e0 : ((x0 ^^^ b) &&& 1#u8).val = (flag ^^ bitAt (bodyPad φ g.τ.form z.ch p.i p.taken) 0).toNat := by
    have : x0 = pad.val[0]! := by rw [hx0, e14]; have := pad.property; match pad.val, this with | a :: _, _ => rfl
    rw [UScalar.val_and, UScalar.val_xor, hb, ← hpad, bitAt, bytes_getD (by simp), this, getElem!_pos pad.val 0 (by simp)]
    exact low_cases (byte _) flag
  refine spec_bind (shl8 _ _ (by omega) (by rw [e0]; exact Bool.toNat_le _)) fun bit hbit => spec_bind (udiv8 _) fun i hi =>
    spec_bind (vec_index _ _ (by omega)) fun old hold => spec_bind (spread_spec _ es') fun mk hmk => spec_bind (urem8 _) fun j' hj' =>
    spec_bind (shl8 _ _ (by omega) (by simp)) fun one hone => spec_bind (udiv8 _) fun i' hi' =>
    spec_bind (index_set _ _ (by omega)) ?_
  rintro ⟨old', back1⟩ ⟨hold', hback1⟩
  refine spec_bind (spread_spec _ es') fun mk' hmk' => spec_bind (tail_at _) fun s9 h9 =>
    spec_bind (umul _ _ (by simp; omega)) fun i30 h30 => spec_bind (uadd _ _ (by simp at h30; omega)) fun i31 h31 =>
    spec_bind (uadd _ _ (by simp; omega)) fun i32 h32 => spec_bind (umul _ _ (by simp at h32 ⊢; omega)) fun i33 h33 =>
    spec_bind (uadd _ _ (by simp at h32 h33; omega)) fun i34 h34 => ?_
  replace h31 : i31.val = (s + 7) / 8 + 32 * m.val := by simp at h30; omega
  replace h34 : i34.val = (s + 7) / 8 + 32 * m.val + 32 := by simp at h32 h33; omega
  rw [hi', ← hi, ← hold] at hold'
  subst hold'
  have e9 := hback1 (old' ^^^ ((mk &&& one) &&& (old' ^^^ bit)))
  generalize back1 _ = v9 at e9 ⊢
  have l9 : v9.val.length = out.val.length := by simp [e9]
  have b9 : bytes v9.val = if on then putBit z.out m.val (flag ^^ bitAt (bodyPad φ g.τ.form z.ch p.i p.taken) 0) else z.out := by
    have := bit_write old' bit one mk (j := m.val % 8) (by omega) _ hmk (by rw [hbit, e0, hj]) (by rw [hone, hj']; simp)
    rw [e9, hi', modify_bytes _ _ (by omega) _ (fun y => if on then (if y.val.testBit (m.val % 8) = _ then y else
      .ofNat 256 (y.val ^^^ 2 ^ (m.val % 8))) else y) (by rw [this, hold, hi]), ho]
    cases on
    · simp only [Bool.false_eq_true, if_false]; exact List.modify_id ..
    · rfl
  refine spec_bind (window v9 i31 i34 (by omega) (by omega)) ?_
  rintro ⟨s10, back2⟩ ⟨h10, hback2⟩
  have l10 : s10.val.length = 32 := by rw [h10]; simp; omega
  replace h9 : s9.val = t'.val := by rw [h9, e14]; simp
  refine spec_bind (choose_spec _ hmk' _ _ (by rw [h9]; omega)) fun s11 h11 => ?_
  have l11 : s11.val.length = i34.val - i31.val := by rw [h11, h9]; split_ifs <;> omega
  have e11 := hback2 s11 l11
  generalize back2 s11 = v11 at e11 ⊢
  have lv : v11.val.length = out.val.length := by rw [e11]; simp [l11]; omega
  rw [h11, h10, h9] at e11
  have b11 := chosen (by omega) (by omega) (by omega) e11
  rw [b9, ht', h31] at b11
  replace b11 : bytes v11.val = if on then put (putBit z.out m.val (flag ^^ bitAt (bodyPad φ g.τ.form z.ch p.i p.taken) 0))
      ((s + 7) / 8 + 32 * m.val) (xor ((bodyPad φ g.τ.form z.ch p.i p.taken).drop 1)
        (chainKey φ g.τ.form (bytes link.val) l.opened k'.val flag.toNat)) else z.out := by rw [b11]; cases on <;> rfl
  refine spec_bind (far_keys_spec hX _ hf c hfar h2 _ hd _ (by omega) _) fun w4 h4 => spec_bind (show_spec hX _ _ _) fun shown hsh => ?_
  rw [to_slice_val, h4, hch, hf] at hsh
  have last (v : alloc.vec.Vec U8) (us : Array U8 1#usize) (o u) (hv : bytes v.val = o ∧ v.val.length = (s + 7) / 8 + 32 * s + 1600 * l.slots)
      (hus : (us.val[0]!).val = u ∧ u ≤ l.slots) : (do
        let misses ← chain.far_keys xg.terms.form c y.opened k' 0#u8
        let i ← chain.spread b
        let s15 ← chain.choose (~~~i) (Array.repeat 64#usize 0#u8).to_slice misses.to_slice
        let w5 ← chain.next xg.terms.form c.ch b (misses.from_slice s15).to_slice
        let a18 ← Array.update (Array.repeat 2#usize 0#u8) 0#usize b
        let a19 ← Array.update a18 1#usize sent
        let v10 ← alloc.vec.Vec.push c.places ({ k := k', pick := pick', «show» := shown, marks := a19 } : chain.Place)
        ok (cont (it', { c with ch := w5, places := v10 }, picks', v, us)) : Result (ControlFlow (Span × chain.Chain ×
          alloc.vec.Vec (Usize × group.Pick) × alloc.vec.Vec U8 × Array U8 1#usize) (chain.Chain × alloc.vec.Vec U8))) ⦃ r =>
        ∃ c' picks'' out' used', r = cont (it', c', picks'', out', used') ∧ picks''.val = rest ∧ IsWalk g.τ l s c' out' used'
          ⟨o, u, chainNext φ g.τ.form z.ch flag.toNat (if flag then farKeys φ g l k'.val 0 else zeros 64),
            z.places ++ [⟨k'.val, P, showing φ g.τ.form z.ch (farKeys φ g l k'.val 1), flag, on⟩]⟩ ⦄ := by
    refine spec_bind (far_keys_spec hX _ hf c hfar h2 _ hd _ (by omega) _) fun ms hms => spec_bind (spread_spec _ hb') fun mb hmb =>
      spec_bind (misses_spec b flag hb ms mb hmb) fun s15 h15 => spec_bind (next_spec hX _ _ _ _ (by simp)) fun ch' hch' => ?_
    rw [← bind_assoc_eq]
    refine spec_bind (marks_val b sent) fun mks hmks => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun pl hpl' =>
      (spec_ok _).2 ⟨_, _, _, _, rfl, hrest, ⟨?_, hfar, ?_⟩, hv, hus⟩
    · rw [hch', to_slice_val, h15, hms, hch, hf, hb]; rfl
    · show List.Forall₂ _ pl.val _
      rw [hpl']
      exact List.rel_append hpl (.cons ⟨rfl, hP, hsh, by rw [hmks, hb, es]⟩ .nil)
  split
  next pos =>
    have pos : 0 < l.slots := by scalar_tac
    refine spec_bind (slot_pad_spec hX _ _ _ _ _ (by simp)) fun sp ⟨hsp, lsp⟩ => ?_
    simp only [alloc.vec.Vec.deref_mut]
    refine spec_bind (response_spec (y := { y with chain := c }) hp ha k' hkl hP) fun pt ⟨hpt, lpt⟩ =>
      spec_bind (xor_spec _ _ (by simp only [Slice.length, deref_val, lpt]; exact lsp.le)) fun sx ⟨lsx, hsx⟩ =>
      spec_bind (slots_loop _ slots (by omega) v11 (by omega) (by omega) used hu (by omega) b flag hb ⟨sx⟩ (lsx.trans lsp)) fun v12 h12 =>
      spec_bind (array_index _ _ (by simp)) fun u' eu' => ?_
    replace eu' : u'.val = z.used := by rw [eu']; exact hu
    step as ⟨us, hus⟩
    rw [hch, hp.set.1, to_slice_val, hp.names.2.2.2.2, hf, hsh] at hsp
    rw [deref_val, hpt, show bytes (_ : Slice U8).val = _ from hsp] at hsx
    have fills : (0 < l.slots ∧ on = true ∧ flag = true) ↔ z.used < y.slots.val ∧ flag = true := by rw [hs1 pos, w8.1]; simp [pos]
    refine last v12 us _ _ ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [h12, b11, hsl, if_congr fills rfl rfl, vec_mk_val, hsx]; rfl
    · rw [← bytes_length, h12]
      split_ifs with c
      · rw [put_length (by simp only [bytes_length, vec_mk_val, show sx.val.length = 1600 from lsx.trans lsp]; omega), bytes_length]; omega
      · rw [bytes_length]; omega
    · have : (core.num.U8.wrapping_add u' (b &&& sent)).val = (z.used + (b.val &&& sent.val)) % 256 := by
        rw [core.num.U8.wrapping_add_val_eq, size_eq, eu', UScalar.val_and]; rfl
      simp only [hus, Array.set_val_eq]
      rw [Rime.Tie.get_set _ _ _ _ (by simp), if_pos (by simp), this, hb, es]
      cases flag <;> cases on <;> simp [pos] <;> omega
    · split_ifs with c
      · have := (hs1 pos).1 c.2.1; omega
      · exact hu'
  next zero =>
    have zero : ¬ 0 < l.slots := by scalar_tac
    refine last v11 used _ _ ⟨?_, by omega⟩ ⟨?_, ?_⟩
    · rw [b11, if_neg (c := 0 < l.slots ∧ _) (fun h => zero h.1)]
    · rw [hu, if_neg (fun h => zero h.1)]
    · rw [if_neg (fun h => zero h.1)]; exact hu'
end Refine.Ogive.Chain
