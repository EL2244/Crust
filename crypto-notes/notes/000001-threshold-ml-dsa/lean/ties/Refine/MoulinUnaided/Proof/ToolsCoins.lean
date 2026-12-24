import Refine.MoulinUnaided.Statement.Sessions
import Refine.MoulinUnaided.Proof.SignSteps
/-! # src/coins.rs and commitment.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] (w : Wide) {c : coins.Coins} {C : Coins} {n : channel.Channel} {ch : Chan} {L : channel.Landed} {l : Landed}

omit X in
theorem first_length (f : Stream) (k) : (f.first k).length = k := by simp [Stream.first]
omit X in
theorem vec_mk {T} (s : Slice T) : (⟨s⟩ : alloc.vec.Vec T).val = s.val := rfl
omit X in
theorem vec_slice {T} (v : alloc.vec.Vec T) : v.slice.val = v.val := rfl
omit X in
theorem vec_deref {T} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp
omit X in
/-- The steps that only wrap, unwrap or pass on a value. -/
theorem plumb : (∀ {T} (i : moulin_core.secret.Wipe T) (v : T), moulin_core.secret.Secret.new i v = ok v) ∧
    (∀ {T} (i : moulin_core.secret.Wipe T) (v : T), moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref i v = ok v) ∧
    (∀ {T} (i : moulin_core.secret.Wipe T) (v : T),
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut i v = ok (v, fun t => t)) ∧
    (∀ {T} (v : alloc.vec.Vec T), v.deref_mut = (v.slice, fun s => ⟨s⟩)) ∧ (∀ {α : Type} (x : α), Std.lift x = ok x) ∧
    (∀ {α β : Type} (x : α) (f : α → Result β), (ok x >>= f) = f x) ∧
    ∀ {α β γ : Type} (f : α → β → γ) a b, Std.uncurry f (a, b) = f a b :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => by simp, fun _ _ _ => rfl⟩
omit X in
theorem u16_le (x : U16) : bytes (core.num.U16.to_le_bytes x).val = le 2 x.val := by rw [u16_to_le, le_eq]
omit X in
theorem draw_label : bytes labels.DRAW.val = purpose "draw" := by unfold labels.DRAW; exact ascii_lit _ _
theorem CoinsIs.key (h : CoinsIs c C) {v : alloc.vec.Vec U8} {k} (e : bytes v.val = (C.key k).getD []) :
    (alloc.vec.Vec.len v = 64#usize ↔ C.key k ≠ none) ∧ ∀ y ∈ C.key k, bytes v.val = y := by
  have len : v.val.length = ((C.key k).getD []).length := by rw [← e]; simp
  cases t : C.key k with
  | none => rw [t] at len; exact ⟨by simp [UScalar.eq_equiv, len], nofun⟩
  | some y =>
    have := h.2.2.2.2 k y t
    rw [t] at len e
    exact ⟨by simp [UScalar.eq_equiv, len, this], fun _ z => Option.some.inj z ▸ e⟩
/-- A call that first tests that the key k is there. -/
theorem CoinsIs.guard (h : CoinsIs c C) {v : alloc.vec.Vec U8} {k} (e : bytes v.val = (C.key k).getD []) {α β : Type}
    {R : α → β → Prop} {g : Bytes → Except Abort β} {f : _ → Result (core.result.Result α Abort)}
    (yes : ∀ y, bytes v.val = y → f (.Continue ()) ⦃ r => Ends R r (g y) ⦄) (no : f (.Break (.Err .OutOfTurn)) = ok (.Err .OutOfTurn)) :
    (do let r ← error.check .OutOfTurn (alloc.vec.Vec.len v = 64#usize)
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        f cf) ⦃ r => Ends R r (due (C.key k) >>= g) ⦄ := by
  obtain ⟨a, b⟩ := h.key e
  refine checked _ _ (fun z => ?_) fun z => ?_
  · obtain ⟨y, t⟩ := Option.ne_none_iff_exists'.1 (a.1 (by simpa using z))
    rw [t]; exact yes y (b y t)
  · rw [no, show C.key k = none by simpa [a] using z]; exact spec.ret rfl

theorem coins_new (s : Slice U8) (f : Array U8 64#usize) :
    coins.Coins.new s f ⦃ c => CoinsIs c ⟨bytes s.val, bytes f.val, fun _ => none⟩ ⦄ := by
  simp only [coins.Coins.new, coins.erased, to_vec_eq, plumb]
  exact spec.ret ⟨fun _ e => ⟨rfl, by simpa [vec_mk] using e⟩, rfl, rfl, rfl, nofun⟩
theorem coins_none : coins.Coins.none ⦃ c => CoinsIs c .empty ⦄ := by
  simp only [coins.Coins.none, coins.erased, secret_new, bind_tc_ok]
  exact spec.ret ⟨nofun, rfl, rfl, rfl, nofun⟩
theorem nonce_spec (h : CoinsIs c C) (hs : C.st ≠ none) {t : task.Task} (ht : t.signers.val.length ≤ 2 ^ 16) :
    coins.Coins.nonce c t ⦃ y => C.nonce calls (partsOf t) = .ok (bytes y.val) ∧ y.val.length = 64 ⦄ := by
  obtain ⟨s, es⟩ := Option.ne_none_iff_exists'.1 hs
  obtain ⟨h1, h2⟩ := h.1 s es
  have lab : bytes labels.NONCE.val = purpose "nonce" := by unfold labels.NONCE; exact ascii_lit _ _
  unfold coins.Coins.nonce
  refine spec_bind (parts_spec ht) fun v hv => ?_
  refine spec_bind (Pₘ := fun r => Yields r (calls.prf C.hk (purpose "nonce") (s :: partsOf t))) ?_ fun r hr => ?_
  · have len : v.val.length = 6 ∨ v.val.length = 8 := by
      have := congrArg List.length hv
      cases e : t.resharing <;> simp [owned, partsOf, e] at this <;> simp [this]
    rw [← hv, ← h1, ← h2, ← lab]
    unfold coins.Coins.nonce_stream
    have at' (i : Usize) (hi : i.val < v.val.length) : v.deref.index_usize i = ok v.val[i.val]! := by
      simpa using slice_at v.deref (i := i) (by simpa using hi)
    rcases len with len | len
    · obtain ⟨a, b, c, d, e, f, ev⟩ : ∃ a b c d e f, v.val = [a, b, c, d, e, f] := by
        match v.val, len with | [a, b, c, d, e, f], _ => exact ⟨_, _, _, _, _, _, rfl⟩
      rw [if_pos (by simp [UScalar.eq_equiv, len])]
      simp (disch := simp [len]) only [plumb, at']
      exact spec_mono (answers.prf _ _ _) fun r hr => by simpa [parts, owned, ev] using hr
    · obtain ⟨a, b, c, d, e, f, g, h, ev⟩ : ∃ a b c d e f g h, v.val = [a, b, c, d, e, f, g, h] := by
        match v.val, len with | [a, b, c, d, e, f, g, h], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
      rw [if_neg (by simp [UScalar.eq_equiv, len])]
      simp (disch := simp [len]) only [plumb, at']
      exact spec_mono (answers.prf _ _ _) fun r hr => by simpa [parts, owned, ev] using hr
  refine spec_bind (stream_bytes hr 64#usize) ?_
  rintro ⟨a, _⟩ ⟨ha, -⟩
  simp only [plumb, to_vec_eq]
  exact spec.ret ⟨by rw [Coins.nonce, es]; exact congrArg Except.ok (by simpa [vec_mk] using ha.symm), by simp [vec_mk]⟩
theorem derived_spec {hk st} (h : bytes c.secret.val = hk ∧ bytes c.string.val = st) (sid : Array U8 64#usize) (s : Slice U8) :
    coins.Coins.derived c sid s ⦃ y => bytes y.val = (calls.prf hk (purpose "coins") [st, bytes sid.val, bytes s.val]).first 64 ⦄ := by
  have lab : bytes labels.COINS.val = purpose "coins" := by unfold labels.COINS; exact ascii_lit _ _
  unfold coins.Coins.derived
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  simp only [plumb]
  refine spec_bind (answers.prf _ _ _) fun r hr => spec_bind (stream_fill hr _) ?_
  rintro ⟨_, y⟩ ⟨-, hy⟩
  refine spec.ret (hy.trans ?_)
  rw [← h.1, ← h.2, ← lab, show v.slice.val.length = 64 by simp [vec_slice, hv.1]]
  simp [parts]
theorem derive_spec (h : CoinsIs c C) (hs : C.st ≠ none) (sid : Array U8 64#usize) :
    coins.Coins.derive c sid ⦃ c' => ∃ C', C.derive calls (bytes sid.val) = .ok C' ∧ CoinsIs c' C' ∧ ∀ k, C'.key k ≠ none ⦄ := by
  obtain ⟨s, es⟩ := Option.ne_none_iff_exists'.1 hs
  have h1 := h.1 s es
  simp only [coins.Coins.derive, coins.erased, plumb]
  refine spec_bind (derived_spec h1 sid _) fun a ha => spec_bind (derived_spec (c := { c with early := a }) h1 sid _) fun b hb => ?_
  refine spec_bind (derived_spec (c := { c with early := a, dither := b }) h1 sid _) fun d hd => ?_
  simp only [Array.val_to_slice, Array.make_val] at ha hb hd
  exact spec.ret ⟨⟨C.hk, none, fun k => some ((calls.prf C.hk (purpose "coins") [s, bytes sid.val, k.title]).first 64)⟩,
    by rw [Coins.derive, es]; rfl, ⟨nofun, ha, hb, hd, fun _ _ e => Option.some.inj e ▸ first_length _ _⟩, fun _ => nofun⟩
def keyOf' : coins.Key → Key | .Early => .early | .Dither => .dither | .Check => .check
theorem erase_spec (h : CoinsIs c C) (k) : coins.Coins.erase c k ⦃ c' => CoinsIs c' (C.erase (keyOf' k)) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h6 (j) : ∀ k, ∀ y ∈ (C.erase j).key k, y.length = 64 := fun k y e => by
    by_cases z : k = j
    · simp [Coins.erase, z] at e
    · exact h5 k y (by simpa [Coins.erase, z] using e)
  cases k <;> simp only [coins.Coins.erase, coins.erased, secret_new, bind_tc_ok] <;>
    exact spec.ret ⟨h1, by simpa [Coins.erase, keyOf'] using by first | exact h2 | rfl,
      by simpa [Coins.erase, keyOf'] using by first | exact h3 | rfl, by simpa [Coins.erase, keyOf'] using by first | exact h4 | rfl, h6 _⟩
theorem early_spec (h : CoinsIs c C) {step : Slice U8} {s : String} (hs : bytes step.val = ascii s) (i : U16) :
    coins.Coins.impl.early c step i ⦃ r => Ends (fun x f => x = moulin_core.hash.opened 136#usize f) r (C.stream calls .early s i.val []) ⦄ := by
  simp only [coins.Coins.impl.early, plumb]
  refine h.guard h.2.1 (fun y e => ?_) (residual_err _)
  simp only [answers.prf_eq, bind_tc_ok]
  refine spec.ret (congrArg _ ?_)
  simp [parts, e, hs, draw_label, u16_le]
theorem engine_spec (h : CoinsIs c C) (i : U16) :
    coins.Coins.engine c i ⦃ r => Ends KeyOf r (C.stream calls .early "engine" i.val []) ⦄ := by
  simp only [coins.Coins.engine, plumb]
  refine spec_bind (early_spec h (s := "engine") (by decide) i) fun r hr => ?_
  generalize C.stream calls .early "engine" i.val [] = z at hr
  match r, z, hr with
  | .Err _, .error _, e => simp only [branch_err, residual_err, bind_tc_ok]; exact spec.ret e
  | .Ok _, .ok f, rfl =>
    simp only [branch_ok, bind_tc_ok, engine.sample.Draws.fresh, LawfulMonad.bind_assoc]
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
    simp only [plumb, LawfulMonad.bind_assoc]
    refine spec_bind (stream_fill (yields_opened f) _) ?_
    rintro ⟨_, y⟩ ⟨-, hy⟩
    rw [show v.slice.val.length = 64 by simp [vec_slice, hv.1]] at hy
    simp only [plumb]
    exact spec.ret hy
theorem dither_spec (h : CoinsIs c C) {d : U16} (hd : d.val < 64) (dg : Array U8 64#usize) : coins.Coins.impl.dither c d dg ⦃ r =>
    Ends (fun x k => x.val = (List.range 4).map fun j => moulin_core.hash.opened 136#usize
      (calls.prf k (purpose "draw") [ascii "dither", le 2 (4 * d.val + j), bytes dg.val])) r (due (C.key .dither)) ⦄ := by
  have one (i : U16) : coins.Coins.dither_stream c i dg = ok (moulin_core.hash.opened 136#usize
      (calls.prf (bytes c.dither.val) (purpose "draw") [ascii "dither", le 2 i.val, bytes dg.val])) := by
    simp only [coins.Coins.dither_stream, plumb, answers.prf_eq]
    simp only [parts, draw_label, u16_le, Array.val_to_slice, Array.make_val, List.map_cons, List.map_nil, vec_deref]
    rfl
  simp only [coins.Coins.impl.dither, one, plumb]
  rw [← bind_pure (due (C.key .dither))]
  refine h.guard h.2.2.1 (fun y e => ?_) (residual_err _)
  step*
  simp_all [Ends, List.range_succ, pure, Except.pure]
theorem check_coins (h : CoinsIs c C) (dg : Array U8 64#usize) (v : Slice U8) : coins.Coins.impl.check c dg v ⦃ r =>
    Ends (fun x f => x = moulin_core.hash.opened 136#usize f) r (C.stream calls .check "check-rnd" 0 [bytes dg.val, bytes v.val]) ⦄ := by
  simp only [coins.Coins.impl.check, plumb]
  refine h.guard h.2.2.2.1 (fun y e => ?_) (residual_err _)
  simp only [answers.prf_eq, bind_tc_ok]
  refine spec.ret (congrArg _ ?_)
  simp only [parts, draw_label, Array.val_to_slice, Array.make_val, List.map_cons, List.map_nil, vec_deref, e]
  rfl

/-! ## Commitments -/
theorem print_val : commitment.FINGERPRINT = 64#usize := by unfold commitment.FINGERPRINT; rfl
theorem form_spec {k : Usize} (hk : k.val ≤ 2 ^ 20) : commitment.form k ⦃ v => formsOf v.val = [.bytes (64 + k.val)] ⦄ := by
  have := usize_big
  simp only [commitment.form, print_val, Std.lift, bind_tc_ok]
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i hi => spec_bind (vector_bytes i) fun v hv => spec.ret ?_
  simp [formsOf, alloc.slice.Slice.into_vec, hv, hi]
theorem opening_form_spec : commitment.opening_form ⦃ v => formsOf v.val = [.bytes 64] ⦄ := by
  simp only [commitment.opening_form, Std.lift, bind_tc_ok]
  exact spec_bind (vector_bytes _) fun v hv => spec.ret (by simp [formsOf, alloc.slice.Slice.into_vec, hv])
omit X in
theorem byte_xor (a b : U8) : byte (a ^^^ b) = .ofNat 256 ((byte a).val ^^^ (byte b).val) :=
  Fin.ext (by
    have : a.val ^^^ b.val < 256 := Nat.xor_lt_two_pow (n := 8) a.hBounds b.hBounds
    simp [byte, Nat.mod_eq_of_lt this])
variable {e : labels.Echo} (he : ∀ k, e = .Toss k → k.val ≤ 9)
include he
theorem expand_spec (i : U16) (rnd : Slice U8) {k : Usize} (hk : k.val ≤ 2 ^ 20) : commitment.expand n i e rnd k ⦃ y =>
    bytes y.val = (calls.g (purpose "commit") [bytes n.sid.val, le 2 i.val, titleOf e, bytes rnd.val]).first (64 + k.val) ⦄ := by
  have := usize_big
  have lab : bytes labels.COMMIT.val = purpose "commit" := by unfold labels.COMMIT; exact ascii_lit _ _
  simp only [commitment.expand, print_val, plumb]
  refine spec_bind (Usize.add_spec (by simp; omega)) fun m hm => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  refine spec_bind (title_spec he) fun t ht => spec_bind (answers.g _ _) fun r hr => spec_bind (stream_fill hr _) ?_
  rintro ⟨_, y⟩ ⟨-, hy⟩
  refine spec.ret (hy.trans ?_)
  rw [← ht, ← lab, ← u16_le, show v.slice.val.length = 64 + k.val by simpa [vec_slice, hv.1] using hm]
  simp [parts]
theorem commit_spec {ps} (hp : PartiesAre n.parties ps) (hj : n.place.val ∈ ps.places .all) (x : Slice U8) (hx : x.val.length ≤ 2 ^ 20)
    {s} {f : Stream} (hs : Yields s f) : commitment.commit n e x s ⦃ r => bytes r.1.2.val = f.first 64 ∧
      bytes r.1.1.val = commit calls (bytes n.sid.val) (ps.number n.place) (titleOf e) (bytes x.val) (f.first 64) ⦄ := by
  have := usize_big
  unfold commitment.commit
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v hv => ?_
  simp only [plumb, to_vec_eq]
  refine spec_bind (stream_fill hs _) ?_
  rintro ⟨_, rnd⟩ ⟨-, hr⟩
  rw [show v.slice.val.length = 64 by simp [vec_slice, hv.1]] at hr
  have hr : bytes rnd.val = f.first 64 := hr
  refine spec_bind (number_spec hp hj) fun i hi => spec_bind (expand_spec he i _ (k := x.len) (by simpa using hx)) fun y hy => ?_
  have hy : bytes y.val = (calls.g (purpose "commit") [bytes n.sid.val, ps.number n.place, titleOf e, f.first 64]).first
      (64 + x.val.length) := by rw [hy, Parties.number, ← hi, ← hr]; simp [vec_mk]
  have ly : y.val.length = 64 + x.val.length := by simpa [first_length] using congrArg List.length hy
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec U8 => z.val.length = y.val.length ∧ ∀ j, z.val[j]! =
    if 64 ≤ j ∧ j < 64 + x.val.length then y.val[j]! ^^^ x.val[j - 64]! else y.val[j]!) ?_ fun z hz => spec.ret ⟨hr, ?_⟩
  · refine index_loop _ (fun k (z : alloc.vec.Vec U8) => z.val.length = y.val.length ∧ ∀ j, z.val[j]! =
      if 64 ≤ j ∧ j < 64 + k then y.val[j]! ^^^ x.val[j - 64]! else y.val[j]!) _ _ x.len _ (by simp)
      ⟨rfl, fun j => (if_neg (by simp)).symm⟩ ?_ ?_
    · rintro k it it' z hk e ⟨z1, z2⟩
      have hk : k.val < x.val.length := by simpa using hk
      simp only [commitment.commit_loop.body, e, print_val, slice_at x hk, plumb]
      refine spec_bind (Usize.add_spec (by simp; omega)) fun m hm => ?_
      have hm : m.val = 64 + k.val := by simpa using hm
      rw [alloc.vec.Vec.index_mut_slice_index]
      refine spec_bind (alloc.vec.Vec.index_mut_usize_spec z m (by simp; omega)) ?_
      rintro ⟨u, back⟩ ⟨eu, rfl⟩
      refine spec.ret ⟨_, rfl, by simpa using z1, fun j => ?_⟩
      by_cases s : j = m.val
      · rw [s, if_pos (by omega), hm, Nat.add_sub_cancel_left, ← hm, ← (z2 m).trans (if_neg (by omega)), eu]
        simp [getElem!_pos z.val m.val (by omega), show m.val < z.val.length by omega]
      · rw [if_congr (show 64 ≤ j ∧ j < 64 + (k.val + 1) ↔ 64 ≤ j ∧ j < 64 + k.val by omega) rfl rfl, ← z2 j]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm s)]
    · intro it it' z e w
      simp only [commitment.commit_loop.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, by simpa using w⟩
  · rw [commit, veil, show (bytes x.val).length = x.val.length by simp, ← hy]
    refine List.ext_getElem (by simp [xor, hz.1, ly]) fun j h1 h2 => ?_
    have hj : j < z.val.length := by simpa using h1
    have := hz.2 j
    rw [getElem!_pos z.val j hj, getElem!_pos y.val j (by omega)] at this
    by_cases s : j < 64
    · rw [List.getElem_append_left (by simp; omega)]; simp [bytes, this, show ¬ 64 ≤ j by omega]
    · rw [if_pos (by omega), getElem!_pos x.val _ (by omega)] at this
      rw [List.getElem_append_right (by simp; omega)]
      simp [bytes, xor, this, byte_xor, ly, show 64 + (j - 64) = j by omega]
theorem open_spec {ps} (hp : PartiesAre n.parties ps) {j : Usize} (hj : j.val ∈ ps.places .all) (y rnd : Slice U8) {k : Usize}
    (hk : k.val ≤ 2 ^ 20) (hy : y.val.length = 64 + k.val) : commitment.open n j e y rnd k ⦃ r => r.1.val.length = k.val ∧
      uncommit calls (bytes n.sid.val) (ps.number j) (titleOf e) (bytes y.val) (bytes rnd.val) k =
        if r.2 then some (bytes r.1.val) else none ⦄ := by
  have := usize_big
  unfold commitment.open
  refine spec_bind (number_spec hp hj) fun i hi => spec_bind (expand_spec he i rnd hk) fun d hd => ?_
  rw [hi, ← Parties.number] at hd
  have ld : d.val.length = 64 + k.val := by simpa [first_length] using congrArg List.length hd
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec U8 => z.val = (List.range k.val).map fun j => d.val[64 + j]! ^^^ y.val[64 + j]!) ?_
    fun z hz => ?_
  · refine index_loop _ (fun m (z : alloc.vec.Vec U8) => z.val = (List.range m).map fun j => d.val[64 + j]! ^^^ y.val[64 + j]!) _ _ k _
      (by simp) rfl ?_ ?_
    · intro m it it' z hm e hz
      simp only [commitment.open_loop.body, e, print_val, plumb]
      refine spec_bind (Usize.add_spec (by simp; omega)) fun a ha => ?_
      have ha : a.val = 64 + m.val := by simpa using ha
      rw [vec_at d (by omega), bind_tc_ok]
      refine spec_bind (Usize.add_spec (by simp; omega)) fun b hb => ?_
      have hb : b.val = 64 + m.val := by simpa using hb
      rw [slice_at y (by omega), bind_tc_ok]
      exact spec_bind (alloc.vec.Vec.push_spec z _ (by simp [hz]; omega)) fun z' e' =>
        spec.ret ⟨_, rfl, by simp [e', hz, List.range_succ, ha, hb]⟩
    · intro it it' z e w
      simp only [commitment.open_loop.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, w⟩
  simp only [print_val, secret_deref, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine spec_bind (same_spec a b) fun s hs => spec.ret ⟨by simp [hz], ?_⟩
  have same : s = true ↔ (bytes d.val).take 64 = (bytes y.val).take 64 := by
    rw [hs, ha, hb]; simp only [bytes, ← List.map_take]
    exact ⟨fun e => congrArg _ (by simpa using e), fun e => by simpa using List.map_injective_iff.2 byte_injective e⟩
  rw [uncommit, veil, ← hd]
  simp only [show (bytes y.val).length = 64 + k.val by simpa using hy, true_and, ← same]
  refine if_congr Iff.rfl (congrArg some ?_) rfl
  refine List.ext_getElem (by simp [xor, hz, ld, hy]) fun m h1 h2 => ?_
  have hm : m < k.val := by simpa [hz] using h2
  simp [bytes, xor, hz, byte_xor, List.getElem?_eq_getElem (show 64 + m < d.val.length by omega),
    List.getElem?_eq_getElem (show 64 + m < y.val.length by omega)]
end Refine.MoulinUnaided.Wire
