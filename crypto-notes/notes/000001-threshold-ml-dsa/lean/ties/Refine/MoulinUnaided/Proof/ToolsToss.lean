import Refine.MoulinUnaided.Proof.ToolsCoins
/-! # src/toss.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] (w : Wide) {c : coins.Coins} {C : Coins} {n : channel.Channel} {ch : Chan} {L : channel.Landed} {l : Landed}

omit X in
theorem le_64 (y : Bytes) (h : y.length = 64) : le 64 (Nat.ofDigits 256 (y.map Fin.val)) = y := by
  have lt := ofDigits_lt (B := 256) (l := y.map Fin.val) (by simp)
  rw [List.length_map, h] at lt
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => Fin.ext ?_
  have := ofDigits_at (B := 256) (l := y.map Fin.val) (by simp) i (by simpa using h2)
  simp only [le, pack, List.getElem_ofFn, Nat.mod_eq_of_lt lt, Nat.ofDigits_singleton, Fin.val_ofNat]
  simpa using this
omit X in
theorem check_iff {a : Abort} {p : Prop} {b : Bool} (h : p ↔ b = true) : check a p = if b then .ok () else .error a := by
  rw [check]; exact if_congr h rfl rfl
/-- The number that bytes write, low end first. -/
def numberOf (y : List U8) : ℕ := Nat.ofDigits 256 (nats y)
omit X in
theorem number_take {y : List U8} {k : ℕ} (hk : k < y.length) : numberOf (y.take (k + 1)) = numberOf (y.take k) + 256 ^ k * y[k]!.val := by
  rw [List.take_succ_eq_append_getElem hk, getElem!_pos y k hk]
  simp only [numberOf, nats, List.map_append, Nat.ofDigits_append, List.length_map, List.length_take, min_eq_left hk.le,
    List.map_cons, List.map_nil, Nat.ofDigits_singleton]
theorem add_bytes (a : Array U8 64#usize) {y : Slice U8} (hy : y.val.length = 64) :
    toss.add a y ⦃ b => numberOf b.val ≡ numberOf a.val + numberOf y.val [MOD 256 ^ 64] ⦄ := by
  have la : a.val.length = 64 := by simp
  refine index_loop _ (fun k (s : Array U8 64#usize × U32) => s.2.val ≤ 1 ∧ (∀ j, k ≤ j → s.1.val[j]! = a.val[j]!) ∧
    numberOf (s.1.val.take k) + 256 ^ k * s.2.val = numberOf (a.val.take k) + numberOf (y.val.take k)) _ _ 64#usize _ (by simp)
    ⟨by simp, fun _ _ => rfl, rfl⟩ ?_ ?_
  · rintro k it it' ⟨s, c⟩ hk e ⟨hc, same, sum⟩
    have hk : k.val < 64 := hk
    have ls : s.val.length = 64 := by simp
    dsimp only at hc same sum
    simp only [toss.add_loop.body, e, plumb, slice_at y (show k.val < _ by omega)]
    refine spec_bind (Array.index_usize_spec s k (by simpa using hk)) fun u eu => ?_
    rw [← getElem!_pos s.val, same k le_rfl] at eu
    have b1 : u.val < 256 := u.hBounds
    have b2 : (y.val[k.val]!).val < 256 := (y.val[k.val]!).hBounds
    refine spec_bind (U32.add_spec (by scalar_tac)) fun i hi => spec_bind (U32.add_spec (by scalar_tac)) fun t ht => ?_
    have ht : t.val = c.val + (u.val + (y.val[k.val]!).val) := by scalar_tac
    refine spec_bind (Array.update_spec s k _ (by simpa using hk)) fun s' es => ?_
    step as ⟨c', ec⟩
    have ec : c'.val = t.val / 256 := by rw [ec, Nat.shiftRight_eq_div_pow]
    have low : (UScalar.cast .U8 t).val = t.val % 256 := by simp [UScalar.cast_val_eq]
    refine ⟨_, rfl, by dsimp only; omega, fun j hj => ?_, ?_⟩
    · rw [← same j (by omega), es]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show k.val ≠ j by omega)]
    · have front : s'.val.take k = s.val.take k := by rw [es]; simp [List.take_set_of_le]
      have here : s'.val[k.val]! = UScalar.cast .U8 t := by rw [es]; simp [hk]
      dsimp only
      rw [number_take (by simp [hk]), number_take (by omega), number_take (by omega), front, here, low, ec, ← eu, pow_succ]
      have := Nat.div_add_mod t.val 256
      nlinarith [congrArg (256 ^ k.val * ·) this, congrArg (256 ^ k.val * ·) ht]
  · rintro it it' ⟨s, c⟩ e ⟨-, -, sum⟩
    simp only [toss.add_loop.body, e, plumb]
    refine spec.ret ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp), List.take_of_length_le (by simp [hy])] at sum
    rw [← sum]; exact (Nat.add_mul_mod_self_left _ _ _).symm
omit X in
theorem number_bytes (y : List U8) : Nat.ofDigits 256 ((bytes y).map Fin.val) = numberOf y := by
  simp [numberOf, bytes, nats, byte, Function.comp_def]
theorem draw_one_spec (hn : ChannelIs n ch) (hp : ch.party) (h : CoinsIs c C) (t : toss.Tosses) (few : t.openings.val.length ≤ 8)
    {i : U8} (hi : i.val ≤ 9) (y : alloc.vec.Vec U8) (hy : y.val.length ≤ 2 ^ 12) : toss.Tosses.draw_one t n c i y ⦃ r =>
      match C.key .early with
      | none => r = (.Err .OutOfTurn, t, y)
      | some k => let f (s : String) := (calls.prf k (purpose "draw") [ascii s, le 2 i.val]).first 64
        r.1 = .Ok () ∧ bytes r.2.2.val = bytes y.val ++
            commit calls ch.sid (ch.parties.number ch.place) (tossName i.val) (f "piece") (f "toss-rnd") ∧
          ∃ v, r.2.1 = { t with openings := v } ∧ owned v.val = owned t.openings.val ++ [f "toss-rnd"] ⦄ := by
  have := usize_big
  have num : (UScalar.cast .U16 i).val = i.val := by simp
  simp only [toss.Tosses.draw_one, plumb]
  refine spec_bind (early_spec h (s := "piece") (by decide) _) fun r hr => ?_
  cases e : C.key .early with
  | none =>
    rw [Coins.stream, e] at hr
    match r, hr with
    | .Err _, rfl => simp only [branch_err, residual_err, plumb]; exact spec.ret rfl
  | some k =>
    rw [Coins.stream, e, num] at hr
    match r, hr with
    | .Ok _, rfl =>
      simp only [branch_ok, plumb]
      refine spec_bind (stream_bytes (yields_opened _) 64#usize) ?_
      rintro ⟨a, _⟩ ⟨ha, -⟩
      simp only [plumb]
      refine spec_bind (early_spec h (s := "toss-rnd") (by decide) _) fun r hr => ?_
      rw [Coins.stream, e, num] at hr
      match r, hr with
      | .Ok _, rfl =>
        obtain ⟨x, ex, hx⟩ := whole_array a
        simp only [branch_ok, plumb, ex]
        refine spec_bind (commit_spec (e := .Toss i) (fun _ z => by cases z; exact hi) hn.are (hn.place ▸ (hn.keys hp).1) x
          (by simp [hx]) (yields_opened _)) ?_
        rintro ⟨⟨cm, op⟩, _⟩ ⟨h1, h2⟩
        have lc : cm.val.length = 128 := by simpa [commit, veil, xor, first_length, hx] using congrArg List.length h2
        simp only [plumb]
        step as ⟨y', ey⟩
        · simp [lc]; omega
        refine spec_bind (alloc.vec.Vec.push_spec t.openings op (by omega)) fun v ev => spec.ret ?_
        rw [hx, ha, hn.sid, hn.place] at h2
        exact ⟨rfl, by simpa [ey, titleOf] using h2, v, rfl, by simpa [owned, ev] using h1⟩

include w
theorem tosses_draw {t a k} (hn : ChannelIs n ch) (hp : ch.party) (h : CoinsIs c C) (ht : TossesIs ch t a k [] none) (hk : a + k ≤ 5) :
    toss.Tosses.draw t n c ⦃ r => Ends (fun y z => bytes y.val = z.1 ∧ y.val.length = 128 * k ∧ z.2.length = k ∧
      TossesIs ch r.2 a k z.2 none) r.1 (tossing calls ch C (List.range' a k)) ⦄ := by
  obtain ⟨t1, t2, t3, -, -⟩ := ht
  have t3 : t.openings.val = [] := by simpa [owned] using t3
  cases e : C.key .early with
  | none =>
    unfold toss.Tosses.draw
    refine spec_bind (Pₘ := fun y => y = (t, alloc.vec.Vec.new U8, decide (k = 0))) ?_ ?_
    · refine index_loop _ (fun j y => y = (t, alloc.vec.Vec.new U8, decide (j = 0))) _ _ t.count _ (by simp) rfl ?_ ?_
      · rintro j it it' _ hj en rfl
        simp only [toss.Tosses.draw_loop.body, en, plumb]
        refine spec_bind (U8.add_spec (by scalar_tac)) fun i hi => ?_
        refine spec_bind (draw_one_spec hn hp h t (by simp [t3]) (i := i) (by scalar_tac) _ (by simp)) fun r hr => ?_
        rw [e] at hr
        subst hr
        simp only [plumb, core.result.Result.is_ok]
        exact spec.ret ⟨_, rfl, by simp⟩
      · rintro it it' _ en rfl
        simp only [toss.Tosses.draw_loop.body, en, plumb]
        exact spec.ret ⟨_, rfl, by rw [t2]⟩
    rintro _ rfl
    simp only [plumb]
    rcases k with _ | k
    · simp [check_eq, branch_ok, tossing, Ends, TossesIs, t1, t2, t3, owned, pure, Except.pure, Bind.bind, Except.bind]
    · simp [check_eq, branch_err, residual_err, tossing, Ends, Coins.bytes, Coins.stream, e, due, List.range'_succ, pure,
        Except.pure, Bind.bind, Except.bind, Functor.map, Except.map]
  | some key =>
    let f (s : String) (i : ℕ) := (calls.prf key (purpose "draw") [ascii s, le 2 i]).first 64
    let cm (i : ℕ) := commit calls ch.sid (ch.parties.number ch.place) (tossName i) (f "piece" i) (f "toss-rnd" i)
    have lc (i) : (cm i).length = 128 := by simp [cm, f, commit, veil, xor, first_length]
    have model (l : List ℕ) : tossing calls ch C l = .ok (l.flatMap cm, l.map (f "toss-rnd")) := by
      have (l : List ℕ) : l.mapM (fun ι => do
          let piece ← C.bytes calls .early "piece" ι []; let rnd ← C.bytes calls .early "toss-rnd" ι []
          pure (commit calls ch.sid (ch.parties.number ch.place) (tossName ι) piece rnd, rnd)) =
          Except.ok (l.map fun i => (cm i, f "toss-rnd" i)) := by
        induction l with
        | nil => rfl
        | cons i l ih => rw [List.mapM_cons, ih]; simp only [Coins.bytes, Coins.stream, e]; rfl
      rw [tossing, this]; simp [ok_bind, List.flatMap_map, pure, Except.pure]
    rw [model]
    unfold toss.Tosses.draw
    let I (j : ℕ) (y : toss.Tosses × alloc.vec.Vec U8 × Bool) := y.2.2 = true ∧ bytes y.2.1.val = (List.range' a j).flatMap cm ∧
      ∃ v, y.1 = { t with openings := v } ∧ owned v.val = (List.range' a j).map (f "toss-rnd")
    refine spec_bind (Pₘ := I k) ?_ ?_
    · refine index_loop _ I _ _ t.count _ (by simp) ⟨rfl, rfl, _, rfl, by simp [owned, t3]⟩ ?_ ?_
      · rintro j it it' ⟨_, y, _⟩ hj en ⟨rfl, hy, v, rfl, hv⟩
        have lv : v.val.length = j.val := by simpa [owned] using congrArg List.length hv
        have ly : y.val.length = 128 * j.val := by simpa [flatMap_length lc] using congrArg List.length hy
        simp only [toss.Tosses.draw_loop.body, en, plumb]
        refine spec_bind (U8.add_spec (by scalar_tac)) fun i hi => ?_
        have hi : i.val = a + j.val := by scalar_tac
        refine spec_bind (draw_one_spec hn hp h _ (by dsimp only; omega) (i := i) (by omega) y (by omega)) ?_
        rintro ⟨r, t', y'⟩ hr
        rw [e, hi] at hr
        obtain ⟨rfl, h1, v', rfl, h2⟩ := hr
        simp only [plumb, core.result.Result.is_ok]
        refine spec.ret ⟨_, rfl, rfl, ?_, v', rfl, ?_⟩ <;> rw [List.range'_concat]
        · rw [h1, List.flatMap_append, ← hy]; simp [cm, f]
        · rw [h2, List.map_append, ← hv]; simp [f]
      · rintro it it' y en hy
        simp only [toss.Tosses.draw_loop.body, en, plumb]
        exact spec.ret ⟨_, rfl, t2 ▸ hy⟩
    rintro ⟨_, y, _⟩ ⟨rfl, hy, v, rfl, hv⟩
    simp only [plumb, check_eq, if_true, branch_ok]
    exact spec.ret ⟨hy, by simpa [flatMap_length lc] using congrArg List.length hy, by simp, t1, t2, hv,
      fun z hz => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hz; exact first_length _ _, nofun⟩
omit X w in
theorem entry_same (r en src dst ps j) : (plain r en src dst).entryOf ps j = en := by simp [Field.entryOf, plain]
theorem tosses_keep {t a k rnds old fs src dst} {i : Usize} (ht : TossesIs ch t a k rnds old) (hl : Heard ch fs L l)
    (hf : fs[i.val]? = some (commitments k src dst)) (read : ch.party → (commitments k src dst).ReadBy ch.parties ch.place) :
    toss.Tosses.keep t L i ⦃ t' => TossesIs ch t' a k rnds (some (l, i.val)) ⦄ := by
  obtain ⟨hL, ⟨ep, formed⟩, rfl⟩ := hl
  obtain ⟨hi, ef⟩ := List.getElem?_eq_some_iff.1 hf
  have hi' : i.val < L.fields.val.length := hL.fields.size ▸ hi
  have side : sideOf (L.fields.val[i.val]!).from = src := by
    have := hL.fields.get hi'
    rw [ef] at this
    rw [getElem!_pos L.fields.val _ hi']; exact congrArg Field.src this
  have are : PartiesAre L.parties ch.parties := ⟨hL.parties.trans ep, ep ▸ hL.fine⟩
  simp only [toss.Tosses.keep, channel.Landed.impl.parties, channel.Landed.field, channel.Landed.senders, vec_at _ hi', to_vec_eq, plumb]
  refine spec_bind (common_spec w hL hi) fun y hy => spec_bind (places_spec are _) fun r hr => spec_bind (size_spec are _) fun m hm => ?_
  rw [side] at hr hm
  refine spec.ret ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, fun _ z => ?_⟩
  cases z
  refine ⟨src, dst, hf, ep, hy, ?_, by rw [hm, hr.2.2]; simp⟩
  have := ((formed i _ hf).1 read).1
  rw [← hy] at this
  simp only [Field.common, commitments, plain, len_flatMap] at this
  simpa [vec_mk, hm, Field.entryOf, len, Form.len, Form.bytes, mul_comm, mul_left_comm] using this
omit w in
theorem tosses_opening {t a k rnds x} (ht : TossesIs ch t a k rnds x) {i : U8} (hi : a ≤ i.val ∧ i.val - a < rnds.length) :
    toss.Tosses.opening t i ⦃ y => bytes y.val = rnds.getD (i.val - a) [] ⦄ := by
  obtain ⟨t1, -, t3, -⟩ := ht
  have len : t.openings.val.length = rnds.length := by rw [← t3]; simp [owned]
  simp only [toss.Tosses.opening, plumb, to_vec_eq]
  refine spec_bind (U8.sub_spec (by omega)) fun j hj => ?_
  have hj : (UScalar.cast .Usize j).val = i.val - a := by simp [hj.1, t1]
  rw [vec_at _ (by omega), plumb.2.2.2.2.2.1]
  refine spec.ret ?_
  rw [vec_mk, vec_deref, hj, ← t3, getElem!_pos _ _ (by omega)]
  simp [owned, show i.val - a < t.openings.val.length by omega]
omit X w in
theorem entry_length {i j f} (hf : l.fields[i]? = some f) (hl : f.Lists) (fits : Fits (f.common l.parties) (l.common.getD i []))
    (hj : j ∈ l.parties.places f.src) : (l.entry i j).length = len (f.entryOf l.parties j) := by
  have e : f.common l.parties = (l.parties.places f.src).flatMap (f.entryOf l.parties) := by
    unfold Field.Lists at hl; unfold Field.common; split at hl <;> simp_all
  have lt := List.idxOf_lt_length_of_mem hj
  have cl := cut_lengths (ns := (l.parties.places f.src).map fun k => len (f.entryOf l.parties k)) (y := l.common.getD i [])
    (by rw [fits.1, e, len_flatMap])
  have := congrArg (·[(l.parties.places f.src).idxOf j]?) cl
  simp only [List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem_idxOf, Option.map_some] at this
  simp only [Landed.entry, hf, List.getD_eq_getElem?_getD]
  obtain ⟨z, ez, hz⟩ := Option.map_eq_some_iff.1 this
  rw [← List.getD_eq_getElem?_getD (l := l.common), ez]; exact hz
/-- Field 0 of the reply l holds an opening of 64 bytes from each party that committed. -/
theorem tosses_open {t a k rnds l₀ i₀ fs f} (hn : ChannelIs n ch) (ht : TossesIs ch t a k rnds (some (l₀, i₀))) (hl : Heard ch fs L l)
    (hf : fs[0]? = some f) (hl' : f.Lists) (read : ch.party → f.ReadBy ch.parties ch.place)
    (open' : ∀ f₀ ∈ l₀.fields[i₀]?, ∀ j ∈ ch.parties.places f₀.src, j ∈ ch.parties.places f.src ∧ f.entryOf ch.parties j = [.bytes 64])
    {i : U8} (hi : a ≤ i.val ∧ i.val < a + k ∧ i.val ≤ 9) : toss.Tosses.open t n L i ⦃ r =>
      Ends (fun x z => coinOf x = z) r (toss calls ch.sid l₀ i₀ (i.val - a) l 0 i.val) ⦄ := by
  have := usize_big
  obtain ⟨t1, t2, -, -, t5⟩ := ht
  obtain ⟨src, dst, f₀, p₀, lst, llen, pls⟩ := t5 _ rfl
  obtain ⟨hL, ⟨ep, formed⟩, rfl⟩ := hl
  have fits := (formed 0 f hf).1 read
  have few := hn.fine.places src
  rw [← pls, List.length_range'] at few
  have short : t.listed.val.length ≤ Usize.max := t.listed.property
  dsimp only at f₀ p₀ lst
  let P (j : ℕ) := uncommit calls ch.sid (l₀.parties.number j) (tossName i.val)
    (((l₀.entry i₀ j).drop (128 * (i.val - a))).take 128) (l.entry 0 j) 64
  unfold toss.Tosses.open
  refine spec_bind (form_spec (by simp)) fun v hv => spec_bind (len_ok w
    (by simpa [hv] using (((sane_small (n := 128) (by norm_num)).1.len (n := 0) (by norm_num)).2.2 w).1) (by simp [hv, len, Form.len, Form.bytes])) fun size hs => ?_
  have hs : size.val = 128 := by simpa [hv, len, Form.len, Form.bytes] using hs
  let I (m : ℕ) (y : Array U8 64#usize × Bool) := (y.2 = true ↔ ∀ x ∈ (List.range' t.start.val m).map P, x.isSome) ∧
    (y.2 = true → numberOf y.1.val ≡ (((List.range' t.start.val m).map P).map fun x => Nat.ofDigits 256 ((x.getD []).map Fin.val)).sum
      [MOD 256 ^ 64])
  refine spec_bind (Pₘ := I t.places.val) ?_ ?_
  · refine index_loop _ I _ _ t.places _ (by simp) ⟨by simp, fun _ => show numberOf (Array.repeat 64#usize 0#u8).val ≡ 0 [MOD _] by
      rw [Array.repeat_val, numberOf, nats, List.map_replicate, show (0#u8).val = 0 from rfl, Nat.ofDigits_replicate_zero]⟩ ?_ ?_
    · rintro m it it' ⟨s, b⟩ hm e ⟨h1, h2⟩
      have top : 128 * (k * m.val + (i.val - a)) + 128 ≤ t.listed.val.length := by
        have : k * (m.val + 1) ≤ k * t.places.val := Nat.mul_le_mul_left k hm
        rw [llen, mul_assoc]; rw [Nat.mul_succ] at this; omega
      have mem : t.start.val + m.val ∈ ch.parties.places src := pls ▸ List.mem_range'_1.2 ⟨by omega, by omega⟩
      obtain ⟨o1, o2⟩ := open' _ f₀ _ mem
      have all : t.start.val + m.val ∈ ch.parties.places .all := by
        cases src <;> simp [Parties.places] at mem ⊢ <;> omega
      have small : t.start.val + m.val < 256 := by
        have := hn.fine.1; have := hn.fine.2.1; simp [Parties.places] at all; omega
      simp only [toss.Tosses.open_loop.body, e, plumb]
      refine spec_bind (Usize.mul_spec (by rw [t2]; omega)) fun i3 e3 => spec_bind (U8.sub_spec (by omega)) fun i4 e4 => ?_
      have e4 : (UScalar.cast .Usize i4).val = i.val - a := by simp [e4.1, t1]
      refine spec_bind (Usize.add_spec (by rw [e3, e4, t2]; omega)) fun i6 e6 => ?_
      have e6 : i6.val = k * m.val + (i.val - a) := by rw [← e4, ← t2, ← e3]; simpa using e6
      refine spec_bind (Usize.mul_spec (by rw [hs, e6]; omega)) fun pos ep' => spec_bind (Usize.add_spec (by omega)) fun pl epl => ?_
      have epl : pl.val = t.start.val + m.val := by simpa using epl
      rw [hs, e6] at ep'
      refine spec_bind (Usize.add_spec (by omega)) fun i7 e7 => ?_
      have e7 : i7.val = pos.val + 128 := by simpa [hs] using e7
      refine spec_bind (vec_range t.listed (by omega) (by omega)) fun y hy => ?_
      have ly : y.val.length = 128 := by
        have := congrArg List.length hy; simp at this; omega
      refine spec_bind (entry_spec w hL (i := 0#usize) (j := pl) hf hl' (ep ▸ fits.1) (by rw [ep, epl]; exact o1)) fun o ho => ?_
      refine spec_bind (open_spec (e := .Toss i) (fun _ z => by cases z; exact hi.2.2) hn.are (epl ▸ all) y o (k := 64#usize)
        (by simp) ly) ?_
      rintro ⟨piece, holds⟩ ⟨lp, hp⟩
      have ey : bytes y.val = ((l₀.entry i₀ (t.start.val + m.val)).drop (128 * (i.val - a))).take 128 := by
        have idx : (List.range' t.start.val t.places.val).idxOf (t.start.val + m.val) = m.val := by
          have := List.Nodup.idxOf_getElem (List.nodup_range' (s := t.start.val) (n := t.places.val)) m.val (by simpa using hm)
          rwa [List.getElem_range', one_mul] at this
        have each (j) : len ((commitments k src dst).entryOf ch.parties j) = 128 * k := by
          rw [commitments, entry_same]; simp [len, Form.len, Form.bytes, mul_comm]
        simp only [Landed.entry, f₀, each, show (commitments k src dst).src = src from rfl, p₀, ← pls, idx, cut_getD, ← lst]
        rw [hy, show i7.val - pos.val = 128 by omega, ep', List.map_const', List.take_replicate, List.sum_replicate,
          List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_replicate, List.drop_take, List.take_take, List.drop_drop]
        simp only [List.length_range', min_eq_left (show m.val ≤ t.places.val from le_of_lt hm), smul_eq_mul]
        congr 1
        · omega
        · congr 1; ring
      have hP : P (t.start.val + m.val) = if holds then some (bytes piece.val) else none := by
        rw [← hp, hn.sid, epl, ey, ho, epl, ← p₀]; rfl
      refine spec_bind (add_bytes s (y := piece.deref) (by simpa using lp)) fun s' hs' => spec.ret ⟨_, rfl, ?_, fun z => ?_⟩
      · simp only [List.range'_concat, List.map_append, List.mem_append, or_imp, forall_and, ← h1, Bool.and_eq_true]
        cases holds <;> simp [hP]
      · obtain ⟨rfl, rfl⟩ : b = true ∧ holds = true := by simpa using z
        simp only [List.range'_concat, List.map_append, List.sum_append, one_mul, List.map_cons, List.map_nil, hP, if_true,
          Option.getD_some, number_bytes, List.sum_singleton]
        exact hs'.trans (vec_deref piece ▸ (h2 rfl).add_right _)
    · rintro it it' y e hy
      simp only [toss.Tosses.open_loop.body, e, plumb]
      exact spec.ret ⟨_, rfl, hy⟩
  rintro ⟨s, b⟩ ⟨h1, h2⟩
  simp only [plumb, toss, f₀, Option.map_some, Option.getD_some, show (commitments k src dst).src = src from rfl, p₀, ← pls]
  simp only [P, p₀] at h1 h2
  rw [check_iff h1.symm]
  cases b
  · simp [check_eq, branch_err, residual_err, Ends, err_bind]
  · simp only [check_eq, if_true, branch_ok, plumb, ok_bind]
    refine spec.ret ?_
    show Coin.mk _ _ _ = Coin.mk _ _ _
    rw [hn.sid, ← le_64 (bytes s.val) (by simp), number_bytes, le, h2 rfl]
    simp [le]
omit w in
theorem coin_stream (t : toss.Coin) {i r : Usize} (h : i.val < 2 ^ 16 ∧ r.val < 2 ^ 16) :
    toss.Coin.stream t i r = ok (moulin_core.hash.opened 136#usize ((coinOf t).stream calls i.val r.val)) := by
  have one : (1#usize <<< 16#i32 : Result Usize) ⦃ r => r.val = 2 ^ 16 ⦄ := by
    step as ⟨a, ea⟩ <;> rcases System.Platform.numBits_eq with h | h <;> simp_all [Usize.size, Usize.numBits, Nat.shiftLeft_eq]
  obtain ⟨a, e, ea⟩ := spec_imp_exists one
  simp only [toss.Coin.stream, e, plumb, massert, show i < a by scalar_tac, show r < a by scalar_tac, if_true, answers.g_eq,
    show bytes labels.TOSS.val = purpose "toss" by unfold labels.TOSS; exact ascii_lit _ _]
  simp [parts, u16_le, Coin.stream, coinOf, show (UScalar.cast .U16 i).val = i.val by scalar_tac,
    show (UScalar.cast .U16 r).val = r.val by scalar_tac]
end Refine.MoulinUnaided.Wire
