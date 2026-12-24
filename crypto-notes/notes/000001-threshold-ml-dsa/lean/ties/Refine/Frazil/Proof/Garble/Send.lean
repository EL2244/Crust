import Refine.Frazil.Proof.Garble.Parts
import Refine.Frazil.Proof.Garble.Tables
import Refine.Frazil.Proof.Garble.Pure
import Refine.Frazil.Proof.Sources
/-! # Tables, bundles and rows of all attempts -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
open seed_engine (k.K)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
variable [X : Ext]


/-- The state of the code holds x. -/
structure Holding (x : Garbling) (sh : Share) (layer : Slice (Array U8 32#usize)) (made : items.Made) (fresh : Array U8 48#usize) : Prop where
  eq : x = ⟨sh, asKeys layer.val, x.source, made, bytes fresh.val⟩
  two : InTwo sh.group.profile
  me : sh.me.val < sh.group.profile.n.val
  keys : layer.val.length = sh.group.profile.n.val
  fit : FitMade sh.group.profile sh.me.val made
/-- The block, slot and owner of each seed that a holder reads for attempt a. -/
def wanted (p : Profile) (τ me a : ℕ) : List (ℕ × ℕ × ℕ) := if (rowPanel p τ a).testBit me then
  (rising (garblers p τ a)).flatMap fun g => [(seedAt a g, a % p.slots.val, 2 ^ g), (seedAt a g + 2, a % p.slots.val, 2 ^ g)] else []
def triple (w : sources.Want) : ℕ × ℕ × ℕ := (w.block.val, w.slot.val, w.owner.val)

omit X in
theorem wanted_length {p : Profile} (h : InTwo p) (τ me a : ℕ) :
    (wanted p τ me a).length = 2 * (late p + 1) * ((rowPanel p τ a).testBit me).toNat := by
  unfold wanted
  cases (rowPanel p τ a).testBit me
  · simp
  · rw [if_pos rfl, flatMap_len (n := 2) fun _ _ => rfl, (h.garblers τ a).2.1]; simp
omit X in
theorem pairs_get {α : Type} (u v : ℕ → α) : ∀ (l : List ℕ) (g : ℕ), g < l.length →
    (l.flatMap fun g => [u g, v g])[2 * g]? = some (u l[g]!) ∧ (l.flatMap fun g => [u g, v g])[2 * g + 1]? = some (v l[g]!)
  | _ :: _, 0, _ => by simp
  | _ :: l, g + 1, h => by simpa [Nat.mul_succ] using pairs_get u v l g (by simpa using h)
omit X in
/-- The seeds of garbler number g among elements that start with those of an attempt. -/
theorem seeds_get {p : Profile} {τ me a : ℕ} (F : ℕ × ℕ × ℕ → K) {l : List k.K} (hp : (rowPanel p τ a).testBit me)
    (h : (wanted p τ me a).map F <+: elsK l) {g : ℕ} (hg : g < (rising (garblers p τ a)).length) :
    let j := (rising (garblers p τ a))[g]!
    2 * g + 1 < l.length ∧ elK l[2 * g]! = F (seedAt a j, a % p.slots.val, 2 ^ j) ∧
      elK l[2 * g + 1]! = F (seedAt a j + 2, a % p.slots.val, 2 ^ j) := by
  obtain ⟨rest, e⟩ := h
  rw [wanted, if_pos hp, List.map_flatMap] at e
  obtain ⟨a1, a2⟩ := pairs_get (fun j => F (seedAt a j, a % p.slots.val, 2 ^ j)) (fun j => F (seedAt a j + 2, a % p.slots.val, 2 ^ j)) _ g hg
  have b2 := (List.getElem?_eq_some_iff.1 a2).1
  simp only [List.map_cons, List.map_nil] at e
  have c1 := (List.getElem?_append_left (l₂ := rest) (Nat.lt_of_succ_lt b2)).trans a1
  have c2 := (List.getElem?_append_left (l₂ := rest) b2).trans a2
  rw [e] at c1 c2
  have ll : 2 * g + 1 < l.length := by simpa [elsK] using (List.getElem?_eq_some_iff.1 c2).1
  refine ⟨ll, ?_, ?_⟩
  · simpa [elsK, show 2 * g < l.length by omega] using c1
  · simpa [elsK, ll] using c2

theorem want_spec (W : Words64) {p : Profile} (h : InTwo p) {me} (made : items.Made) (hm : FitMade p me made) (a : Usize)
    (wants : alloc.vec.Vec sources.Want) (ha : a.val < made.order.attempts.val) (hw : wants.val.length < 2 ^ 30)
    (hp : (rowPanel p made.order.turn.val a.val).testBit me) :
    garble.want p made a wants ⦃ r => r.val.map triple = wants.val.map triple ++ wanted p made.order.turn.val me a.val ⦄ := by
  have := big W
  have := h.sizes
  obtain ⟨o1, -, -, -, o2⟩ := hm.order
  rw [if_neg h.2] at o2
  obtain ⟨g1, g2, -⟩ := h.garblers made.order.turn.val a.val
  have k1 : a.val < made.kits.val.length := by rw [hm.kits.1, madeKits, if_neg h.2]; exact ha
  unfold garble.want
  step with garblers_all W _ _ h.1 as ⟨G, hG⟩
  step as ⟨all, hall⟩
  rw [hG] at hall
  have la : all.val.length = late p + 1 := by rw [← nats_length, hall, g2]
  rw [wanted, if_pos hp, ← hall, flat_by_index]
  unfold garble.want_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec sources.Want) => r.val.length = wants.val.length + 2 * k ∧ r.val.map triple = wants.val.map triple ++
    (List.range k).flatMap fun i => [(seedAt a.val (nats all.val)[i]!, a.val % p.slots.val, 2 ^ (nats all.val)[i]!),
      (seedAt a.val (nats all.val)[i]! + 2, a.val % p.slots.val, 2 ^ (nats all.val)[i]!)]) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro g it it' r hg nx ⟨a1, a2⟩
    have hg : g.val < all.val.length := by simpa using hg
    simp only [garble.want_loop.body, nx, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨i, hi⟩
    have il : i.val < p.n.val := hi ▸ lt_of_nats (fun _ m => rising_lt g1 (hall ▸ m)) hg
    step with Sources.seed_spec W a i (by omega) (by omega) as ⟨b, hb⟩
    step as ⟨k, hk⟩
    step as ⟨i', hi'⟩
    obtain rfl : i' = i := by rw [hi, hi']
    step as ⟨o, ho⟩
    have ho : o.val = 2 ^ i'.val := by
      rw [ho, Nat.one_shiftLeft, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by simp; omega))
    step as ⟨r1, h1⟩
    have : b.val < 2 ^ 40 := by rw [hb, seedAt, kitAt]; omega
    step as ⟨b2, hb2⟩
    have l1 : r1.val.length = r.val.length + 1 := by simp [h1]
    step as ⟨r2, h2⟩
    refine ⟨_, rfl, by simp [h2, h1]; omega, ?_⟩
    rw [h2, h1, range_snoc, ← List.append_assoc, ← a2, nats_get _ hg, ← hi]
    simp [triple, hb, hb2, ho, hk, (hm.kits.2 _ k1).2]
  · rintro it it' r nx a
    simp only [garble.want_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using a.2⟩
theorem wants_spec (W : Words64) {p : Profile} (h : InTwo p) (me : Usize) (made : items.Made) (hm : FitMade p me.val made) (hme : me.val < 32) :
    garble.wants p made me ⦃ r room => room.val ≤ 2 ^ 22 ∧
      r.val.map triple = (List.range made.order.attempts.val).flatMap (wanted p made.order.turn.val me.val) ⦄ := by
  have := big W
  have := h.sizes
  obtain ⟨o1, -, -, -, o2⟩ := hm.order
  rw [if_neg h.2] at o2
  have la := hm.attempts.1
  unfold garble.wants garble.wants_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec sources.Want × Usize) => s.2.val ≤ 2 ^ 15 * k ∧ s.1.val.length ≤ 22 * k ∧
    s.1.val.map triple = (List.range k).flatMap (wanted p made.order.turn.val me.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' ⟨r, room⟩ ha nx ⟨a1, a2, a3⟩
    have ha : a.val < made.order.attempts.val := by simpa [la] using ha
    dsimp only at a1 a2 a3
    simp only [garble.wants_loop.body, nx, bind_tc_ok]
    step with row_panel_all W _ _ h.1 as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have e := bit_val h1 h2
    rw [hi] at e
    have l : (if i2 = 1#u32 then garble.want p made a r else ok r) ⦃ y =>
        y.val.map triple = r.val.map triple ++ wanted p made.order.turn.val me.val a.val ⦄ := by
      cases c : (rowPanel p made.order.turn.val a.val).testBit me.val <;> rw [c] at e
      · rw [if_neg (by intro d; simp [d] at e)]; simp [wanted, c]
      · rw [if_pos (UScalar.eq_of_val_eq e)]; exact want_spec W h made hm a r ha (by omega) c
    step with l as ⟨y, hy⟩
    step with garble_bytes_spec W h made.order.turn a me (by omega) (by omega) hme as ⟨s, hs⟩
    have := h.sent_lt made.order.turn.val a.val me.val
    step as ⟨room', hr⟩
    have ly := congrArg List.length hy
    have lw := wanted_length h made.order.turn.val me.val a.val
    have : (wanted p made.order.turn.val me.val a.val).length ≤ 22 := by
      rw [lw]; cases (rowPanel p made.order.turn.val a.val).testBit me.val <;> simp; omega
    simp only [List.length_map, List.length_append] at ly
    exact ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, by rw [hy, a3, range_snoc]⟩
  · rintro it it' ⟨r, room⟩ nx ⟨a1, -, a3⟩
    simp only [garble.wants_loop.body, nx, bind_tc_ok]
    simp only [vec_len_val, la] at a1 a3
    exact (spec_ok _).2 ⟨_, rfl, show room.val ≤ _ by omega, a3⟩

omit X in
theorem rows_length (x : Garbling) (h : InTwo x.p) (hm : FitMade x.p x.me x.made) {a} (ha : a < x.made.order.attempts.val) :
    (x.rows a).length = rowBytes x.p := by
  have k1 : a < x.made.kits.val.length := by rw [hm.kits.1, madeKits, if_neg h.2]; exact ha
  have : ∀ (l : List ℕ) (t : ℕ → Tape) (r : Bytes), (l.foldl (fun r l => under (t l) r) r).length = r.length := fun l t => by
    induction l with
    | nil => simp
    | cons _ _ ih => intro r; simp [ih]
  rw [Garbling.rows, this, Garbling.terms, flatMap_len (n := 32 * (late x.p + 1)) fun _ _ => by
    rw [flatMap_len (n := 32) fun _ _ => by simp, Garbling.garblers, (h.garblers _ _).2.1]]
  simp [k1, (hm.kits.2 _ k1).1.bits.1, rowBytes]; ring
omit X in
theorem sent_length (x : Garbling) (h : InTwo x.p) (hm : FitMade x.p x.me x.made) (hme : x.me < x.p.n.val) {a b}
    (ha : a < x.made.order.attempts.val) (e : b ∈ x.sent a) : b.length = garbleBytes x.p x.made.order.turn.val a x.me := by
  have lr := rows_length x h hm ha
  unfold Garbling.sent Garbling.garblers Garbling.panel at e
  unfold garbleBytes
  split at e <;> rename_i c
  · obtain ⟨⟨T, keys⟩, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨s1, s2, -⟩ := tables_sizes h e1
    have lb : ∀ b, (x.bundle a b).length = 32 * (x.p.n.val - 1) := fun b => by
      rw [Garbling.bundle, bundled, under_len, flatMap_len (n := 32) fun _ _ => by simp [partOf, short], List.length_erase_of_mem (by simpa)]; simp
    rw [if_pos c, if_pos ((h.garblers _ _).2.2.2 _ c)]
    simp only [List.length_append, s1, lb, garbledBytes]
    rw [flatMap_len (n := 32 * (late x.p + 1)), List.length_zipIdx, s2, rowBytes]
    · ring_nf
    · intro k hk
      have := (List.mem_zipIdx hk).2.1
      rw [coverRow, under_len, chunk_len]
      rw [lr, rowBytes, Nat.mul_right_comm 32 (cells x.p)]
      exact Nat.mul_le_mul_left _ (show k.2 + 1 ≤ cells x.p by omega)
  · obtain rfl := Option.some.inj e
    rw [if_neg c]
    split <;> simp [lr]

variable {x : Garbling} {sh : Share} {layer : Slice (Array U8 32#usize)} {made : items.Made} {fresh : Array U8 48#usize}
omit X in
theorem Holding.rows (H : Holding x sh layer made fresh) {a} (ha : a < made.order.attempts.val) : (x.rows a).length = rowBytes sh.group.profile := by
  rw [H.eq]; exact rows_length _ H.two H.fit ha
omit X in
theorem Holding.sent (H : Holding x sh layer made fresh) {a b} (ha : a < made.order.attempts.val) (e : x.sent a = some b) : b.length < 2 ^ 15 := by
  rw [H.eq] at e
  exact (sent_length ⟨sh, asKeys layer.val, x.source, made, bytes fresh.val⟩ H.two H.fit H.me ha e).trans_lt (H.two.sent_lt ..)
omit X in
theorem Holding.sizes (H : Holding x sh layer made fresh) {a T} (e : x.ownTables a = some T) :
    T.1.length = tableBytes sh.group.profile ∧ T.2.length = cells sh.group.profile := by
  rw [H.eq] at e
  exact ⟨(tables_sizes H.two e).1, (tables_sizes H.two e).2.1⟩
theorem rows_spec (W : Words64) (H : Holding x sh layer made fresh) (n : garble.Name) (seeds : Slice k.K) (without : U64)
    (hn : nameOf n = x.nm n.index.val) (ha : n.index.val < made.order.attempts.val)
    (hp : (rowPanel sh.group.profile made.order.turn.val n.index.val).testBit sh.me.val)
    (hs : (wanted sh.group.profile made.order.turn.val sh.me.val n.index.val).map (fun t => x.source.pointK t.1 t.2.1 t.2.2) <+: elsK seeds.val) :
    garble.rows sh layer n made seeds without ⦃ r => bytes r.val.val = x.rows n.index.val ⦄ := by
  have := big W
  have h := H.two
  have := h.sizes
  have hm := H.fit
  have := H.me
  obtain ⟨o1, -, -, -, o2⟩ := hm.order
  rw [if_neg h.2] at o2
  obtain ⟨g1, g2, g3, -⟩ := h.garblers made.order.turn.val n.index.val
  have k1 : n.index.val < made.kits.val.length := by rw [hm.kits.1, madeKits, if_neg h.2]; exact ha
  obtain ⟨k2, k3⟩ := hm.kits.2 _ k1
  have lr := H.rows ha
  unfold garble.rows
  simp only [alloc.vec.Vec.index_slice_index]
  step as ⟨kit, hk⟩
  rw [← hk] at k2 k3
  step with small_on h.1.toTabled as ⟨e, he⟩
  step with row_panel_all W _ _ h.1 as ⟨panel, hpa⟩
  step with slot_on _ h.1.toTabled k2.slot as ⟨s, _, hs1⟩
  step with lagrange_atE_spec sh.group.profile.n.val e panel sh.me s he hs1 (by omega) (hpa ▸ g3) H.me (by omega) as ⟨l, hl⟩
  step with embedK_spec e l he hl as ⟨w, hw⟩
  have last := (seeds_get _ hp hs (g := late sh.group.profile) (by omega)).1
  step with row_terms_spec W h w _ seeds (by omega) (by rw [deref_val]; exact k2.bits) as ⟨t, ht⟩
  have et : bytes t.val.val = x.terms n.index.val := by
    rw [ht, H.eq]
    simp only [Garbling.terms, Garbling.garblers, Garbling.panel, Garbling.me, List.getElem?_eq_getElem k1, Option.map_some, Option.getD_some,
      ← hk, deref_val]
    refine List.flatMap_congr fun b _ => ?_
    rw [flat_by_index (rising _), g2]
    refine List.flatMap_congr fun g hg => ?_
    obtain ⟨-, a1, a2⟩ := seeds_get _ hp hs (g := g) (by simp at hg; omega)
    rw [a1, a2, hw, hpa, k3]
  have lt : t.val.val.length = rowBytes sh.group.profile := by
    have : ∀ (l : List ℕ) (t : ℕ → Tape) (r : Bytes), (l.foldl (fun r l => under (t l) r) r).length = r.length := fun l t => by
      induction l with
      | nil => simp
      | cons _ _ ih => intro r; simp [ih]
    rw [bytes_len et, ← lr, Garbling.rows, this]
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with zeros_spec as ⟨v, hv⟩
  unfold garble.period
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, holds_eq,
    if_true, bind_assoc]
  step
  step with row_bytes_spec W h as ⟨r, hr⟩
  step with pad_rows_spec n layer panel sh.me r v.slice t.val.slice (by omega) (by rw [H.keys, hpa]; exact g3) (by simp [hv]) (by simp [hr, lt])
    as ⟨_, y, _, hy⟩
  show bytes y.val = _
  rw [hy, slice_val t.val, et, hn, hpa, Garbling.rows, H.eq]
  rfl

omit X in
theorem private_spec (kid : Digest) (x : items.Nonce) : sealed.tables kid x ⦃ o => match x.seed with
    | none => o = none
    | some s => ∃ t, o = some t ∧ Gives t (oracle "frazil/tables" (bytes kid.val ++ bytes s.val)) 0 ⦄ := by
  unfold sealed.tables
  rcases x.seed with _ | s
  · simp [lift, core.option.Option.as_ref, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  simp only [lift, core.option.Option.as_ref, bind_tc_ok, branch_some, core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index]
  refine spec_bind (oracle_spec "frazil/tables" _ (by constructor <;> decide)) fun t ht => (spec_ok _).2 ⟨t, rfl, ?_⟩
  simpa [joined, Rust.parts] using ht
theorem garble_spec (W : Words64) (H : Holding x sh layer made fresh) {w} (hw : IsWalk w sh.group.profile) (n : garble.Name) (parts : Slice U8)
    (rank : Usize) (out : alloc.vec.Vec U8) {c T} (hn : nameOf n = x.nm n.index.val) (ha : n.index.val < made.order.attempts.val)
    (hg : (garblers sh.group.profile made.order.turn.val n.index.val).testBit sh.me.val) (hc : c ≤ 32) (hp : parts.val.length = 64 * c)
    (hr : rank.val < c) (h0 : chunk 32 (bytes parts.val) rank.val = x.seed n.index.val 0)
    (h1 : chunk 32 (bytes parts.val) (c + rank.val) = x.seed n.index.val 1) (ho : out.val.length < 2 ^ 61) (e : x.ownTables n.index.val = some T) :
    garble.garble (sh, layer) (w, n) (made, fresh) (parts, rank) out ⦃ k r => asKeys k.val.val = T.2 ∧
      bytes r.val = bytes out.val ++ (T.1 ++ x.bundle n.index.val 0 ++ x.bundle n.index.val 1) ⦄ := by
  have := big W
  have h := H.two
  have := h.sizes
  have := h.bytes
  have hm := H.fit
  have o1 := hm.order.1
  have k1 : n.index.val < made.nonces.val.length := hm.nonces.1 ▸ ha
  have k2 := (hm.nonces.2 _ k1).own.1
  have k3 := hm.steps.2.1
  simp only [hg, if_true, ifTwo, if_neg h.2] at k2 k3
  have lT := (H.sizes e).1
  rw [H.eq] at e
  simp only [Garbling.ownTables, Garbling.me, List.getElem?_eq_getElem k1, Option.map_some, Option.getD_some, Option.bind_some] at e
  unfold garble.garble
  simp only [lift, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  refine spec_bind (Pₘ := fun s : Slice U8 => s.val = sh.own.val) (by
    simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index]) fun s1 hs1 => ?_
  have e1 : le 2 n.index.val = [byte (UScalar.cast .U8 n.index), byte 0#u8] := by
    rw [le_succ, show n.index.val / 256 = 0 by omega, show [byte (UScalar.cast .U8 n.index), byte 0#u8] = [byte (UScalar.cast .U8 n.index)] ++ [byte 0#u8] from rfl,
      cast8, le_succ 0 n.index.val]; rfl
  have ej : joined (Array.make 5#usize [fresh.to_slice, s1, (Array.make 1#usize [UScalar.cast .U8 sh.me]).to_slice, made.digest.to_slice,
      (Array.make 2#usize [UScalar.cast .U8 n.index, 0#u8]).to_slice]).to_slice =
      bytes fresh.val ++ bytes sh.own.val ++ le 1 sh.me.val ++ bytes made.digest.val ++ le 2 n.index.val := by
    simp [joined, Rust.parts, hs1, e1, ← cast8]
  have en : nameOf n = _ := hn.trans (congrArg (Garbling.nm · n.index.val) H.eq)
  have ek : bytes n.kid.val = bytes sh.group.kid.val := by
    have := congrArg (List.take 64) en
    simpa [nameOf, Garbling.nm, attemptName, List.take_append_of_le_length] using this
  step as ⟨z, hz⟩
  refine spec_bind (private_spec n.kid z) fun o ho' => ?_
  refine spec_bind (Pₘ := fun t => Gives t (made.nonces.val[n.index.val].seed.elim
    (oracle "frazil/garble" (bytes fresh.val ++ bytes sh.own.val ++ le 1 sh.me.val ++ bytes made.digest.val ++ le 2 n.index.val))
    fun s => oracle "frazil/tables" (bytes sh.group.kid.val ++ bytes s.val)) 0) ?_ fun t ht => ?_
  · rw [← hz, ← ek]
    rcases ez : z.seed with _ | s <;> rw [ez] at ho'
    · subst ho'
      exact ej ▸ oracle_spec "frazil/garble" _ (by constructor <;> decide)
    · obtain ⟨t, rfl, ht⟩ := ho'
      exact (spec_ok _).2 ht
  step as ⟨y, hy⟩
  step with tables_spec W h hw n sh.me y.own.deref made.own_step.deref t out (by simp [hy, k2]) (by simp [k3]) ht ho
    (by rw [deref_val, deref_val, en, hy]; exact e) as ⟨k, _, o, a1, a2⟩
  have lo := bytes_len a1
  rw [List.length_append, bytes_length, lT] at lo
  step as ⟨i, hi⟩
  step as ⟨s, b1, b2⟩
  have : 32 ≤ s.length := by rw [b2]; simp only [Slice.length]; omega
  step as ⟨u, b3, _⟩
  step with bundle_spec W n layer _ sh.me 0#usize u o H.keys.symm (by omega) (by omega) as ⟨o1, c1, c2⟩
  step as ⟨j, hj⟩
  step as ⟨j1, hj1⟩
  step as ⟨j2, hj2⟩
  have ej2 : j2.val = 32 * (c + rank.val) := by simp [hp] at hj; omega
  step as ⟨s', d1, d2⟩
  have : 32 ≤ s'.length := by rw [d2]; simp only [Slice.length]; omega
  step as ⟨u', d3, _⟩
  step with bundle_spec W n layer _ sh.me 1#usize u' o1 H.keys.symm (by omega) (by omega) as ⟨o2, _, f2⟩
  refine ⟨a2, ?_⟩
  have u0 : bytes u.val = x.seed n.index.val 0 := by rw [b3, List.slice_zero_j, bytes_take, b1, bytes_drop, hi, ← h0]; rfl
  have u1 : bytes u'.val = x.seed n.index.val 1 := by rw [d3, List.slice_zero_j, bytes_take, d1, bytes_drop, ej2, ← h1]; rfl
  rw [f2, c2, a1, u0, u1, hn, Garbling.bundle, Garbling.bundle]
  simp only [List.append_assoc]
  rw [H.eq]; rfl

theorem attempt_spec' (W : Words64) (H : Holding x sh layer made fresh) {w} (hw : IsWalk w sh.group.profile) (n : garble.Name)
    (drawn : sources.Expanded) (pos : Usize) (without : U64) (out : alloc.vec.Vec U8) {b} (hn : nameOf n = x.nm n.index.val)
    (ha : n.index.val < made.order.attempts.val) (h1 : pos.val ≤ drawn.k.val.length) (h2 : pos.val ≤ drawn.own_k.val.length)
    (hk : (wanted sh.group.profile made.order.turn.val sh.me.val n.index.val).map (fun t => x.source.pointK t.1 t.2.1 t.2.2) <+:
      elsK (drawn.k.val.drop pos.val))
    (ho : (wanted sh.group.profile made.order.turn.val sh.me.val n.index.val).map (fun t => x.source.ownK t.1 t.2.2) <+:
      elsK (drawn.own_k.val.drop pos.val)) (hl : out.val.length < 2 ^ 61) (e : x.sent n.index.val = some b) :
    garble.attempt (sh, layer) (w, n) (made, fresh) (drawn, pos) without out ⦃ k r =>
      asKeys k.val = [x.key n.index.val 0, x.key n.index.val 1] ∧ bytes r.val = bytes out.val ++ b ⦄ := by
  have := big W
  have h := H.two
  have := h.sizes
  have := h.bytes
  have hm := H.fit
  have := H.me
  obtain ⟨o1, -, -, -, o2⟩ := hm.order
  rw [if_neg h.2] at o2
  obtain ⟨g1, g2, g3, g4⟩ := h.garblers made.order.turn.val n.index.val
  have xp : x.p = sh.group.profile := by rw [H.eq]
  have xm : x.me = sh.me.val := by rw [H.eq]; rfl
  have xg : x.garblers n.index.val = garblers sh.group.profile made.order.turn.val n.index.val := by rw [H.eq]; rfl
  have xr : x.panel n.index.val = rowPanel sh.group.profile made.order.turn.val n.index.val := by rw [H.eq]; rfl
  have xl : x.layer = asKeys layer.val := by rw [H.eq]
  have lr := H.rows ha
  unfold garble.attempt
  step with garblers_all W _ _ h.1 as ⟨G, hG⟩
  step as ⟨all, hall⟩
  rw [hG] at hall
  have la : all.val.length = late sh.group.profile + 1 := by rw [← nats_length, hall, g2]
  step with rank_spec as ⟨rank, hrank⟩
  rw [deref_val] at hrank
  step as ⟨half, hhalf⟩
  step as ⟨own, hown, _⟩
  have seeds : ∀ b, SeedAt all.deref.val sh.me own.val b (x.seed n.index.val b) := fun b g hg c => by
    rw [deref_val] at hg
    have c : (rising (garblers sh.group.profile made.order.turn.val n.index.val))[g]! = sh.me.val := by
      rw [← hall, nats_get _ hg, ← c]; simp
    have m : sh.me.val ∈ rising (garblers sh.group.profile made.order.turn.val n.index.val) := by
      rw [← c, getElem!_pos _ _ (by omega)]; exact List.getElem_mem _
    obtain ⟨a1, a2, a3⟩ := seeds_get _ (g4 _ (mem_rising.1 m).2) (hown ▸ ho) (g := g) (by omega)
    exact ⟨a1, by rw [a2, a3, c, Garbling.seed, xm]⟩
  step with parts_spec W n layer all.deref sh.me own (by simp; omega) (fun g m => by
    rw [deref_val, hall] at m; exact H.keys ▸ rising_lt g1 m) (seeds 0) (seeds 1) rfl as ⟨parts, p1, p2, p3⟩
  simp only [deref_val, hall] at p1 p2 p3
  set Q : ℕ → Bytes := fun b => (rising (garblers sh.group.profile made.order.turn.val n.index.val)).flatMap fun g =>
    if g = sh.me.val then x.seed n.index.val b else partOf (nameOf n) g sh.me.val b (asKeys layer.val)[g]! with hQ
  change bytes parts.val.val = Q 0 ++ Q 1 at p1
  change (Q 0).length = _ at p2
  change (Q 1).length = _ at p3
  have lp : parts.val.val.length = 64 * all.val.length := by rw [bytes_len p1, List.length_append]; omega
  have key : ∀ b, x.key n.index.val b = keyOf (nameOf n) sh.me.val b (Q b) := fun b => by rw [Garbling.key, xm, xg, xl, ← hn]
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have l1 : (if rank < alloc.vec.Vec.len all then do
        let (arcs2, out2) ← garble.garble (sh, layer) (w, n) (made, fresh) (parts.val.deref, rank) out
        ok (out2, arcs2)
      else ok (out, ⟨alloc.vec.Vec.new (Array U8 32#usize)⟩)) ⦃ o k => o.val.length ≤ out.val.length + 2 ^ 14 ∧ k.val.val.length ≤ 32 ∧
      if (garblers sh.group.profile made.order.turn.val n.index.val).testBit sh.me.val then rank.val < all.val.length ∧
        (nats all.val)[rank.val]! = sh.me.val ∧ ∃ T, x.ownTables n.index.val = some T ∧ asKeys k.val.val = T.2 ∧
          k.val.val.length = cells sh.group.profile ∧ bytes o.val = bytes out.val ++ (T.1 ++ x.bundle n.index.val 0 ++ x.bundle n.index.val 1)
      else o = out ∧ k.val.val = [] ⦄ := by
    rcases hrank with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · have c : (nats all.val)[rank.val]! = sh.me.val := by rw [nats_get _ r1, r2]
      have m : sh.me.val ∈ rising (garblers sh.group.profile made.order.turn.val n.index.val) := by
        rw [← hall, ← r2]; exact List.mem_map_of_mem (List.getElem_mem _)
      have m := (mem_rising.1 m).2
      have e := e
      rw [Garbling.sent, xg, xm, if_pos m] at e
      obtain ⟨T, eT, e'⟩ := Option.map_eq_some_iff.1 e
      have sT := H.sizes eT
      have at' : ∀ b rest, chunk 32 (Q b ++ rest) rank.val = x.seed n.index.val b := fun b rest => by
        rw [hQ, chunk_flatMap _ rest _ _ (by omega) fun g _ => by split <;> simp [Garbling.seed, partOf, short]]
        rw [hall, getElem!_pos _ _ (by omega)] at c
        rw [if_pos c]
      rw [if_pos (by scalar_tac)]
      step with garble_spec W H hw n parts.val.deref rank out hn ha m (c := all.val.length) (by omega) (by simpa using lp) r1
        (by rw [deref_val, p1, at']) (by rw [deref_val, p1, chunk_right _ _ p2, ← at' 1 [], List.append_nil]) hl eT as ⟨k, o, a1, a2⟩
      have lk : k.val.val.length = cells sh.group.profile := by rw [← sT.2, ← a1]; simp
      have lb2 : ∀ b, (x.bundle n.index.val b).length ≤ 1024 := fun b => by
        rw [Garbling.bundle, bundled, under_len, flatMap_len (n := 32) fun _ _ => by simp [partOf, short]]
        have := List.length_erase_le (a := x.me) (l := List.range x.p.n.val)
        simp only [List.length_range, xp] at this ⊢; omega
      have lo := bytes_len a2
      simp only [List.length_append, bytes_length, sT.1] at lo
      have := lb2 0; have := lb2 1
      refine ⟨by omega, by rcases h.last with ⟨-, c⟩ | ⟨-, c⟩ <;> omega, ?_⟩
      rw [if_pos m]
      exact ⟨r1, c, T, eT, a1, lk, a2⟩
    · rw [if_neg (by scalar_tac), spec_ok]
      have m : ¬ (garblers sh.group.profile made.order.turn.val n.index.val).testBit sh.me.val :=
        fun c => r2 (hall ▸ mem_rising.2 ⟨by omega, c⟩)
      simp [m]
  step with l1 as ⟨o, k, a1, a2, a3⟩
  step with row_panel_all W _ _ h.1 as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have bit := bit_val (b := i1 &&& 1#u32) hi1 rfl
  rw [hi] at bit
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytes r.val = bytes out.val ++ b) ?_ fun r hr => ?_
  · rw [Garbling.sent, xg, xm, xr] at e
    cases c : (rowPanel sh.group.profile made.order.turn.val n.index.val).testBit sh.me.val <;> rw [c] at bit e
    · have m : ¬ (garblers sh.group.profile made.order.turn.val n.index.val).testBit sh.me.val := fun d => by simp [g4 _ d] at c
      rw [if_neg (by intro d; simp [d] at bit), spec_ok]
      rw [if_neg m] at e a3
      simp at e
      simp [a3.1, e]
    · rw [if_pos (UScalar.eq_of_val_eq bit)]
      step as ⟨s, hs, _⟩
      step with rows_spec W H n s without hn ha c (hs ▸ hk) as ⟨rows, hrows⟩
      have l2 : rows.val.val.length = rowBytes sh.group.profile := by rw [bytes_len hrows, lr]
      have l3 : k.val.val = [] ∨ rank.val < all.val.length ∧ k.val.val.length = cells sh.group.profile := by
        split at a3
        · obtain ⟨r1, -, _, -, -, r2, -⟩ := a3; exact .inr ⟨r1, r2⟩
        · exact .inl a3.2
      step with cover_rows_spec W n all.deref rank k.val.deref without rows.val.slice (by simp; omega) (by simp; omega)
        (by simpa using l3.imp_right And.left) (by
          rw [deref_val, deref_val, slice_val rows.val, l2, la, rowBytes]
          rcases l3 with d | d
          · simp [d]
          · rw [d.2, Nat.mul_right_comm]) as ⟨y, hy⟩
      simp only [deref_val, slice_val, hrows] at hy
      have ly : (bytes y.val).length ≤ 2 ^ 16 := by
        rw [hy, List.length_append, List.length_drop, lr]
        have := List.length_flatMap (l := (asKeys k.val.val).zipIdx) (f := fun k => coverRow (nameOf n) (nats all.val)[rank.val]! k.2 k.1
          (chunk (32 * all.val.length) (x.rows n.index.val) k.2))
        have b1 := List.sum_le_card_nsmul (((asKeys k.val.val).zipIdx).map fun k => (coverRow (nameOf n) (nats all.val)[rank.val]! k.2 k.1
          (chunk (32 * all.val.length) (x.rows n.index.val) k.2)).length) 352 (by
            simp only [List.mem_map]; rintro _ ⟨z, -, rfl⟩; simp [coverRow, chunk]; omega)
        simp only [List.length_map, List.length_zipIdx, smul_eq_mul] at b1
        omega
      rw [bytes_length] at ly
      simp only [deref_mk]
      step as ⟨r, hr⟩
      rw [hr, bytes_append, hy]
      split at a3 <;> rename_i m
      · obtain ⟨-, r1, T, eT, r2, r3, r4⟩ := a3
        rw [if_pos m, eT] at e
        rw [r4, r1, r2, r3, la, List.drop_of_length_le (by rw [lr, rowBytes, Nat.mul_right_comm]), ← Option.some.inj e, hn, xp]
        simp
      · rw [if_neg m] at e
        simp at e
        simp [a3.1, a3.2, e]
  have hh : half.val = (Q 0).length := by rw [p2]; simpa using hhalf
  step as ⟨s, s1, _⟩
  step as ⟨k0, hk0⟩
  step as ⟨s', s2, _⟩
  step as ⟨k1, hk1⟩
  refine ⟨?_, hr⟩
  rw [s1, List.slice_zero_j, bytes_take, p1, hh, List.take_left] at hk0
  rw [s2, bytes_drop, p1, hh, List.drop_left] at hk1
  simp [key, hk0, hk1]

theorem attempts_spec (W : Words64) (H : Holding x sh layer made fresh) {w} (hw : IsWalk w sh.group.profile) (drawn : sources.Expanded)
    (without : U64) (own : Slice (Array (Array U8 64#usize) 2#usize)) (out : alloc.vec.Vec U8) {b} {l : List (ℕ × ℕ × ℕ)}
    (hl : l = (List.range made.order.attempts.val).flatMap (wanted sh.group.profile made.order.turn.val sh.me.val))
    (hk : elsK drawn.k.val = l.map fun t => x.source.pointK t.1 t.2.1 t.2.2) (ho : elsK drawn.own_k.val = l.map fun t => x.source.ownK t.1 t.2.2)
    (h1 : own.val.length = made.order.attempts.val) (h2 : out.val.length < 2 ^ 60) (e : b ∈ x.message) :
    garble.attempts (sh, layer) (w, drawn) (made, fresh) without own out ⦃ k r =>
      k.val.map (asKeys ·.val) = x.keys ∧ bytes r.val = bytes out.val ++ b ⦄ := by
  have := big W
  have h := H.two
  have := h.sizes
  have hm := H.fit
  have := H.me
  obtain ⟨o1, -, -, -, o2⟩ := hm.order
  rw [if_neg h.2] at o2
  have xa : x.made = made := by rw [H.eq]
  obtain ⟨parts, e', rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨lp, e⟩ := mapM_range e'
  rw [xa] at lp e
  have cut : ∀ a < made.order.attempts.val, ∀ (F : ℕ × ℕ × ℕ → K) (v : List k.K), elsK v = l.map F →
      let pos := ((List.range a).flatMap (wanted sh.group.profile made.order.turn.val sh.me.val)).length
      pos ≤ v.length ∧ (wanted sh.group.profile made.order.turn.val sh.me.val a).map F <+: elsK (v.drop pos) := fun a ha F v hv => by
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt ha
    rw [hl, hc, show a + c + 1 = a + 1 + c by omega, List.range_add, List.flatMap_append, range_snoc, List.append_assoc, List.map_append] at hv
    refine ⟨by have := congrArg List.length hv; simp only [elsK, List.length_map, List.length_append] at this; omega, ?_⟩
    rw [elsK, List.map_drop, ← elsK, hv, ← List.length_map F, List.drop_left, List.map_append]
    exact List.prefix_append ..
  unfold garble.attempts garble.attempts_loop
  refine index_loop _ (fun a (s : Slice (Array (Array U8 64#usize) 2#usize) × alloc.vec.Vec U8 × Usize) => s.1.val.length = own.val.length ∧
    (∀ j < a, asKeys (s.1.val[j]!).val = [x.key j 0, x.key j 1]) ∧ s.2.1.val.length ≤ out.val.length + 2 ^ 15 * a ∧
    bytes s.2.1.val = bytes out.val ++ (parts.take a).flatten ∧ s.2.2.val ≤ 22 * a ∧
    s.2.2.val = ((List.range a).flatMap (wanted sh.group.profile made.order.turn.val sh.me.val)).length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' ⟨s, o, pos⟩ ha nx ⟨a1, a2, a3, a4, a5, a6⟩
    have ha : a.val < made.order.attempts.val := by simpa [h1] using ha
    dsimp only at a1 a2 a3 a4 a5 a6
    have lw := lateWord_val sh.group.profile
    simp only [garble.attempts_loop.body, nx, late_run, bind_tc_ok]
    obtain ⟨c1, c2⟩ := cut _ ha _ _ hk
    obtain ⟨c3, c4⟩ := cut _ ha _ _ ho
    step with attempt_spec' W H hw ⟨sh.group.kid, made.digest, a⟩ drawn pos without o (by rw [H.eq]; rfl) ha (a6 ▸ c1) (a6 ▸ c3) (a6 ▸ c2)
      (a6 ▸ c4) (by omega) (e _ ha) as ⟨k, o', b1, b2⟩
    step as ⟨s', hs⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with row_panel_all W _ _ h.1 as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    have bit := bit_val e4 e5
    rw [e3] at bit
    have e6 : i6.val = i5.val := by rw [e6]; simp
    have b3 : i5.val ≤ 1 := by rw [bit]; exact Bool.toNat_le _
    have b4 : i2.val * i6.val ≤ 22 * 1 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i7, e7⟩
    step as ⟨pos', e8⟩
    have lb := H.sent ha (e _ ha)
    refine ⟨_, rfl, by simp [hs, a1], fun j hj => ?_, ?_, ?_, by dsimp only; omega, ?_⟩ <;> dsimp only
    · rw [hs, Slice.set_val_eq, set_get _ (by omega)]
      split
      · subst j; exact b1
      · exact a2 j (by omega)
    · rw [bytes_len b2, List.length_append, bytes_length]; omega
    · rw [b2, a4, List.take_add_one, List.flatten_append, List.append_assoc, getElem!_pos parts _ (by omega), List.getElem?_eq_getElem (by omega)]
      simp
    · rw [range_snoc, List.length_append, wanted_length h, ← a6, e8, e7, e6, bit, e2, e1, lw]
  · rintro it it' ⟨s, o, pos⟩ nx ⟨a1, a2, -, a4, -⟩
    simp only [garble.attempts_loop.body, nx, bind_tc_ok]
    simp only [Slice.len_val, Slice.length, h1] at a1 a2 a4
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [Garbling.keys, xa, a1]) fun j j1 j2 => ?_, by rwa [List.take_of_length_le lp.le] at a4⟩
    have hj : j < s.val.length := by simpa using j1
    have := a2 j (by omega)
    rw [getElem!_pos s.val j hj] at this
    simpa [Garbling.keys] using this

theorem send_spec {aes} (hX : Real X aes) (sh : Share) (k) (layer : Slice (Array U8 32#usize)) (made) (fresh : Array U8 48#usize) (without)
    (out : alloc.vec.Vec U8) (hs : ShareOn Served sh) (h2 : ¬ Three sh.group.profile) (hk : Seeded k) (ht : Serves k.terms sh.group.profile)
    (_hme : k.me = sh.me) (hl : layer.val.length = sh.group.profile.n.val) (hm : FitMade sh.group.profile sh.me.val made)
    (ho : out.val.length < 2 ^ 60) {x : Garbling} (hx : x = ⟨sh, asKeys layer.val, ofBatch aes k (bytes made.rid.val), made, bytes fresh.val⟩)
    {b} (e : b ∈ x.message) : garble.send sh k layer made fresh without out ⦃ own r =>
      bytes r.val = bytes out.val ++ b ∧ own.val.val.map (asKeys ·.val) = x.keys ⦄ := by
  have W := hX.words
  have := big W
  have h : InTwo sh.group.profile := ⟨hs.group.row, h2⟩
  have := h.sizes
  have := hs.me
  have H : Holding x sh layer made fresh := ⟨by rw [hx], h, hs.me, hl, hm⟩
  have o1 := hm.order.1
  unfold garble.send
  step with walk_new_spec W h as ⟨w, hw⟩
  step with wants_spec W h sh.me made hm (by omega) as ⟨wants, room, a1, a2⟩
  step as ⟨i, _⟩
  step as ⟨o, ho1⟩
  step as ⟨none', hnone⟩
  have each : ∀ y ∈ wants.val, y.block.val < 2 ^ 55 ∧ y.slot.val < sh.group.profile.slots.val := fun y hy => by
    have m : triple y ∈ _ := a2 ▸ List.mem_map_of_mem hy
    obtain ⟨a, ha, m⟩ := List.mem_flatMap.1 m
    rw [wanted] at m
    split at m
    · obtain ⟨g, hg, m⟩ := List.mem_flatMap.1 m
      have := (mem_rising.1 hg).1
      have := Nat.mod_lt a (show 0 < sh.group.profile.slots.val by omega)
      simp only [triple, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, seedAt, kitAt, List.mem_range] at m ha
      omega
    · simp at m
  have count : wants.val.length ≤ 22 * 128 := by
    have := congrArg List.length a2
    rw [List.length_map, List.length_flatMap] at this
    have b1 := List.sum_le_card_nsmul ((List.range made.order.attempts.val).map fun a =>
      (wanted sh.group.profile made.order.turn.val sh.me.val a).length) 22 (by
        simp only [List.mem_map]; rintro _ ⟨a, -, rfl⟩; rw [wanted_length h]
        cases (rowPanel _ _ a).testBit sh.me.val <;> simp; omega)
    simp only [List.length_map, List.length_range, smul_eq_mul] at b1
    omega
  step with (expands_holds X aes hX k made.rid wants.deref none' hk ⟨by simp; omega, fun y hy => (each y (by simpa using hy)).1⟩
    ⟨by simp [hnone], by simp [hnone, Std.Array.empty]⟩ fun y hy => ht.2.2 ▸ (each y (by simpa using hy)).2).1 as ⟨drawn, hd⟩
  refine spec_bind (zeros_spec _ _ _ (by
    obtain ⟨_, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) _
      fun x _ => array_clone x)
    exact e)) fun v hv => ?_
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have src : x.source = ofBatch aes k (bytes made.rid.val) := by rw [hx]
  step with attempts_spec W H hw drawn without v.slice o rfl (by rw [hd.k, ← a2, src]; simp [triple]) (by rw [hd.ownK, ← a2, src]; simp [triple])
    (by simp [hv, hm.attempts.1]) (ho1 ▸ ho) e as ⟨own, r, b1, b2⟩
  rw [ho1] at b2
  have := bytes_len b2
  rw [List.length_append, bytes_length] at this
  step
  step
  exact ⟨b2, b1⟩
theorem garbles_holds : Garbles := fun _ hX sh k layer made fresh without out hs h2 hk ht hme hl hm ho =>
  ⟨fun _ ha _ e => sent_length ⟨sh, _, _, made, _⟩ ⟨hs.group.row, h2⟩ hm hs.me ha e, fun _ e => send_spec hX sh k layer made fresh without out hs h2 hk ht hme hl hm ho rfl e⟩

end Refine.Frazil.Proof
