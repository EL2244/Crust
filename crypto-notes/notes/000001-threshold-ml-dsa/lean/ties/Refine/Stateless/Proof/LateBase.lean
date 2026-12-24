import Refine.Stateless.Proof.LatePure
import Refine.Stateless.Proof.StartBase
import Refine.Stateless.Proof.LinkRead
import Refine.Stateless.Proof.LinkFact
import Refine.Stateless.Proof.Sign
/-! # Steps 6 to 9: what the steps read of a run, the two sides of a tag, and the reading of a claim -/
noncomputable section
namespace Refine.Stateless.Late
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust _root_.Stateless _root_.Stateless.Sessions Classical
open _root_.Nunatak (ctOf dither)
open Refine.Nunatak (H IsTag RustTag IsKey IsChallenge bitsAt residuesAt below_iff nats_iff ints_iff)
open nunatak_stateless

theorem get_eq {T : Type} {v : alloc.vec.Vec T} {i : Usize} {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨y, e, hy⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i l)
  rw [alloc.vec.Vec.index_slice_index, e, hy]
theorem array_eq' {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Std.Array.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (Std.Array.index_usize_spec a i (by simpa using h))
  rw [e, hy, bang _ _ (by simpa using h)]
theorem go {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) = ok (.Continue v) := rfl
theorem halt {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
theorem back {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem pair_ok {α β : Type} {a : α} {b : β} {P : α → β → Prop} (h : P a b) : ok (a, b) ⦃ x y => P x y ⦄ :=
  (spec_ok _).2 h
theorem forall₂_at {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) {i : ℕ} {y : β}
    (hy : m[i]? = some y) : ∃ x, l[i]? = some x ∧ R x y := by
  obtain ⟨c, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  have c' : i < l.length := h.length_eq ▸ c
  exact ⟨l[i], List.getElem?_eq_getElem c', (List.forall₂_iff_get.1 h).2 i c' c⟩

/-- What the steps use of the stored keys and the outside calls. -/
structure Keyed [nunatak_stateless.Ext] (s : Listing) (L : Setting) (k : keys.Keys) : Prop where
  items : L.items = s.listed ∧ L.other = s.model.other L.me
  key : IsKey k.public L.a L.t
  piece : ∀ j : Party, j ≠ L.me → IsPiece (k.pieces.val[j.val]!).val (L.key j)
  shown : IsLasting ((k.key_tags.val[L.other.val]!).val[s.D]!).val L.U
  lasting : ∀ w : Usize, w.val = L.me → tags.lasting k.seeds.val[L.other.val]! k.kd k.rules w ⦃ c m =>
    IsRows c.values.val L.κ.1 ∧ IsLasting m.val L.κ.2.1 ⦄
  mask : ∀ (mu : Std.Array U8 64#usize) (x : Slice U8) (p w : U32) i r, bytes mu.val = L.mu → bytes x.val = itemCode i r →
    p.val = place r → w.val = L.me → oracle.item_mask k.seeds.val[L.other.val]! k.kd mu x p w ⦃ y =>
      IsTag y (L.κ.2.2 (label L.mu) (maskAt i r) r) ⦄
  masks : ∀ (j : Party) (mu : Std.Array U8 64#usize) (ν a : U32) (i : Item), j ≠ L.me → bytes mu.val = L.mu →
    ν.val = i.1.val → a.val = i.2.val → pieces.Masks.expand k.seeds.val[j.val]! k.kd mu ν a ⦃ p =>
      IsMasks p.mask.val p.mask2.val p.dither2.val (L.P i j) ⦄
theorem other_ne {s : Listing} (h : s.Valid) {e : Party} (he : s.E₁ = e ∨ s.E₂ = e) : s.model.other e ≠ e := by
  have d := h.distinct
  obtain ⟨-, r1, r2⟩ := h.roles
  unfold Session.other
  split
  · rename_i c; rw [c]; exact d.2.2.symm
  · rename_i c; exact fun e => c e.symm
theorem itemCode_maskAt (i : Item) (r : Poly) : itemCode (maskAt i r) r = itemCode i r := by
  cases r <;> simp [itemCode, maskAt]
theorem keyed [nunatak_stateless.Ext] {O : Oracles} {K : Keys} {e : Party} {k : keys.Keys} (hO : Runs O) (hk : HoldsKeys K e k)
    {s : Listing} (g w1 dealt) (hs : s.Valid) (he : s.E₁ = e ∨ s.E₂ = e) (hf : K.Fits s e) (ha : s.attempts = true) :
    Keyed s (setting O K s e g w1 dealt) k := by
  have ne := other_ne hs he
  obtain ⟨-, hd, hr, -⟩ := hk.me
  refine ⟨⟨rfl, rfl⟩, hk.key.1, fun j hj => (hk.others j hj).2.2.1, ?_, fun w hw => ?_,
    fun mu x p w i r hm hx hp hw => ?_, fun j mu ν a i hj hm h1 h2 => ?_⟩
  · obtain ⟨r0, r1, r2⟩ := hs.roles
    obtain ⟨-, -, -, d1, d2, d3, -⟩ := id hs
    have eo : (s.model.other e).val = if e.val = s.E₁ then s.E₂ else s.E₁ := by
      unfold Session.other
      split
      · rename_i c; rw [if_pos (by rw [c, r1]), r2]
      · rename_i c; rw [if_neg fun h => c (Fin.ext (h.trans r1.symm)), r1]
    have t := (hk.others _ ne).2.2.2 s.model.D (fun h => by have := congrArg Fin.val h; omega)
      (fun h => by have := congrArg Fin.val h; split at eo <;> omega)
    rw [if_pos (by rw [eo, r0]; exact hf.2 ha (by omega)), r0] at t
    exact t
  · have := lasting_spec hO k.seeds.val[(s.model.other e).val]! k.kd k.rules w (by rw [hw]; exact e.isLt)
    rwa [(hk.others _ ne).1, hd, hr, hw] at this
  · have l : x.val.length ≤ 12 := by
      have := congrArg List.length hx
      rw [bytes_length] at this; rw [this, itemCode]; split <;> simp
    have := hO.mask k.seeds.val[(s.model.other e).val]! k.kd mu x p w (l.trans_lt (by norm_num))
    rw [(hk.others _ ne).1, hd, hm, hx, hp, hw, ← itemCode_maskAt] at this
    exact this
  · have := hO.attempt k.seeds.val[j.val]! k.kd mu ν a
    rw [(hk.others _ hj).1, hd, hm, h1, h2] at this
    exact masks_expand_spec this

/-- The values of an attempt. -/
def IsAttempt (L : Setting) (x : party.Attempt) (i : Item) : Prop := x.nu.val = i.1.val ∧ x.a.val = i.2.val ∧
  x.nonce.val = L.nonces.idxOf i.1 ∧ Below 16 x.w1.val (L.w1 i) ∧ bytes x.c_tilde.val = ctOf H L.mu (L.w1 i) ∧
  IsChallenge x.c (L.c i) ∧ IntsAre x.ct0.val (scale (L.c i) (low L.t)) ∧ Below q x.show2.val (L.part L.other i).low ∧
  Below q x.own2.val (L.own i).low
/-- The values of a nonce. -/
def IsHeld (L : Setting) (h : party.NonceHeld) (ν : Index) : Prop := h.nu.val = ν.val ∧ Below 8 h.g.val (L.g ν) ∧
  ∀ j : Party, j ≠ L.me → Below 8 (h.dither.val[j.val]!).val (dither (L.X ν j)) ∧
    Below q (h.xi.val[j.val]!).val fun i => ((L.X ν j i).val : Fq)
/-- The part of Ready that the steps do not change. -/
structure Fixed (s : Listing) (L : Setting) (r : party.Run) : Prop where
  begun : s.attempts = true ∧ Begun s L r ∧ IsDealt L r.dealer_tags.val
  attempts : List.Forall₂ (IsAttempt L) r.attempts.val L.items
variable [nunatak_stateless.Ext] {s : Listing} {L : Setting} {k : keys.Keys} {r r' : party.Run} {i : Usize} {it : Item}
omit [nunatak_stateless.Ext] in
theorem _root_.Refine.Stateless.Ready.fixed {o t} (h : Ready s L o t r) : Fixed s L r := ⟨h.begun, h.attempts⟩
omit [nunatak_stateless.Ext] in
theorem Fixed.rest (h : Fixed s L r) (e : Rest r r') : Fixed s L r' := by
  rw [e]; exact ⟨⟨h.begun.1, ⟨h.begun.2.1.1, h.begun.2.1.2, h.begun.2.1.3, h.begun.2.1.4⟩, h.begun.2.2⟩, h.attempts⟩
omit [nunatak_stateless.Ext] in
theorem rest_refl (r : party.Run) : Rest r r := rfl
omit [nunatak_stateless.Ext] in
theorem rest_trans {a b c : party.Run} (h : Rest a b) (h' : Rest b c) : Rest a c := by
  unfold Rest at *; rw [h', h]
theorem Keyed.valid (_ : Keyed s L k) (h : Fixed s L r) : s.Valid := h.begun.2.1.session.2.1
theorem Keyed.ne (K : Keyed s L k) (h : Fixed s L r) : L.other ≠ L.me := by
  rw [K.items.2]; exact other_ne (K.valid h) (h.begun.2.1.role.imp And.right And.right)
theorem Keyed.count (K : Keyed s L k) (h : Fixed s L r) : L.items.length ≤ 64 ∧ L.nonces.length ≤ L.items.length ∧
    r.attempts.val.length = L.items.length ∧ r.nonces.val.length = L.nonces.length ∧
    r.session.items.val.length = L.items.length ∧ L.items.Nodup ∧ L.nonces.Nodup := by
  have v := K.valid h
  have e : L.items.length = s.items.length := by rw [K.items.1]; simp [Listing.listed]
  refine ⟨e ▸ v.length_le, (List.dedup_sublist _).length_le.trans (by simp), h.attempts.length_eq,
    h.begun.2.1.nonces.length_eq, ?_, K.items.1 ▸ v.listed_nodup, List.nodup_dedup _⟩
  rw [e, ← h.begun.2.1.session.1]; simp [listing]
omit [nunatak_stateless.Ext] in
theorem nonce_at (hi : L.items[i.val]? = some it) : L.nonces[L.nonces.idxOf it.1]? = some it.1 :=
  List.getElem?_idxOf (List.mem_dedup.2 (List.mem_map_of_mem (List.mem_of_getElem? hi)))
omit [nunatak_stateless.Ext] in
theorem Fixed.held (h : Fixed s L r) {n : ℕ} {ν : Index} (hν : L.nonces[n]? = some ν) :
    ∃ y, r.nonces.val[n]? = some y ∧ IsHeld L y ν := by
  obtain ⟨y, e, h1, h2, h3⟩ := forall₂_at h.begun.2.1.nonces hν
  exact ⟨y, e, h1, h2 h.begun.1, fun j hj => ⟨(h3 j hj).1.2, (h3 j hj).2⟩⟩
theorem other_eq (K : Keyed s L k) (h : Fixed s L r) : ∃ j p, party.Run.other r = ok (j, p) ∧ j.val = L.other.val ∧
    Std.Array.index_usize r.parties p = ok j := by
  obtain ⟨⟨j, p⟩, e, hj, -⟩ := spec_imp_exists (other_spec h.begun.2.1 K.items.2)
  refine ⟨j, p, e, hj, ?_⟩
  unfold party.Run.other at e
  rw [role_eq] at e
  by_cases c : r.role = .First
  · simp only [c, decide_true, bind_tc_ok, if_true, array_eq' r.parties 2#usize (by simp), ok.injEq, Prod.mk.injEq] at e
    rw [← e.1, ← e.2, array_eq' _ _ (by simp)]
  · simp only [c, decide_false, bind_tc_ok, Bool.false_eq_true, if_false, array_eq' r.parties 1#usize (by simp), ok.injEq,
      Prod.mk.injEq] at e
    rw [← e.1, ← e.2, array_eq' _ _ (by simp)]

/-- The sum of ψ over the held pieces, and ψ of the piece that the other lacks. -/
theorem nonce_side_spec (K : Keyed s L k) (h : Fixed s L r) (hi : L.items[i.val]? = some it) :
    party.Run.nonce_side r k i ⦃ own shown => Below q own.val (L.own it).resp ∧
      Below q shown.val (L.part L.other it).resp ⦄ := by
  obtain ⟨j, p, eo, hj, -⟩ := other_eq K h
  obtain ⟨x, ex, hx⟩ := forall₂_at h.attempts hi
  obtain ⟨y, ey, -, -, hy⟩ := h.held (nonce_at hi)
  rw [← hx.2.2.1] at ey
  have me := h.begun.2.1.session.2.2.2.1
  have part (j : Party) : (L.part j it).resp = (fun c => ((L.X it.1 j c).val : Fq)) + ((8 : ℕ) : Fq) • scale (L.c it) (L.key j).1 := by
    funext c
    simp only [Setting.part, itemPart, keyPart, Polys.resp, Pi.add_apply, polys, pair_eta, Pi.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  unfold party.Run.nonce_side
  simp only [eo, get_eq ex, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (Nunatak.zeros core.clone.CloneU32 (fun _ => rfl) _ _) fun z ez => ?_
  unfold party.Run.nonce_side_loop
  refine index_loop _ (fun n (u : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    Below q u.1.val (∑ j : Party with j.val < n ∧ j ≠ L.me, (L.part j it).resp) ∧
    (L.other.val < n → Below q u.2.val (L.part L.other it).resp)) _ _ _ _ (by simp) ⟨?_, by simp⟩ ?_ ?_
  · have lz : z.val.length = 1280 := by rw [ez, List.length_replicate, nonce_len]
    refine below_iff.2 ⟨lz, fun c => ?_⟩
    have := c.isLt
    rw [Finset.sum_eq_zero (by simp), ← bang _ _ (by show _ < z.val.length; omega)]
    simp only [ez, List.getElem_replicate]; rfl
  · rintro n it1 it2 ⟨own, shown⟩ hn e ⟨h1, h2⟩
    have hn : n.val < 4 := by rwa [Sign.parties_val] at hn
    have sum (c : (⟨n.val, hn⟩ : Party) ≠ L.me) : ∑ j : Party with j.val < n.val + 1 ∧ j ≠ L.me, (L.part j it).resp =
        ∑ j : Party with j.val < n.val ∧ j ≠ L.me, (L.part j it).resp + (L.part ⟨n.val, hn⟩ it).resp := by
      rw [add_comm (Finset.sum _ _), ← Finset.sum_insert (f := fun j => (L.part j it).resp) (by simp)]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, ne_eq] at c ⊢; omega
    simp only [party.Run.nonce_side_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
    by_cases c : n = r.me
    · rw [if_neg (by simp [c])]
      refine (spec_ok _).2 ⟨_, rfl, ?_, fun l => h2 ?_⟩
      · convert h1 using 2; ext j
        have : n.val = L.me.val := by rw [c, me]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, ne_eq]; omega
      · have : n.val = L.me.val := by rw [c, me]
        have := Fin.val_ne_of_ne (K.ne h); omega
    · have ne : (⟨n.val, hn⟩ : Party) ≠ L.me := fun e => c (by have := congrArg Fin.val e; scalar_tac)
      rw [if_pos (by simp [c])]
      simp only [get_eq ex, get_eq ey, array_eq' k.pieces n hn, array_eq' y.xi n hn, bind_tc_ok]
      refine spec_bind (Sign.times_c_spec x.c _ _ _ hx.2.2.2.2.2.1 (by simpa using K.piece _ ne)) ?_
      rintro ⟨cs, -⟩ ⟨hc, -⟩
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (with_product_spec _ _ 8#u32 (by simpa using (hy _ ne).2) (by simpa using hc) (by simp [q])) fun ψ hψ => ?_
      refine spec_bind (party_plus_spec _ _ (by simpa using h1) (by simpa using hψ)) fun o ho => ?_
      have hψ : Below q ψ.val (L.part ⟨n.val, hn⟩ it).resp := by rw [part]; exact hψ
      have ho : Below q o.val (∑ j : Party with j.val < n.val + 1 ∧ j ≠ L.me, (L.part j it).resp) := by
        rw [sum ne, part ⟨n.val, hn⟩]; exact ho
      split
      · rename_i d
        refine (spec_ok _).2 ⟨_, rfl, ho, fun _ => ?_⟩
        rwa [show L.other = ⟨n.val, hn⟩ from Fin.ext (hj.symm.trans (congrArg (·.val) d.symm))]
      · rename_i d
        refine (spec_ok _).2 ⟨_, rfl, ho, fun l => h2 ?_⟩
        have : n.val ≠ j.val := fun e => d (by scalar_tac)
        omega
  · rintro it1 it2 ⟨own, shown⟩ e ⟨h1, h2⟩
    simp only [party.Run.nonce_side_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_, h2 (by rw [Sign.parties_val]; exact L.other.isLt)⟩
    convert h1 using 1
    funext c
    rw [Sign.parties_val]
    simp only [Setting.own, Polys.resp, Pi.add_apply, polys, Pi.zero_apply, zero_add, Finset.sum_apply]
    congr 1; ext j; simp

/-- The dealt tag on polynomial p of the attempt at place i. -/
theorem dealt_at (K : Keyed s L k) (h : Fixed s L r) (hi : L.items[i.val]? = some it) (p : Poly) :
    ∃ y, r.dealer_tags.val[if 5 ≤ place p then 6 * i.val + place p - 5 else
      6 * L.items.length + 5 * L.nonces.idxOf it.1 + place p]? = some y ∧ IsTag y (L.dealt it p) := by
  obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨ln, en⟩ := List.getElem?_eq_some_iff.1 (nonce_at hi)
  have a := Sign.blocks_get (n := 6) (fun i => lows.map (L.dealt i)) L.items fun _ => by rw [List.length_map, lows_length]
  have b := Sign.blocks_get (n := 5) (fun ν => highs.map (L.dealt (ν, 0))) L.nonces fun _ => by
    rw [List.length_map, highs_length]
  refine forall₂_at h.begun.2.2.1 ?_
  rcases p with p | p
  · have := p.isLt
    rw [if_neg (by simp [place]), List.getElem?_append_right (by rw [a.1]; omega), a.1, Nat.add_assoc, Nat.add_sub_cancel_left,
      show place (.inl p) = p.val from rfl, b.2 _ ln _ this, en, h.begun.2.2.2 it]
    simp [highs, maskAt]
  · have := p.isLt
    rw [if_pos (by simp [place]), List.getElem?_append_left (by rw [a.1]; simp only [place]; omega),
      show 6 * i.val + place (.inr p) - 5 = 6 * i.val + p.val by simp only [place]; omega, a.2 _ li _ this, ei]
    simp [lows]
/-- The tag that the evaluator shows on the polynomials ps. -/
theorem show_tag_spec (K : Keyed s L k) (h : Fixed s L r) (hi : L.items[i.val]? = some it) (l : Slice Usize) {ps : List Poly}
    (hl : nats l.val = ps.map place) : party.Run.show_tag r k i l ⦃ y =>
      IsTag y (ps.map fun p => L.dealt it p + ∑ c, (L.c it c : Fq) • L.U p c).sum ⦄ := by
  obtain ⟨j, p, eo, hj, -⟩ := other_eq K h
  obtain ⟨x, ex, hx⟩ := forall₂_at h.attempts hi
  obtain ⟨c1, c2, -, -, c3, -⟩ := K.count h
  obtain ⟨li, -⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨ln, -⟩ := List.getElem?_eq_some_iff.1 (nonce_at hi)
  obtain ⟨ll, hp⟩ := listed hl
  have big := usize_big
  unfold party.Run.show_tag
  simp only [vec_wipe, array_wipe, bind_ok_id]
  simp only [eo, get_eq ex, bind_tc_ok, Std.uncurry_apply_pair]
  have loop : party.Run.show_tag_loop ⟨0#usize, l.len⟩ r.dealer_tags i l x r.session.items.len
      (alloc.vec.Vec.with_capacity RustTag l.len) ⦃ t b => t = x ∧ List.Forall₂ IsTag b.val (ps.map (L.dealt it)) ⦄ := by
    unfold party.Run.show_tag_loop
    refine index_loop _ (fun n (u : party.Attempt × alloc.vec.Vec RustTag) => u.1 = x ∧
      List.Forall₂ IsTag u.2.val ((ps.take n).map (L.dealt it))) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro n it1 it2 ⟨t, b⟩ hn e ⟨rfl, hb⟩
      have hn : n.val < ps.length := by simpa [ll] using hn
      have lb : b.val.length = n.val := by rw [hb.length_eq]; simp; omega
      have := place_lt ps[n.val]
      obtain ⟨y, ey, hy⟩ := dealt_at K h hi ps[n.val]
      have hs := l.property
      simp only [party.Run.show_tag_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with Nunatak.slice_read as ⟨u, eu⟩
      have eu : u.val = place ps[n.val] := by rw [eu, hp _ hn]
      have en := hx.2.2.1
      have fin (a : Usize) (ha : a.val = if 5 ≤ place ps[n.val] then 6 * i.val + place ps[n.val] - 5 else
          6 * L.items.length + 5 * L.nonces.idxOf it.1 + place ps[n.val]) : (do
          let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice RustTag) r.dealer_tags a
          let b1 ← alloc.vec.Vec.push b a
          ok (ControlFlow.cont (it2, t, b1)) : Result (ControlFlow _ (party.Attempt × alloc.vec.Vec RustTag))) ⦃ z =>
          ∃ s', z = .cont (it2, s') ∧ s'.1 = t ∧ List.Forall₂ IsTag s'.2.val ((ps.take (n.val + 1)).map (L.dealt it)) ⦄ := by
        rw [get_eq (ha ▸ ey), bind_tc_ok]
        step as ⟨b1, eb⟩
        refine ⟨_, rfl, rfl, ?_⟩
        rw [eb, List.take_succ_eq_append_getElem hn, List.map_append]
        exact List.rel_append hb (by simpa using hy)
      split
      · step as ⟨a1, e1⟩
        step as ⟨a2, e2⟩
        step as ⟨a3, e3⟩
        exact fin a3 (by rw [if_pos (by scalar_tac)]; scalar_tac)
      · step as ⟨a1, e1⟩
        step as ⟨a2, e2⟩
        step as ⟨a3, e3⟩
        step as ⟨a4, e4⟩
        exact fin a4 (by rw [if_neg (by scalar_tac)]; scalar_tac)
    · rintro it1 it2 ⟨t, b⟩ e ⟨rfl, hb⟩
      simp only [party.Run.show_tag_loop.body, vec_wipe, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp [ll])] at hb
  refine spec_bind loop ?_
  rintro ⟨t, b⟩ ⟨rfl, hb⟩
  have e0 : (r.parties.val[0]!).val = s.D := by rw [h.begun.2.1.session.2.2.1, ← h.begun.2.1.session.1]; rfl
  simp only [array_eq' r.parties 0#usize (by simp), array_eq' k.key_tags j (hj ▸ L.other.isLt), bind_tc_ok]
  rw [array_eq' _ _ (show (r.parties.val[0]!).val < 4 from e0 ▸ (K.valid h).1)]
  simp only [bind_tc_ok]
  exact prove_spec _ _ _ _ hx.2.2.2.2.2.1 hl (by simpa using hb) (by
    have := K.shown
    rw [← e0, ← hj] at this
    rw [deref_val]; exact this)

end Refine.Stateless.Late
