import Refine.Seed.Proof.Batch.Forms

/-! # The plan of a batch meets the premises of the game, and bytes name their values -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising
open _root_.Seed.Phase (Low Slot)

variable {st : setup.Setup}

/-! ## Places -/

theorem le_len (κ : Bool) (a : ℕ) : keys st * (if κ then 8224 else 8268) ≤ len st κ a * yield st a := by
  have := yield_pos (st := st) a
  have := Nat.lt_div_mul_add (a := keys st * (if κ then 8224 else 8268) + yield st a - 1) this
  unfold len; omega

theorem place_spec (κ : Bool) (M : Finset F) {v : ℕ} (hv : v < keys st * (if κ then 8224 else 8268)) :
    (placeOf st κ M v).1.val = v % len st κ #M ∧ v % len st κ #M < len st κ #M ∧ (placeOf st κ M v).2 < yield st #M := by
  have h1 := le_len (st := st) κ #M
  have h2 := len_le (st := st) κ #M
  have pos : 0 < len st κ #M := Nat.pos_of_ne_zero fun e => by rw [e] at h1; omega
  have := Nat.mod_lt v pos
  exact ⟨Nat.mod_eq_of_lt (by omega), this, (Nat.div_lt_iff_lt_mul pos).2 (by rw [Nat.mul_comm]; omega)⟩

theorem place_inj (κ : Bool) (M : Finset F) {u v : ℕ} (hu : u < keys st * (if κ then 8224 else 8268))
    (hv : v < keys st * (if κ then 8224 else 8268)) (e : placeOf st κ M u = placeOf st κ M v) : u = v := by
  have e1 := congrArg (·.1.val) e
  have e2 : u / len st κ #M = v / len st κ #M := congrArg (·.2) e
  simp only [(place_spec κ M hu).1, (place_spec κ M hv).1] at e1
  rw [← Nat.div_add_mod u (len st κ #M), e1, e2, Nat.div_add_mod]

theorem square_some {s : Slot (types st)} {v} (h : square st s = some v) :
    v.val = s.1.val * width st + s.2.val ∧ v.val < keys st * 8224 := by
  unfold square at h
  split at h
  · obtain rfl := Option.some.inj h; exact ⟨rfl, ‹_›⟩
  · cases h

theorem check_share (M : Finset F) (κ : Bool) (d : Places st → F) (y) {c : Places st} (hc : c.val < len st κ #M)
    (hd : d c ≠ 0) : _root_.Seed.share (fun g => check st M κ g d = y) ≤ 1 / 3329 ^ 36 := by
  have hj : (LinearMap.pi fun c : Places st => if c.val < len st κ #M then (.proj c : _ →ₗ[F] F) else 0) d ≠ 0 := fun e => by
    have := congrFun e c
    rw [LinearMap.pi_apply, if_pos hc] at this
    exact hd this
  have := _root_.Seed.hankelUniversal F 36 (keys st * 8268 + 36) (keys st * 8268 + 1) (by omega) _ y hj
  rw [ZMod.card] at this
  exact le_of_eq (by exact_mod_cast this)

/-! ## Decoders -/

theorem low_of {I : Type} {f : ℕ} {W : F → I → F} (h : ∀ i, ∃ k, ∀ x, W x i = _root_.Seed.Session.at' f k x) : Low f W := by
  choose k hk using h
  exact ⟨fun a i => k i a, fun x => funext fun i => by rw [hk, Finset.sum_apply]; rfl⟩

theorem digits_sound : _root_.Seed.Phase.Game.Sound st.f.val (decDigits st) := by
  intro posts W h
  obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, J, hJ, hs, hc⟩ := Params.decode_sound hV
  refine ⟨low_of fun i => (hc i i.isLt).1, J, hJ, fun j hj => ?_⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ hs j hj)
  rw [hy]
  exact congrArg some (funext fun i =>
    (Params.getD_of (Params.ofFn_at' y i)).symm.trans ((hc i i.isLt).2 j hj _ (by rw [hy]; rfl)))

theorem col_sound (u) : _root_.Seed.Phase.Game.Sound st.f.val (decCol st u) := by
  intro posts W h
  unfold decCol at h
  generalize (u.map keysWidth).getD (width st) = w at h
  obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hl, J, hJ, hs, hc⟩ := Params.decode_sound hV
  have z (x : F) (c : Columns st) (hw : ¬ c.val < w) : columns st (V x) c = 0 := List.getD_eq_default _ _ (by rw [hl]; omega)
  refine ⟨low_of fun c => ?_, J, hJ, fun j hj => ?_⟩
  · by_cases hw : c.val < w
    · exact (hc c hw).1
    · exact (Params.zero_at' st.f.val).imp fun k hk x => (z x c hw).trans (hk x)
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ hs j hj)
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hy
    rw [h1]
    refine congrArg some (funext fun c => ?_)
    by_cases hw : c.val < w
    · refine (Params.getD_of ?_).symm.trans ((hc c hw).2 j hj ((List.ofFn y).take w) (by rw [hy]; rfl))
      rw [List.getElem?_take_of_lt hw, Params.ofFn_at']
    · exact (of_decide_eq_true h2 c (by omega)).trans (z j c hw).symm

open Polynomial in
/-- More than 2f senders, all on polynomials of degree at most f, are decoded. -/
theorem decode_complete {n : ℕ} {posts : F → Option (List F)} {J : Finset F} (h1 : ∀ j, (posts j).isSome ↔ j ∈ J)
    (h2 : 2 * st.f.val < #J)
    (h3 : ∀ c < n, ∃ k : ℕ → F, ∀ j, ∀ y ∈ posts j, y.getD c 0 = ∑ i ∈ range (st.f.val + 1), j ^ i * k i) :
    (decode st n posts).isSome := by
  unfold decode
  have fs : (present (rising univ) posts).map (·.1) = rising J := by
    rw [present_fst]
    exact (rising_eq ((rising_rises _).filter _) fun j => by simp [mem_rising, h1]).symm
  have ml : ∀ y ∈ present (rising univ) posts, posts y.1 = some y.2 := fun y hy => (mem_present.1 hy).2
  generalize present (rising univ) posts = l at fs ml
  dsimp only
  have nd : (l.map (·.1)).Nodup := fs ▸ (rising_rises J).nodup
  obtain ⟨act, ha, -⟩ := agreed_complete st.f.val (2 * st.f.val + 1) n (l.map (·.1)) (l.map (·.2)) J nd (by omega)
    (by rw [fs, rising_toFinset]) h2 (by rw [fs, rising_length]; omega) fun c hc => by
      obtain ⟨k, hk⟩ := h3 c hc
      refine ⟨∑ i ∈ range (st.f.val + 1), monomial i (k i), natDegree_sum_le_of_forall_le _ _ fun i hi =>
        (natDegree_monomial_le _).trans (by have := mem_range.1 hi; omega), fun j hj => ?_⟩
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem (fs ▸ mem_rising.2 hj : j ∈ l.map (·.1))
      have hi' : i < l.length := by simpa using hi
      have := Dec.sent_at nd (l.map (·.2)) c i hi
      rw [List.getD_eq_getElem _ _ hi, e] at this
      rw [List.getElem_map] at e
      rw [this, cell, List.getD_eq_getElem (l.map _) _ (by simpa using hi'), List.getElem_map,
        hk j _ (e ▸ ml _ (List.getElem_mem hi')), eval_finsetSum]
      exact sum_congr rfl fun i _ => by rw [eval_monomial, mul_comm]
  rw [ha]; rfl

theorem col_finds (W : F → Columns st → F) (J : Finset F) (hW : Low st.f.val W) (hJ : 2 * st.f.val < #J)
    (p : F → Option (Columns st → F)) (hp : ∀ j, p j = if j ∈ J then some (W j) else none) : (decCol st none p).isSome := by
  obtain ⟨k, hk⟩ := hW
  rw [decCol, Option.isSome_map]
  refine decode_complete (J := J) (fun j => ?_) hJ fun c hc => ⟨fun i => k i ⟨c, hc⟩, fun j y hy => ?_⟩
  · rw [hp]
    split
    · exact iff_of_true (by
        rw [Option.filter_some, if_pos (decide_eq_true fun c hc => absurd c.isLt (not_lt.2 hc))]; rfl) ‹_›
    · exact iff_of_false nofun ‹_›
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    have := (Option.filter_eq_some_iff.1 hz).1
    rw [hp] at this
    obtain rfl := Option.some.inj (Option.ite_none_right_eq_some.1 this).2
    refine (Params.getD_of ((List.getElem?_take_of_lt hc).trans (Params.ofFn_at' (W j) ⟨c, hc⟩))).trans ?_
    rw [hk, Finset.sum_apply]; rfl

theorem plan_fits : PlanFits := by
  intro H st γ a v hs A K Root w q e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 hl ht
  have ⟨h4, hn, hf, hT, _⟩ := hs
  have cc : #w.base.committee = st.n.val := by rw [e1]; exact (congrArg _ (committee_eq hn)).trans (card_committee hn)
  choose C hC using exists_cover (st := st) H
  refine ⟨fun y ω o => if h : ∃ u, (∀ l, u.1 (w.base.digit l) = ω l) ∧ w.base.lin y ω u = o then h.choose else 0, C,
    ⟨by show _ ≤ #w.base.committee; omega, cc.le, ?_, ?_, hl, le_max_left .., le_max_right ..⟩,
    ⟨by positivity, fun M κ d y h => ?_⟩, fun M d i hi h => ?_, fun M h => ?_, fun l l' e => ?_, ?_, fun W J h1 h2 => ?_,
    fun y t => ?_, fun y ω t => ?_, ht⟩
  · show #w.base.committee + _ < 2 * w.base.T
    rw [cc, e2]; show _ < 2 * st.t.val; omega
  · show 0 ∉ w.base.committee
    rw [e1]; exact fun c => by simpa using (mem_committee' hn).1 c
  · show _root_.Seed.share (fun g => w.base.check M κ g d = y) ≤ _
    rw [e3]
    cases κ
    · obtain ⟨v, hv⟩ : ∃ v, d (w.base.place M v).1 ≠ 0 := h
      rw [e5] at hv
      have := place_spec false M v.isLt
      exact check_share M false d y (this.1.trans_lt this.2.1) hv
    · obtain ⟨s, hv⟩ : ∃ s, d (w.base.mask M s).1 ≠ 0 := h
      rw [e6] at hv
      refine check_share M true d y ?_ hv
      show (mask st M s).1.val < _
      unfold mask
      cases e : square st s with
      | some u => have := place_spec true M (square_some e).2; exact this.1.trans_lt this.2.1
      | none =>
        have k : 0 < keys st * 8224 := Nat.pos_of_ne_zero fun z => by
          have : s.2.val < columnsOf st.f.val (keys st * 8224) := s.2.isLt
          rw [z, columnsOf, Nat.zero_add, Nat.div_eq_of_lt (by omega)] at this; omega
        exact (Nat.zero_le _).trans_lt (place_spec true M k).2.1
  · obtain ⟨h1, h2⟩ := following_spec hi h
    show w.base.streamed M d i ⊆ _ ∧ #(w.base.streamed M d i) = d
    rw [e4]
    exact ⟨fun j hj => by simp only [mem_erase]; exact (h2 j (List.mem_toFinset.1 hj)).symm,
      (List.toFinset_card_of_nodup h1).trans (following_length ..)⟩
  · have y : yield st #M = #M - st.f.val := by unfold yield; omega
    show (w.base.place M).Injective ∧ (∀ v, (w.base.place M v).2 < _) ∧
      Set.InjOn (w.base.mask M) {s | (w.base.square s).isSome} ∧ ∀ s, (w.base.mask M s).2 < _
    rw [e5, e6, e7, ← y]
    refine ⟨fun u v e => Fin.ext (place_inj false M u.isLt v.isLt e), fun v => (place_spec false M v.isLt).2.2,
      fun s h1 s' h2 e => ?_, fun s => ?_⟩
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h1
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.1 h2
      replace e : mask st M s = mask st M s' := e
      rw [mask, mask, show square st s = _ from hu, show square st s' = _ from hu'] at e
      have := place_inj true M (square_some hu).2 (square_some hu').2 e
      rw [(square_some hu).1, (square_some hu').1] at this
      have b : s.2.val = s'.2.val := by
        have := congrArg (· % width st) this
        simpa only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.2.isLt, Nat.mod_eq_of_lt s'.2.isLt] using this
      exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right s.2.pos (by omega))) (Fin.ext b)
    · show (mask st M s).2 < _
      unfold mask
      cases e : square st s with
      | some u => exact (place_spec true M (square_some e).2).2.2
      | none => exact yield_pos _
  · have a : l.val < st.f.val + 1 := l.isLt
    have b : l'.val < st.f.val + 1 := l'.isLt
    exact Fin.ext (by rw [← val_cast (k := l.val) (by omega), e, val_cast (by omega)])
  · show _root_.Seed.Phase.Game.Sound _ w.base.decDigits ∧ ∀ y, _root_.Seed.Phase.Game.Sound _ (w.base.decCol y)
    rw [e10, e11]; exact ⟨digits_sound, col_sound⟩
  · show (w.base.decCol none _).isSome
    rw [e11]; exact col_finds W J h1 h2 _ fun j => by congr
  · have h : ∃ u, (∀ l, u.1 (w.base.digit l) = t.1 (w.base.digit l)) ∧
      w.base.lin y (fun l => t.1 (w.base.digit l)) u = w.base.lin y (fun l => t.1 (w.base.digit l)) t := ⟨t, fun _ => rfl, rfl⟩
    dsimp only
    rw [dif_pos h]; exact h.choose_spec
  · show (∀ l, C y ω t (w.base.digit l) = 0) ∧ w.base.lin y ω (C y ω t, t) = 0
    rw [e8, e9]; exact hC y ω t

/-! ## Bytes -/

theorem keysWidth_le (y : Slot (types st) → F) : keysWidth y ≤ width st := by
  have : (ranks y).length ≤ keys st := (List.length_filter_le ..).trans (List.length_range ..).le
  exact Nat.div_le_div_right (by omega)

theorem key_lengths {y : Slot (types st) → F} {ω l r x} (h : keyAt y ω l r = some x) :
    x.1.length = 1568 ∧ x.2.length = 205 := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨lt, -⟩ := List.idxOf?_eq_some_iff.1 hk
  have : 1229 * (k + 1) ≤ 1229 * (ranks y).length := Nat.mul_le_mul_left _ lt
  constructor
  · rw [List.length_append, packF_length, rhoBytes, List.length_ofFn, List.length_take, List.length_drop, listAt,
      List.length_map, List.length_range, min_eq_left (by omega)]; rfl
  · rw [List.length_take, List.length_drop, List.length_drop, listAt, List.length_map, List.length_range]; omega

theorem one_to_one : OneToOne := by
  intro st hs
  have hn := hs.2.1
  refine ⟨fun X Y hX hY e => ?_, fun x y hx hy e => ?_, fun a x y hx hy hk e => ?_, fun M i d d' e => ?_,
    fun w x y e c hc => ?_, fun x y e s h => ?_, fun y y' ω ω' l l' r e => ?_⟩
  · have rng : ∀ Z ⊆ committee st, ∀ j ∈ (rising Z).map ZMod.val, 1 ≤ j ∧ j ≤ 128 := fun Z hZ j hj => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
      have := (mem_committee' hn).1 (hZ (mem_rising.1 hi)); omega
    ext j
    rw [← mem_rising, ← mem_vals, Params.setBytes_inj (rng X hX) (rng Y hY) e, mem_vals, mem_rising]
  · refine Params.eq_of_present (Params.flat_inj₂ (c := 1568 + 1) (by omega) (fun a ha => ?_) (fun a ha => ?_)
      (fun a _ b _ k => ?_) e)
    · rw [List.length_cons, hx _ _ (mem_present.1 ha).2]
    · rw [List.length_cons, hy _ _ (mem_present.1 ha).2]
    · exact Prod.ext (Params.val_inj (List.cons.inj k).1) (List.cons.inj k).2
  · obtain ⟨c, r⟩ := x
    obtain ⟨c', r'⟩ := y
    rw [partBytes, partBytes, if_pos hx, if_pos hy] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (hx.trans hy.symm)
    have := (Params.flat_inj (r := []) (s := []) (fun κ _ => by
      rw [piece_length, piece_length]
      have := hk κ
      dsimp only at this
      cases h1 : r κ <;> cases h2 : r' κ <;> simp_all) (congrArg (· ++ []) e2)).1
    refine ⟨e1, fun κ => ?_⟩
    have k1 := hk κ
    have k2 := this κ (by cases κ <;> simp)
    dsimp only at k1 ⊢
    cases h1 : r κ <;> cases h2 : r' κ <;> rw [h1, h2] at k1 k2
    · cases k1
    · cases k1
    · exact congrArg some (Params.packF_inj k2)
  · obtain ⟨e1, e2⟩ := Params.flat_inj (fun j _ => by rw [bytesOf_length, bytesOf_length]) e
    refine ⟨fun j hj => bytesOf_inj (e1 j hj), fun κ x hx => funext fun c => ?_⟩
    have a := responses_at M i d κ (List.idxOf_lt_length_of_mem hx) c
    rwa [Params.packF_inj e2, responses_at M i d' κ (List.idxOf_lt_length_of_mem hx), List.getElem_idxOf, eq_comm] at a
  · have := congrArg (·[c.val]?) (Params.packF_inj e)
    simp only [List.getElem?_take_of_lt hc, Params.ofFn_at'] at this
    exact Option.some.inj this
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨v1, v2⟩ := square_some hv
    have d : v.val / width st = s.1.val := by
      rw [v1, Nat.add_comm, Nat.add_mul_div_right _ _ s.2.pos, Nat.div_eq_of_lt s.2.isLt, Nat.zero_add]
    have m : v.val % width st = s.2.val := by rw [v1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s.2.isLt]
    have at' : ∀ z : Slot (types st) → F, (squaresList z)[v.val]? = some (z s) := fun z => by
      rw [squaresList, listAt, List.getElem?_map, List.getElem?_range v2, Option.map_some,
        dif_pos ⟨d ▸ s.1.isLt, m ▸ s.2.isLt⟩]
      exact congrArg (fun a => some (z a)) (Prod.ext (Fin.ext d) (Fin.ext m))
    exact Option.some.inj ((at' x).symm.trans ((congrArg (·[v.val]?) (Params.packF_inj e)).trans (at' y)))
  · cases h1 : keyAt y ω l r <;> cases h2 : keyAt y' ω' l' r <;> rw [h1, h2] at e
    · have := congrArg List.length e
      rw [leafBytes, leafBytes, Option.map_some, Option.getD_some, List.length_append, (key_lengths h2).1] at this
      simp at this
    · have := congrArg List.length e
      rw [leafBytes, leafBytes, Option.map_some, Option.getD_some, List.length_append, (key_lengths h1).1] at this
      simp at this
    · obtain ⟨e1, e2⟩ := List.append_inj e ((key_lengths h1).1.trans (key_lengths h2).1.symm)
      exact congrArg some (Prod.ext e1 (Params.packF_inj e2))

theorem handed : Handed := by
  intro H st π m c hs hL _ ⟨⟨h0, _⟩, h1, _, _, ⟨k1, k2⟩, h2⟩
  have ko : Log.KeysOk c.keys := by
    have a := congrArg List.length k1
    have b := congrArg List.length k2
    rw [Session.words, Rust.nats_length, List.length_map] at a
    rw [List.length_map] at b
    refine ⟨a.trans b.symm, fun k hk => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (k2 ▸ hk)
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 (mem_present.1 hy).2
    exact hL.2.2.2.2.2 _ _ e
  split at h2
  · cases e : _root_.Seed.Session.carry (Session.planOf H st π m) (Session.env H st π) m with
    | none => exact ⟨[], h1, by rw [h2, e]; rfl, .inl rfl, ko, h0⟩
    | some y =>
      refine ⟨(Session.rows st).flatMap fun v => List.ofFn (y v), h1, by rw [h2, e]; rfl, .inr ?_, ko, h0⟩
      have a := Params.rows_total hs (g := fun v => List.replicate 21 0 ++ List.ofFn (y v)) (a := 0) (b := 1) fun v => by
        have := pad_ge st.plan (v.val + 1)
        rw [List.length_append, List.length_replicate, List.length_ofFn]
        show 21 + (padLen st.plan (v.val + 1) - 21) = _; omega
      have b := pairsLen_eq st
      rw [(layout _ hs.2.2.2.2).2.2.2.2.2.2] at b
      show List.length (List.flatMap _ _) = _
      rw [List.length_flatMap] at a ⊢
      simp only [List.length_append, List.length_replicate, List.sum_map_add, List.map_const', List.sum_replicate,
        smul_eq_mul, rows_length hs.2.2.2.2] at a
      show (List.map (fun v => (List.ofFn (y v)).length) _).sum = st.plan.count.val * 205
      omega
  · exact ⟨[], h1, h2, .inl rfl, ko, h0⟩

end Refine.Seed.Batch.Proof
