import Refine.Seed.Proof.Batch.Frames
import Refine.Seed.Proof.OpenMath

/-! # Values, masked squares and slices -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

open _root_.Seed.Phase (dealing parts sharing checked slices maskedOf extract valuesOf)

variable {H : Calls} {st : setup.Setup} {γ : Ground} {m : Member F (types st)}

/-! ## Sums of powers -/

theorem mix_map {L : List F} (nd : L.Nodup) (p : F → F) (y : F → List F) (n : ℕ) :
    mix (L.map p) (L.map y) n = (List.range n).map fun c => ∑ i ∈ L.toFinset, p i * (y i).getD c 0 := by
  refine List.ext_getElem (by simp [mix]) fun c h1 _ => ?_
  simp only [mix, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [List.sum_toFinset _ nd, ← Fin.sum_univ_fun_getElem]
  refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun k => ?_
  have : k.val < L.length := by simpa using k.isLt
  simp only [Fin.getElem_fin, List.getElem_map, finCongr_apply, Fin.val_cast]
  rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map]

theorem rows_flat (G : ℕ → ℕ → F) (a n : ℕ) :
    ((List.range a).flatMap fun e => (List.range n).map (G e)) = (List.range (a * n)).map fun v => G (v / n) (v % n) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append, List.map_map,
      List.flatMap_singleton]
    refine congrArg _ (List.map_congr_left fun c hc => ?_)
    have hc := List.mem_range.1 hc
    rw [Function.comp, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]; rfl

theorem len_ge (κ : Bool) (a : ℕ) : keys st * (if κ then 8224 else 8268) ≤ yield st a * len st κ a := by
  have y : 1 ≤ yield st a := le_max_left ..
  have := Nat.div_add_mod (keys st * (if κ then 8224 else 8268) + yield st a - 1) (yield st a)
  have := Nat.mod_lt (keys st * (if κ then 8224 else 8268) + yield st a - 1) y
  unfold len; omega

/-- The sums of powers over the points of the active parties are the machine's values. -/
theorem power_values (A : Finset F) (κ : Bool) (sh : F → Option (Bool → Places st → F)) (a : ℕ) :
    ((List.range a).flatMap fun e => mix ((rising A).map (· ^ e))
      ((rising A).map fun i => (List.ofFn ((sh i).getD 0 κ)).take (len st κ #A)) (len st κ #A)) =
    (List.range (a * len st κ #A)).map fun v => extract (τ := types st) A sh κ (placeOf st κ A v) := by
  have hn := len_most (st := st) κ #A
  simp only [mix_map (rising_rises A).nodup, rising_toFinset]
  rw [rows_flat fun e c => ∑ i ∈ A, i ^ e * ((List.ofFn ((sh i).getD 0 κ)).take (len st κ #A)).getD c 0]
  refine List.map_congr_left fun v hv => Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have pos : 0 < len st κ #A := Nat.pos_of_ne_zero fun c => by simp [c] at hv
  have lt := Nat.mod_lt v pos
  rw [List.getD_eq_getElem _ _ (by rwa [places_length hn]), List.getElem_take, List.getElem_ofFn]
  have : (placeOf st κ A v).1 = ⟨v % len st κ #A, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [this]
  cases sh i <;> rfl

theorem raise_spec (powers by' : Slice U16) {p l : List F} (hp : Is powers.val p) (hl : Is by'.val l) (h : p.length = l.length) :
    varve_keys.batch.raise powers by' ⦃ r => Is r.val (List.zipWith (· * ·) p l) ⦄ := by
  have l1 := hp.len
  have l2 := hl.len
  unfold varve_keys.batch.raise varve_keys.batch.raise_loop
  refine index_loop _ (fun k (x : Slice U16) => x.val.length = p.length ∧ ∀ c < p.length, x.val[c]!.val < 3329 ∧
    fv x.val[c]! = p.getD c 0 * if c < k then l.getD c 0 else 1) _ _ _ _ (by simp)
    ⟨l1, fun c _ => ⟨Reduced.at hp.red c, by simpa using hp.getD c⟩⟩ ?_ ?_
  · rintro k it it' x hk e ⟨a1, a2⟩
    have hk : k.val < p.length := by scalar_tac
    unfold varve_keys.batch.raise_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨w, w1, w2⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, a1], fun c hc => ?_⟩
    by_cases d : c = k.val
    · subst d
      have : s.val[k.val]! = w := by rw [hs]; simp [a1, hk]
      rw [this, w2, hy, hz, ← getElem!_pos x.val k.val (by omega), ← getElem!_pos by'.val k.val (by omega), (a2 _ hk).2, hl.getD]
      exact ⟨w1, by simp⟩
    · have : s.val[c]! = x.val[c]! := by rw [hs]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)]
      rw [this, (a2 c hc).2]
      exact ⟨(a2 c hc).1, by simp only [show c < k.val + 1 ↔ c < k.val by omega]⟩
  · rintro it it' x e ⟨a1, a2⟩
    unfold varve_keys.batch.raise_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, is_iff.2 ⟨reduced_of _ fun c hc => (a2 c (by omega)).1, fvs_eq _ _ (by simp; omega) fun c hc => ?_⟩⟩
    rw [(a2 c (by omega)).2, if_pos (by scalar_tac), getElem!_pos _ c (by simp; omega), List.getElem_zipWith,
      List.getD_eq_getElem, List.getD_eq_getElem]

theorem add_squares_spec (list values : Slice U16) {p l : List F} (hp : Is list.val p) (hl : Is values.val l)
    (h : p.length ≤ l.length) :
    varve_keys.batch.add_squares list values ⦃ r => Is r.val (List.zipWith (fun z a => z + a * a) p l) ⦄ := by
  have l1 := hp.len
  have l2 := hl.len
  unfold varve_keys.batch.add_squares varve_keys.batch.add_squares_loop
  refine index_loop _ (fun k (x : Slice U16) => x.val.length = p.length ∧ ∀ c < p.length, x.val[c]!.val < 3329 ∧
    fv x.val[c]! = p.getD c 0 + if c < k then l.getD c 0 * l.getD c 0 else 0) _ _ _ _ (by simp)
    ⟨l1, fun c _ => ⟨Reduced.at hp.red c, by simpa using hp.getD c⟩⟩ ?_ ?_
  · rintro k it it' x hk e ⟨a1, a2⟩
    have hk : k.val < p.length := by scalar_tac
    unfold varve_keys.batch.add_squares_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨z', hz'⟩
    step as ⟨u, u1, u2⟩
    step as ⟨w, w1, w2⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, a1], fun c hc => ?_⟩
    by_cases d : c = k.val
    · subst d
      have : s.val[k.val]! = w := by rw [hs]; simp [a1, hk]
      rw [this, w2, u2, hy, hz, hz', ← getElem!_pos x.val k.val (by omega), ← getElem!_pos values.val k.val (by omega),
        (a2 _ hk).2, hl.getD]
      exact ⟨w1, by simp⟩
    · have : s.val[c]! = x.val[c]! := by rw [hs]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)]
      rw [this, (a2 c hc).2]
      exact ⟨(a2 c hc).1, by simp only [show c < k.val + 1 ↔ c < k.val by omega]⟩
  · rintro it it' x e ⟨a1, a2⟩
    unfold varve_keys.batch.add_squares_loop.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, is_iff.2 ⟨reduced_of _ fun c hc => (a2 c (by omega)).1, fvs_eq _ _ (by simp; omega) fun c hc => ?_⟩⟩
    rw [(a2 c (by omega)).2, if_pos (by scalar_tac), getElem!_pos _ c (by simp; omega), List.getElem_zipWith,
      List.getD_eq_getElem, List.getD_eq_getElem]

theorem power_sums_spec (big : 2 ^ 63 ≤ Usize.max) (f : Usize) (dealers : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (n : Usize)
    {ds : List F} {ys : List (List F)} (hd : Is dealers.val ds) (hr : Are rows.val ys) (h1 : ds.length ≤ 128)
    (h2 : ys.length = ds.length) (h3 : f.val ≤ ds.length) (h4 : ∀ y ∈ ys, n.val ≤ y.length) (h5 : n.val ≤ 2 ^ 40) :
    varve_keys.batch.power_sums f dealers rows n ⦃ r =>
      Is r.val ((List.range (ds.length - f.val)).flatMap fun e => mix (ds.map (· ^ e)) ys n.val) ⦄ := by
  have l1 := hd.len
  unfold varve_keys.batch.power_sums varve_keys.batch.power_sums_loop
  (try dsimp only); refine spec_bind (first_spec _) ?_; rintro all hall
  (try dsimp only); refine spec_bind (alloc.vec.from_elem_spec core.clone.CloneU16 1#u16 _ rfl) ?_; rintro pw ⟨hpw, -⟩
  step as ⟨i3, e3⟩
  have : n.val * i3.val ≤ 2 ^ 40 * 128 := Nat.mul_le_mul h5 (by scalar_tac)
  step as ⟨i4, e4⟩
  step as ⟨i6, e6⟩
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  refine index_loop _ (fun k (x : alloc.vec.Vec U16 × alloc.vec.Vec U16) => Is x.1.val (ds.map (· ^ k)) ∧
    x.2.val.length = k * n.val ∧ Is x.2.val ((List.range k).flatMap fun e => mix (ds.map (· ^ e)) ys n.val)) _ _ _ _ (by simp)
    ⟨by rw [hpw]; simp [Is, nats, residues, l1]; exact .inr rfl, by simp, by simpa using Is.nil⟩ ?_ ?_
  · rintro k it it' ⟨p, out⟩ hk e ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    unfold varve_keys.batch.power_sums_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (combine_is p.slice rows all.slice 0#usize n (k := ds.length) a1 hr (by rw [Session.Proof.slice_val, hall]; simp [l1])
      (by omega) (by simp) h2.ge (fun y hy => by simpa using h4 y (List.mem_of_mem_take hy)) (by simp; omega)) ?_; rintro v hv
    have lv : v.val.length = n.val := by rw [hv.len, mix_length]
    have : (k.val + 1) * n.val ≤ 128 * 2 ^ 40 := Nat.mul_le_mul (by scalar_tac) h5
    (try dsimp only); refine spec_bind (extend16 out _ (by simp only [Session.Proof.slice_val]; rw [a2, lv]; nlinarith)) ?_; rintro out1 e1
    (try dsimp only); refine spec_bind (raise_spec p.slice dealers a1 hd (by simp)) ?_; rintro p1 e2
    refine ret ⟨_, rfl, ?_, by simp [e1, a2, lv]; ring, ?_⟩
    · rw [List.zipWith_map_left, List.zipWith_self] at e2
      simp only [pow_succ]; exact e2
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, e1]
      exact a3.append (by simpa [← h2] using hv)
  · rintro it it' ⟨p, out⟩ e ⟨-, -, a3⟩
    unfold varve_keys.batch.power_sums_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [show i6.val = ds.length - f.val by scalar_tac] at a3⟩

theorem extract_spec (big : 2 ^ 63 ≤ Usize.max) (f : Usize) (dealers : Slice U16)
    (shares : Slice (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16)))) (kind n : Usize) {ds : List F} {ys : List (List F)}
    (hd : Is dealers.val ds) (hs : ∀ s ∈ shares.val, kind.val < s.val.length)
    (hr : shares.val.map (fun s => (sharesV s).getD kind.val []) = ys.map residues) (h1 : ds.length ≤ 128)
    (h2 : ys.length = ds.length) (h3 : f.val ≤ ds.length) (h4 : ∀ y ∈ ys, n.val ≤ y.length) (h5 : n.val ≤ 2 ^ 40) :
    varve_keys.batch.extract f dealers shares kind n ⦃ r =>
      Is r.1.val.val ((List.range (ds.length - f.val)).flatMap fun e => mix (ds.map (· ^ e)) ys n.val) ∧
      r.2.val.map sharesV = shares.val.map fun s => (sharesV s).set kind.val [] ⦄ := by
  have l1 := hd.len
  have l2 : shares.val.length = ds.length := by rw [← h2]; simpa using congrArg List.length hr
  unfold varve_keys.batch.extract varve_keys.batch.extract_loop
  refine spec_bind (index_loop _ (fun k (x : Slice _ × alloc.vec.Vec (alloc.vec.Vec U16)) =>
    x.1.val.length = shares.val.length ∧ x.1.val.drop k = shares.val.drop k ∧
      (x.1.val.take k).map sharesV = (shares.val.take k).map (fun s => (sharesV s).set kind.val []) ∧
      x.2.val.map Session.words = (shares.val.take k).map fun s => (sharesV s).getD kind.val [])
    (fun x => x.1.val.map sharesV = shares.val.map (fun s => (sharesV s).set kind.val []) ∧ Are x.2.val ys) _ _ _ (by simp)
    ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨x, rows⟩ hk e ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    have hk : k.val < shares.val.length := by scalar_tac
    have ex : x.val[k.val] = shares.val[k.val] := by
      have := List.getElem_of_eq a2 (i := 0) (by simp; omega)
      simpa using this
    have lr : rows.val.length = k.val := by have := congrArg List.length a4; simp at this; omega
    have kd := hs _ (List.getElem_mem hk)
    unfold varve_keys.batch.extract_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, back, e1, e2⟩
    rw [ex] at e1
    subst e1
    step as ⟨z, back1, e3, e4⟩
    step as ⟨rows1, e5⟩
    refine ⟨_, rfl, by simp [e2, a1], ?_, ?_, ?_⟩
    · simp only [e2, Slice.set_val_eq]
      rw [List.drop_set_of_lt (by omega), ← List.drop_drop, a2, List.drop_drop]
    · simp only [e2, e4, Slice.set_val_eq]
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.take_succ_eq_append_getElem hk, List.map_append,
        List.map_append, List.take_set_of_le le_rfl, a3, List.getElem_set_self]
      simp [sharesV, List.map_set, Session.words]; rfl
    · rw [e5, List.take_succ_eq_append_getElem hk, List.map_append, List.map_append, a4, e3]
      simp [sharesV, kd]
  · rintro it it' ⟨x, rows⟩ e ⟨a1, -, a3, a4⟩
    dsimp only at a1 a3 a4
    unfold varve_keys.batch.extract_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by scalar_tac)] at a4
    rw [List.take_of_length_le (by scalar_tac), List.take_of_length_le (by scalar_tac)] at a3
    exact ⟨_, rfl, a3, a4.trans hr⟩
  rintro ⟨x, rows⟩ ⟨b1, b2⟩
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (power_sums_spec big f dealers rows.slice n hd b2 h1 h2 h3 h4 h5) ?_; rintro v hv
  (try dsimp only); refine spec_bind (wipe_ok _) ?_; rintro s -
  exact ret ⟨hv, b1⟩

/-! ## Slices -/

theorem columns_mono (f : ℕ) {a b : ℕ} (h : a ≤ b) : columnsOf f a ≤ columnsOf f b := Nat.div_le_div_right (by omega)

/-- The first round on a list whose slots y holds gives the machine's slices. -/
theorem spread_model (hr : Ready H st) {A : Finset F} (hA : Many st A) (readers list : Slice U16)
    (h1 : nats readers.val = numbers A) {L : List F} (h2 : Is list.val L) (h3 : L.length ≤ keys st * 8224)
    (y : _root_.Seed.Phase.Slot (types st) → F)
    (hy : ∀ k c, c.val < columnsOf st.f.val L.length → y (k, c) = L.getD (k.val * columnsOf st.f.val L.length + c.val) 0) :
    open.spread st.n st.f readers list ⦃ r => r.val.map octets = (parties st).map (fun j =>
      sliceBytes (columnsOf st.f.val L.length) (slices A y j)) ∧ ∀ p ∈ r.val, p.val.length ≤ 2 ^ 50 ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hA.sizes hr.2.1
  have big := hr.1
  have hk : keys st ≤ 2 ^ 14 := hr.2.1.2.2.2.2.2.2.2.1
  have ll := h2.len
  have hw : columnsOf st.f.val L.length ≤ width st := columns_mono _ h3
  have hw' : columnsOf st.f.val L.length ≤ L.length + st.f.val := Nat.div_le_self ..
  refine spec_mono (Refine.Seed.Proof.spreading.2.1 st.n st.f readers list (by omega)
    (List.Nodup.of_map _ (show (nats readers.val).Nodup from h1 ▸ (numbers_rise _).imp ne_of_lt))
    (fun x hx => numbers_range a3 (committee_eq a3 ▸ hA.1) _ (h1 ▸ List.mem_map_of_mem hx)) h2.red
    (by unfold packedLen; simp only [Slice.length]; omega)) fun r e => ?_
  rw [h2.eq, h1] at e
  refine ⟨e.trans ?_, fun p hp => ?_⟩
  · rw [parties, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range'_1.1 hj
    rw [Function.comp, slices]
    by_cases c : (j : F) ∈ A
    · rw [if_pos ((mem_numbers (by omega)).2 c), if_pos c]
      refine congrArg packF (List.ext_getElem (by simp [sliceFor]; omega) fun k h4 _ => ?_)
      have h4 : k < columnsOf st.f.val L.length := by simpa [sliceFor] using h4
      simp only [sliceFor, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_ofFn]
      exact Finset.sum_congr rfl fun l _ => congrArg _ (hy l ⟨k, by omega⟩ h4).symm
    · rw [if_neg (mt (mem_numbers (by omega)).1 c), if_neg c]; rfl
  · obtain ⟨j, -, ej⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem hp : nats p.val ∈ List.map _ _)
    have := congrArg List.length ej
    rw [Rust.nats_length] at this
    split_ifs at this
    · rw [pack12_length, residues, List.length_map, sliceFor, List.length_map, List.length_range, packedLen] at this; omega
    · exact this ▸ Nat.zero_le _

section
variable [varve_keys.Ext] (hH : CallsAre H) (hr : Ready H st) {fr : deal.Frame}
include hH hr

omit [varve_keys.Ext] hH in
/-- The member's points of the values, and its slices of the masked squares. -/
theorem squares_model (h : Framed H st γ m fr)
    (shares : Slice (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16)))) (sh : F → Option (Bool → Places st → F))
    (h1 : shares.val.map sharesV = (rising (activeOf st m)).map fun i => sharesList st #(activeOf st m) ((sh i).getD 0)) :
    varve_keys.batch.squares st fr shares ⦃ r =>
      let A := activeOf st m
      words r.1.1.val = residues ((List.range (yield st #A * len st false #A)).map fun v =>
        extract (τ := types st) A sh false (placeOf st false A v)) ∧
      r.1.2.val.map octets = (parties st).map (fun j =>
        sliceBytes (width st) (slices A (maskedOf (planOf H st γ m) A sh) j)) ∧
      ∀ p ∈ r.1.2.val, p.val.length ≤ 2 ^ 50 ⦄ := by
  obtain ⟨s0, s1, hD, hs, rg, lm, r2⟩ := h.facts hr
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.many.sizes hr.2.1
  have big := hr.1
  have hk : st.plan.count.val ≤ 2 ^ 14 := hr.2.1.2.2.2.2.2.2.2.1
  have l0 : s0.len.val = len st false #(activeOf st m) := (hs false).2.1
  have l1 : s1.len.val = len st true #(activeOf st m) := (hs true).2.1
  have hd : Is fr.members.val (rising (activeOf st m)) := Is.of_numbers h.members
  have lr := rising_length (activeOf st m)
  have two : ∀ (x : List (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16)))) (g : F → List (List ℕ)),
      x.map sharesV = (rising (activeOf st m)).map g → (∀ i, (g i).length = 2) → ∀ s ∈ x, s.val.length = 2 := fun x g e hg s hs => by
    obtain ⟨i, -, ei⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem hs : sharesV s ∈ List.map g _)
    have := hg i
    rwa [ei, sharesV, List.length_map] at this
  have long : ∀ κ, ∀ y ∈ (rising (activeOf st m)).map fun i => (List.ofFn ((sh i).getD 0 κ)).take (len st κ #(activeOf st m)),
      len st κ #(activeOf st m) ≤ y.length := fun κ y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact (places_length (len_most ..) _).ge
  unfold varve_keys.batch.squares
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (sharing_at (fr := fr) (kind := 0#usize) (s := s0) (by simp [hD.two])) ?_; rintro s0' rfl
  (try dsimp only); refine spec_bind (extract_spec big st.f fr.members.slice shares 0#usize s0'.len (ys := (rising (activeOf st m)).map fun i =>
      (List.ofFn ((sh i).getD 0 false)).take (len st false #(activeOf st m))) hd (fun s hs => by
      rw [two _ _ h1 (fun _ => rfl) s hs]; decide)
    (by rw [show (fun s => (sharesV s).getD (0#usize : Usize).val []) = (·.getD 0 []) ∘ sharesV from rfl, ← List.map_map, h1,
      List.map_map, List.map_map]; rfl) (by omega) (List.length_map _) (by omega) (by rw [l0]; exact long false) (hD.len0.trans (by norm_num))) ?_; rintro ⟨va, sh1⟩ ⟨v1, v2⟩
  dsimp only at v1 v2
  rw [show (fun s => (sharesV s).set (0#usize : Usize).val []) = (·.set 0 []) ∘ sharesV from rfl, ← List.map_map, h1,
    List.map_map] at v2
  (try dsimp only); refine spec_bind (sharing_at (fr := fr) (kind := 1#usize) (s := s1) (by simp [hD.two])) ?_; rintro s1' rfl
  (try dsimp only); refine spec_bind (extract_spec big st.f fr.members.slice sh1 1#usize s1'.len (ys := (rising (activeOf st m)).map fun i =>
      (List.ofFn ((sh i).getD 0 true)).take (len st true #(activeOf st m))) hd (fun s hs => by
      rw [two _ _ v2 (fun _ => rfl) s hs]; decide)
    (by rw [show (fun s => (sharesV s).getD (1#usize : Usize).val []) = (·.getD 1 []) ∘ sharesV from rfl, ← List.map_map, v2,
      List.map_map, List.map_map]; rfl) (by omega) (List.length_map _) (by omega) (by rw [l1]; exact long true) (hD.len1.trans (by norm_num))) ?_; rintro ⟨ze, sh2⟩ ⟨z1, -⟩
  dsimp only at z1
  rw [l0, power_values, lr, ← a5] at v1
  rw [l1, power_values, lr, ← a5] at z1
  have g0 := len_ge (st := st) false #(activeOf st m)
  have g1 := len_ge (st := st) true #(activeOf st m)
  rw [if_neg Bool.false_ne_true] at g0
  rw [if_pos rfl] at g1
  replace g0 := (Nat.mul_le_mul_left (keys st) (show 8224 ≤ 8268 by norm_num)).trans g0
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have e1 : i1.val = keys st * 8224 := by rw [hi1, hi]
  step as ⟨w, hw⟩
  have iw := z1.take i1.val
  rw [← hw, ← List.map_take, List.take_range, min_eq_left (by omega), e1] at iw
  (try dsimp only); refine spec_bind (add_squares_spec w.slice va.val.slice iw v1 (by simpa only [List.length_map, List.length_range] using g0)) ?_; rintro s6 h6
  have l6 : (List.zipWith (fun z a => z + a * a) ((List.range (keys st * 8224)).map fun v =>
      extract (τ := types st) (activeOf st m) sh true (placeOf st true (activeOf st m) v))
      ((List.range (yield st #(activeOf st m) * len st false #(activeOf st m))).map fun v =>
      extract (τ := types st) (activeOf st m) sh false (placeOf st false (activeOf st m) v))).length = keys st * 8224 := by
    simpa only [List.length_zipWith, List.length_map, List.length_range] using min_eq_left g0
  refine spec_bind (spread_model hr h.many fr.members.slice s6 h.members h6 l6.le (maskedOf (planOf H st γ m) (activeOf st m) sh)
    fun k c _ => ?_) fun ps ⟨p1, p2⟩ => ?_
  · rw [l6]
    show ((square st (k, c)).map fun v => extract (τ := types st) (activeOf st m) sh false (placeOf st false (activeOf st m) v.val) ^ 2 +
      extract (τ := types st) (activeOf st m) sh true (mask st (activeOf st m) (k, c))).getD 0 = List.getD _ (k.val * width st + c.val) 0
    unfold mask square
    split
    · rw [List.getD_eq_getElem _ _ (by rwa [l6]), List.getElem_zipWith, List.getElem_map, List.getElem_map, List.getElem_range,
        List.getElem_range, ← sq]
      exact add_comm _ _
    · rw [List.getD_eq_default _ _ (by rw [l6]; exact not_lt.1 ‹_›)]; rfl
  · rw [l6] at p1
    exact ret ⟨v1, p1, p2⟩

omit [varve_keys.Ext] hH in
/-- The slices of the list of keys are the machine's. -/
theorem spread_keys_model {A : Finset F} (hA : Many st A) (readers list : Slice U16) (h1 : nats readers.val = numbers A)
    (y : _root_.Seed.Phase.Slot (types st) → F) (ω x) (h2 : Is list.val (keysList H y ω x))
    (h3 : list.val.length = (ranks y).length * 1229) :
    open.spread st.n st.f readers list ⦃ r => r.val.map octets = (parties st).map (fun j =>
      sliceBytes (keysWidth y) (slices A (keysAt H y ω x) j)) ∧ ∀ p ∈ r.val, p.val.length ≤ 2 ^ 50 ⦄ := by
  have ll := h2.len
  have hk : (ranks y).length ≤ keys st := (List.length_filter_le ..).trans (by simp)
  have e : columnsOf st.f.val (keysList H y ω x).length = keysWidth y := by rw [← ll, h3]; rfl
  rw [← e]
  exact spread_model hr hA readers list h1 h2 (by omega) _ fun k c hc => by rw [e] at hc ⊢; exact if_pos hc

end

end Refine.Seed.Batch.Proof
