import Refine.Seed.Proof.TableCode

/-! # Reading the model's table: Passes, read and opened -/

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed

namespace Model
open Finset

/-! ## Pads as lists -/

abbrev PadT (tl : ℕ) := (Fin 21 → F) × (Fin tl → F)
abbrev PairT (tl : ℕ) := PadT tl × (Fin 21 → F)

/-- A pad with its mask as values: head, tail, mask. -/
def flat {tl : ℕ} (p : PairT tl) : List F := padList p.1 ++ List.ofFn p.2

theorem padList_eq {tl : ℕ} (p : PadT tl) : padList p = List.ofFn (join tl p) :=
  (List.ofFn_fin_append p.1 p.2).symm

theorem padList_length {tl : ℕ} (p : PadT tl) : (padList p).length = 21 + tl := by
  rw [padList_eq, List.length_ofFn]

theorem getD_ofFn {n : ℕ} (f : Fin n → F) (i : Fin n) : (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

/-- A slice of a list, as a function of the place. -/
theorem slice_eq (l : List F) (a n : ℕ) (h : a + n ≤ l.length) :
    (l.drop a).take n = List.ofFn fun i : Fin n => l.getD (a + i.val) 0 := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, List.length_ofFn]; omega
  intro i h1 h2
  rw [List.length_ofFn] at h2
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getD_eq_getElem _ _ (by dsimp only; omega)]

theorem padList_pairOf {tl : ℕ} (l : List F) (h : 21 + tl ≤ l.length) :
    padList (pairOf tl l).1 = l.take (21 + tl) := by
  have h1 := slice_eq l 0 21 (by omega)
  have h2 := slice_eq l 21 tl h
  simp only [List.drop_zero, Nat.zero_add] at h1
  rw [List.take_add, h1, h2]; rfl

theorem ofFn_pairOf {tl : ℕ} (l : List F) (h : 21 + tl + 21 ≤ l.length) :
    List.ofFn (pairOf tl l).2 = (l.drop (21 + tl)).take 21 := (slice_eq l _ _ h).symm

theorem flat_pairOf {tl : ℕ} (l : List F) (h : l.length = 21 + tl + 21) : flat (pairOf tl l) = l := by
  rw [flat, padList_pairOf l (by omega), ofFn_pairOf l (by omega),
    List.take_of_length_le (l := l.drop _) (by rw [List.length_drop]; omega), List.take_append_drop]

/-- The code's check value is the mask plus the Hankel product. -/
theorem tagOf_eq {tl : ℕ} (c : List F) (g : Fin 246 → F) (hc : c.length = 246) (hg : ∀ i : Fin 246, c.getD i.val 0 = g i)
    (p : PadT tl) (mask : Fin 21 → F) :
    tagOf c (padList p) (List.ofFn mask) = List.ofFn (mask + _root_.Seed.hankel 21 g (join tl p)) := by
  unfold tagOf
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [getD_ofFn, Pi.add_apply]
  congr 1
  show _ = ∑ j : Fin (21 + tl), (if h : i.val + j.val < 246 then g ⟨_, h⟩ else 0) * join tl p j
  refine Fintype.sum_equiv (finCongr (padList_length p)) _ _ fun k => ?_
  congr 1
  · split_ifs with h
    · exact hg ⟨_, h⟩
    · exact List.getD_eq_default _ _ (by rw [hc]; exact Nat.le_of_not_lt h)
  · simp only [Fin.getElem_fin, padList_eq, List.getElem_ofFn]; rfl

/-- The code's test and point against an entry e, on a pad y. -/
theorem givesAny_eq {tl m : ℕ} (hm : m = 21 + tl) (c : List F) (g : Fin 246 → F) (hc : c.length = 246)
    (hg : ∀ i : Fin 246, c.getD i.val 0 = g i) (pd : ℕ → ℕ → ℕ → Key → List F) (u j h : ℕ) (k : Key) (y e : PairT tl)
    (hy : pd u j h k = flat y) (off : List F) (hoff : (off ++ List.replicate m 0).take m = padList e.1)
    [Decidable (y.2 + _root_.Seed.hankel 21 g (join tl y.1) = e.2)] :
    givesAny pd c m u j h k off (List.ofFn e.2) =
      if y.2 + _root_.Seed.hankel 21 g (join tl y.1) = e.2 then some (padList (y.1 + e.1)) else none := by
  subst hm
  have h1 : (flat y).take (21 + tl) = padList y.1 := List.take_left' (padList_length _)
  have h2 : (flat y).drop (21 + tl) = List.ofFn y.2 := List.drop_left' (padList_length _)
  have h3 : List.zipWith (· + ·) (padList y.1) (off ++ List.replicate (21 + tl) 0) = padList (y.1 + e.1) := by
    rw [List.zipWith_eq_zipWith_take_min, padList_length,
      min_eq_left (by rw [List.length_append, List.length_replicate]; omega), hoff,
      List.take_of_length_le (by rw [padList_length])]
    simp only [padList_eq, map_add]
    apply List.ext_getElem
    · simp only [List.length_zipWith, List.length_ofFn, min_self]
    intro i _ _
    simp only [List.getElem_zipWith, List.getElem_ofFn, Pi.add_apply]
  simp only [givesAny, hy, h1, h2, tagOf_eq c g hc hg, List.ofFn_inj, h3]

/-- Lagrange's weights on lists of pads give the model's interpolation. -/
theorem combo_eq {tl m : ℕ} (hm : m = 21 + tl) (xs : List F) (hn : xs.Nodup) (Y : F → PadT tl) (ys : List (List F))
    (hys : ys = xs.map fun x => padList (Y x)) :
    (List.ofFn fun i : Fin m => ∑ c : Fin ys.length, (lagrange xs 0).getD c.val 0 * ys[c].getD i.val 0) =
      padList (_root_.Seed.through xs.toFinset Y 0) := by
  subst hm hys
  rw [← lagrange_through xs hn Y 0, padList_eq, map_sum]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Finset.sum_apply]
  refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun k => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  · rw [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
  · simp only [Fin.getElem_fin, List.getElem_map, padList_eq, getD_ofFn]; rfl

theorem allSome_map {α : Type} (ys : List α) : (ys.map some).allSome = some ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.allSome] at ih ⊢; simp [List.mapM_cons, ih]

theorem allSome_none {α : Type} (l : List (Option α)) (h : none ∈ l) : l.allSome = none := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.allSome] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h'
    · simp [List.mapM_cons]
    · have := ih h'
      cases y <;> simp [List.mapM_cons, this]

/-! ## Points of parties -/

theorem cast_inj {a b : ℕ} (ha : a < 3329) (hb : b < 3329) (h : (a : F) = b) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b 3329).1 h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem pt_mem {l : List U16} (hl : ∀ x ∈ l, x.val < 3329) {j : U16} (hj : j.val < 3329) : pt j ∈ pts l ↔ j ∈ l := by
  simp only [pts, List.mem_toFinset, List.mem_map]
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun h => ⟨j, h, rfl⟩⟩
  rwa [← UScalar.eq_of_val_eq (cast_inj (hl x hx) hj e)]

theorem nodup_cast {l : List ℕ} (hl : l.Pairwise (· < ·)) (hb : ∀ x ∈ l, x < 3329) :
    (l.map (Nat.cast : ℕ → F)).Nodup :=
  List.Nodup.map_on (fun x hx y hy e => cast_inj (hb x hx) (hb y hy) e) (hl.imp fun h => h.ne)

theorem coe_map (l : List ℕ) : (l.map fun x => (x : F)) = l.map (Nat.cast : ℕ → F) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons (x : F)) ih

theorem setOf_rises (b : List U8) (a : ℕ) : (setOf b a).Pairwise (· < ·) := by
  refine List.Pairwise.filterMap _ (fun x y h u hu v hv => ?_) List.pairwise_lt_range
  split_ifs at hu hv
  simp at hu hv
  omega

/-! ## The model's world of a row -/

section
variable {S : Type} {run : S → Dig} {st : setup.Setup} {hd : table.Head} {rw : table.Row}
  {ω : (setupOf S st).Draws Key Key} {s : S}
  {D : (setupOf S st).Deal} {X : (setupOf S st).Fix Key}

theorem padLen_ge (pl : setup.Plan) (u : ℕ) : 21 ≤ padLen pl u := by unfold padLen; split_ifs <;> omega

theorem padLen_le (pl : setup.Plan) (u : ℕ) : padLen pl u ≤ 226 := by unfold padLen; split_ifs <;> omega

/-- The pads of a draw, as lists. -/
def pdOf {S : Type} (st : setup.Setup) (ω : (setupOf S st).Draws Key Key) (s : S) (u j h : ℕ) (k : Key) : List F :=
  flat (tl := padLen st.plan (r32 u).val - 21) (ω.pad s (r32 u) (j : F) (h : F) k)

theorem padIs_of [varve.Ext] {r : Array U8 48#usize} (h : Oracles st run r ω s) : PadIs st.plan r (pdOf st ω s) := by
  intro u j h' κ n hn
  refine spec_mono (h.2.2.1 u j h' κ n hn) fun e ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩
  have hu : (r32 u.val).val = u.val := Nat.mod_eq_of_lt (by scalar_tac)
  have := padLen_ge st.plan u.val
  unfold pdOf
  rw [← flat_pairOf (tl := padLen st.plan (r32 u.val).val - 21) (fvs e.val)
    (by rw [hu, fvs, List.length_map]; have : e.val.length = n.val := h1; omega), h3]
  rfl

theorem row_val (hs : SetupOk st) (h : rw.u.val ≤ rowsOf st.plan) : (rowN rw).val = rw.u.val := by
  obtain ⟨-, -, -, -, -, h1, h2, -⟩ := hs
  exact Nat.mod_eq_of_lt (by unfold rowsOf at h; omega)

theorem rowOk_of (hs : SetupOk st) (h : RowHolds st hd rw ω s D X) : RowOk st hd rw := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  rw [row_val hs h2] at h3
  exact ⟨h1, h2, h4, h3⟩

open Classical in
/-- A key against the model's entry: the code's test is Fits, and its point is gives. -/
theorem gives_model (hh : HeadIs st hd ω s D X) (j h : ℕ) (k : Key) (off e : List F)
    (hoff : (off ++ List.replicate (padLen st.plan (rowN rw).val) 0).take (padLen st.plan (rowN rw).val) =
      padList (_root_.Seed.Setup.entry ω s D X (rowN rw) j h).1)
    (he : e = List.ofFn (_root_.Seed.Setup.entry ω s D X (rowN rw) j h).2) :
    givesAny (pdOf st ω s) (fvs hd.coin.val) (padLen st.plan (rowN rw).val) rw.u.val j h k off e =
      if _root_.Seed.Setup.Fits ω s D X (rowN rw) j h k then
        some (padList (_root_.Seed.Setup.gives ω s D X (rowN rw) j h k)) else none := by
  obtain ⟨⟨-, -, -, -, -, -, -, hc, -⟩, -, -, -, hg⟩ := hh
  have hc' : hd.coin.val.length = 246 := hc
  subst he
  refine Eq.trans (givesAny_eq (tl := padLen st.plan (rowN rw).val - 21) (by have := padLen_ge st.plan (rowN rw).val; omega)
    (fvs hd.coin.val) (_root_.Seed.Setup.coin ω s D 0) (by rw [fvs, List.length_map, hc'])
    (fun i => by
      rw [← hg i, fvs, List.getD_eq_getElem _ _ (by rw [List.length_map, hc']; exact i.isLt), List.getElem_map,
        getElem!_pos _ _ (by rw [hc']; exact i.isLt)])
    (pdOf st ω s) rw.u.val j h k (ω.pad s (rowN rw) j h k) (_root_.Seed.Setup.entry ω s D X (rowN rw) j h) rfl off hoff)
    (if_congr Iff.rfl rfl rfl)

theorem small (hs : SetupOk st) (hh : HeadOk st hd) : (∀ x ∈ hd.dealers.val, x.val < 3329) ∧
    (∀ x ∈ hd.missing.val, x.val < 3329) ∧ ∀ x ∈ hd.helpers.val, x.val < 3329 := by
  obtain ⟨-, h1, h2, -, h3, -⟩ := hh
  have hn := hs.2.1
  refine ⟨fun x hx => by have := (h1 x hx).2; omega, fun x hx => ?_, fun x hx => by have := (h3 x hx).2; omega⟩
  have : x.val ∈ Rust.nats hd.missing.val := List.mem_map_of_mem hx
  rw [h2, List.mem_filter, List.mem_range'_1] at this
  omega

open Classical in
theorem dealer_eq (hh : HeadIs st hd ω s D X) (hr : RowHolds st hd rw ω s D X) {j : U16} {k : ℕ}
    (hk0 : hd.dealers.val.idxOf? j = some k) (κ : Key) :
    givesAny (pdOf st ω s) (fvs hd.coin.val) (padLen st.plan (rowN rw).val) rw.u.val j.val 0 κ
      (if k < st.t.val then [] else ((fvs rw.values.val).drop
        (21 * hd.dealers.length + padLen st.plan (rowN rw).val * (k - st.t.val))).take (padLen st.plan (rowN rw).val))
      (((fvs rw.values.val).drop (21 * k)).take 21) =
    if _root_.Seed.Setup.Passes ω s D X (rowN rw) (pt j) {0} (fun _ => κ) then
      some (padList (_root_.Seed.Setup.read ω s D X (rowN rw) (pt j) {0} fun _ => κ)) else none := by
  obtain ⟨hk, rfl, -⟩ := List.idxOf?_eq_some_iff.1 hk0
  obtain ⟨-, -, hl, -, hd1, -⟩ := hr
  obtain ⟨h1, h2⟩ := hd1 k hk
  rw [getElem!_pos hd.dealers.val k hk] at h1 h2
  have hm := padLen_ge st.plan (rowN rw).val
  have hj : pt hd.dealers.val[k] ∈ D.dealers := by
    rw [hh.2.1]; exact List.mem_toFinset.2 (List.mem_map_of_mem (List.getElem_mem hk))
  rw [gives_model hh]
  · rw [show ((hd.dealers.val[k].val : ℕ) : F) = pt hd.dealers.val[k] from rfl, Nat.cast_zero]
    refine if_congr ?_ ?_ rfl
    · simp [_root_.Seed.Setup.Passes, _root_.Seed.Setup.places, hj]
    · simp [_root_.Seed.Setup.read, _root_.Seed.through]
  · rw [Nat.cast_zero]
    refine Eq.trans ?_ h2.symm
    split_ifs with c
    · rw [List.nil_append, List.take_replicate, min_self]
    · rw [if_neg c] at h2
      exact List.take_left' (by rw [← h2]; exact (padList_length _).trans (Nat.add_sub_cancel' hm))
  · rw [Nat.cast_zero, slice_eq _ _ _ ?_]
    · exact congrArg List.ofFn h1
    · have : rw.values.val.length = _ := hl
      have hk' : k < hd.dealers.length := hk
      rw [fvs, List.length_map, this]; omega

open Classical in
theorem helper_eq (hh : HeadIs st hd ω s D X) (hr : RowHolds st hd rw ω s D X) {j : U16} {k : ℕ}
    (hk0 : hd.missing.val.idxOf? j = some k) {x : ℕ} (hx : x ∈ Rust.nats hd.helpers.val) (κ : Key) :
    (((Rust.nats hd.helpers.val).idxOf? x).bind fun i =>
      givesAny (pdOf st ω s) (fvs hd.coin.val) (padLen st.plan (rowN rw).val) rw.u.val j.val x κ
        (((fvs rw.values.val).drop (21 * hd.dealers.length + padLen st.plan (rowN rw).val * (hd.dealers.length - st.t.val) +
          (padLen st.plan (rowN rw).val + 21) * (k * hd.helpers.length + i))).take (padLen st.plan (rowN rw).val))
        (((fvs rw.values.val).drop (21 * hd.dealers.length + padLen st.plan (rowN rw).val * (hd.dealers.length - st.t.val) +
          (padLen st.plan (rowN rw).val + 21) * (k * hd.helpers.length + i) + padLen st.plan (rowN rw).val)).take 21)) =
    if _root_.Seed.Setup.Fits ω s D X (rowN rw) (pt j) x κ then
      some (padList (_root_.Seed.Setup.gives ω s D X (rowN rw) (pt j) x κ)) else none := by
  obtain ⟨hk, rfl, -⟩ := List.idxOf?_eq_some_iff.1 hk0
  rcases hi0 : (Rust.nats hd.helpers.val).idxOf? x with _ | i
  · exact absurd hx (List.idxOf?_eq_none_iff.1 hi0)
  obtain ⟨hi, rfl, -⟩ := List.idxOf?_eq_some_iff.1 hi0
  have hi' : i < hd.helpers.val.length := by rwa [Rust.nats, List.length_map] at hi
  obtain ⟨-, -, hl, -, -, hd2⟩ := hr
  have h := hd2 k hk i hi'
  dsimp only at h
  rw [getElem!_pos hd.missing.val k hk, getElem!_pos hd.helpers.val i hi'] at h
  have hx' : (((Rust.nats hd.helpers.val)[i] : ℕ) : F) = pt hd.helpers.val[i] := by
    simp only [Rust.nats, List.getElem_map]; rfl
  have hm := padLen_ge st.plan (rowN rw).val
  have hl' : (fvs rw.values.val).length = _ := (List.length_map _).trans hl
  rw [Option.bind_some]
  generalize fvs rw.values.val = l at h hl' ⊢
  generalize 21 * hd.dealers.length + padLen st.plan (rowN rw).val * (hd.dealers.length - st.t.val) = own at h hl' ⊢
  have hb : (padLen st.plan (rowN rw).val + 21) * (k * hd.helpers.length + i) + (padLen st.plan (rowN rw).val + 21) ≤
      (padLen st.plan (rowN rw).val + 21) * hd.missing.length * hd.helpers.length := by
    rw [← Nat.mul_succ, Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)))
    have : i < hd.helpers.length := hi'
    rw [Nat.succ_mul]; omega
  generalize (padLen st.plan (rowN rw).val + 21) * (k * hd.helpers.length + i) = c at h hb ⊢
  have hz : ((l.drop (own + c)).take (padLen st.plan (rowN rw).val + 21)).length = padLen st.plan (rowN rw).val + 21 := by
    rw [List.length_take, List.length_drop]; omega
  have e21 : 21 + (padLen st.plan (rowN rw).val - 21) = padLen st.plan (rowN rw).val := Nat.add_sub_cancel' hm
  refine gives_model hh _ _ κ _ _ ?_ ?_
  · rw [hx']
    refine Eq.trans ?_ (congrArg (fun e => padList e.1) h).symm
    refine Eq.trans ?_ (padList_pairOf (tl := padLen st.plan (rowN rw).val - 21) _ (by omega)).symm
    rw [e21, List.take_take, min_eq_left (by omega)]
    exact List.take_left' (by rw [List.length_take, List.length_drop]; omega)
  · rw [hx']
    refine Eq.trans ?_ (congrArg (fun e => List.ofFn e.2) h).symm
    refine Eq.trans ?_ (ofFn_pairOf (tl := padLen st.plan (rowN rw).val - 21) _ (by omega)).symm
    rw [e21, List.drop_take, List.drop_drop, List.take_take, Nat.add_sub_cancel_left, min_self]

open Classical in
/-- On the model's table, what the code reads is what the model reads. -/
theorem readAny_eq (hs : SetupOk st) (hh : HeadIs st hd ω s D X) (hr : RowHolds st hd rw ω s D X) (j : U16)
    (b : List U8) : readAny st hd (pdOf st ω s) rw.u.val (fvs rw.values.val) j b =
      readField st hd ω s D X (rowN rw) j b := by
  have hm : padLen st.plan rw.u.val = padLen st.plan (rowN rw).val := by rw [row_val hs hr.2.1]
  obtain ⟨sd, sm, sh⟩ := small hs hh.1
  unfold readAny readField decodeField
  rw [hm]
  dsimp only
  rcases hk : hd.dealers.val.idxOf? j with _ | k
  swap
  · obtain ⟨hk', e, -⟩ := List.idxOf?_eq_some_iff.1 hk
    rw [if_pos (e ▸ List.getElem_mem hk')]
    dsimp only
    by_cases c : b.length = 32
    · rw [if_pos c, if_pos c, Option.bind_some]
      exact dealer_eq hh hr hk _
    · rw [if_neg c, if_neg c]; rfl
  have hj := List.idxOf?_eq_none_iff.1 hk
  rw [if_neg hj]
  rcases hk : hd.missing.val.idxOf? j with _ | k
  · rw [if_neg (List.idxOf?_eq_none_iff.1 hk)]; rfl
  obtain ⟨hk', e, -⟩ := List.idxOf?_eq_some_iff.1 hk
  have hjm : j ∈ hd.missing.val := e ▸ List.getElem_mem hk'
  rw [if_pos hjm]
  dsimp only
  simp only [coe_map]
  have hrise := setOf_rises b 0
  generalize Refine.Seed.setOf b 0 = named at hrise ⊢
  by_cases c : b.length = 16 + 32 * (st.f.val + 1) ∧ (∀ x ∈ named, x ≤ st.n.val) ∧ named.length = st.f.val + 1
  swap
  · rw [if_neg c, if_neg fun h => c ⟨h.1, h.2.1, h.2.2.1⟩]; rfl
  rw [if_pos c]
  by_cases c' : ∀ x ∈ named, x ∈ Rust.nats hd.helpers.val
  swap
  · rw [if_neg fun h => c' h.2.2.2, allSome_none]
    · rfl
    push Not at c'
    obtain ⟨x, hx, hx'⟩ := c'
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    refine List.mem_iff_getElem.2 ⟨n, by rw [List.length_mapIdx]; exact hn, ?_⟩
    rw [List.getElem_mapIdx, List.idxOf?_eq_none_iff.2 hx']; rfl
  rw [if_pos ⟨c.1, c.2.1, c.2.2, c'⟩, Option.bind_some]
  dsimp only
  have hn := hs.2.1
  have nd := nodup_cast hrise fun x hx => by have := c.2.1 x hx; omega
  set xs := named.map (Nat.cast : ℕ → F) with hxs
  set ks : F → Key := fun h => keyAt b (16 + 32 * xs.idxOf h) with hks
  have hlist : (named.mapIdx fun c x => ((Rust.nats hd.helpers.val).idxOf? x).bind fun i =>
      givesAny (pdOf st ω s) (fvs hd.coin.val) (padLen st.plan (rowN rw).val) rw.u.val j.val x (keyAt b (16 + 32 * c))
        (((fvs rw.values.val).drop (21 * hd.dealers.length + padLen st.plan (rowN rw).val * (hd.dealers.length - st.t.val) +
          (padLen st.plan (rowN rw).val + 21) * (k * hd.helpers.length + i))).take (padLen st.plan (rowN rw).val))
        (((fvs rw.values.val).drop (21 * hd.dealers.length + padLen st.plan (rowN rw).val * (hd.dealers.length - st.t.val) +
          (padLen st.plan (rowN rw).val + 21) * (k * hd.helpers.length + i) + padLen st.plan (rowN rw).val)).take 21)) =
      xs.map fun x => if _root_.Seed.Setup.Fits ω s D X (rowN rw) (pt j) x (ks x) then
        some (padList (_root_.Seed.Setup.gives ω s D X (rowN rw) (pt j) x (ks x))) else none := by
    apply List.ext_getElem
    · rw [List.length_mapIdx, List.length_map, hxs, List.length_map]
    intro n h1 h2
    rw [List.length_map] at h2
    have h3 : n < named.length := by rwa [List.length_mapIdx] at h1
    have e1 : xs[n] = (named[n] : F) := List.getElem_map _
    have e2 : ks xs[n] = keyAt b (16 + 32 * n) := by simp only [hks, nd.idxOf_getElem n h2]
    rw [List.getElem_mapIdx, List.getElem_map, e2, e1]
    exact helper_eq hh hr hk (c' _ (List.getElem_mem h3)) _
  rw [hlist]
  have hP : _root_.Seed.Setup.Passes ω s D X (rowN rw) (pt j) xs.toFinset ks ↔
      ∀ x ∈ xs, _root_.Seed.Setup.Fits ω s D X (rowN rw) (pt j) x (ks x) := by
    have hd' : pt j ∉ D.dealers := by rw [hh.2.1, pt_mem sd (sm j hjm)]; exact hj
    simp only [_root_.Seed.Setup.Passes, _root_.Seed.Setup.places, if_neg hd', List.mem_toFinset]
    refine ⟨fun h => h.2.2, fun h => ⟨fun x hx => ?_, ?_, h⟩⟩
    · rw [hh.2.2.2.1 (List.ne_nil_of_mem hjm)]
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (c' y hy)
      exact List.mem_toFinset.2 (List.mem_map_of_mem (f := pt) hz)
    · rw [List.toFinset_card_of_nodup nd, hxs, List.length_map, c.2.2]; rfl
  by_cases p : ∀ x ∈ xs, _root_.Seed.Setup.Fits ω s D X (rowN rw) (pt j) x (ks x)
  · have e : (xs.map fun x => if _root_.Seed.Setup.Fits ω s D X (rowN rw) (pt j) x (ks x) then
        some (padList (_root_.Seed.Setup.gives ω s D X (rowN rw) (pt j) x (ks x))) else none) =
        (xs.map fun x => padList (_root_.Seed.Setup.gives ω s D X (rowN rw) (pt j) x (ks x))).map some := by
      exact (List.map_congr_left fun x hx => if_pos (p x hx)).trans (List.map_map ..).symm
    rw [if_pos (hP.2 p), e, allSome_map, Option.map_some]
    exact congrArg some (combo_eq (tl := padLen st.plan (rowN rw).val - 21)
      (by have := padLen_ge st.plan (rowN rw).val; omega) xs nd _ _ rfl)
  · rw [if_neg fun h => p (hP.1 h), allSome_none]
    · rfl
    push Not at p
    obtain ⟨x, hx, hx'⟩ := p
    exact List.mem_map.2 ⟨x, hx, if_neg hx'⟩

theorem reads_at [varve.Ext] (hs : SetupOk st) (ho : Oracles st run hd.run ω s) (hh : HeadIs st hd ω s D X)
    (hr : RowHolds st hd rw ω s D X) (j : U16) (b : Slice U8) :
    table.Row.point rw st hd j b ⦃ r => (∀ y ∈ r, Reduced y.val) ∧
      r.map (fun y => fvs y.val) = readField st hd ω s D X (rowN rw) j b.val ⦄ :=
  spec_mono (point_spec (fine hs hh.1 (rowOk_of hs hr) (padIs_of ho)) hs.2.1
      (by have := hs.2.1; have := hs.2.2.1; omega) j b)
    fun _ h => ⟨fun y hy => (h.1 y hy).1, h.2.trans (readAny_eq hs hh hr j b.val)⟩

end

/-! ## The code of the opening -/

theorem pad_len_val (pl : setup.Plan) (h : PlanOk pl) (u : Usize) :
    setup.Plan.pad_len pl u ⦃ r => r.val = padLen pl u.val ⦄ := by
  obtain ⟨-, -, -, h4, -, h6, h7, h8, -⟩ := h
  have hb : setup.Plan.keyed_below pl u ⦃ r => r.val = keyedBelow pl u.val ⦄ := by
    unfold setup.Plan.keyed_below keyedBelow
    split
    · rw [if_pos (by scalar_tac)]; simp
    · rw [if_neg (by scalar_tac)]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      have : c.val ≤ b.val := by rw [hc]; exact Nat.div_le_self _ _
      step as ⟨d, hd⟩
      have e : d.val = (u.val - pl.first.val - 1) / pl.every.val + 1 := by rw [hd, hc, hb, ha]
      split <;> simp only [spec_ok] <;> scalar_tac
  have hr : setup.Plan.rank pl u ⦃ r => r.isSome = (rankOf pl u.val).isSome ⦄ := by
    unfold setup.Plan.rank rankOf setup.Plan.keyed
    apply spec_bind hb
    intro b hb
    rw [← hb]
    split
    · have h1 : b.val < pl.count.val := by scalar_tac
      have big := Rust.usize_big
      have : b.val * pl.every.val ≤ 2 ^ 14 * 2 ^ 16 := Nat.mul_le_mul (by scalar_tac) h8
      simp only [bind_assoc]
      step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      split
      · rename_i q
        rw [if_pos ⟨h1, by rw [← q, hc, ha]⟩]; simp
      · rw [if_neg fun h => by scalar_tac]; simp
    · rw [if_neg fun h => by scalar_tac]; simp
  unfold setup.Plan.pad_len padLen
  apply spec_bind hr
  intro o ho
  rw [← ho]
  cases o
  · simp [setup.WIDTH]
  · simp only [core.option.Option.is_some, Option.isSome_some, if_true]
    step as ⟨a, ha⟩
    · simp only [setup.WIDTH, setup.TAIL]; scalar_tac
    · simp only [setup.WIDTH, setup.TAIL] at ha; scalar_tac

theorem through_at (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (len : Usize) (x : U16) (hx : Reduced xs.val)
    (hn : xs.length ≤ 387) (hl : rows.length = xs.length)
    (hrows : ∀ y ∈ rows.val, len.val ≤ y.length ∧ Reduced y.val) (ys : List (List F))
    (hys : ys = rows.val.map fun y => fvs y.val) :
    field.through xs rows len x ⦃ r => Reduced r.val ∧ fvs r.val = List.ofFn fun i : Fin len.val =>
      ∑ c : Fin ys.length, (lagrange (fvs xs.val) (fv x)).getD c.val 0 * ys[c].getD i.val 0 ⦄ := by
  unfold field.through
  apply spec_bind (weights_spec xs x hx)
  rintro w ⟨hw, hw'⟩
  apply spec_bind (first_spec _)
  intro f hf
  have dw : (alloc.vec.Vec.deref w).val = w.val := by simp [alloc.vec.Vec.deref]
  have df : (alloc.vec.Vec.deref f).val = f.val := by simp [alloc.vec.Vec.deref]
  rw [← dw] at hw hw'
  rw [← df] at hf
  clear dw df
  generalize alloc.vec.Vec.deref w = w at hw hw' ⊢
  generalize alloc.vec.Vec.deref f = f at hf ⊢
  have lw : w.val.length = xs.length := by
    have := congrArg List.length hw'
    simpa [fvs, lagrange] using this
  have lf : f.val.length = xs.length := by simpa using congrArg List.length hf
  have vf : ∀ k (h : k < f.val.length), f.val[k].val = k := fun k h => by
    have := List.getElem_of_eq hf (i := k) (by simpa using h)
    simpa using this
  have lr : rows.val.length = xs.length := hl
  have ly : ys.length = f.val.length := by rw [hys, List.length_map, lr, lf]
  have z : (0#usize).val = 0 := rfl
  refine spec_mono (combine_spec w rows f 0#usize len
    (by show f.val.length ≤ _; omega) (by show f.val.length ≤ w.val.length; omega) hw (by scalar_tac) fun k => ?_) ?_
  · have hk : k.val < f.val.length := k.isLt
    have e : f.val[k].val = k.val := vf k.val hk
    have hk' : k.val < rows.val.length := by omega
    have := hrows _ (List.getElem_mem hk')
    rw [e, z, getElem!_pos rows.val k.val hk']
    exact ⟨hk', by omega, fun i _ => Reduced.at this.2 _⟩
  · rintro r ⟨h1, h2, h3⟩
    refine ⟨h2, List.ext_getElem (by rw [fvs, List.length_map, List.length_ofFn]; exact h1) fun i h4 h5 => ?_⟩
    have h6 : i < r.length := by rwa [fvs, List.length_map] at h4
    rw [List.getElem_ofFn]
    refine Eq.trans (List.getElem_map _) ((h3 ⟨i, h6⟩).trans ?_)
    refine Fintype.sum_equiv (finCongr ly.symm) _ _ fun k => ?_
    have hk : k.val < f.val.length := k.isLt
    have e : f.val[k].val = k.val := vf k.val hk
    have hk' : k.val < rows.val.length := by omega
    have := hrows _ (List.getElem_mem hk')
    have hi : i < rows.val[k.val].val.length := by have : len.val ≤ rows.val[k.val].val.length := this.1; omega
    rw [e, z, getElem!_pos rows.val k.val hk', Nat.zero_add]
    congr 1
    · rw [← hw', fvs, List.getD_eq_getElem _ _ (by rw [List.length_map]; show k.val < _; omega), List.getElem_map]
      exact congrArg fv (getElem!_pos w.val k.val (by omega))
    · subst hys
      simp only [Fin.getElem_fin, List.getElem_map, finCongr_apply, Fin.val_cast]
      rw [getElem!_pos _ i hi, fvs, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]

/-- The loop over the voters, for any reading R of fields that the test of a field computes. -/
theorem check_all_at [varve.Ext] (rw : table.Row) (st : setup.Setup) (hd : table.Head) (voters : Slice U16)
    (fields : Slice (alloc.vec.Vec U8)) (hl : fields.length = voters.length) (R : U16 → List U8 → Option (List F))
    (hR : ∀ (j : U16) (b : Slice U8), table.Row.point rw st hd j b ⦃ r => (∀ y ∈ r, Reduced y.val) ∧
      r.map (fun y => fvs y.val) = R j b.val ⦄) :
    table.Row.check_all rw st hd voters fields ⦃ r => match r with
      | some rows => rows.val.length = voters.val.length ∧ voters.val.Pairwise (·.val < ·.val) ∧
        ∀ k (h : k < rows.val.length), Reduced rows.val[k].val ∧
          R voters.val[k]! (fields.val.map (·.val))[k]! = some (fvs rows.val[k].val)
      | none => ¬ (voters.val.Pairwise (·.val < ·.val) ∧
        ∀ k < voters.val.length, (R voters.val[k]! (fields.val.map (·.val))[k]!).isSome) ⦄ := by
  have hl' : fields.val.length = voters.val.length := hl
  unfold table.Row.check_all table.Row.check_all_loop
  refine Rust.span_loop Rust.stepsSize _ (fun n (rows : alloc.vec.Vec (alloc.vec.Vec U16)) => rows.val.length = n ∧
    (∀ a b, a < b → b < n → voters.val[a]!.val < voters.val[b]!.val) ∧
    ∀ k (h : k < rows.val.length), Reduced rows.val[k].val ∧
      R voters.val[k]! (fields.val.map (·.val))[k]! = some (fvs rows.val[k].val)) _ _ _ _
    ⟨by simp, fun a b _ h => by simp at h, fun k h => by simp at h⟩ ?_ ?_
  · rintro i it it' rows - hi e ⟨h1, h2, h3⟩
    have hi' : i.val < voters.val.length := by scalar_tac
    have tail : (∀ a b, a < b → b < i.val + 1 → voters.val[a]!.val < voters.val[b]!.val) → (do
        let i3 ← Slice.index_usize voters i
        let v ← Slice.index_usize fields i
        let s := alloc.vec.Vec.deref v
        let o1 ← table.Row.point rw st hd i3 s
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let rows1 ← alloc.vec.Vec.push rows val
          Result.ok (ControlFlow.cont (it', rows1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let o2 ← core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec (alloc.vec.Vec Std.U16)) residual
          Result.ok (ControlFlow.done o2)) ⦃ r => (∃ s', r = ControlFlow.cont (it', s') ∧ s'.val.length = i.val + 1 ∧
          (∀ a b, a < b → b < i.val + 1 → voters.val[a]!.val < voters.val[b]!.val) ∧
          ∀ k (h : k < s'.val.length), Reduced s'.val[k].val ∧
            R voters.val[k]! (fields.val.map (·.val))[k]! = some (fvs s'.val[k].val)) ∨
          ∃ y, r = ControlFlow.done y ∧ y = none ∧ ¬ (R voters.val[i.val]! (fields.val.map (·.val))[i.val]!).isSome ⦄ := by
      intro h2'
      step as ⟨j, hj⟩
      step as ⟨v, hv⟩
      apply spec_bind (hR j (alloc.vec.Vec.deref v))
      rintro o ⟨ho, ho'⟩
      have dv : (alloc.vec.Vec.deref v).val = (fields.val.map (·.val))[i.val]! := by
        rw [getElem!_pos _ i.val (by rw [List.length_map]; omega), List.getElem_map, ← hv]
        simp [alloc.vec.Vec.deref]
      rw [dv, hj, ← getElem!_pos voters.val i.val hi'] at ho'
      cases o with
      | none =>
        simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
        exact .inr ⟨_, rfl, rfl, by rw [← ho']; simp⟩
      | some y =>
        simp only [Rust.branch_some, bind_tc_ok]
        step as ⟨z, hz⟩
        refine .inl ⟨z, rfl, by rw [hz, List.length_append, h1]; rfl, h2', fun k hk => ?_⟩
        by_cases q : k < rows.val.length
        · have : z.val[k] = rows.val[k] := by simp only [hz, List.getElem_append_left q]
          rw [this]; exact h3 k q
        · have q' : k = i.val := by rw [hz, List.length_append, List.length_singleton] at hk; omega
          have : z.val[k] = y := by simp only [hz, List.getElem_append_right (Nat.le_of_not_lt q), List.getElem_singleton]
          rw [this, q']; exact ⟨ho y rfl, ho'.symm⟩
    unfold table.Row.check_all_loop.body
    simp only [e, bind_tc_ok]
    change spec (ite (i > 0#usize) _ _) _
    split
    · step as ⟨p, hp⟩
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have hp' : p.val < i.val := by scalar_tac
      split
      · simp only [spec_ok]
        refine .inr ⟨_, rfl, fun h => ?_⟩
        have := List.pairwise_iff_getElem.1 h.1 p.val i.val (by omega) hi' hp'
        scalar_tac
      · refine spec_mono (tail fun a b hab hb => ?_) ?_
        · by_cases q : b < i.val
          · exact h2 a b hab q
          have hxy : voters.val[p.val]!.val < voters.val[i.val]!.val := by
            rw [getElem!_pos voters.val p.val (by omega), getElem!_pos voters.val i.val hi']; scalar_tac
          obtain rfl : b = i.val := by omega
          by_cases q' : a = p.val
          · rwa [q']
          · exact (h2 a p.val (by scalar_tac) hp').trans hxy
        · rintro _ (h | ⟨_, rfl, rfl, h⟩)
          · exact .inl h
          · exact .inr ⟨_, rfl, fun h' => h (h'.2 _ hi')⟩
    · refine spec_mono (tail fun a b hab hb => by scalar_tac) ?_
      rintro _ (h | ⟨_, rfl, rfl, h⟩)
      · exact .inl h
      · exact .inr ⟨_, rfl, fun h' => h (h'.2 _ hi')⟩
  · rintro it it' rows e ⟨h1, h2, h3⟩
    unfold table.Row.check_all_loop.body
    simp only [e, bind_tc_ok]
    have m : max (0#usize).val (Slice.len voters).val = voters.val.length := by simp
    rw [m] at h1 h2
    refine (spec_ok _).2 ⟨_, rfl, h1, List.pairwise_iff_getElem.2 fun a b ha hb hab => ?_, h3⟩
    have := h2 a b hab hb
    rwa [getElem!_pos voters.val a ha, getElem!_pos voters.val b hb] at this

section
variable {S : Type} {run : S → Dig} {st : setup.Setup} {hd : table.Head} {rw : table.Row}
  {ω : (setupOf S st).Draws Key Key} {s : S} {D : (setupOf S st).Deal} {X : (setupOf S st).Fix Key}

/-- A field that the model reads names a party of the table, and shows the model's read. -/
theorem readField_some {v : RowN} {j : U16} {b : List U8} {y : List F} (h : readField st hd ω s D X v j b = some y) :
    (j ∈ hd.dealers.val ∨ j ∈ hd.missing.val) ∧ ∃ J, decodeField st hd j b = some J ∧
      y = padList (_root_.Seed.Setup.read ω s D X v (pt j) J.1 J.2) := by
  unfold readField at h
  obtain ⟨J, hJ, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨?_, J, hJ, ?_⟩
  · by_contra c
    push Not at c
    rw [decodeField, if_neg c.1, if_neg c.2] at hJ
    cases hJ
  · split_ifs at h
    exact (Option.some.inj h).symm

theorem opens_at [varve.Ext] (hs : SetupOk st) (ho : Oracles st run hd.run ω s) (hh : HeadIs st hd ω s D X)
    (hr : RowHolds st hd rw ω s D X) (hb : OfHead st hd rw) (view : U64) (voters : Slice U16) (fields : Slice (alloc.vec.Vec U8)) :
    table.Row.open rw st hd view voters fields ⦃ r => (∀ y ∈ r, Reduced y.val) ∧ r.map (fun y => fvs y.val) =
      if rowOfView st.plan view.val = some rw.u.val then
        openFields st hd ω s D X (rowN rw) voters.val (fields.val.map (·.val)) else none ⦄ := by
  unfold table.Row.open
  apply spec_bind (serves_spec rw st view hs.2.2.2.2 hb)
  rintro sv hsv
  split
  swap
  · rename_i hv
    simp only [spec_ok]
    exact ⟨by simp, by rw [if_neg fun c => hv (hsv.2 c)]; rfl⟩
  rename_i hv
  rw [if_pos (hsv.1 hv)]
  unfold openFields
  dsimp only
  split
  · rename_i c
    rw [if_neg fun h => by have := h.1; scalar_tac]; simp
  split
  · rename_i c
    rw [if_neg fun h => by have := h.2.1; rw [List.length_map] at this; scalar_tac]; simp
  have lv : voters.val.length = st.t.val := by scalar_tac
  have lf : fields.val.length = st.t.val := by scalar_tac
  apply spec_bind (check_all_at rw st hd voters fields (lf.trans lv.symm) _ (reads_at hs ho hh hr))
  intro o ho'
  cases o with
  | none =>
    simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
    rw [if_neg fun h => ho' ⟨h.2.2.1, h.2.2.2⟩]; simp
  | some rows =>
    obtain ⟨h1, h2, h3⟩ := ho'
    simp only [Rust.branch_some, bind_tc_ok]
    apply spec_bind (pad_len_val st.plan hs.2.2.2.2 rw.u)
    intro m hm
    rw [← row_val hs hr.2.1] at hm
    have ge := padLen_ge st.plan (rowN rw).val
    obtain ⟨sd, sm, -⟩ := small hs hh.1
    have hv : Reduced voters.val := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have := (readField_some (h3 k (by omega)).2).1
      rw [getElem!_pos voters.val k hk] at this
      exact this.elim (sd _) (sm _)
    have nd : (fvs voters.val).Nodup := List.Nodup.map_on
      (fun x hx y hy e => UScalar.eq_of_val_eq (cast_inj (hv x hx) (hv y hy) e))
      (h2.imp fun h e => by rw [e] at h; exact lt_irrefl _ h)
    have dr : (alloc.vec.Vec.deref rows).val = rows.val := by simp [alloc.vec.Vec.deref]
    have tn : st.t.val ≤ 128 := by have := hs.2.1; have := hs.2.2.2.1; omega
    apply spec_bind (through_at voters (alloc.vec.Vec.deref rows) m 0#u16 hv (by show voters.val.length ≤ _; omega)
      (by show (alloc.vec.Vec.deref rows).val.length = voters.val.length; rw [dr, h1]) ?_ _ rfl)
    · rintro r ⟨hr1, hr2⟩
      simp only [spec_ok]
      refine ⟨fun y hy => by cases hy; exact hr1, ?_⟩
      rw [if_pos ⟨lv, by rw [List.length_map, lf], h2, fun k hk => by rw [(h3 k (by omega)).2]; rfl⟩,
        Option.map_some, hr2]
      refine congrArg some (combo_eq (tl := padLen st.plan (rowN rw).val - 21) (by omega) _ nd _ _ ?_)
      rw [dr]
      apply List.ext_getElem
      · rw [List.length_map, List.length_map, fvs, List.length_map, h1]
      intro k k1 k2
      rw [List.length_map] at k1
      have kv : k < voters.val.length := by omega
      have kf : k < (fields.val.map (·.val)).length := by rw [List.length_map]; omega
      obtain ⟨-, J, hJ, hy⟩ := readField_some (h3 k k1).2
      rw [getElem!_pos voters.val k kv] at hJ hy
      rw [getElem!_pos _ k kf] at hJ
      have ex : (fvs voters.val)[k]'(by rw [fvs, List.length_map]; exact kv) = pt voters.val[k] := List.getElem_map _
      have fi : voters.val.findIdx (fun x => decide (pt x = pt voters.val[k])) = k := by
        refine (List.findIdx_eq kv).2 ⟨decide_eq_true rfl, fun i hi => decide_eq_false fun e => ?_⟩
        have := List.pairwise_iff_getElem.1 h2 i k (by omega) kv hi
        have := cast_inj (hv _ (List.getElem_mem _)) (hv _ (List.getElem_mem _)) e
        omega
      rw [List.getElem_map, List.getElem_map, ex, hy]
      simp only [fi, List.getD_eq_getElem _ _ kv, List.getD_eq_getElem _ _ kf, hJ, Option.getD_some]
      rfl
    · intro y hy
      rw [dr] at hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      obtain ⟨-, J, -, e⟩ := readField_some (h3 k hk).2
      have := (congrArg List.length e).trans (padList_length _)
      rw [fvs, List.length_map] at this
      refine ⟨?_, (h3 k hk).1⟩
      have e' : (setupOf S st).t (rowN rw) = padLen st.plan (rowN rw).val - 21 := rfl
      show _ ≤ rows.val[k].val.length
      omega

end

end Model

theorem reads [varve.Ext] : Reads := by
  intro st hd rw view j b S run ω s D X hs ho hh hr hb
  unfold table.Row.check
  apply spec_bind (serves_spec rw st view hs.2.2.2.2 hb)
  rintro sv hsv
  split
  · rename_i hv
    rw [if_pos (hsv.1 hv)]
    exact Model.reads_at hs ho hh hr j b
  · rename_i hv
    simp only [spec_ok]
    exact ⟨by simp, by rw [if_neg fun c => hv (hsv.2 c)]; rfl⟩

theorem opens [varve.Ext] : Opens :=
  fun _ _ _ view voters fields _ _ _ _ _ _ hs ho hh hr hb => Model.opens_at hs ho hh hr hb view voters fields

end Refine.Seed.Proof
