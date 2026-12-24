import Refine.Pingo.Proof.Rests.Tables
import Refine.Pingo.Proof.Ramp
/-! # pair and spread -/
noncomputable section
namespace Refine.Pingo.Rs
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo Result
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Finset

abbrev Z := ZMod (2 ^ 64)
abbrev Line := Std.Array U64 16#usize
def z (x : U64) : Z := x.val
def ln (a : Line) : Fin 16 → Z := fun i => z a.val[i.val]!
theorem size64 : UScalar.size .U64 = 2 ^ 64 := by rw [UScalar.size]; rfl
theorem z_add (x y : U64) : z (core.num.U64.wrapping_add x y) = z x + z y := by
  simp only [z, core.num.U64.wrapping_add_val_eq, size64, ZMod.natCast_mod, Nat.cast_add]
theorem z_mul (x y : U64) : z (core.num.U64.wrapping_mul x y) = z x * z y := by
  simp only [z, core.num.U64.wrapping_mul_val_eq, size64, ZMod.natCast_mod, Nat.cast_mul]
theorem z_sub (x y : U64) : z (core.num.U64.wrapping_sub x y) = z x - z y := by
  have := y.hBounds
  simp only [z, core.num.U64.wrapping_sub_val_eq, size64, ZMod.natCast_mod, Nat.cast_add]
  rw [Nat.cast_sub (by scalar_tac), ZMod.natCast_self]; ring
theorem z_hcast {ty} (x : IScalar ty) : z (IScalar.hcast .U64 x) = (x.val : Z) := by
  rw [z, IScalar.hcast_val_eq, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact ZMod.intCast_mod _ (2 ^ 64)
theorem side : ramp.rests.SIDE = 16#usize := by simp [ramp.rests.SIDE]

theorem add_spec (a b : Line) : ramp.rests.add a b ⦃ r => ln r = ln a + ln b ⦄ := by
  unfold ramp.rests.add ramp.rests.add_loop
  rw [side]
  refine spec_mono (fill_loop _ (fun j v => z v = z a.val[j]! + z b.val[j]!) _ _ a (by simp) (by simp) ?_ ?_) fun r h => funext fun i => h.1 i (by simp) i.2
  · intro i it it' x _ hi e _ h2
    simp only [ramp.rests.add_loop.body, e, bind_tc_ok, lift]
    have : i.val < 16 := hi
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨w, hw⟩
    refine ⟨_, ?_, by rw [hw]⟩
    rw [z_add, ← h2 i (.inr le_rfl), hu, hv, getElem!_pos x.val _ (by simpa using this), getElem!_pos b.val _ (by simpa using this)]
  · intro it it' x e
    simp [ramp.rests.add_loop.body, e]

variable {α : Type} [DecidableEq α]
def Holds (s : List Line) (l : List α) (m : ℕ) (f : Finset α → Fin 16 → Z) : Prop := s.map ln = (tab l m).map f
theorem Holds.length {s} {l : List α} {m f} (h : Holds s l m f) : s.length = lines l.length m := by
  have := congrArg List.length h; simpa [tab_length] using this
theorem Holds.congr {s} {l : List α} {m f g} (h : Holds s l m f) (e : ∀ S ∈ tab l m, f S = g S) : Holds s l m g :=
  h.trans (List.map_congr_left e)
theorem Holds.split {s} {p : α} {l m f} (h : Holds s (p :: l) (m + 1) f) : Holds (s.take (lines l.length (m + 1))) l (m + 1) f ∧
    Holds (s.drop (lines l.length (m + 1))) l m fun S => f (insert p S) := by
  simp only [Holds, tab, List.map_append, List.map_map] at h ⊢
  rw [List.map_take, List.map_drop, h]
  exact ⟨List.take_left' (by simp [tab_length]), List.drop_left' (by simp [tab_length])⟩
theorem Holds.join {s t} {p : α} {l m f} (h : Holds s l (m + 1) f) (h' : Holds t l m fun S => f (insert p S)) : Holds (s ++ t) (p :: l) (m + 1) f := by
  simp only [Holds, tab, List.map_append, List.map_map] at h h' ⊢
  rw [h, h']; rfl

/-- The lines and the terms of a party among N, with m idle parties and e other members of a group. -/
structure IsSums (s : ramp.rests.Sums) (N m e : ℕ) (t c : ℕ → Z) : Prop where
  sizes : s.n.val = N ∧ s.idle.val = m ∧ s.members.val = e ∧ e ≤ m ∧ N ≤ 25 ∧ s.party.val < N
  lines : s.lines.length = N ∧ ∀ r < N, (s.lines.val[r]!).length = m + 1 ∧ ∀ k ≤ m, ((s.lines.val[r]!).val[k]!).val = lines r k
  pieces : s.pieces.length = m + 1 ∧ ∀ a ≤ m, z s.pieces.val[a]! = t a
  noises : s.noises.length = e + 1 ∧ ∀ a ≤ e, z s.noises.val[a]! = c a
variable {s : ramp.rests.Sums} {N M E : ℕ} {t c : ℕ → Z}
theorem IsSums.read (h : IsSums s N M E t c) (r k : Usize) (hr : r.val < N) (hk : k.val ≤ M) {β : Type} {f : Usize → Result β} {Q : β → Prop}
    (hf : ∀ x : Usize, x.val = Rs.lines r.val k.val → f x ⦃ Q ⦄) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Usize)) s.lines r >>= fun v =>
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v k >>= f) ⦃ Q ⦄ := by
  obtain ⟨l1, l2⟩ := h.lines
  obtain ⟨l3, l4⟩ := l2 r hr
  rw [getElem!_pos _ _ (by simpa [l1] using hr)] at l3 l4
  step as ⟨v, hv⟩
  subst hv
  step as ⟨x, hx⟩
  exact hf x (by rw [← l4 k hk, hx, getElem!_pos _ _ (by simp at l3; omega)])

def paired (b : Bool) (x y : List (Fin 16 → Z)) : List (Fin 16 → Z) × List (Fin 16 → Z) :=
  if b then (List.zipWith (· + ·) x y ++ x.drop y.length, y) else (x, List.zipWith (· + ·) y x)
theorem pair_loop (more fewer : Slice Line) (b : Bool) (h : fewer.length ≤ more.length) :
    ramp.rests.Sums.pair_loop0 ⟨0#usize, fewer.len⟩ more fewer b ⦃ x y => (x.val.map ln, y.val.map ln) = paired b (more.val.map ln) (fewer.val.map ln) ⦄ := by
  unfold ramp.rests.Sums.pair_loop0
  refine index_loop _ (fun k (x : Slice Line × Slice Line × Bool) => x.2.2 = b ∧ x.1.length = more.length ∧ x.2.1.length = fewer.length ∧
    ∀ j, ln x.1.val[j]! = (if b = true ∧ j < k then ln more.val[j]! + ln fewer.val[j]! else ln more.val[j]!) ∧
      ln x.2.1.val[j]! = (if b = false ∧ j < k then ln fewer.val[j]! + ln more.val[j]! else ln fewer.val[j]!)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨x, y, _⟩ hi e ⟨rfl, h1, h2, h3⟩
    simp only [ramp.rests.Sums.pair_loop0.body, e, bind_tc_ok]
    simp only [Slice.len_val] at hi
    dsimp only at h1 h2 h3
    have hx : i.val < x.val.length := by simp at h h1 hi; omega
    have hy : i.val < y.val.length := by simp at h2 hi; omega
    have q := h3 i
    rw [getElem!_pos x.val _ hx, getElem!_pos y.val _ hy] at q
    simp only [lt_self_iff_false, and_false, if_false] at q
    split
    · next hb =>
      subst hb
      step as ⟨u, back, hu, hb⟩; step as ⟨v, hv⟩; step with add_spec as ⟨w, hw⟩
      refine ⟨(_, _, true), rfl, rfl, by simpa [hb] using h1, h2, fun j => ⟨?_, by simpa using (h3 j).2⟩⟩
      by_cases ej : j = i.val
      · subst ej; simp [hb, hx, hw, hu, hv, q.1, q.2]
      · have := (h3 j).1
        simp only [hb, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ej)] at this ⊢
        rw [this]; simp only [true_and, show j < i.val + 1 ↔ j < i.val by omega]
    · next hb =>
      simp only [Bool.not_eq_true] at hb
      subst hb
      step as ⟨u, back, hu, hb⟩; step as ⟨v, hv⟩; step with add_spec as ⟨w, hw⟩
      refine ⟨(_, _, false), rfl, rfl, h1, by simpa [hb] using h2, fun j => ⟨by simpa using (h3 j).1, ?_⟩⟩
      by_cases ej : j = i.val
      · subst ej; simp [hb, hy, hw, hu, hv, q.1, q.2]
      · have := (h3 j).2
        simp only [hb, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ej)] at this ⊢
        rw [this]; simp only [true_and, show j < i.val + 1 ↔ j < i.val by omega]
  · rintro it it' ⟨x, y, _⟩ e ⟨rfl, h1, h2, h3⟩
    simp only [ramp.rests.Sums.pair_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    dsimp only at h1 h2 h3 ⊢
    simp only [Slice.len_val, Slice.length] at h h1 h2 h3
    unfold paired
    split
    · next hb =>
      subst hb
      refine Prod.ext (List.ext_getElem (by simp; omega) fun j a b => ?_) (List.ext_getElem (by simpa using h2) fun j a b => ?_)
      · simp only [List.length_map] at a
        have := (h3 j).1
        rw [getElem!_pos x.val _ a, getElem!_pos more.val _ (by omega)] at this
        simp only [List.getElem_map, this, List.getElem_append, List.length_zipWith, List.length_map, min_eq_right h, true_and]
        split
        · next c => simp [c]
        · simp only [List.getElem_drop, List.getElem_map]; congr 2; omega
      · simp only [List.length_map] at a
        simpa [a, h2 ▸ a] using (h3 j).2
    · next hb =>
      simp only [Bool.not_eq_true] at hb
      subst hb
      refine Prod.ext (List.ext_getElem (by simpa using h1) fun j a b => ?_) (List.ext_getElem (by simp; omega) fun j a b => ?_)
      · simp only [List.length_map] at a
        simpa [a, h1 ▸ a] using (h3 j).1
      · simp only [List.length_map] at a
        have a' : j < fewer.val.length := h2 ▸ a
        simpa [a, a', a'.trans_le h] using (h3 j).2

theorem pair_spec (h : IsSums s N M E t c) (b : Bool) (l : List α) (hl : l.Nodup) (hN : l.length < N) (m : ℕ) (hm : m < M) (r k : Usize)
    (hr : r.val = l.length) (hk : k.val = m + 1) (more fewer : Slice Line) (f g) (h1 : Holds more.val l (m + 1) f) (h2 : Holds fewer.val l m g) :
    ramp.rests.Sums.pair s more fewer r k b ⦃ x y =>
      Holds x.val l (m + 1) (if b then fun S => f S + if #S < m + 1 then g S else 0 else f) ∧ Holds y.val l m (if b then g else fun S => g S + f S) ⦄ := by
  induction l generalizing m r k more fewer f g with
  | nil =>
    rw [ramp.rests.Sums.pair, if_pos (by simp at hr; scalar_tac)]
    refine spec_mono (pair_loop more fewer b (by simp [h1.length, h2.length, lines, sum_range_succ'])) ?_
    rintro ⟨x, y⟩ e
    rw [h1, h2] at e
    cases b <;> simpa [paired, Holds, tab] using e
  | cons p l ih =>
    rw [ramp.rests.Sums.pair]
    have base (c : (p :: l).length ≤ m ∨ m = 0) : ramp.rests.Sums.pair_loop0 ⟨0#usize, fewer.len⟩ more fewer b ⦃ x y =>
        Holds x.val (p :: l) (m + 1) (if b then fun S => f S + if #S < m + 1 then g S else 0 else f) ∧
        Holds y.val (p :: l) m (if b then g else fun S => g S + f S) ⦄ := by
      refine spec_mono (pair_loop more fewer b (by simp only [Slice.length, h1.length, h2.length, lines, sum_range_succ _ (m + 1)]; omega)) ?_
      rintro ⟨x, y⟩ e
      rw [h1, h2] at e
      rcases c with c | rfl
      · have big (S) (hS : S ∈ tab (p :: l) m) : #S < m + 1 := by have := ((mem_tab hl).1 hS).2; omega
        rw [tab_big _ _ c] at e
        cases b
        · simp only [paired, Bool.false_eq_true, if_false, Prod.mk.injEq] at e
          exact ⟨by rw [Holds, tab_big _ _ c]; exact e.1, by simpa [Holds] using e.2⟩
        · simp only [paired, if_true, Prod.mk.injEq] at e
          refine ⟨?_, e.2⟩
          rw [Holds, tab_big _ _ c, e.1]
          simp only [List.zipWith_map, List.zipWith_self, List.length_map, ← List.map_drop, List.drop_length, List.map_nil, List.append_nil, if_true]
          exact List.map_congr_left fun S hS => by rw [if_pos (big S hS)]
      · obtain ⟨u, hu⟩ := tab_head (p :: l) (0 + 1)
        have nd := tab_nodup hl (0 + 1)
        rw [hu] at e nd
        cases b
        · simp only [paired, Bool.false_eq_true, if_false, Prod.mk.injEq] at e
          exact ⟨by rw [Holds, hu]; exact e.1, by simpa [Holds, tab_zero] using e.2⟩
        · simp only [paired, if_true, Prod.mk.injEq] at e
          refine ⟨?_, e.2⟩
          rw [Holds, hu, e.1]
          simp only [tab_zero, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right, List.length_singleton, List.drop_succ_cons,
            List.drop_zero, List.singleton_append, if_true, card_empty, Nat.lt_one_iff, List.cons.injEq, true_and, zero_add]
          exact List.map_congr_left fun S hS => by
            rw [if_neg (fun x => (List.nodup_cons.1 nd).1 (card_eq_zero.1 x ▸ hS)), add_zero]
    split
    · exact base (.inl (by scalar_tac))
    split
    · exact base (.inr (by scalar_tac))
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by scalar_tac⟩
    simp only [List.length_cons] at hr hN
    have l1 := h1.length; have l2 := h2.length
    simp only [List.length_cons, lines_succ] at l1 l2
    obtain ⟨a1, a2⟩ := h1.split; obtain ⟨b1, b2⟩ := h2.split
    have hl' := (List.nodup_cons.1 hl).2
    step as ⟨i, hi⟩
    have ei : i.val = l.length := by omega
    refine h.read i k (by omega) (by omega) fun x hx => ?_
    rw [ei, hk] at hx
    refine spec_bind (core.slice.Slice.split_at_mut.spec more x (by simp only [Slice.length]; omega)) ?_
    rintro ⟨⟨u1, u2⟩, back⟩ ⟨-, -, c1, c2, hb⟩
    simp only [uncurry_apply_pair]
    step as ⟨i', hi'⟩
    obtain ⟨k', ek, hk'⟩ := spec_imp_exists (Usize.sub_spec (x := k) (y := 1#usize) (by simp; omega))
    simp only [ek, bind_tc_ok]
    refine h.read i' k' (by omega) (by simp at hk'; omega) fun y hy => ?_
    rw [show i'.val = l.length by omega, show k'.val = m + 1 by simp at hk'; omega] at hy
    refine spec_bind (core.slice.Slice.split_at_mut.spec fewer y (by simp only [Slice.length]; omega)) ?_
    rintro ⟨⟨v1, v2⟩, back'⟩ ⟨-, -, d1, d2, hb'⟩
    simp only [uncurry_apply_pair]
    dsimp only at c1 c2 d1 d2
    rw [hx] at c1 c2 hb; rw [hy] at d1 d2 hb'
    step as ⟨i5, hi5⟩
    step with ih hl' (by omega) (m + 1) hm i5 k (by omega) hk u1 v1 f g (c1 ▸ a1) (d1 ▸ b1) as ⟨w1, w2, e1, e2⟩
    step as ⟨i6, hi6⟩
    step with ih hl' (by omega) m (by omega) i6 k' (by omega) (by simp at hk'; omega) u2 v2 _ _ (c2 ▸ a2) (d2 ▸ b2) as ⟨w3, w4, e3, e4⟩
    rw [(hb w1 w3 e1.length (by simp only [Slice.length, e3.length]; omega)).1, (hb' w2 w4 e2.length (by simp only [Slice.length, e4.length]; omega)).1]
    refine ⟨e1.join (e3.congr fun S hS => ?_), e2.join (e4.congr fun S hS => by cases b <;> rfl)⟩
    cases b
    · rfl
    · simp only [if_true, card_insert_of_notMem (not_mem_of_tab hl hS), Nat.add_lt_add_iff_right]

/-- The table of extra terms: a table for e, or empty. -/
def Extra (x : List Line) (l : List α) (e : ℕ) (X : Finset α → Fin 16 → Z) : Prop :=
  (x = [] ∧ ∀ T ⊆ l.toFinset, X T = 0) ∨ (Holds x l e X ∧ ∀ T ⊆ l.toFinset, e < #T → X T = 0)
theorem scale_loop (h : IsSums s N M E t c) (k : Usize) (hk : k.val ≤ M) (table : Slice Line) (a : Line) (ht : table.val = [a]) :
    ramp.rests.Sums.spread_loop0 ⟨0#usize, ramp.rests.SIDE⟩ s table k ⦃ y => ∃ b, y.val = [b] ∧ ln b = ln a * fun _ => t (M - k.val) ⦄ := by
  unfold ramp.rests.Sums.spread_loop0
  rw [side]
  have hs := h.sizes; have hp := h.pieces
  refine index_loop _ (fun j (y : Slice Line) => ∃ b, y.val = [b] ∧ ∀ i : Fin 16, ln b i = if i.val < j then ln a i * t (M - k.val) else ln a i)
    _ _ _ _ (by simp) ⟨a, ht, by simp⟩ ?_ ?_
  · rintro i it it' y hi e ⟨b, hy, hb⟩
    simp only [ramp.rests.Sums.spread_loop0.body, e, bind_tc_ok, lift]
    have : i.val < 16 := hi
    have ly : 0 < y.val.length := by simp [hy]
    step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨d, hd⟩; step as ⟨w, hw⟩; step as ⟨u', back, hu', hback⟩; step as ⟨o, ho⟩
    have eu : u = b := by simp [hu, hy]
    have eu' : u' = b := by simp [hu', hy]
    subst eu; subst eu'
    refine ⟨_, rfl, o, by simp [hback, hy], fun j => ?_⟩
    have tw : z w = t (M - k.val) := by
      rw [← hp.2 _ (Nat.sub_le _ _), hw, getElem!_pos _ _ (by simp at hp; omega)]; congr 2; omega
    by_cases ej : j.val = i.val
    · have := hb j
      rw [if_neg (by omega)] at this
      rw [if_pos (by omega), ← this, ← tw]
      simp only [ln, ho, ej, Array.set_val_eq]
      rw [getElem!_pos _ _ (by simpa), List.getElem_set_self, z_mul, hv, getElem!_pos _ _ (by simpa)]
    · have := hb j
      simp only [ln, ho, Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ej)] at this ⊢
      rw [this]; simp only [show j.val < i.val + 1 ↔ j.val < i.val by omega]
  · rintro it it' y e ⟨b, hy, hb⟩
    simp only [ramp.rests.Sums.spread_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, b, hy, funext fun i => by simpa using hb i⟩

theorem sat_one (e : Usize) : (core.num.Usize.saturating_sub e 1#usize).val = e.val - 1 := by
  have : e.val < 2 ^ System.Platform.numBits := e.bv.isLt
  simp [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  show (BitVec.ofNat _ (e.val - 1)).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt this)
theorem spread_spec (h : IsSums s N M E t c) (l : List α) (hl : l.Nodup) (hN : l.length < N) (r k e : Usize) (hk : k.val ≤ M) (he : e.val ≤ M)
    (hr : r.val = l.length) (table extra : Slice Line) (f X) (h1 : Holds table.val l k.val f) (h2 : Extra extra.val l e.val X) :
    ramp.rests.Sums.spread s table extra r k e ⦃ y =>
      Holds y.val l k.val (spread (fun a _ => t (M - k.val + a)) l.toFinset k.val f X) ⦄ := by
  have base (l : List α) (k : Usize) (hk : k.val ≤ M) (c : l = [] ∨ k.val = 0) (e : ℕ) (table extra : Slice Line) (f X)
      (h1 : Holds table.val l k.val f) (h2 : Extra extra.val l e X) :
      (do let table1 ← ramp.rests.Sums.spread_loop0 ⟨0#usize, ramp.rests.SIDE⟩ s table k
          let b ← core.slice.Slice.is_empty extra
          if b then ok table1 else
            let (a, back) ← Slice.index_mut_usize table1 0#usize
            let a1 ← Slice.index_usize extra 0#usize
            let a2 ← ramp.rests.add a a1
            ok (back a2)) ⦃ y => Holds y.val l k.val (spread (fun a _ => t (M - k.val + a)) l.toFinset k.val f X) ⦄ := by
    have one : tab l k.val = [∅] := by rcases c with rfl | c; exacts [rfl, by rw [c, tab_zero]]
    rw [Holds, one] at h1
    obtain ⟨a, ha, hf⟩ := List.map_eq_singleton_iff.1 h1
    have val := spread_empty (fun a (_ : Fin 16) => t (M - k.val + a)) l.toFinset k.val (c.imp_left fun x => by simp [x]) f X
    step with scale_loop h k hk table a ha as ⟨y, b, hy, hb⟩
    simp only [core.slice.Slice.is_empty, bind_tc_ok]
    rcases h2 with ⟨x0, x1⟩ | ⟨x0, -⟩
    · rw [if_pos (by simp [x0])]
      simp only [spec_ok, Holds, one, hy, List.map_cons, List.map_nil, val, x1 ∅ (by simp), hb, hf, add_zero]
    · obtain ⟨u, hu⟩ := tab_head l e
      rw [Holds, hu] at x0
      obtain ⟨v, w, ev, hv, -⟩ := List.map_eq_cons_iff.1 x0
      rw [if_neg (by simp [ev])]
      have ly : 0 < y.val.length := by simp [hy]
      have lx : 0 < extra.val.length := by simp [ev]
      step as ⟨q, back, hq, hback⟩; step as ⟨q', hq'⟩; step with add_spec as ⟨o, ho⟩
      simp [Holds, one, hback, hy, ho, hq, hq', ev, val, hb, hf, hv]
  induction l generalizing r k e table extra f X with
  | nil =>
    rw [ramp.rests.Sums.spread, if_pos (by simp at hr; scalar_tac)]
    exact base [] k hk (.inl rfl) _ table extra f X h1 h2
  | cons p l ih =>
    rw [ramp.rests.Sums.spread]
    simp only [List.length_cons] at hr hN
    rw [if_neg (by scalar_tac)]
    split
    · exact base _ k hk (.inr (by scalar_tac)) _ table extra f X h1 h2
    obtain ⟨m, hm⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by scalar_tac⟩
    obtain ⟨hp, hl'⟩ := List.nodup_cons.1 hl
    have hp' : p ∉ l.toFinset := by simpa using hp
    rw [hm] at h1 ⊢
    have l1 := h1.length
    simp only [List.length_cons, lines_succ] at l1
    obtain ⟨a1, a2⟩ := h1.split
    step as ⟨i, hi⟩
    refine h.read i k (by omega) (by omega) fun x hx => ?_
    rw [show i.val = l.length by omega, hm] at hx
    refine spec_bind (core.slice.Slice.split_at_mut.spec table x (by simp only [Slice.length]; omega)) ?_
    rintro ⟨⟨u1, u2⟩, back⟩ ⟨-, -, c1, c2, hb⟩
    simp only [uncurry_apply_pair]
    dsimp only at c1 c2
    rw [hx] at c1 c2 hb
    step as ⟨i', hi'⟩
    refine h.read i' e (by omega) he fun y hy => ?_
    rw [show i'.val = l.length by omega] at hy
    step as ⟨w, hw⟩
    replace hw : w.val = min extra.length y.val := by rw [hw]; simp
    refine spec_bind (core.slice.Slice.split_at.spec extra w (by omega)) ?_
    rintro ⟨v1, v2⟩ ⟨-, -, d1, d2⟩
    simp only [uncurry_apply_pair]
    have ex : Extra v1.val l e.val X ∧ Extra v2.val l (e.val - 1) fun S => X (insert p S) := by
      have sub {T : Finset α} (hT : T ⊆ l.toFinset) : T ⊆ (p :: l).toFinset ∧ insert p T ⊆ (p :: l).toFinset ∧ #(insert p T) = #T + 1 := by
        rw [List.toFinset_cons]
        exact ⟨hT.trans (subset_insert _ _), insert_subset_insert _ hT, card_insert_of_notMem fun c => hp' (hT c)⟩
      rcases h2 with ⟨x0, x1⟩ | ⟨x0, x1⟩
      · exact ⟨.inl ⟨by simp [d1, x0], fun T hT => x1 _ (sub hT).1⟩, .inl ⟨by simp [d2, x0], fun T hT => x1 _ (sub hT).2.1⟩⟩
      · have lx := x0.length
        rcases hz : e.val with _ | n
        · rw [hz] at x0 x1 lx hy
          simp only [lines, zero_add, range_one, sum_singleton, Nat.choose_zero_right] at lx hy
          have : w.val = 1 := by simp only [Slice.length] at hw; omega
          refine ⟨.inr ⟨?_, fun T hT => x1 _ (sub hT).1⟩, .inl ⟨by rw [d2, this, List.drop_of_length_le lx.le], fun T hT => x1 _ (sub hT).2.1 (by rw [(sub hT).2.2]; omega)⟩⟩
          rw [d1, this, List.take_of_length_le lx.le]
          simpa [Holds, tab_zero] using x0
        · rw [hz] at x0 x1 lx hy
          simp only [List.length_cons, lines_succ] at lx
          have : w.val = lines l.length (n + 1) := by simp only [Slice.length] at hw; omega
          rw [d1, d2, this]
          exact ⟨.inr ⟨x0.split.1, fun T hT => x1 _ (sub hT).1⟩, .inr ⟨x0.split.2, fun T hT c => x1 _ (sub hT).2.1 (by rw [(sub hT).2.2]; omega)⟩⟩
    step as ⟨i6, hi6⟩
    step with pair_spec h true l hl' (by omega) m (by omega) i6 k (by omega) hm u1 u2 _ _ (c1 ▸ a1) (c2 ▸ a2) as ⟨w1, w2, e1, e2⟩
    step as ⟨i7, hi7⟩
    step with ih hl' (by omega) i7 k e hk he (by omega) w1 v1 _ X (hm ▸ e1) ex.1 as ⟨w3, e3⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    have h9 : i9.val = m := by omega
    simp only [lift, bind_tc_ok]
    have h10 := sat_one e
    generalize core.num.Usize.saturating_sub e 1#usize = e' at h10 ⊢
    step with ih hl' (by omega) i8 i9 _ (by omega) (by omega) (by omega) w2 v2 _ _ (h9 ▸ e2) (h10 ▸ ex.2) as ⟨w4, e4⟩
    step as ⟨i11, hi11⟩
    rw [hm] at e3; rw [h9] at e4
    step with pair_spec h false l hl' (by omega) m (by omega) i11 k (by omega) hm w3 w4 _ _ e3 e4 as ⟨w5, w6, e5, e6⟩
    rw [(hb w5 w6 e5.length (by simp only [Slice.length, e6.length]; omega)).1, List.toFinset_cons]
    refine (e5.congr fun S hS => ?_).join (e6.congr fun S hS => ?_)
    · rw [spread_without hp' _ m f X (not_mem_of_tab hl hS)]
      simp only [Bool.false_eq_true, if_false, if_true]
    · rw [spread_with hp' _ m f X (not_mem_of_tab hl hS)]
      simp only [Bool.false_eq_true, if_false, if_true, show ∀ a, M - (m + 1) + (a + 1) = M - m + a by omega]

end Refine.Pingo.Rs
