import Refine.MoulinCore.Proof.Field.RootsCode
import Refine.MoulinCore.Proof.Field.WeighSpec
import Refine.MoulinMajority.Proof.Coordinator.Parts
import Refine.MoulinMajority.Proof.Packed.Field
import Refine.MoulinMajority.Proof.Rounding.Base
import Rust.MoulinMajority.Funs.PackedDesk
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.Packed.ShapeOnce
open Common Refine.Moulin.Coordinator Moulin MoulinMajority MoulinMajority.Check MoulinMajority.Packed
/-! # Rows, mixes and pieces for the coordinator of a packed batch -/
noncomputable section
namespace Refine.Moulin.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority
open Moulin.Engine (nth)
open MoulinMajority.Check (le_per_mul)
open Refine.Moulin.Audit (Tab Is IsP IsQ IsZ tab_slice tab_vec tab_iff tab_p tab_q)
variable {G : Setup} {t : MoulinMajority.Task G} {ι K : Type}

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem sum_list [AddCommMonoid K] {l : List ι} (hl : l.Nodup) {s : Finset ι} (hs : ∀ j, j ∈ s ↔ j ∈ l) (F : ℕ → K) (f : ι → K)
    (h : ∀ i (hi : i < l.length), F i = f l[i]) : ∑ i ∈ range l.length, F i = ∑ j ∈ s, f j := by
  obtain rfl : s = l.toFinset := by ext j; rw [hs, List.mem_toFinset]
  rw [List.sum_toFinset _ hl, ← List.ofFn_getElem_eq_map, List.sum_ofFn, Finset.sum_range]
  exact sum_congr rfl fun i _ => h i i.isLt
/-- The rows of the parties l, each of D values. -/
def rowsOf [Zero K] (l : List ι) (D : ℕ) (f : ι → ℕ → K) (y : ℕ) : K := l[y / D]?.elim 0 (f · (y % D))
theorem rowsOf_at [Zero K] {l : List ι} {D : ℕ} {f : ι → ℕ → K} {i g : ℕ} (hi : i < l.length) (hg : g < D) : rowsOf l D f (D * i + g) = f l[i] g := by
  rw [rowsOf, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg, Nat.mul_add_mod, Nat.mod_eq_of_lt hg, Nat.add_zero, List.getElem?_eq_getElem hi]; rfl
theorem weighL_sum [_root_.Field K] (w c : List K) (n : ℕ) (hw : w.length = n) (hc : c.length = n) :
    weighL w c = ∑ i ∈ range n, w.getD i 0 * c.getD i 0 := by
  subst hw
  induction w generalizing c with
  | nil => simp [weighL]
  | cons a w ih =>
    obtain ⟨b, c, rfl⟩ := List.exists_cons_of_length_eq_add_one hc
    rw [List.length_cons, sum_range_succ', add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ← ih c (by simpa using hc)]
    simp [weighL]
section
variable {F : Type} {I : field.Scalar F} {m : ℕ} {L : Laws I m} {l : List F} {n : ℕ} {f : ℕ → ZMod m}
theorem tab_goods (h : Moulin.Audit.Tab (Is L) l n f) : Goods L l := fun a ha => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (h.2 i hi).1
theorem tab_map (h : Moulin.Audit.Tab (Is L) l n f) : l.map L.val = (List.range n).map f :=
  List.ext_getElem (by simp [h.1]) fun i h1 _ => by simpa using (h.2 i _).2
theorem tab_of (hg : Goods L l) (hl : l.length = n) (h : ∀ i < n, (l.map L.val).getD i 0 = f i) : Moulin.Audit.Tab (Is L) l n f :=
  ⟨hl, fun i hi => ⟨hg _ (List.getElem_mem hi), by rw [← h i (hl ▸ hi), List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]⟩⟩
/-- mix weighs the rows of the parties ls: place W g + r takes the weights of row r on column g. -/
theorem mix_tab [Fact m.Prime] (hw : Usize.max = 2 ^ 64 - 1) {ls : List ι} (hl : ls.Nodup) (hm : ls.length ≤ 256) {s : Finset ι} (hs : ∀ j, j ∈ s ↔ j ∈ ls)
    {rows : Slice F} {D W : Usize} {v : ι → ℕ → ZMod m} (hr : Moulin.Audit.Tab (Is L) rows.val (D.val * ls.length) (rowsOf ls D.val v))
    {ws : Slice (alloc.vec.Vec F)} {w : ℕ → ι → ZMod m} (hg : ∀ x ∈ ws.val, Goods L x.val)
    (he : ws.val.map (fun x => x.val.map L.val) = (List.range W.val).map fun r => ls.map (w r)) {out : Slice F} (ho : Goods L out.val)
    (hN : out.val.length ≤ W.val * D.val) (hW : W.val ≤ 256) (hD : D.val ≤ 2 ^ 32) :
    shamir.mix I rows D ws out (Array.make 2#usize [W, 1#usize]) ⦃ r =>
      Moulin.Audit.Tab (Is L) r.val out.val.length fun y => ∑ j ∈ s, w (y % W.val) j * v j (y / W.val) ⦄ := by
  have lw : ws.val.length = W.val := by simpa using congrArg List.length he
  have ld : rows.val.length / D.val ≤ 256 := by rw [hr.1]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul_left _ hm)
  refine spec_mono (points_mix_spec (X := ⟨0, 0, 0, 0, 0⟩) L rows D ws out _ (tab_goods hr) hg ho (by omega) (by omega) fun g hg r hr => ?_) fun r ⟨a, b, c⟩ =>
    tab_of b a fun y hy => ?_
  · have : W.val * g ≤ 256 * 2 ^ 32 := Nat.mul_le_mul hW (by omega)
    simp [Array.make]; omega
  · have W0 : 0 < W.val := Nat.pos_of_ne_zero fun z => by rw [z] at hN; omega
    have hg : y / W.val < D.val := Nat.div_lt_of_lt_mul (by omega)
    have := mixL_getD_at (rows.val.map L.val) D.val (ws.val.map fun x => x.val.map L.val) (out.val.map L.val) W.val 1
      (fun g r g' r' _ h1 _ h2 e => by
        simp only [List.length_map, lw, one_mul] at h1 h2 e
        have e1 := congrArg (· / W.val) e; have e2 := congrArg (· % W.val) e
        simp only [Nat.mul_add_div W0, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e1 e2
        exact ⟨by omega, e2⟩) hg (r := y % W.val) (by simpa [lw] using Nat.mod_lt _ W0) (by simpa [Nat.div_add_mod] using hy)
    rw [one_mul, Nat.div_add_mod] at this
    rw [show (Array.make 2#usize [W, 1#usize]).val[0]!.val = W.val by simp [Array.make],
      show (Array.make 2#usize [W, 1#usize]).val[1]!.val = 1 by simp [Array.make]] at c
    rw [c]
    have lc : (colL (rows.val.map L.val) D.val (y / W.val)).length = ls.length := by
      simp [colL, hr.1, Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hg)]
    rw [this, he, List.getD_eq_getElem _ _ (by simpa using Nat.mod_lt _ W0), List.getElem_map, List.getElem_range,
      weighL_sum _ _ ls.length (by simp) lc]
    refine sum_list hl hs _ _ fun i hi => ?_
    have lt : D.val * i + y / W.val < D.val * ls.length := by nlinarith
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (lc ▸ hi), List.getElem_map]
    simp only [colL, List.getElem_map, List.getElem_range, tab_map hr]
    rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_range, rowsOf_at hi hg]
theorem zeros_tab (L : Laws I m) (k : Usize) : (do let z ← I.ZERO; alloc.vec.from_elem I.coremarkerCopyInst.cloneInst z k) ⦃ r => Moulin.Audit.Tab (Is L) r.val k.val 0 ⦄ :=
  spec_bind L.zero fun z hz => spec_mono (alloc.vec.from_elem_spec _ z k (L.clone z)) fun r e => e.1 ▸ Tab.replicate fun _ _ => hz
theorem zeros_fp (k : Usize) : alloc.vec.from_elem field.Fp.Insts.CoreCloneClone field.Fp.ZERO k ⦃ r => Moulin.Audit.Tab IsP r.val k.val 0 ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ k rfl) fun r e => e.1 ▸ Tab.replicate fun _ _ => ⟨show (field.Fp.ZERO).val < Moulin.P by unfold field.Fp.ZERO; decide, by unfold field.Fp.ZERO; rfl⟩
theorem put_vec {α β : Type} {R : α → β → Prop} {f g : ℕ → β} (v : alloc.vec.Vec α) (i : Usize) (h : Moulin.Audit.Tab R v.val n f) (hi : i.val < n)
    (e : ∀ j < n, j ≠ i.val → f j = g j) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ r =>
      ∀ x, R x (g i.val) → Moulin.Audit.Tab R (r.2 x).val n g ⦄ := by
  have := h.1
  rw [alloc.vec.Vec.index_mut_slice_index]
  refine spec_mono (alloc.vec.Vec.index_mut_usize_spec v i (by scalar_tac)) ?_
  rintro ⟨_, back⟩ ⟨_, eb⟩ x hx
  dsimp only at eb ⊢
  rw [eb, alloc.vec.Vec.set_val_eq]; exact h.set hx e
theorem extend_vec {T : Type} (C : core.clone.Clone T) (hc : ∀ x, C.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length ≤ Usize.max) : alloc.vec.Vec.extend_from_slice C v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := C.clone) (s := s) fun x _ => hc x)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i s' heq
    have : ok s = ok s' := e.symm.trans (Result.match.isOk.1 heq)
    simp only [Result.ok.injEq] at this
    simp [this]
  all_goals simp_all
end

/-! ## The pieces of the parties -/
/-- The pieces hold the bytes A, by place. -/
def Pieces (t : MoulinMajority.Task G) (g : List (alloc.vec.Vec U8)) (A : Party G → Bytes) : Prop :=
  List.Forall₂ (fun (v : alloc.vec.Vec U8) j => bytes v.val = A j) g (partyList t)
theorem Pieces.congr {g A B} (h : Pieces t g A) (e : ∀ j ∈ partyList t, A j = B j) : Pieces t g B :=
  forall₂_congr_right h fun _ j hj r => r.trans (e j hj)
/-- Party number p of the list s takes P after what it has. -/
theorem piece_put (s : Sound t) {g : Slice (alloc.vec.Vec U8)} {A P : Party G → Bytes} {ls : List (Party G)} (nd : ls.Nodup) (sub : ls ⊆ partyList t)
    {p : ℕ} (hp : p < ls.length) (h : Pieces t g.val fun j => A j ++ if j ∈ ls.take p then P j else []) (i : Usize) (hi : i.val = placeOf t ls[p]) :
    Slice.index_mut_usize g i ⦃ v back => bytes v.val = A ls[p] ∧ ∀ w : alloc.vec.Vec U8, bytes w.val = A ls[p] ++ P ls[p] →
      Pieces t (back w).val fun j => A j ++ if j ∈ ls.take (p + 1) then P j else [] ⦄ := by
  have hj := sub (List.getElem_mem hp)
  obtain ⟨lt, e⟩ := forall₂_place h hj
  have out : ls[p] ∉ ls.take p := fun c => by
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem c
    rw [List.getElem_take, nd.getElem_inj_iff] at e; simp at hk; omega
  step as ⟨v, back, ev, eb⟩
  refine ⟨by simpa [ev, hi, out] using e, fun w hw => ?_⟩
  rw [eb, Pieces, List.forall₂_iff_get]
  obtain ⟨len, all⟩ := List.forall₂_iff_get.1 h
  refine ⟨by simpa using len, fun k h1 h2 => ?_⟩
  have a := all k (by simpa using h1) h2
  simp only [List.get_eq_getElem, Slice.set_val_eq, List.getElem_set, List.take_succ_eq_append_getElem hp, List.mem_append, List.mem_singleton] at a ⊢
  split
  · have : (partyList t)[k] = ls[p] := by subst_vars; simp only [hi]; exact List.getElem_idxOf _
    simp [this, hw]
  · have : (partyList t)[k] ≠ ls[p] := fun c => by
      have := s.placeOf_at h2; rw [c] at this; omega
    simpa [this] using a

/-! ## Lists of places -/
theorem filter_div (q : ℕ → Bool) {w : ℕ} : ∀ k : ℕ, (List.range (w * k)).filter (fun g => q (g / w)) =
    ((List.range k).filter q).flatMap fun a => (List.range w).map (w * a + ·)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.mul_succ, List.range_add, List.filter_append, filter_div q k, List.range_succ, List.filter_append, List.flatMap_append]
    congr 1
    rw [List.filter_map, List.filter_congr (q := fun _ => q k) fun x hx => by
      have := List.mem_range.1 hx; simp [Nat.mul_add_div (show 0 < w by omega), Nat.div_eq_of_lt this]]
    cases h : q k <;> simp [h]
theorem flatMap_wide {w : ℕ} (f : ℕ → ℕ → ℕ) : ∀ (l : List ℕ) {y : ℕ}, y < w * l.length →
    (l.flatMap fun a => (List.range w).map (f a)).getD y 0 = f (l.getD (y / w) 0) (y % w)
  | [], y, h => by simp at h
  | a :: l, y, h => by
    have w0 : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at h
    rw [List.flatMap_cons]
    by_cases c : y < w
    · rw [List.getD_append _ _ _ _ (by simpa using c)]; simp [c, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
    · obtain ⟨z, rfl⟩ : ∃ z, y = w + z := ⟨y - w, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left,
        flatMap_wide f l (by simp [Nat.mul_succ] at h; omega), Nat.add_div_left _ w0, Nat.add_mod_left]; rfl
/-- Place number y among the places whose dealing passes q. -/
theorem filter_at (q : ℕ → Bool) {w n y : ℕ} (w0 : 0 < w) (hy : y < ((List.range n).filter fun g => q (g / w)).length) :
    let D := (List.range (ceilDiv n w)).filter q
    y < w * D.length ∧ ((List.range n).filter fun g => q (g / w)).getD y 0 = w * D.getD (y / w) 0 + y % w := by
  intro D
  have pre : (List.range n).filter (fun g => q (g / w)) <+: D.flatMap fun a => (List.range w).map (w * a + ·) := by
    rw [← filter_div]; exact ((List.range_sublist.1 (List.range_sublist.2 (le_per_mul n w w0))) |> fun h => (show List.range n <+: _ from
      ⟨_, by rw [← List.range_add, Nat.add_sub_cancel' h]⟩)).filter _
  have lt : y < w * D.length := by simpa [List.length_flatMap, Nat.mul_comm] using hy.trans_le pre.length_le
  refine ⟨lt, ?_⟩
  obtain ⟨r, e⟩ := pre
  rw [← flatMap_wide (fun a b => w * a + b) D lt, ← e, List.getD_append _ _ _ _ hy]
theorem idxOf_filter {l : List ℕ} (hl : l.Nodup) (q : ℕ → Bool) {n : ℕ} (hn : n < l.length) (hq : q l[n]) :
    (l.filter q).idxOf l[n] = ((l.take n).filter q).length := by
  have e : l.filter q = (l.take n).filter q ++ (l[n] :: l.drop (n + 1)).filter q := by
    rw [← List.filter_append, ← List.drop_eq_getElem_cons hn, List.take_append_drop]
  rw [e, List.idxOf_append_of_notMem fun c => ?_]
  · rw [List.filter_cons_of_pos hq, List.idxOf_cons_self, Nat.add_zero]
  · obtain ⟨k, hk, e⟩ := List.getElem_of_mem (List.mem_of_mem_filter c)
    rw [List.getElem_take, hl.getElem_inj_iff] at e; simp at hk; omega

/-! ## Sizes -/
theorem cover_within (F : Facts t) (r : Broadcast G) {n j : ℕ} (hn : n ∈ Icc 3 11) (hj : j < openedIn t n) :
    coverOf t r n j < Packed.width t * coverDealings t := by
  have hW := F.width_le.1
  obtain ⟨-, -, -, -, ht, -⟩ := F.rests
  have hz : start t 12 ≤ Packed.width t * ceilDiv (start t 12) (Packed.width t) := le_per_mul _ _ hW
  have hcov : Packed.width t * coverDealings t = Packed.width t * mixing t + Packed.width t * tied t +
    Packed.width t * ceilDiv (start t 12) (Packed.width t) := by unfold coverDealings; ring
  have hrest : rest t false = Packed.width t * mixing t := by simp [rest]
  have h1 := start_succ t (mem_Icc.1 hn).1
  have h2 := MoulinMajority.Packed.start_mono (t := t) (show n + 1 ≤ 12 by have := mem_Icc.1 hn; omega)
  rcases cover_cases r hn hj with ⟨e5, hB, e⟩ | ⟨hk, e⟩ | ⟨ha, hzr, e⟩
  · have := F.mixAt_lt hB; omega
  · rcases hk with ⟨rfl, _⟩ | ⟨rfl, h2, h244⟩
    · have := F.tiedOf6 r j; omega
    · rw [tiedOf11] at e; omega
  · rw [mul_add] at e; omega
theorem shown_le (F : Facts t) {n : ℕ} (hn : n ∈ Icc 3 11) : openedIn t n ≤ 2 ^ 22 := by
  have cl := F.claims
  by_cases e : n = 3
  · subst e; simp [openedIn, Packed.ahead, zeroed]; omega
  · have := single_le_sum (f := openedIn t) (fun _ _ => Nat.zero_le _) (mem_Icc.2 (show 4 ≤ n ∧ n ≤ 11 by have := mem_Icc.1 hn; omega))
    omega
theorem parties_eq (F : Facts t) : partyList t = t.partyList := by simp [partyList, Task.receiverList, F.new]
theorem side_sub (b : Bool) : holders t b ⊆ partyList t := by cases b; exacts [good_olds.2, good_keepers.2]
theorem root_sq {y : Fp} (h : IsSquare y) : sqrtLow y * sqrtLow y = y := by
  obtain ⟨w, hw⟩ := h
  have ex : ∃ s : Fp, 2 * s.val < Moulin.P ∧ s * s = y := by
    by_cases lt : 2 * w.val < Moulin.P
    · exact ⟨w, lt, hw.symm⟩
    · refine ⟨-w, ?_, by rw [hw]; ring⟩
      have := ZMod.val_lt w
      have nz : w ≠ 0 := fun e => lt (by rw [e]; decide)
      have odd : Moulin.P % 2 = 1 := by decide
      rw [ZMod.neg_val, if_neg nz]; omega
  exact (Classical.epsilon_spec ex).2
end Refine.Moulin.Packed
