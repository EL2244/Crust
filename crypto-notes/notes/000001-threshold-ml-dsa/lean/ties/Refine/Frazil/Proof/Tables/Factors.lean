import Refine.Frazil.Proof.Tables.Scripts
import Refine.Frazil.Proof.Tables.Values.Scripts
/-! # Products and the factors of the verdict bits -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil
open frazil.tables (Gates Value Terms Table)
open _root_.MoulinCores.Circuits (Bit bitAt)
variable {C B : Type} [Inhabited B]

theorem factors_sim (G : Gates C B) (c : C) (T : Table) (k : Usize) (cell index fair : Slice B) (h : Fit T index.val.length)
    (hf : fair.val.length = T.bits.val) (hc : cell.val.length = index.val.length) (hk : k.val < 2 ^ index.val.length) :
    Sim (tables.factors G c T k cell (index, fair)) (halves (calls G) T k.val cell.val index.val fair.val c)
      fun a b => a.1.val.map (·.val) = [b.1.1, b.1.2] ∧ a.2 = b.2 := by
  obtain ⟨hl, w1, w7⟩ := h.cells
  have h7 : 2 ^ index.val.length ≤ 128 := Nat.pow_le_pow_right (by norm_num) w7
  unfold tables.factors halves
  simp only [uncurry_apply_pair, run_bind, run_map, hc]
  refine .step (P := fun n => n.val = 2 ^ index.val.length - k.val) (by step*) fun n hn => ?_
  refine .step (least_spec T.cells.len n (by simp; omega) (by simp; omega) (by simp; omega)) fun v hv => ?_
  have hv' : v.deref.val.map (·.val.testBit) = (List.range' 1 (2 ^ index.val.length - k.val - 1)).map
      fun i x => decide (i ≤ x ∧ x < 2 ^ index.val.length) := by rw [deref_val, hv, hn]; simp [hl]
  rw [← hv']
  refine .bind' (alias_sim G c T _ index fair h hf) ?_
  rintro ⟨terms, c1⟩ ⟨_, _⟩ ⟨⟨rfl, e2, rfl⟩, e3⟩
  simp only [uncurry_apply_pair]
  refine .bind' (ends_sim G c1 terms fun t ht => (e3 t ht).1) ?_
  rintro ⟨above, c2⟩ ⟨_, _⟩ ⟨rfl, e4, rfl⟩
  simp only [uncurry_apply_pair]
  refine .bind' (products_sim G c2 cell (by omega) (by omega)) ?_
  rintro ⟨all, c3⟩ ⟨_, _⟩ ⟨rfl, e5, rfl⟩
  simp only [uncurry_apply_pair, List.map_id] at e2 e4 e5 ⊢
  refine .bind' (cells_sim G c3 _ (deref_val all) _ w1 w7 (by rw [e5, hc])) ?_
  rintro ⟨hot, c4⟩ ⟨_, _⟩ ⟨⟨rfl, e6, rfl⟩, e7⟩
  exact .ret (by simp [Array.make])

variable {tot : Prop} {holds : C → B → Bit → Prop} {inv : C → Prop} {o : Ops (StateT C Result) B} {c : C}
theorem halves_tr (L : Law tot holds inv o) {cell index fair x j d} (T : Table) (k : ℕ) (hT : Fit T j.length) (hl : d.length = T.bits.val)
    (hx : x.length = j.length) (hc : All holds c cell x) (hj : All holds c index j) (hd : All holds c fair d) :
    Tr tot holds inv (halves o T k cell index fair) c fun c' r =>
      List.Forall₂ (VH holds c') r.1 ((List.range (2 ^ j.length)).map fun i => bit (number x = i)) ∧
      List.Forall₂ (VH holds c') r.2 ((List.range' 1 (2 ^ j.length - k - 1)).map fun i => bit (i ≤ drawn T j d)) := by
  obtain ⟨-, w1, w7⟩ := hT.cells
  have big : 2 ^ j.length ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) w7
  have xl := hx ▸ number_lt x
  have El : drawn T j d < 2 ^ j.length := by
    unfold drawn; dsimp only; split
    exacts [number_lt j, hT.others _ (number_lt j)]
  unfold halves
  rw [hc.length_eq, hx]
  generalize hG : 2 ^ j.length = G at *
  refine (alias_tr L T _ w7 (hl ▸ hT.bits) hl hj hd).bind fun c1 ts u1 p1 => ?_
  obtain ⟨val, hv, he⟩ : ∃ val : List (Form B × Bit), (∀ y ∈ val, Small y.1 2 ∧ FH holds c1 y.1 y.2) ∧ ts = val.map (·.1) ∧
      val.map (·.2) = (List.range' 1 (G - k - 1)).map fun i => bit (i ≤ drawn T j d) := by
    rw [List.forall₂_map_right_iff] at p1
    generalize List.range' 1 (G - k - 1) = l at p1
    induction p1 with
    | nil => exact ⟨[], by simp⟩
    | cons h _ ih =>
      obtain ⟨val, a1, a2, a3⟩ := ih
      simp only [decide_eq_true_eq, El, and_true] at h
      exact ⟨(_, bit _) :: val, List.forall_mem_cons.2 ⟨h, a1⟩, by simp [a2], by simp [a3]⟩
  rw [he.1, List.mapM_map]
  refine (Tr.mapM _ (fun c' r (y : Form B × Bit) => VH holds c' r y.2) (fun _ _ _ _ u p => p.up u) val c1 fun y hy c2 u2 =>
    settle_tr L ((hv y hy).1.mono (by norm_num)) ((hv y hy).2.up u2)).bind fun c2 above u2 p2 => ?_
  rw [← List.forall₂_map_right_iff (f := fun y : Form B × Bit => y.2), he.2] at p2
  refine (products_tr L (hx ▸ w7) (hc.up (u1.trans u2))).bind fun c3 all u3 p3 => ?_
  rw [hx, hG] at p3
  refine .map ((Tr.mapM _ (fun c' (r : Value B) y => VH holds c' r (bit (number x = y))) (fun _ _ _ _ u p => p.up u) _ c3
    fun y _ c4 u4 => (function_tr L _ big xl (p3.up u4)).mono fun _ _ _ q => by simpa using q.1).mono fun c4 hot u4 p4 => ?_)
  exact ⟨List.forall₂_map_right_iff.2 p4, p2.imp fun _ _ q => q.up (u3.trans u4)⟩

omit [Inhabited B] in
theorem prod_bits (l : List ℕ) (p : ℕ → Prop) : (l.map fun i => bit (p i)).prod = bit (∀ i ∈ l, p i) := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.prod_cons, ih, ← bit_and]; exact bit_congr (by simp)
theorem named_bits : ∀ a < 128, ∀ n < 128, (a &&& n = a ↔ ∀ i ∈ factors a, n.testBit i = true) := by decide +kernel
theorem factor_lt : ∀ w ≤ 7, ∀ a < 2 ^ w, ∀ i ∈ factors a, i < w := by decide +kernel
theorem sub_eq (x : List Bit) (hw : x.length ≤ 7) {a : ℕ} (ha : a < 2 ^ x.length) : sub a (number x) = ((factors a).map (x[·]!)).prod := by
  have big : 2 ^ x.length ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) hw
  have := number_lt x
  rw [List.map_congr_left fun i hi => get_eq x i (factor_lt _ hw a ha i hi), prod_bits, sub]
  exact bit_congr (named_bits a (by omega) _ (by omega))

theorem factors_holds : Factors := by
  intro C B _ G c cell w w1 w7
  refine ⟨((products_sim G c cell w1 w7).mono fun _ _ r => Prod.ext (by simpa using r.1) r.2.2).eq, fun T k index fair h e hf hk => ?_⟩
  rw [run_map]
  exact ((factors_sim G c T k cell index fair (e ▸ h) hf e.symm (e ▸ hk)).right fun a b r => ⟨_, rfl, Prod.ext r.1 r.2⟩).eq

end Refine.Frazil.Tables.Proof
