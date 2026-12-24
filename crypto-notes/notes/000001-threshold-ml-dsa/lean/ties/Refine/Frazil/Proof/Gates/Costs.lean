import Refine.Frazil.Proof.Joined.Depth.Scripts
/-! # The cost of rows on seven bits and of the factors -/
noncomputable section
namespace Refine.Frazil.Joined.Depth
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.Frazil.Tables Refine.Frazil.Tables.Proof
open frazil.tables (Value Table)
variable {C B : Type} [Inhabited B] {o : Ops (StateT C Result) B} {S : C → ℕ → Prop} {Ext : C → C → Prop} {R : C → B → ℕ → Prop}
  {K : C → B → Prop} {N D ρ : ℕ} (L : Law o S Ext R K N D) {c : C} {m : ℕ} (h : S c m)
include L h

theorem rows_cost {index fair i f} (table : List ℕ) (hm : m + (13 * 2 ^ index.length + 6 * fair.length) ≤ N) (hi : List.Forall₂ (R c) index i)
    (hf : List.Forall₂ (R c) fair f) (w : 1 ≤ index.length ∧ index.length ≤ 7) (t : 1 ≤ fair.length ∧ fair.length ≤ 64) (ub : Upto ρ i) (ub' : Upto ρ f)
    (hd : ρ + 63 ≤ D) : Tr S Ext (rows o table index fair) c (m + (13 * 2 ^ index.length + 6 * fair.length)) fun _ y => ∀ t ∈ y, t.linear.length ≤ 300 := by
  have cap : 2 ^ index.length ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) w.2
  have big : (index.length + 1) * 2 ^ index.length ≤ 8 * 2 ^ index.length := Nat.mul_le_mul_right _ (by omega)
  unfold rows
  refine L.bind (products_tr L h (by omega) w.1 (by omega) hi ub (by omega)) fun c1 all u1 e1 p1 =>
    L.bind (prefixes_tr L u1 (by omega) t.1 (L.all e1 hf) ub' (by omega)) fun c2 z u2 e2 p2 => ?_
  exact L.weak (L.each _ (fun _ => ()) (fun _ _ t _ => t.linear.length ≤ 300) (2 ^ index.length) _ u2 (by rw [List.length_range]; omega) (fun _ p => p)
    fun a _ c3 m3 e3 u3 hm3 => L.weak (bitForm_tr L u3 _ (by omega) (by omega) (L.all (L.trans e2 e3) p1.1) (L.all e3 p2.1)
      (upto_mono (r' := ρ + 63) p1.2.2 (by omega)) (upto_mono p2.2.2 (by omega))) (by omega) fun _ _ _ q => q.2.2.trans (by omega))
    (by rw [List.length_range]; omega) fun _ _ _ q => left_of q.2 fun _ _ ⟨_, x⟩ => x

/-- A form of an alias table names a wire if some threshold has a bit set and its function differs between a cell and the alias. -/
theorem alias_named {index i fair f} (T : Table) (fs : List (ℕ → Bool)) (hm : m + (5 * 2 ^ index.length + 1000 + 2 * fs.length) ≤ N)
    (hi : List.Forall₂ (R c) index i) (hf : List.Forall₂ (R c) fair f) (fit : Fit T index.length) (t : fair.length = T.bits.val)
    (ub : Upto ρ i) (ub' : Upto ρ f) (hd : ρ + 67 ≤ D) :
    Tr S Ext («alias» o T fs index fair) c (m + (5 * 2 ^ index.length + 1000 + 2 * fs.length)) fun c' y =>
      List.Forall₂ (fun t φ => (∃ s, FormRel (R c') t s ∧ FormUpto (ρ + 67) s) ∧ Form.Small 1 t ∧ (Lively T index.length [φ] → Form.Named t)) y fs := by
  obtain ⟨-, w1, w7⟩ := fit.cells
  have big : 2 ^ index.length ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) w7
  unfold «alias»
  refine L.bind (products_tr L h (by omega) w1 w7 hi ub (by omega)) fun c1 all u1 e1 p1 =>
    L.bind (keeps_tr L u1 T _ (by omega) (by omega) (t ▸ fit.bits) t p1.1 (L.all e1 hf) p1.2.2 (upto_mono ub' (by omega)) (by omega))
      fun c2 r u2 e2 p2 => ?_
  have up : Upto (ρ + 67) (products depth i) := upto_mono p1.2.2 (by omega)
  refine L.weak (L.each _ (fun _ => ()) (fun c' φ t _ => (∃ s, FormRel (R c') t s ∧ FormUpto (ρ + 67) s) ∧ Form.Small 1 t ∧
      (Lively T index.length [φ] → Form.Named t)) 2 _ u2 (by omega)
    (fun e p => ⟨p.1.imp fun _ q => ⟨L.form e q.1, q.2⟩, p.2⟩) fun φ _ c3 m3 e3 u3 hm3 => ?_) (by omega) fun c' y _ q => q.2.imp fun _ _ ⟨_, x⟩ => x
  refine L.bind (function_tr L u3 _ (by omega) (by omega) (L.all (L.trans e2 e3) p1.1) up) fun c4 gap u4 e4 p4 => .map ?_
  refine L.weak (function_tr L u4 _ (by omega) (by omega) (L.all (L.trans e2 (L.trans e3 e4)) p1.1) up) le_rfl fun c5 y e5 p5 =>
    ⟨⟨_, add_rel (add_rel zero_rel (L.value (L.trans e3 (L.trans e4 e5)) p2.1.1) (L.value e5 p4.1.1)) (.fixed _) p5.1.1,
      add_upto (a := .Fixed true) (add_upto zero_upto p2.1.2 p4.1.2) trivial p5.1.2⟩, ?_, fun v => ?_⟩
  · obtain ⟨a1, a2⟩ := (few_zero (B := B)).add (r, gap)
    generalize Form.zero.add (r, gap) = t0 at a1 a2
    cases y <;> simp [Form.add, Form.Small] <;> omega
  · obtain ⟨b, hb⟩ := p2.2 (p1.2.1 ▸ v.1)
    exact named_add (hb ▸ named_new _ _ (p4.2.2 (p1.2.1 ▸ v.2 φ (by simp)))) _

theorem halves_cost {cell x index i fair f} (T : Table) (k : ℕ) (hm : m + 3500 ≤ N) (hx : List.Forall₂ (R c) cell x)
    (hi : List.Forall₂ (R c) index i) (hf : List.Forall₂ (R c) fair f) (fit : Fit T index.length) (t : fair.length = T.bits.val)
    (e : cell.length = index.length) (ux : Upto ρ x) (ub : Upto ρ i) (ub' : Upto ρ f) (hd : ρ + 69 ≤ D) :
    Tr S Ext (halves o T k cell index fair) c (m + 3500) fun _ y => (∀ v ∈ y.1, IsBits v) ∧
      (k + 1 < 2 ^ index.length → Lively T index.length [fun x => 1 ≤ x ∧ x < 2 ^ index.length] → IsBits (y.2.getD 0 (.Fixed false))) := by
  obtain ⟨-, w1, w7⟩ := fit.cells
  have big : 2 ^ index.length ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) w7
  have two : 2 ≤ 2 ^ index.length := Nat.pow_le_pow_right (n := 2) (by norm_num) w1
  have top := coeff_cell index.length (by omega)
  unfold halves
  rw [e]
  dsimp only
  generalize hG : 2 ^ index.length = G at *
  refine L.bind (L.weak (alias_named L h T _ (by simp; omega) hi hf fit t ub ub' (by omega)) (m' := m + 1900) (by simp; omega) fun _ _ _ p => p)
    fun c1 ts u1 e1 p1 => ?_
  have lt : ts.length = G - k - 1 := by simpa using p1.length_eq
  refine L.bind (L.each (settle o) (fun _ => ()) (fun _ t v _ => Form.Named t → IsBits v) 6 ts u1 (by omega) (fun _ p => p)
    fun a ha c2 m2 e2 u2 hm2 => ?_) fun c2 above u2 e2 p2 => ?_
  · obtain ⟨⟨s, a1, a2⟩, a3⟩ := left_of (P := fun t => (∃ s, FormRel (R c1) t s ∧ FormUpto (ρ + 67) s) ∧ Form.Small 1 t) p1 (fun _ _ q => ⟨q.1, q.2.1⟩) a ha
    exact L.weak (settle_tr L u2 (k := 1) hm2 (L.form e2 a1) a3.1 a3.2 a2 (by omega)) le_rfl fun _ _ _ q => q.2
  refine L.bind (products_tr L u2 (by rw [e, hG]; omega) (by omega) (by omega) (L.all (L.trans e1 e2) hx) ux (by omega)) fun c3 all u3 e3 p3 => ?_
  rw [e, hG] at u3 p3
  refine .map (L.weak (L.each _ (fun _ => ()) (fun _ y v _ => y < G → IsBits v) 1 _ u3 (by simp; omega) (fun _ p => p) fun y _ c4 m4 e4 u4 hm4 =>
      L.weak (function_tr L u4 _ hm4 (by omega) (L.all e4 p3.1) p3.2.2) le_rfl
      fun _ _ _ q hy => q.2.1 (G - 1) (by omega) (by omega) (top y hy)) (by simp; omega) fun c4 hot _ p4 => ⟨fun v hv => ?_, fun k1 v => ?_⟩)
  · obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hv
    have l : y < G := by have := p4.2.length_eq; have : y < hot.length := hy; simp at *; omega
    obtain ⟨_, z⟩ := (List.forall₂_iff_get.1 p4.2).2 y hy (by simpa using l)
    exact z (by simpa using l)
  · obtain ⟨n, hn⟩ : ∃ n, G - k - 1 = n + 1 := ⟨G - k - 2, by omega⟩
    have q := p2.2
    rw [hn, List.range'_succ, List.map_cons] at p1
    cases p1 with
    | cons a _ => cases q with
      | cons b _ => exact b.choose_spec (a.2.2 v)

end Refine.Frazil.Joined.Depth
