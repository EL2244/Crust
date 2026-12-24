import Model.AW.Move
import Model.PB.AlgVal
import Model.PW.Text
import Model.PW.FormsA
/-! The fake values give all openings. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel PF2 PW PB PB.Alg
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT tab Sig.sumTo
variable (E : Env) (s : SL)

theorem abar_solve (A : Mat) (q z t : Nat → Fq) (o : Nat) (h1 : ∀ m, m < 1792 → q (o + m) = z m)
    (h2 : ∀ m, m < 2048 → q (o + (1792 + m)) = t m - (Sig.Assemble.matVec A (polyQ z 0) (m / 256)).coeff (m % 256)) {n : Nat} (hn : n < 2048) :
    (abar A (polyQ q o) (n / 256)).coeff (n % 256) = t n := by
  have e : Sig.Assemble.matVec A (polyQ q o) (n / 256) = Sig.Assemble.matVec A (polyQ z 0) (n / 256) := by
    unfold Sig.Assemble.matVec
    refine Sig.sumTo_congr fun l hl => congrArg _ (ofCoeffs_congr fun j hj => ?_)
    rw [Nat.add_assoc, h1 _ (by omega), Nat.zero_add]
  unfold abar
  rw [cf_add, e, polyQ, Sig.NP.coeff_ofCoeffs _ (by omega), show o + 256 * (7 + n / 256) + n % 256 = o + (1792 + n) by omega, h2 n hn]
  grind
theorem mat_zero (A : Mat) (r m : Nat) : (Sig.Assemble.matVec A (polyQ (fun _ => 0) 0) r).coeff m = 0 := by
  have h := mat_lc 7 (A r) (polyQ (fun _ => 0) 0) (polyQ (fun _ => 0) 0) (Sig.NP.C 1)
  have e := polyQ_lc (fun _ => 0) (fun _ => 0) 1 0
  rw [show (fun _ : Nat => (0 : Fq) + 0 * 1) = fun _ => 0 from funext fun _ => by grind] at e
  simp only [← congrFun e] at h
  have := congrArg (·.coeff m) h
  simp only [cf_lc] at this
  unfold Sig.Assemble.matVec; grind
theorem fit_seed (b : Sec) : form E (fakeK s) b .seed = ⟨tab 12 fun _ => 0, []⟩ := by
  simp only [form]
  exact vec_ext (tab_congr fun n hn => by simp only [fakeK]; rw [if_neg (by omega)]) rfl
theorem fit_tz (b : Sec) (ρ d) : form E (fakeK s) b (.tz ρ d) = ⟨[], tab 2048 (s.t.getD · 0)⟩ := by
  simp only [form]
  refine vec_ext rfl (tab_congr fun n hn => abar_solve _ _ (fun _ => 0) (s.t.getD · 0) 0 (fun m hm => ?_) (fun m hm => ?_) hn) <;> simp only [fakeK, Nat.zero_add]
  · rw [if_pos (by omega), if_neg (by omega)]
  · rw [if_pos (by omega), if_pos (by omega), mat_zero, Nat.add_sub_cancel_left]; grind
theorem fit_tee (b : Sec) : form E (fakeK s) b (.tee s.d2.1) = val s [] (.tee s.d2.1) := by
  simp only [form, val]
  refine vec_ext (congr (congrArg _ ((tab_congr (g' := fun _ => 0) fun n hn => ?_).trans (by unfold tab; rfl))) (tab_congr fun l hl => ?_))
    (tab_congr fun l hl => ?_)
  · simp only [fakeK]; rw [if_neg (by omega)]
  · rw [rowV, MM.lsum_eq_zero fun n hn => by
      have := List.mem_range.1 hn; simp only [fakeK]; rw [if_neg (by omega)]; grind]
    simp only [fakeK]; rw [if_pos (by omega), Nat.add_sub_cancel_left]; grind
  · rw [show rowV s.d2.1 (fakeK s).q l = rowV s.d2.1 (fun n => if 1792 ≤ n then s.t.getD (n - 1792) 0 else 0) l from
      MM.lsum_congr fun n hn => by simp only [fakeK]; rw [if_pos (List.mem_range.1 hn)]]
    simp only [fakeK]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; grind
variable (b : Nat) (ws : List Fq) (V : Views)
/-- Sides are small and name one challenge; a nonce has one response; a phase number names one phase. -/
structure Tidy : Prop where
  lt : ∀ g ∈ s.chalIxs b V, g.2.1 < 160
  side : ∀ g ∈ s.chalIxs b V, ∀ g' ∈ s.chalIxs b V, g.2.1 = g'.2.1 → g = g'
  zed : ∀ g ∈ s.chalIxs b V, ∀ g' ∈ s.chalIxs b V, g.1 = g'.1 → g.2.2.2.isSome → g'.2.2.2.isSome → g = g'
  ph : ∀ φ ∈ s.phs, ∀ φ' ∈ s.phs, φ.b = b → φ'.b = b → phNo φ.I = phNo φ'.I → φ.ψ = φ'.ψ
theorem find_one {α : Type} {l : List α} {p : α → Bool} {a : α} (m : a ∈ l) (h : p a = true) : ∃ x ∈ l, p x = true ∧ l.find? p = some x := by
  cases e : l.find? p with
  | none => exact absurd h (List.find?_eq_none.1 e a m)
  | some x => exact ⟨x, List.mem_of_find?_eq_some e, List.find?_some e, rfl⟩
theorem fake_off {n : Nat} (h : n < xb) (c : n < 3840 ∨ (n - 3840) % 4734 < 4488) : (fakeB E s b ws V).p n = 0 := by
  simp only [fakeB]
  rw [if_neg (by omega), List.find?_eq_none.2 fun g _ z => by
    have := _root_.of_decide_eq_true z; unfold side base at this
    have e := PW.Fm.cut (m := n - 3840) (d := 4734) (q := g.2.1 / 2) (r := n - 3840 - 4734 * (g.2.1 / 2)) (by omega) (by omega)
    omega]
theorem fit_load : form E (fakeB E s b ws V) .zero (.load (FKey.rho ⟨fun _ => 0, s.sd⟩) 32) =
    ⟨tab 3840 fun _ => 0, (List.range 32).flatMap fun a => tab 2048 fun m => ws.getD (2048 * a + m) 0⟩ := by
  simp only [form]
  refine vec_ext (tab_congr fun n hn => ?_) (flat_congr fun a ha => tab_congr fun n hn =>
    abar_solve _ _ (fun m => ((((s.chalIxs b V).find? fun g => g.1 = a ∧ g.2.2.2.isSome).bind (·.2.2.2)).getD []).getD m 0)
      (fun m => ws.getD (2048 * a + m) 0) _ (fun m hm => ?_) (fun m hm => ?_) hn)
  · rw [fake_off E s b ws V (by unfold xb; omega) (.inl hn)]; simp only [Sec.zero]; grind
  · have := List.mem_range.1 ha
    simp only [fakeB]
    rw [show (3840 * a + m) / 3840 = a by omega, show (3840 * a + m) % 3840 = m by omega, if_neg (by omega), if_pos hm]
  · have := List.mem_range.1 ha
    simp only [fakeB]
    rw [show (3840 * a + (1792 + m)) / 3840 = a by omega, show (3840 * a + (1792 + m)) % 3840 = 1792 + m by omega, if_neg (by omega),
      if_neg (by omega), Nat.add_sub_cancel_left]
variable {s b V} (h : Tidy s b V)
include h
theorem fit_psi {φ : Ph} (m : φ ∈ s.phs) (hb : φ.b = b) {e : Nat} (he : e < 10) : (fakeB E s b ws V).p (xb + (8192 * phNo φ.I + e)) = φ.ψ.getD e 0 := by
  obtain ⟨x, x1, x2, x3⟩ := find_one (p := fun x : Ph => decide (x.b = b ∧ phNo x.I = phNo φ.I)) m (decide_eq_true ⟨hb, rfl⟩)
  have y := _root_.of_decide_eq_true x2
  simp only [fakeB]
  rw [if_pos (by omega), Nat.add_sub_cancel_left, show (8192 * phNo φ.I + e) / 8192 = phNo φ.I by omega,
    show (8192 * phNo φ.I + e) % 8192 = e by omega, x3, Option.map_some, Option.getD_some, h.ph x x1 φ m y.1 hb y.2]
theorem fake_side {g} (m : g ∈ s.chalIxs b V) {n : Nat} (hn : n < 123) : (fakeB E s b ws V).p (side g.2.1 + n) =
    if n = 0 then g.2.2.1 else if g.2.2.2.isSome ∧ cell1 g.2.2.1 = some (n - 1) then 1 else 0 := by
  obtain ⟨x, x1, x2, x3⟩ := find_one (p := fun x : Nat × Nat × FP × Option (List Fq) =>
    decide (side x.2.1 ≤ side g.2.1 + n ∧ side g.2.1 + n < side x.2.1 + 123)) m (decide_eq_true ⟨by omega, by omega⟩)
  have y := _root_.of_decide_eq_true x2
  have l := h.lt g m
  obtain rfl := h.side x x1 g m (by unfold side base at y; omega)
  simp only [fakeB]
  rw [if_neg (by unfold xb side base; omega), x3]
  simp only [Nat.add_sub_cancel_left, Nat.add_eq_left]
theorem fit_v {g} (m : g ∈ s.chalIxs b V) (ha : g.1 < 32) (st : Nat → FP) (c) : vShare (fakeB E s b ws V) (fun _ => 0) st g.1 g.2.1 c = g.2.2.1 := by
  have z := vShare_lc .zero .zero (fun _ => 0) (fun _ => 0) st 1 1 g.1 g.2.1 c
  rw [show lc .zero .zero 1 1 = .zero from sec_ext (fun n => by simp only [Sec.zero, lc]; grind) fun n => by simp only [Sec.zero, lc]; grind,
    show (fun _ : Nat => (0 : FP) + 0 * 1) = fun _ => 0 from funext fun _ => by grind] at z
  have e : uShare (fakeB E s b ws V) st g.1 = uShare .zero st g.1 := by
    have o : ∀ n, n < 4488 → (fakeB E s b ws V).p (base g.1 + n) = 0 := fun n hn =>
      fake_off E s b ws V (by unfold xb base; omega) (.inr (by unfold base; omega))
    unfold uShare
    rw [unslot_congr (v := fun _ => 0) fun k hk => by rw [Nat.add_assoc]; exact o _ (by omega),
      Sig.sumTo_congr fun i hi => by rw [polyP_congr (v := fun _ => 0) fun j hj => by rw [Nat.add_assoc]; exact o _ (by omega)]]
    rfl
  have f := fake_side E ws h m (n := 0) (by omega)
  simp only [vShare, Sec.zero] at z ⊢
  rw [e, show side g.2.1 = side g.2.1 + 0 from rfl, f, if_pos rfl]
  simp only [Sec.zero]; grind
theorem fit_b {g} (m : g ∈ s.chalIxs b V) : bShare (fakeB E s b ws V) (g.2.1, g.2.2.1) = if g.2.2.2.isSome ∧ (cell1 g.2.2.1).isSome then 1 else 0 := by
  have f : ∀ j, j < 122 → (fakeB E s b ws V).p (side g.2.1 + 1 + j) = if g.2.2.2.isSome ∧ cell1 g.2.2.1 = some j then 1 else 0 := fun j hj => by
    rw [Nat.add_assoc, fake_side E ws h m (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  unfold bShare
  cases e : cell1 g.2.2.1 with
  | none =>
    rw [if_neg fun z => nomatch z.2]
    exact Sig.sumTo_eq_zero fun j hj => by simp only []; rw [f j hj, e, if_neg (fun z : _ ∧ none = some j => (nomatch z.2)), ite_self]
  | some j0 =>
    have l := List.mem_range.1 (List.mem_of_find?_eq_some e)
    rw [sumTo_one _ l fun j hj ne => by
      simp only []; rw [f j hj, e, if_neg fun z : _ ∧ some j0 = some j => ne (Option.some.inj z.2).symm, ite_self]]
    simp only []
    have a := List.find?_some (p := fun j : Nat => decide (rowL.Admits g.2.2.1.val (2 ^ 27 * j : Nat))) e
    rw [if_pos (_root_.of_decide_eq_true a), f j0 l, e]
    simp only [Option.isSome_some, and_true]
theorem fit_z {g} (m : g ∈ s.chalIxs b V) (ha : g.1 < 32) {z} (hz : g.2.2.2 = some z) {n : Nat} (hn : n < 1792) :
    (fakeB E s b ws V).q (3840 * g.1 + n) = z.getD n 0 := by
  obtain ⟨x, x1, x2, x3⟩ := find_one (p := fun x : Nat × Nat × FP × Option (List Fq) => decide (x.1 = g.1 ∧ x.2.2.2.isSome)) m
    (decide_eq_true ⟨rfl, by rw [hz]; rfl⟩)
  have y := _root_.of_decide_eq_true x2
  obtain rfl := h.zed x x1 g m y.1 y.2 (by rw [hz]; rfl)
  simp only [fakeB]
  rw [show (3840 * x.1 + n) / 3840 = x.1 by omega, show (3840 * x.1 + n) % 3840 = n by omega, if_neg (by omega), if_pos hn, x3,
    Option.bind_some, hz, Option.getD_some]

end E2E.AW
