import Refine.LargeEngine.Proof.Unwedged.Aim
import Refine.LargeEngine.Proof.Wedged.Shapes
import Refine.LargeEngine.Proof.Supply.Gather
/-! The loops of the list that aims the slots. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring}

theorem bang_setSlice {α : Type} [Inhabited α] (l s : List α) {a : ℕ} (h : a + s.length ≤ l.length) (j : ℕ) :
    (l.setSlice! a s)[j]! = if a ≤ j ∧ j < a + s.length then s[j - a]! else l[j]! := by
  have e : min a l.length = a := by omega
  simp only [setSlice_eq l s h, List.getElem!_eq_getElem?_getD, List.getElem?_append, List.length_take, e, List.getElem?_take,
    List.getElem?_drop]
  split_ifs <;> first | rfl | omega | (congr 2; omega)
theorem setSlice_val {α : Type} (v : alloc.vec.Vec α) (a : ℕ) (s : List α) : (v.setSlice! a s).val = v.val.setSlice! a s := by
  simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val, Slice.setSlice!]
theorem other_row {d i k u : ℕ} (hu : u < d) (h : i ≠ k) : ¬ (k * d ≤ i * d + u ∧ i * d + u < k * d + d) := fun c =>
  h (block_div i hu ▸ ((span_iff (by omega) le_rfl).1 c).1)
/-- The stream for the own point at a gate. -/
def Covers (ρ : Ring) (cols count : ℕ) : Option (Planes Self (UScalar ty) × Planes Self (UScalar ty)) → Option (Grid × Grid) → Prop
  | some a, some x => Holds ρ a.2 x.2 ∧ x.2.count = count ∧ cols ≤ x.2.planes
  | none, none => True
  | _, _ => False
/-- The first k rows of a square matrix with d rows hold their entries, and the others are zero. -/
def Rows (ρ : Ring) (d k : ℕ) (f : ℕ → ℕ → ℤ) (m : base.Matrix) : Prop := m.rows.val = d ∧ m.cols.val = d ∧ m.at.val.length = d * d ∧
  m.high.val = [] ∧ ∀ i < d, ∀ u < d, IsScalar ρ m.at.val[i * d + u]! (if i < k then f i u else 0)
theorem Rows.next {d k : ℕ} {f : ℕ → ℕ → ℤ} {m : base.Matrix} (h : Rows ρ d k f m) {v : alloc.vec.Vec U64} (hl : v.val.length = d * d)
    (e : ∀ i < d, ∀ u < d, i ≠ k → v.val[i * d + u]! = m.at.val[i * d + u]!) (e' : ∀ u < d, IsScalar ρ v.val[k * d + u]! (f k u)) :
    Rows ρ d (k + 1) f { m with «at» := v } := by
  refine ⟨h.1, h.2.1, hl, h.2.2.2.1, fun i hi u hu => ?_⟩
  by_cases c : i = k
  · subst c; rw [if_pos (by omega)]; exact e' u hu
  · simp only [e i hi u hu c, show i < k + 1 ↔ i < k by omega]; exact h.2.2.2.2 i hi u hu

variable [L : Laws B ρ] (ne : ρ ≠ .Huge)
include L ne
theorem known_spec {m square : base.Matrix} {M : Mat} (hm : IsMat ρ m M) {slots known : Planes Self (UScalar ty)} {g : Grid} (hs : Holds ρ slots g)
    (hp : g.planes = M.rows) {taken : alloc.vec.Vec Usize} (hl : taken.val.length = M.cols) (ht : ∀ r ∈ nats taken.val, r < M.rows + M.cols)
    {cover x} (hc : Covers ρ M.cols g.count cover x) (h1 : IsMat ρ square (.zero M.cols M.cols)) (h2 : square.high.val = [])
    (h3 : Holds ρ known (.zero M.cols g.count)) :
    wedge.list_loop0 B ⟨0#usize, taken.len⟩ cover slots m.rows m.cols m.at m.high taken square known ⦃ a b =>
      IsMat ρ a ⟨M.cols, M.cols, fun i u => let r := (nats taken.val).getD i 0
        if r < M.rows then M.val r u else if x.isSome ∧ r - M.rows = u then 1 else 0⟩ ∧
      Holds ρ b ⟨M.cols, g.count, fun i l => let r := (nats taken.val).getD i 0
        if r < M.rows then g.val r l else (x.map fun x => x.2.val (r - M.rows) l).getD 0⟩ ⦄ := by
  have mr := hm.rows
  have mc := hm.cols
  have caps := hm.caps
  have small := h1.small
  have big := @usize_big
  simp only [matZero_rows, matZero_cols] at small
  unfold wedge.list_loop0
  refine index_loop _ (fun k (s : _ × base.Matrix × Planes Self (UScalar ty)) => s.1 = cover ∧
    Rows ρ M.cols k (fun i u => let r := (nats taken.val).getD i 0
      if r < M.rows then M.val r u else if x.isSome ∧ r - M.rows = u then 1 else 0) s.2.1 ∧
    Holds ρ s.2.2 ⟨M.cols, g.count, fun i => if i < k then fun l => let r := (nats taken.val).getD i 0
      if r < M.rows then g.val r l else (x.map fun x => x.2.val (r - M.rows) l).getD 0 else fun _ => 0⟩) _ _ _ _ (by simp)
    ⟨rfl, ⟨h1.rows, h1.cols, h1.length, h2, fun i hi u hu => h1.entry (fun _ => h2) hi hu⟩, h3⟩ ?_ ?_
  · rintro i it it' ⟨cover, a, b⟩ hi nx ⟨rfl, p1, p2⟩
    have hi : i.val < M.cols := by simpa [hl] using hi
    have lt := ht _ (List.getD_eq_getElem _ 0 (show i.val < _ by rwa [nats_length, hl]) ▸ List.getElem_mem _)
    have room := succ_mul_le (n := M.cols) hi
    have la := p1.2.2.1
    dsimp only at p1 p2 la
    simp only [wedge.list_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget taken i (by omega)]
    rw [nats_getD!] at lt
    split
    · rename_i c
      have c : taken.val[i.val]!.val < M.rows := by scalar_tac
      refine spec_bind (Usize.mul_spec (by rw [mc]; omega)) fun i4 e4 => spec_bind (Usize.add_spec (by simp; omega)) fun i5 e5 =>
        spec_bind (Usize.mul_spec (by rw [e5, mc]; simp [Nat.succ_mul]; omega)) fun i6 e6 => ?_
      have e6 : i6.val = i.val * M.cols + M.cols := by rw [e6, e5, mc]; simp [Nat.succ_mul]
      rw [mc] at e4
      step as ⟨s, back, s1, s2, s3⟩
      have row := hm.row_length c
      refine spec_bind (Calls.Matrix.row_spec m M hm _ c) fun r hr => ?_
      step as ⟨r', hr'⟩
      · simp only [Slice.length] at s2 ⊢
        rw [s2, hr, row]; omega
      refine spec_bind (Calls.Planes.plane_mut_spec B b _ p2 i hi) fun ⟨pl, back'⟩ ⟨q1, q2⟩ => ?_
      refine spec_bind (Calls.Planes.plane_spec B slots g hs _ (by omega)) fun y hy => spec_bind (copy_plane B pl y q1 hy) fun z hz =>
        (spec_ok _).2 ⟨_, rfl, rfl, p1.next (by simp [s3, la]) (fun j _ u hu ji => ?_) fun u hu => ?_, plane_loop (g := .zero _ _) _ _ _ (q2 z _ ?_)⟩
      · rw [s3, setSlice_val, bang_setSlice _ _ (by rw [hr', hr, row]; omega), hr', hr, row, e4, if_neg (other_row hu ji)]
      · rw [s3, setSlice_val, bang_setSlice _ _ (by rw [hr', hr, row]; omega), hr', hr, row, e4, if_pos (by omega),
          Nat.add_sub_cancel_left]
        simp only [nats_getD!, if_pos c]
        exact (hm.row (fun e => absurd e ne) c).bang (by rwa [row])
      · simpa only [nats_getD!, if_pos c] using hz
    · rename_i c
      have c : ¬ taken.val[i.val]!.val < M.rows := by scalar_tac
      have old (u) (hu : u < M.cols) : IsScalar ρ a.at.val[i.val * M.cols + u]! 0 := by simpa using p1.2.2.2.2 i.val hi u hu
      rcases cover with _ | ⟨y, own⟩ <;> rcases x with _ | x <;> try exact hc.elim
      · refine (spec_ok _).2 ⟨_, rfl, rfl, p1.next la (fun _ _ _ _ _ => rfl) fun u hu => by simpa only [nats_getD!, if_neg c, Option.isSome_none, Bool.false_eq_true, false_and, if_false] using old u hu,
          p2.congr_int rfl rfl fun j _ l _ => ?_⟩
        by_cases e : j = i.val
        · simp only [e, nats_getD!, if_neg c, lt_irrefl, Nat.lt_succ_self, if_true, if_false]; rfl
        · simp only [show j < i.val + 1 ↔ j < i.val by omega]
      dsimp only
      refine spec_bind (Usize.mul_spec (by rw [mc]; omega)) fun i4 e4 => ?_
      rw [mc] at e4
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      simp only [vmut' a.at i7 (by omega), bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (Calls.Planes.plane_mut_spec B b _ p2 i hi) fun ⟨pl, back'⟩ ⟨q1, q2⟩ => ?_
      step as ⟨i9, e9⟩
      refine spec_bind (Calls.Planes.plane_spec B own _ hc.1 _ (by have := hc.2.2; omega)) fun y hy =>
        spec_bind (copy_plane B pl y q1 (hc.2.1 ▸ hy)) fun z hz =>
        (spec_ok _).2 ⟨_, rfl, rfl, p1.next (by simp [la]) (fun j _ u hu ji => ?_) fun u hu => ?_, plane_loop (g := .zero _ _) _ _ _ (q2 z _ ?_)⟩
      · rw [alloc.vec.Vec.set_val_eq, set_other _ (by have := other_row hu ji; omega)]
      · simp only [nats_getD!, if_neg c, Option.isSome_some, true_and, alloc.vec.Vec.set_val_eq]
        split
        · rw [show i.val * M.cols + u = i7.val by omega, set_same (by omega)]; exact scalar_one ρ
        · rw [set_other _ (by omega)]; exact old u hu
      · simpa only [nats_getD!, if_neg c, Option.map_some, Option.getD_some, e9, mr] using hz
  · rintro it it' ⟨_, a, b⟩ nx ⟨rfl, p1, p2⟩
    simp only [wedge.list_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [vec_len_val, hl] at p1 p2
    refine (spec_ok _).2 ⟨_, rfl, isMat_of_entries p1.1 p1.2.1 ⟨caps.2, caps.2⟩ p1.2.2.1 p1.2.2.2.1 fun i hi u hu => ?_,
      p2.congr_int rfl rfl fun i hi l _ => by simp only [if_pos hi]⟩
    simpa only [if_pos hi] using p1.2.2.2.2 i hi u hu
omit L ne in
theorem row_text (g : Grid) (r : ℕ) : (g.rows r 1).text ρ (bitsOf ρ) = planeText ρ g.count (g.val r) := by
  simp [planeText, Grid.text, Grid.shown]
omit ne in
theorem rest_spec {slots : Planes Self (UScalar ty)} {g : Grid} (hs : Holds ρ slots g) (taken : alloc.vec.Vec Usize) {out : Text} {l : Bits}
    (ho : Wrote out l) (hl : l.length < 2 ^ 59 + 2 ^ 58) (hc : g.count < 2 ^ 37) (hp : g.planes ≤ 2048) (e : Usize) (he : e.val = g.planes) :
    wedge.list_loop1 B ⟨0#usize, e⟩ out slots taken ⦃ r =>
      Wrote r (l ++ ((List.range e.val).filter (· ∉ nats taken.val)).flatMap fun r => planeText ρ g.count (g.val r)) ⦄ := by
  have big := Calls.wide
  unfold wedge.list_loop1
  refine index_loop _ (fun k (x : Text) => Wrote x (l ++ ((List.range k).filter (· ∉ nats taken.val)).flatMap fun r => planeText ρ g.count (g.val r)))
    _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · rintro k it it' x hk nx p
    have mem : k ∈ taken.deref.val ↔ k.val ∈ nats taken.val := by simp [nats, ← eq_val]
    have le := flatMap_le ((List.range k.val).filter (· ∉ nats taken.val)) (fun r => planeText ρ g.count (g.val r)) (n := 2 ^ 44) fun r _ => by
      rw [planeText_length]; exact (Nat.mul_le_mul hc.le (bits_le ρ).2).trans (by norm_num)
    have : ((List.range k.val).filter (· ∉ nats taken.val)).length ≤ k.val := (List.length_filter_le ..).trans List.length_range.le
    simp only [wedge.list_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair, contains_eq core.cmp.PartialEqUsize (fun _ _ => rfl), mem,
      decide_eq_true_eq, List.range_succ, List.filter_append, L.ring]
    split
    · rw [List.filter_cons_of_neg (by simpa), List.filter_nil, List.append_nil]
      exact (spec_ok _).2 ⟨_, rfl, p⟩
    · refine spec_bind (Calls.Planes.rows_spec B slots g hs k 1#usize (by simp; omega)) fun y hy => ?_
      step as ⟨b, hb⟩
      refine spec_bind (Calls.Text.put_all_spec B x _ p y _ hy b (by rw [List.length_append]; omega) (hb ▸ width ρ) (by simp; omega)) fun x' hx =>
        (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.filter_cons_of_pos (by simpa), List.filter_nil, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ← row_text, ← hb]
      exact hx
  · rintro it it' x nx p
    simp only [wedge.list_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩

end Refine.LargeEngine.Proof.Wedge
