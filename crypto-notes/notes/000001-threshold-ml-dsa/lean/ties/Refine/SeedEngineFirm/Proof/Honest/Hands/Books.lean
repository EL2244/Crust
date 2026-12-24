import Refine.SeedEngineFirm.Statement.HonestHands
import Refine.SeedEngineFirm.Proof.Honest.Account.Fits
import Refine.SeedEngineFirm.Proof.Sheet.Shelf
/-! # Rows that grow alike, and books that fit -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Hold
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Grid Star Book Six)
open Account Refine.SeedEngineFirm.Proof.Sheet
variable {ι α β R : Type} [CommRing R] {M : (ι → R) → Prop} {t : keys.Terms} {A : ℕ}

/-! ## Lists -/
section
variable {P : (ι → α) → Prop} {S : (ι → β) → Prop} {y : ι → List α}
theorem each_mapIdx (h : Each P y) {f : ι → ℕ → α → β} (hf : ∀ n a, P a → S fun l => f l n (a l)) : Each S fun l => (y l).mapIdx (f l) := by
  simp only [List.mapIdx_eq_zipIdx_map]
  refine h.zipIdx.map ?_
  rintro a ⟨ha, n, hn⟩
  simpa only [hn] using hf n _ ha
theorem each_filter (h : Each P y) {q : α → Bool} (hq : ∀ a, P a → ∃ b, ∀ l, q (a l) = b) : Each P fun l => (y l).filter q := by
  obtain ⟨L, hL, rfl⟩ := h
  induction L with
  | nil => exact .nil
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.forall_mem_cons.1 hL
    obtain ⟨b, hb⟩ := hq a ha
    simp only [List.map_cons, List.filter_cons, hb]
    split
    exacts [.cons ha (ih hL), ih hL]
theorem each_same (h : Each P y) {f : α → β} (hf : ∀ a, P a → ∃ b, ∀ l, f (a l) = b) : ∃ L, ∀ l, (y l).map f = L := by
  obtain ⟨L, hL, rfl⟩ := h
  induction L with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.forall_mem_cons.1 hL
    obtain ⟨b, hb⟩ := hf a ha
    obtain ⟨K, hK⟩ := ih hL
    exact ⟨b :: K, fun l => congrArg₂ List.cons (hb l) (hK l)⟩
theorem each_elim (h : Each P y) {T : (ι → β) → Prop} {d : ι → β} (hd : T d) {f : ι → α → β} (hf : ∀ a, P a → T fun l => f l (a l)) (s : ℕ) :
    T fun l => (y l)[s]?.elim (d l) (f l) := by
  obtain ⟨L, hL, rfl⟩ := h
  by_cases hs : s < L.length
  · simpa [hs] using hf _ (hL _ (List.getElem_mem hs))
  · simpa [List.getElem?_eq_none (not_lt.1 hs)] using hd
theorem each_flatten {z : ι → List (List α)} (h : Each (Each P) z) : Each P fun l => (z l).flatten := by
  simpa only [List.flatMap_id'] using h.flatMap (f := fun _ a => a) fun _ c => c
end
theorem each_on {x : ℕ → R} {f c} {y : ℕ → List R} (h : SeedEngineFirm.OnCurve x f c A y) (len : ∀ l ∈ members A, (y l).length = c) :
    Each (curve x f A) fun l : In A => y l := .of_getD c 0 (fun l => len l l.2) (onCurve_iff.1 h)
theorem on_each {x : ℕ → R} {f} {y : ℕ → List R} (h : Each (curve x f A) fun l : In A => y l) (c : ℕ) : SeedEngineFirm.OnCurve x f c A y :=
  onCurve_iff.2 fun i _ => h.getD (lin_curve ..).zero i

/-! ## Rows -/
/-- Pairs of factors, and whole rows. -/
def PairIn (M : (ι → R) → Prop) (a : ι → R × R) : Prop := M (a · |>.1) ∧ M (a · |>.2)
def RowIn (M : (ι → R) → Prop) (y : ι → List (R × R) × R) : Prop := Each (PairIn M) (y · |>.1) ∧ M (y · |>.2)
section
variable {r : ι → Rows R} (h : RowsIn M r)
include h
theorem rows_product {a b : ι → R} (ha : M a) (hb : M b) : RowsIn M fun l => (r l).product (a l) (b l) :=
  ⟨h.1, h.2.1, h.2.2.1.append (.cons ha .nil), h.2.2.2.append (.cons hb .nil)⟩
theorem rows_row {a : ι → R} (ha : M a) : RowsIn M fun l => (r l).row (a l) := by
  obtain ⟨⟨e, i, k⟩, h1, h2, h3⟩ := h
  obtain ⟨n, hn⟩ := h2.length
  exact ⟨⟨e ++ [n], i, fun l => ⟨by rw [← (k l).1, ← hn l]; rfl, (k l).2⟩⟩, h1.append (.cons ha .nil), h2, h3⟩
theorem rows_input (a b : ℕ) : RowsIn M fun l => (r l).input a b := by
  obtain ⟨⟨e, i, k⟩, h1⟩ := h
  exact ⟨⟨e, i ++ [(a, b)], fun l => ⟨(k l).1, by rw [← (k l).2]; rfl⟩⟩, h1⟩
theorem rows_append {y : ι → List (R × R) × R} (hy : RowIn M y) : RowsIn M fun l => (r l).append (y l) :=
  rows_row (hy.1.foldl (T := RowsIn M) (fun _ _ hc ha => rows_product hc ha.1 ha.2) h) hy.2
theorem rows_appends {y : ι → List (List (R × R) × R)} (hy : Each (RowIn M) y) : RowsIn M fun l => (y l).foldl Rows.append (r l) :=
  hy.foldl (T := RowsIn M) (fun _ _ hc ha => rows_append hc ha) h
theorem rows_on {y : ι → List R} (hy : Each M y) : RowsIn M fun l => rowsOn (r l) (y l) :=
  hy.foldl (T := RowsIn M) (fun _ _ hc ha => rows_row hc ha) h
theorem rows_all : Each M fun l => (r l).lin ++ (r l).left ++ (r l).right := (h.2.1.append h.2.2.1).append h.2.2.2
theorem rows_sizes (l i : ι) : (r l).lin.length = (r i).lin.length ∧ (r l).left.length = (r i).left.length ∧ (r l).ends = (r i).ends ∧
    (r l).inputs = (r i).inputs := by
  obtain ⟨⟨e, k, h0⟩, h1, h2, -⟩ := h
  obtain ⟨a, ha⟩ := h1.length
  obtain ⟨b, hb⟩ := h2.length
  exact ⟨(ha l).trans (ha i).symm, (hb l).trans (hb i).symm, (h0 l).1.trans (h0 i).1.symm, (h0 l).2.trans (h0 i).2.symm⟩
end

/-! ## Books -/
theorem same_map {P : (ι → α) → Prop} {y : ι → List α} (h : Each P y) {f : α → β} (hf : ∀ a, P a → ∃ b, ∀ l, f (a l) = b) (l i : ι) :
    (y l).map f = (y i).map f := let ⟨_, e⟩ := each_same h hf; (e l).trans (e i).symm
theorem same_shape_of {S : (ι → Fs) → Prop} {N : Six fun R => (ι → R) → Prop} {y : ι → Book} (h : BookIn S N y) (l i : ι)
    (s : (y l).shorts = (y i).shorts) : SameShape (y l) (y i) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.rows
  have b1 := rows_sizes a1 l i
  have b2 := rows_sizes a2 l i
  have b3 := rows_sizes a3 l i
  have b4 := rows_sizes a4 l i
  have b5 := rows_sizes a5 l i
  have b6 := rows_sizes a6 l i
  dsimp only [fam, Account.rowsOf] at b1 b2 b3 b4 b5 b6
  obtain ⟨u, hu⟩ := h.spent
  have g1 := same_map h.grids (f := (·.lin.length)) (fun _ c => c.2.1.length) l i
  have g2 := same_map h.grids (f := fun g => g.outer * g.inner) (fun _ ⟨⟨o, _, _, n, _, _, c⟩, _⟩ => ⟨o * n, fun l => by rw [(c l).1, (c l).2.2.2.1]⟩) l i
  have g3 := same_map h.grids (f := fun g => ([g.outer, g.rows, g.cols, g.inner], g.ends, g.reads)) (fun _ ⟨⟨o, r, k, n, e, d, c⟩, _⟩ =>
    ⟨([o, r, k, n], e, d), fun l => by obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c l; rw [c1, c2, c3, c4, c5, c6]⟩) l i
  have s1 := same_map h.stars (f := (·.lin.length)) (fun _ c => c.2.1.length) l i
  have s2 := same_map h.stars (f := (·.rights.flatten.length)) (fun _ c => (each_flatten c.2.2.2).length) l i
  have s3 := same_map h.stars (f := (·.m)) (fun _ c => c.1) l i
  have s4 := same_map h.stars (f := fun s => (s.m * s.lin.length, s.lefts.map (fun a => (a.1, a.2.1, s.m * a.2.2.length)), s.rights.map (s.m * ·.length)))
    (fun s ⟨⟨m, hm⟩, c1, c2, c3⟩ => by
      obtain ⟨n, hn⟩ := c1.length
      obtain ⟨L, hL⟩ := each_same c2 (f := fun a => (a.1, a.2.1, m * a.2.2.length)) fun a ⟨⟨u, v, e⟩, k⟩ =>
        let ⟨n, hn⟩ := k.length; ⟨(u, v, m * n), fun l => by rw [(e l).1, (e l).2, hn]⟩
      obtain ⟨K, hK⟩ := each_same c3 (f := (m * ·.length)) fun a k => let ⟨n, hn⟩ := k.length; ⟨m * n, fun l => by rw [hn]⟩
      exact ⟨(m * n, L, K), fun l => by simp only [hm, hn, hL, hK]⟩) l i
  refine ⟨?_, s3, by rw [b1.2.2.2, b2.2.2.2, b3.2.2.2, b4.2.2.2, b5.2.2.2, b6.2.2.2]⟩
  simp only [Book.shape, Book.sizes, b1, b2, b3, b4, b5, b6, g1, g2, g3, s1, s2, s4, s, hu]
theorem hands_of {p : ℕ → Page} (ok : ∀ l ∈ members A, (p l).book.Ok ∧ (p l).book.Closed)
    (h : BookIn (curve pointS t.f.val A) (curves t A) fun l : In A => (p l).book) (s : ∀ l i : In A, (p l).book.shorts = (p i).book.shorts) :
    Hands t A p := by
  refine ⟨fun l hl => ⟨(ok l hl).1, (ok l hl).2, fun i hi => same_shape_of h ⟨l, hl⟩ ⟨i, hi⟩ (s ..)⟩, fun i hi n a _ => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.rows
  have two {n} {y : ℕ → List (Lam n)} (e : Each (curve (pointZ (degreeOf t) n) t.f.val A) fun l : In A => y l) (c) :
      SeedEngineFirm.OnCurve (pointZ (degreeOf t) n) t.f.val c A fun l => (Vec.two n (y l)).ls n := by simpa only [Vec.ls_two] using on_each e c
  interval_cases i
  · refine on_each ?_ n; exact rows_all a1
  · refine on_each ?_ n; exact rows_all a2
  · refine on_each ?_ n; exact rows_all a3
  · exact on_each (h.grids.flatMap fun g c => (c.2.1.append c.2.2.1).append c.2.2.2) n
  · refine two ?_ n
    exact (rows_all a4).append (h.stars.flatMap fun s c => (c.2.1.append (c.2.2.1.flatMap (f := fun _ a => a.2.2) fun _ k => k.2)).append
      (each_flatten c.2.2.2))
  · refine two ?_ n; exact rows_all a5
  · refine on_each ?_ n; exact rows_all a6
theorem hands_shorts {p : ℕ → Page} (h : Hands t A p) (l i : In A) : (p l).book.shorts = (p i).book.shorts :=
  (Prod.mk.inj (Prod.mk.inj ((h.books l l.2).2.2 i i.2).1).2).1

end Refine.SeedEngineFirm.Honest.Hold
