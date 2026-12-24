import Refine.SeedEngineFirm.Proof.Honest.Account.Each
import Refine.SeedEngine.Proof.Check.BatchMath
/-! # Books and claims are linear in their entries -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
open Refine.SeedEngine.Batch.Check.Proof
variable {ι R : Type} [CommRing R] {M : (ι → R) → Prop}

/-- Rows, claims, grids and stars of one form, with entries in M. -/
def RowsIn (M : (ι → R) → Prop) (r : ι → Rows R) : Prop :=
  (∃ e i, ∀ l, (r l).ends = e ∧ (r l).inputs = i) ∧ Each M (r · |>.lin) ∧ Each M (r · |>.left) ∧ Each M (r · |>.right)
def PartsIn (M : (ι → R) → Prop) (c : ι → Check.Parts R) : Prop := (∀ l, (c l).xs = []) ∧ Each M (c · |>.xw) ∧ Each M (c · |>.yw) ∧ M (c · |>.z)
def GridIn (M : (ι → Fs) → Prop) (g : ι → Grid) : Prop :=
  (∃ o r c i e d, ∀ l, (g l).outer = o ∧ (g l).rows = r ∧ (g l).cols = c ∧ (g l).inner = i ∧ (g l).ends = e ∧ (g l).reads = d) ∧
  Each M (g · |>.lin) ∧ Each M (g · |>.left) ∧ Each M (g · |>.right)
def LeftIn (M : (ι → Lam 17) → Prop) (a : ι → ℕ × ℕ × List (Lam 17)) : Prop := (∃ u v, ∀ l, (a l).1 = u ∧ (a l).2.1 = v) ∧ Each M (a · |>.2.2)
def StarIn (M : (ι → Lam 17) → Prop) (s : ι → Star) : Prop :=
  (∃ m, ∀ l, (s l).m = m) ∧ Each M (s · |>.lin) ∧ Each (LeftIn M) (s · |>.lefts) ∧ Each (Each M) (s · |>.rights)

theorem RowsIn.enter [Nonempty ι] {r : ι → Rows R} (h : RowsIn M r) (L : Lin M) {e : ι → List R} {n} (hn : ∀ l, (r l).inputs.length ≤ n)
    (he : ∀ k < n, M fun l => (e l).getD k 0) : RowsIn M fun l => (r l).enter (e l) := by
  obtain ⟨⟨E, I, hI⟩, h1⟩ := h
  have : I.length ≤ n := by obtain ⟨l⟩ := ‹Nonempty ι›; exact (hI l).2 ▸ hn l
  simp only [Rows.enter, fun l => (hI l).2]
  refine (Each.const I.zipIdx).foldl (T := RowsIn M) ?_ ⟨⟨E, I, hI⟩, h1⟩
  rintro c _ ⟨c1, c2, c3, c4⟩ ⟨b, hb, rfl⟩
  have hk := he b.2 (by have := List.snd_lt_of_mem_zipIdx hb; omega)
  exact ⟨c1, c2.modify _ fun a ha => L.sub ha hk, c3, c4.set _ hk⟩
theorem RowsIn.weigh {r : ι → Rows R} (h : RowsIn M r) (L : Lin M) (w : List R) : PartsIn M fun l => (r l).weigh w := by
  obtain ⟨⟨E, I, hI⟩, h1, h2, h3⟩ := h
  obtain ⟨n, hn⟩ := h1.length
  refine ⟨fun _ => rfl, ?_, h3, L.neg (h1.dot L w)⟩
  simp only [Rows.weigh, Rows.start, hn, fun l => (hI l).1]
  exact Each.flatMap_const _ fun i _ => Each.map_const _ fun k _ => L.mul _ (h2.getD L.zero k)

theorem GridIn.enter {S : (ι → Fs) → Prop} {g : ι → Grid} (h : GridIn S g) (L : Lin S) {e : ι → List Fs} (he : Each S e) :
    GridIn S fun l => (g l).enter (e l) := by
  obtain ⟨⟨o, r, c, i, a, d, hg⟩, h1, h2, h3⟩ := h
  obtain ⟨n, hn⟩ := h3.length
  refine ⟨⟨o, r, c, i, a, d, hg⟩, ?_, h2, ?_⟩ <;> simp only [Grid.enter, fun l => (hg l).2.2.2.2.1, fun l => (hg l).2.2.2.2.2, hn]
  · cases a
    exacts [h1, h1.zipWith (he.drop _) fun _ _ => L.sub]
  · cases d
    exacts [h3, (he.drop _).take _]
theorem GridIn.weigh {S : (ι → Fs) → Prop} {M : (ι → P26) → Prop} {g : ι → Grid} (h : GridIn S g) (LS : Lin S) (L : Lin M)
    (up : ∀ a, S a → M fun l => inP (a l)) (w : List P26) {c : ι → Check.Parts P26} (hc : PartsIn M c) : PartsIn M fun l => (g l).weigh w (c l) := by
  obtain ⟨⟨o, r, k, i, a, d, hg⟩, h1, h2, h3⟩ := h
  simp only [PartsIn, Grid.weigh, fun l => (hg l).1, fun l => (hg l).2.1, fun l => (hg l).2.2.1, fun l => (hg l).2.2.2.1]
  exact ⟨hc.1, hc.2.1.append (Each.map_const _ fun _ _ => L.sum _ fun _ _ => L.mul _ (up _ (h2.getD LS.zero _))),
    hc.2.2.1.append (Each.map_const _ fun _ _ => L.sum _ fun _ _ => L.mul _ (up _ (h3.getD LS.zero _))),
    L.sub hc.2.2.2 (L.sum _ fun _ _ => L.mul _ (L.sum _ fun _ _ => L.mul _ (up _ (h1.getD LS.zero _))))⟩

theorem StarIn.weigh {M : (ι → Lam 17) → Prop} {s : ι → Star} (h : StarIn M s) (L : Lin M) (w : List (Lam 17)) {c : ι → Check.Parts (Lam 17)}
    (hc : PartsIn M c) : PartsIn M fun l => (s l).weigh w (c l) := by
  obtain ⟨⟨m, hm⟩, h1, h2, h3⟩ := h
  obtain ⟨n, hn⟩ := h1.length
  have left (r b) : M fun l => (s l).left w r b := by
    simp only [Star.left, Star.lane, hm, hn, sum_filter']
    refine h2.sum L ?_
    rintro a ⟨⟨u, v, ha⟩, e⟩
    simp only [fun l => (ha l).1, fun l => (ha l).2]
    exact L.ite _ (L.sum _ fun _ _ => L.mul _ (L.mul _ (e.getD L.zero _))) L.zero
  refine ⟨hc.1, hc.2.1.append (h3.zipIdx.flatMap ?_), hc.2.2.1.append ?_, L.sub hc.2.2.2 ?_⟩
  · rintro a ⟨e, r, hr⟩
    obtain ⟨k, hk⟩ := e.length
    simp only [hr, hk]
    exact Each.map_const _ fun b _ => L.add (left r b) (L.ite _ L.zero (L.mul _ (left r _)))
  · simpa only [List.flatMap_id'] using h3.flatMap (f := fun _ a => a) fun _ c => c
  · simp only [hn]
    exact L.sum _ fun _ _ => L.mul _ (h1.getD L.zero _)

section Parts
variable {c : ι → Check.Parts R} (h : PartsIn M c) (L : Lin M)
include h L
theorem PartsIn.ended [Nonempty ι] {x : ι → List R} (hx : M fun l => (x l).getD 0 0) : PartsIn M fun l => Book.ended (c l) (x l) := by
  obtain ⟨n, hn⟩ := h.2.1.length
  simp only [Book.ended, ← List.length_eq_zero_iff, hn]
  split_ifs
  exacts [h, ⟨h.1, h.2.1.append (.cons hx .nil), h.2.2.1.append (.cons L.zero .nil), h.2.2.2⟩]
theorem PartsIn.next (C : Checks R) (b : ℕ) {kept : ι → List R} (hk : ∀ i, M fun l => (kept l).getD i 0) (z : R) :
    PartsIn M fun l => (c l).next C b false (kept l) z := by
  obtain ⟨n, hn⟩ := h.2.1.length
  have X (k) : M fun l => ((c l).laid C b).X () k := by
    simp only [Check.Parts.laid, Check.Parts.near, Check.Parts.far, lay, h.1, hn]
    exact L.ite _ (by simpa using L.zero) (h.2.1.getD L.zero _)
  have Y (k) : M fun l => ((c l).laid C b).Y () k := by
    have e (l : ι) : (c l).near C b = 0 := by simp [Check.Parts.near, h.1 l, upto, Nat.div_eq_zero_iff]; omega
    simp only [Check.Parts.laid, e, Check.Parts.far, lay, hn, Nat.not_lt_zero, if_false]
    exact h.2.2.1.getD L.zero _
  simp only [PartsIn, Check.Parts.next, Triple.next, Check.Parts.size, Check.Parts.near, Check.Parts.far, h.1, hn, Bool.false_eq_true, if_false, if_true]
  exact ⟨fun _ => rfl, Each.map_const _ fun _ _ => L.sum _ fun _ _ => L.mul _ (X _), Each.map_const _ fun _ _ => L.sum _ fun _ _ => L.mul _ (Y _),
    L.add (L.mul _ h.2.2.2) (L.sub (L.sum _ fun _ _ => L.mul _ (hk _)) (L.mul _ (L.sum _ fun _ _ => hk _)))⟩
end Parts

/-- The claim after n levels with these blocks, kept values and coins. -/
def levels (C : Checks R) (bs : List ℕ) (kept : ℕ → List R) (z : ℕ → R) (n : ℕ) (p : Check.Parts R) : Check.Parts R :=
  (List.range n).foldl (fun p l => if l < bs.length then p.next C bs[l]! false (kept l) (z l) else p) p
/-- The term of Δ under the coin θ. -/
def gap (p : Check.Parts R) (x : R) (shadow : Bool) (θ : R) : R :=
  if p.xw = [] then -p.z else x * p.yw.getD 0 0 - p.z + θ * (p.xw.getD 0 0 - if shadow then x else 0)
theorem levels_succ (C : Checks R) (bs kept z n p) : levels C bs kept z (n + 1) p =
    if n < bs.length then (levels C bs kept z n p).next C bs[n]! false (kept n) (z n) else levels C bs kept z n p := by
  rw [levels, List.range_succ, List.foldl_concat]; rfl
theorem PartsIn.levels {c : ι → Check.Parts R} (h : PartsIn M c) (L : Lin M) (C : Checks R) (bs : List ℕ) {kept : ι → ℕ → List R}
    (hk : ∀ n < bs.length, ∀ i, M fun l => (kept l n).getD i 0) (z n) : PartsIn M fun l => levels C bs (kept l) z n (c l) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [levels_succ]
    split_ifs with e
    exacts [ih.next L C _ (hk n e) _, ih]
theorem PartsIn.gap {c : ι → Check.Parts R} (h : PartsIn M c) (L : Lin M) (x θ : R) {shadow : ι → Bool} (hs : M fun l => if shadow l then x else 0) :
    M fun l => gap (c l) x (shadow l) θ := by
  obtain ⟨n, hn⟩ := h.2.1.length
  simp only [Account.gap, ← List.length_eq_zero_iff, hn]
  exact L.ite _ (L.neg h.2.2.2) (L.add (L.sub (L.mul _ (h.2.2.1.getD L.zero _)) h.2.2.2) (L.mul _ (L.sub (h.2.1.getD L.zero _) hs)))

end Refine.SeedEngineFirm.Honest.Account
