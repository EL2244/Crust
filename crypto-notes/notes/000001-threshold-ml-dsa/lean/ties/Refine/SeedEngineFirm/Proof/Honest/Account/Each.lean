import Refine.SeedEngineFirm.Statement.HonestAccount
/-! # Families of values and of lists -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
variable {ι α β R : Type}

/-- The families M are closed under sums and under factors that all members share. -/
structure Lin [CommRing R] (M : (ι → R) → Prop) : Prop where
  zero : M fun _ => 0
  add : ∀ {a b}, M a → M b → M fun l => a l + b l
  mul : ∀ c {a}, M a → M fun l => c * a l
/-- The lists y l have one length, and the entries at each place form a family in P. -/
def Each (P : (ι → α) → Prop) (y : ι → List α) : Prop := ∃ L : List (ι → α), (∀ a ∈ L, P a) ∧ y = fun l => L.map (· l)

namespace Lin
variable [CommRing R] {M : (ι → R) → Prop} (h : Lin M) {a b : ι → R}
include h
theorem neg (ha : M a) : M fun l => -a l := by simpa using h.mul (-1) ha
theorem sub (ha : M a) (hb : M b) : M fun l => a l - b l := by simpa [sub_eq_add_neg] using h.add ha (h.neg hb)
theorem right (ha : M a) (c : R) : M fun l => a l * c := by simpa [mul_comm] using h.mul c ha
theorem sum (s : Finset β) {f : ι → β → R} (hf : ∀ i ∈ s, M (f · i)) : M fun l => ∑ i ∈ s, f l i := by
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert i s hi ih => simpa [Finset.sum_insert hi] using h.add (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))
theorem ite (p : Prop) [Decidable p] (ha : M a) (hb : M b) : M fun l => if p then a l else b l := by split_ifs <;> assumption
end Lin

namespace Each
variable {P Q : (ι → α) → Prop} {S : (ι → β) → Prop} {x y : ι → List α}
theorem nil : Each P fun _ => [] := ⟨[], nofun, rfl⟩
theorem cons {a} (ha : P a) (h : Each P y) : Each P fun l => a l :: y l := by
  obtain ⟨L, hL, rfl⟩ := h
  exact ⟨a :: L, List.forall_mem_cons.2 ⟨ha, hL⟩, rfl⟩
theorem mono (h : Each P y) (e : ∀ a, P a → Q a) : Each Q y := h.imp fun _ c => ⟨fun a ha => e a (c.1 a ha), c.2⟩
theorem length (h : Each P y) : ∃ n, ∀ l, (y l).length = n := by
  obtain ⟨L, -, rfl⟩ := h
  exact ⟨L.length, fun _ => List.length_map _⟩
theorem getD (h : Each P y) {d : α} (hd : P fun _ => d) (i : ℕ) : P fun l => (y l).getD i d := by
  obtain ⟨L, hL, rfl⟩ := h
  by_cases hi : i < L.length
  · simpa [List.getD_eq_getElem?_getD, hi] using hL _ (List.getElem_mem hi)
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)] using hd
theorem of_getD (n : ℕ) (d : α) (hl : ∀ l, (y l).length = n) (h : ∀ i < n, P fun l => (y l).getD i d) : Each P y :=
  ⟨(List.range n).map fun i l => (y l).getD i d, by simpa using h, funext fun l => List.ext_getElem (by simp [hl]) fun i h1 _ => by simp [h1]⟩
theorem append (h : Each P x) (h' : Each P y) : Each P fun l => x l ++ y l := by
  obtain ⟨L, hL, rfl⟩ := h
  obtain ⟨L', hL', rfl⟩ := h'
  exact ⟨L ++ L', List.forall_mem_append.2 ⟨hL, hL'⟩, by simp⟩
theorem map (h : Each P y) {f : ι → α → β} (hf : ∀ a, P a → S fun l => f l (a l)) : Each S fun l => (y l).map (f l) := by
  obtain ⟨L, hL, rfl⟩ := h
  exact ⟨L.map fun a l => f l (a l), List.forall_mem_map.2 fun a ha => hf a (hL a ha), by simp [Function.comp_def]⟩
theorem flatMap (h : Each P y) {f : ι → α → List β} (hf : ∀ a, P a → Each S fun l => f l (a l)) : Each S fun l => (y l).flatMap (f l) := by
  obtain ⟨L, hL, rfl⟩ := h
  induction L with
  | nil => exact nil
  | cons a L ih => exact (hf a (hL a (by simp))).append (ih fun b hb => hL b (by simp [hb]))
theorem foldl {T : (ι → β) → Prop} (h : Each P y) {f : ι → β → α → β} (hf : ∀ c a, T c → P a → T fun l => f l (c l) (a l)) {c : ι → β} (hc : T c) :
    T fun l => (y l).foldl (f l) (c l) := by
  obtain ⟨L, hL, rfl⟩ := h
  induction L generalizing c with
  | nil => exact hc
  | cons a L ih => exact ih (hf c a hc (hL a (by simp))) fun b hb => hL b (by simp [hb])
/-- One list for all members. -/
theorem const (L : List α) : Each (fun a => ∃ b ∈ L, a = fun _ => b) fun _ : ι => L :=
  ⟨L.map fun b _ => b, List.forall_mem_map.2 fun b hb => ⟨b, hb, rfl⟩, by simp [Function.comp_def]⟩
theorem map_const (L : List α) {f : ι → α → β} (hf : ∀ a ∈ L, S (f · a)) : Each S fun l => L.map (f l) :=
  (const L).map (by rintro _ ⟨b, hb, rfl⟩; exact hf b hb)
theorem flatMap_const (L : List α) {f : ι → α → List β} (hf : ∀ a ∈ L, Each S (f · a)) : Each S fun l => L.flatMap (f l) :=
  (const L).flatMap (by rintro _ ⟨b, hb, rfl⟩; exact hf b hb)
theorem take (h : Each P y) (n : ℕ) : Each P fun l => (y l).take n := by
  obtain ⟨L, hL, rfl⟩ := h
  exact ⟨L.take n, fun a ha => hL a (List.mem_of_mem_take ha), by simp [List.map_take]⟩
theorem drop (h : Each P y) (n : ℕ) : Each P fun l => (y l).drop n := by
  obtain ⟨L, hL, rfl⟩ := h
  exact ⟨L.drop n, fun a ha => hL a (List.mem_of_mem_drop ha), by simp [List.map_drop]⟩
theorem set (h : Each P y) (n : ℕ) {a} (ha : P a) : Each P fun l => (y l).set n (a l) := by
  obtain ⟨L, hL, rfl⟩ := h
  exact ⟨L.set n a, fun b hb => (List.mem_or_eq_of_mem_set hb).elim (hL b) (· ▸ ha), by simp [List.map_set]⟩
theorem modify (h : Each P y) (n : ℕ) {f : ι → α → α} (hf : ∀ a, P a → P fun l => f l (a l)) : Each P fun l => (y l).modify n (f l) := by
  obtain ⟨L, hL, rfl⟩ := h
  induction L generalizing n with
  | nil => simpa using nil
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.forall_mem_cons.1 hL
    rcases n with _ | n
    exacts [cons (hf a ha) ⟨L, hL, rfl⟩, cons ha (ih n hL)]
theorem zipWith {γ : Type} {T : (ι → γ) → Prop} {z : ι → List β} (h : Each P y) (h' : Each S z) {f : α → β → γ}
    (hf : ∀ a b, P a → S b → T fun l => f (a l) (b l)) : Each T fun l => List.zipWith f (y l) (z l) := by
  obtain ⟨L, hL, rfl⟩ := h
  obtain ⟨L', hL', rfl⟩ := h'
  induction L generalizing L' with
  | nil => exact nil
  | cons a L ih =>
    rcases L' with _ | ⟨b, L'⟩
    · exact nil
    · exact cons (hf a b (hL a (by simp)) (hL' b (by simp))) (ih (fun c hc => hL c (by simp [hc])) L' fun c hc => hL' c (by simp [hc]))
theorem zip_const (h : Each P y) (W : List β) : Each (fun a => P (fun l => (a l).1) ∧ ∃ w, ∀ l, (a l).2 = w) fun l => (y l).zip W :=
  h.zipWith (const W) (by rintro a _ ha ⟨w, -, rfl⟩; exact ⟨ha, w, fun _ => rfl⟩)
theorem zipIdx (h : Each P y) : Each (fun a => P (fun l => (a l).1) ∧ ∃ n, ∀ l, (a l).2 = n) fun l => (y l).zipIdx := by
  obtain ⟨n, hn⟩ := h.length
  simpa only [List.zipIdx_eq_zip_range', hn] using h.zip_const (List.range' 0 n)
theorem of_append (h : Each P fun l => x l ++ y l) {n : ℕ} (hn : ∀ l, (x l).length = n) : Each P x ∧ Each P y :=
  ⟨by simpa only [List.take_left' (hn _)] using h.take n, by simpa only [List.drop_left' (hn _)] using h.drop n⟩
theorem of_flatMap {f : α → List β} (h : Each P y) (hf : ∀ a, P a → ∃ n, ∀ l, (f (a l)).length = n) (h' : Each S fun l => (y l).flatMap f) :
    Each (fun a => P a ∧ Each S fun l => f (a l)) y := by
  obtain ⟨L, hL, rfl⟩ := h
  induction L with
  | nil => exact nil
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.forall_mem_cons.1 hL
    obtain ⟨n, hn⟩ := hf a ha
    have := of_append (x := fun l => f (a l)) h' hn
    exact cons ⟨ha, this.1⟩ (ih hL this.2)
/-- Lists that stand entry by entry in a relation to one list. -/
theorem of_rel {T : β → α → Prop} {y₀ : List β} (h : ∀ l, List.Forall₂ T y₀ (y l)) : Each (fun a => ∃ b ∈ y₀, ∀ l, T b (a l)) y := by
  induction y₀ generalizing y with
  | nil => exact (funext fun l => List.forall₂_nil_left_iff.1 (h l) : y = _) ▸ nil
  | cons b y₀ ih =>
    choose a t h1 h2 e using fun l => List.forall₂_cons_left_iff.1 (h l)
    exact (funext e : y = _) ▸ cons ⟨b, by simp, h1⟩ ((ih h2).mono fun _ ⟨c, hc, e⟩ => ⟨c, by simp [hc], e⟩)
variable [CommRing R] {M : (ι → R) → Prop}
theorem sum (h : Each P y) (L : Lin M) {f : ι → α → R} (hf : ∀ a, P a → M fun l => f l (a l)) : M fun l => ((y l).map (f l)).sum := by
  obtain ⟨K, hK, rfl⟩ := h
  induction K with
  | nil => exact L.zero
  | cons a K ih => simpa using L.add (hf a (hK a (by simp))) (ih fun b hb => hK b (by simp [hb]))
theorem dot {y : ι → List R} (h : Each M y) (L : Lin M) (w : List R) : M fun l => dot w (y l) := by
  simpa [SeedEngine.dot] using ((const w).zipWith h (T := M) (f := (· * ·)) (by rintro _ b ⟨c, -, rfl⟩ hb; exact L.mul c hb)).sum L (f := fun _ a => a) fun _ c => c
end Each

/-- Three places: two parts and their sum. -/
inductive Tri | one | two | sum
def Tri.of (a b c : α) : Tri → α | .one => a | .two => b | .sum => c
/-- The third value is the sum of the others. -/
def Adds [CommRing R] (a : Tri → R) : Prop := a .sum = a .one + a .two
theorem linAdds [CommRing R] : Lin (Adds (R := R)) :=
  ⟨by simp [Adds], fun ha hb => by simp only [Adds] at *; rw [ha, hb]; ring, fun c _ ha => by simp only [Adds] at *; rw [ha]; ring⟩
theorem Each.three {P : (Tri → α) → Prop} {T : α → α → Prop} {f : α → α → α} {y : Tri → List α} (h : List.Forall₂ T (y .one) (y .two))
    (e : y .sum = List.zipWith f (y .one) (y .two)) (hP : ∀ a : Tri → α, T (a .one) (a .two) → a .sum = f (a .one) (a .two) → P a) : Each P y := by
  suffices ∀ {a b}, List.Forall₂ T a b → Each P (Tri.of a b (List.zipWith f a b)) from
    (funext fun l => by cases l <;> simp [Tri.of, e] : Tri.of (y .one) (y .two) (List.zipWith f (y .one) (y .two)) = y) ▸ this h
  intro a b h
  induction h with
  | nil => exact (funext fun l => by cases l <;> rfl : (fun _ => []) = Tri.of _ _ _) ▸ nil
  | @cons a b u v h _ ih =>
    exact (funext fun l => by cases l <;> rfl : (fun l => Tri.of a b (f a b) l :: Tri.of u v (List.zipWith f u v) l) = Tri.of _ _ _) ▸ cons (hP _ h rfl) ih
theorem Each.adds [CommRing R] {y : Tri → List R} (h : (y .one).length = (y .two).length) (e : y .sum = List.zipWith (· + ·) (y .one) (y .two)) :
    Each Adds y := Each.three (T := fun _ _ => True) (List.forall₂_of_length_eq_of_get h fun _ _ _ => trivial) e fun _ _ c => c

end Refine.SeedEngineFirm.Honest.Account
