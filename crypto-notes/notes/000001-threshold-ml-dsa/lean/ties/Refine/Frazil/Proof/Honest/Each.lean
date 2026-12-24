import Refine.Frazil.Statement.KeyShared
import Refine.Frazil.Proof.Honest.Moves
/-! # Lists of points, and keys that agree -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open seed_engine.keys (Keys)
open Common (Bytes)

/-- The relation reads the members of S alone. -/
def Local {α : Type} (ρ : (ℕ → α) → α → Prop) (S : ℕ) : Prop := ∀ y y' v, (∀ j ∈ members S, y j = y' j) → ρ y v → ρ y' v
theorem Shares.local {R : Type} [CommRing R] (π : ℕ → R) (z : R) (d S : ℕ) : Local (Shares π z d S) S := fun _ _ _ e h => h.congr e rfl

namespace Each
variable {α β : Type} {ρ : (ℕ → α) → α → Prop} {τ : (ℕ → β) → β → Prop} {S : ℕ} {y y' : ℕ → List α} {v v' : List α}
theorem congr (h : Each ρ S y v) (e : ∀ j ∈ members S, y j = y' j) : Each ρ S y' v :=
  let ⟨c, a, b⟩ := h; ⟨c, a, fun j hj => (e j hj).symm.trans (b j hj)⟩
theorem «local» : Local (Each ρ S) S := fun _ _ _ e h => h.congr e
theorem nil : Each ρ S (fun _ => []) [] := ⟨[], .nil, fun _ _ => rfl⟩
theorem cons {x : ℕ → α} {a : α} (hx : ρ x a) (h : Each ρ S y v) : Each ρ S (fun j => x j :: y j) (a :: v) :=
  let ⟨c, p, e⟩ := h; ⟨x :: c, .cons hx p, fun j hj => by dsimp only; rw [e j hj]; rfl⟩
theorem single {x : ℕ → α} {a : α} (hx : ρ x a) : Each ρ S (fun j => [x j]) [a] := cons hx nil
theorem append (h : Each ρ S y v) (h' : Each ρ S y' v') : Each ρ S (fun j => y j ++ y' j) (v ++ v') :=
  let ⟨c, p, e⟩ := h; let ⟨c', p', e'⟩ := h'
  ⟨c ++ c', List.rel_append p p', fun j hj => by dsimp only; rw [e j hj, e' j hj, List.map_append]⟩
theorem take (h : Each ρ S y v) (n : ℕ) : Each ρ S (fun j => (y j).take n) (v.take n) :=
  let ⟨c, p, e⟩ := h; ⟨c.take n, List.forall₂_take n p, fun j hj => by dsimp only; rw [e j hj, List.map_take]⟩
theorem drop (h : Each ρ S y v) (n : ℕ) : Each ρ S (fun j => (y j).drop n) (v.drop n) :=
  let ⟨c, p, e⟩ := h; ⟨c.drop n, List.forall₂_drop n p, fun j hj => by dsimp only; rw [e j hj, List.map_drop]⟩
theorem tail (h : Each ρ S y v) : Each ρ S (fun j => (y j).tail) v.tail := by simpa using h.drop 1
theorem length (h : Each ρ S y v) {j : ℕ} (hj : j ∈ members S) : (y j).length = v.length := by
  obtain ⟨c, p, e⟩ := h
  rw [e j hj, List.length_map, p.length_eq]
/-- A list that is made place by place from a public list. -/
theorem ofList {ι : Type} (l : List ι) {f : ι → ℕ → α} {g : ι → α} (h : ∀ i ∈ l, ρ (f i) (g i)) : Each ρ S (fun j => l.map (f · j)) (l.map g) := by
  induction l with
  | nil => exact nil
  | cons i l ih => exact cons (h i (by simp)) (ih fun k hk => h k (by simp [hk]))
theorem flatMap {ι : Type} (l : List ι) {f : ι → ℕ → List α} {g : ι → List α} (h : ∀ i ∈ l, Each ρ S (f i) (g i)) :
    Each ρ S (fun j => l.flatMap (f · j)) (l.flatMap g) := by
  induction l with
  | nil => exact nil
  | cons i l ih => simpa only [List.flatMap_cons] using append (h i (by simp)) (ih fun k hk => h k (by simp [hk]))
theorem get [Inhabited α] (h : Each ρ S y v) (loc : Local ρ S) (zero : ρ (fun _ => default) default) (i : ℕ) : ρ (fun j => (y j)[i]!) v[i]! := by
  obtain ⟨c, p, e⟩ := h
  by_cases hi : i < c.length
  · have hv : i < v.length := p.length_eq ▸ hi
    rw [getElem!_pos v i hv]
    exact loc _ _ _ (fun j hj => by rw [e j hj, getElem!_pos _ i (by simpa using hi), List.getElem_map]; rfl) (List.forall₂_iff_get.1 p |>.2 i hi hv)
  · rw [getElem!_neg v i (p.length_eq ▸ hi)]
    exact loc _ _ _ (fun j hj => by rw [e j hj, getElem!_neg _ i (by simpa using hi)]) zero
theorem mapIdx (h : Each ρ S y v) {f : ℕ → ℕ → α → β} {g : ℕ → α → β} (hf : ∀ i x a, ρ x a → τ (fun j => f j i (x j)) (g i a)) :
    Each τ S (fun j => (y j).mapIdx (f j)) (v.mapIdx g) := by
  obtain ⟨c, p, e⟩ := h
  refine ⟨c.mapIdx fun i x j => f j i (x j), List.forall₂_iff_get.2 ⟨by simp [p.length_eq], fun i h1 h2 => ?_⟩, fun j hj => ?_⟩
  · simp only [List.get_eq_getElem, List.getElem_mapIdx]
    exact hf _ _ _ ((List.forall₂_iff_get.1 p).2 i (by simpa using h1) (by simpa using h2))
  · dsimp only; rw [e j hj]; exact List.ext_getElem (by simp) fun i _ _ => by simp
theorem map (h : Each ρ S y v) {f : ℕ → α → β} {g : α → β} (hf : ∀ x a, ρ x a → τ (fun j => f j (x j)) (g a)) :
    Each τ S (fun j => (y j).map (f j)) (v.map g) := by
  have := h.mapIdx (τ := τ) (f := fun j _ => f j) (g := fun _ => g) fun _ => hf
  simpa only [List.mapIdx_eq_zipIdx_map, ← List.map_map, Function.comp_def, show ∀ (l : List α) (f : α → β), l.zipIdx.map (fun x => f x.1) = l.map f from
    fun l f => by rw [show (fun x : α × ℕ => f x.1) = f ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]] using this
theorem zipWith {γ : Type} (h : Each ρ S y v) (u : List γ) {f : α → γ → β} (hf : ∀ x a b, ρ x a → τ (fun j => f (x j) b) (f a b)) :
    Each τ S (fun j => List.zipWith f (y j) u) (List.zipWith f v u) := by
  obtain ⟨c, p, e⟩ := h
  refine Each.congr (y := fun j => List.zipWith f (c.map (· j)) u) ?_ fun j hj => by rw [e j hj]
  clear e
  induction p generalizing u with
  | nil => exact nil
  | cons a _ ih => cases u with
    | nil => exact nil
    | cons b u => exact cons (hf _ _ _ a) (ih u)
theorem bind {y : ℕ → List α} (h : Each ρ S y v) {f : α → List β} (hf : ∀ x a, ρ x a → Each τ S (fun j => f (x j)) (f a)) :
    Each τ S (fun j => (y j).flatMap f) (v.flatMap f) := by
  obtain ⟨c, p, e⟩ := h
  refine Each.congr (y := fun j => (c.map (· j)).flatMap f) ?_ fun j hj => by rw [e j hj]
  clear e
  induction p with
  | nil => exact nil
  | cons a _ ih => simpa only [List.map_cons, List.flatMap_cons] using append (hf _ _ a) ih
theorem sum {R : Type} [CommRing R] {π : ℕ → R} {z : R} {d : ℕ} {y : ℕ → List R} {v : List R} (h : Each (Shares π z d S) S y v) :
    Shares π z d S (fun j => (y j).sum) v.sum := by
  obtain ⟨c, p, e⟩ := h
  refine Shares.congr (y := fun j => (c.map (· j)).sum) ?_ (fun j hj => by rw [e j hj]) rfl
  clear e
  induction p with
  | nil => simpa using Shares.const π z d S 0
  | cons a _ ih => simpa only [List.map_cons, List.sum_cons] using a.add ih
end Each

theorem deals_holds : Deals := by
  intro t setup seed k h a
  have big := @usize_big
  have hn := h.2.2.1
  have h0 : 0 < t.n.val := by have := h.2.1; omega
  have p : 2 ^ t.n.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hn
  have l : (sets t.n.val t.f.val 0).length ≤ 2 ^ t.n.val := (List.length_filter_le ..).trans (by simp)
  obtain ⟨s, -, hs⟩ := spec_imp_exists (words_spec .U32 (sets t.n.val t.f.val 0) (by omega) fun x hx => by
    have := (mem_sets.1 hx).1
    show _ < 2 ^ 32
    omega)
  -- a seed of 32 bytes for each set
  have seeds : ∀ U, ∃ x : Array U8 32#usize, ∀ j < t.n.val, U ∈ nats (k j).sets.val → bytes x.val = seed U := fun U => by
    by_cases c : ∃ j < t.n.val, U ∈ nats (k j).sets.val
    · obtain ⟨j, hj, m⟩ := c
      have : seed U ∈ keyList (k j).seeds := by rw [a.seeds j hj]; exact List.mem_map_of_mem m
      obtain ⟨x, -, e⟩ := List.mem_map.1 this
      exact ⟨x, fun _ _ _ => e⟩
    · exact ⟨default, fun j hj m => absurd ⟨j, hj, m⟩ c⟩
  choose x hx using seeds
  refine ⟨⟨t, 0#usize, (k 0).«name», .new _, s, .from ((nats s.val).map x) (by simpa [nats] using s.property), .new _, .new _,
    (k 0).tag, .Run, (k 0).salt, none⟩,
    ⟨hs, fun j hj => ?_, fun j hj l hl => ?_⟩, rfl⟩
  · obtain ⟨fit, e1, e2, e3⟩ := a.fit j hj
    refine ⟨fit, e1, Aeneas.Std.Array.ext _ _ (bytes_injective (e3.trans (a.fit 0 h0).2.2.2.symm)), e2, fun y hy => ?_⟩
    rw [a.seeds j hj, List.zip_map_right] at hy
    obtain ⟨⟨U, V⟩, m, rfl⟩ := List.mem_map.1 hy
    have e : U = V := by
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem m
      rw [List.getElem_zip, Prod.mk.injEq] at e
      exact e.1.symm.trans e.2
    subst e
    have hU := (List.of_mem_zip m).1
    have m' : U ∈ nats s.val := by
      have := hU
      rw [fit.sets, e1, mem_sets] at this
      rw [hs, mem_sets]; exact ⟨this.1, this.2.1, Nat.and_zero _⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m'
    refine List.mem_iff_getElem.2 ⟨i, by simpa [keyList, nats] using hi, ?_⟩
    simp only [List.getElem_zip, keyList, Prod.map, id]
    simp [hx _ j hj hU]
  · by_cases c : l = j
    · rw [c]
    · exact a.pairs j hj l hl c

end Refine.Frazil.Honest
