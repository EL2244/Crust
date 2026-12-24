import Refine.GlazeLasting.Proof.Use.Layout
/-! # The run of a coin commutes with linear maps, and reads the opened values of past rounds alone -/
noncomputable section
namespace Refine.GlazeLasting.Layout
open Glaze (F)
variable (L : Layout) {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N] (φ : M →ₗ[F] N) (far : ℕ) (a : ℕ → M) (q t : ℕ → F)

theorem value_map (c : ℕ → M) (s : Terms) : value (φ ∘ c) s = φ (value c s) := by
  unfold value
  rw [map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => by simp)
theorem update_map (c : ℕ → M) (i v) : Function.update (φ ∘ c) i (φ v) = φ ∘ Function.update c i v := (Function.comp_update φ c i v).symm
theorem start_map : L.start (φ ∘ a) q = φ ∘ L.start a q := by
  have key : ∀ (l : List (ℕ × M)) (c : ℕ → M), (l.map fun x => (x.1, φ x.2)).foldl (fun c x => Function.update c x.1 x.2) (φ ∘ c) =
      φ ∘ l.foldl (fun c x => Function.update c x.1 x.2) c := by
    intro l
    induction l with
    | nil => intro c; rfl
    | cons x l ih => intro c; simp only [List.map_cons, List.foldl_cons, update_map, ih]
  unfold start
  dsimp only
  rw [← key, show (φ ∘ (0 : ℕ → M)) = 0 from funext fun _ => map_zero φ]
  simp [Function.comp_def]
theorem take_map (r) (c : ℕ → M) : L.take far (φ ∘ a) t r (φ ∘ c) = φ ∘ L.take far a t r c := by
  unfold take
  generalize ((Coin.rounds L.chain L.index L.tree far).getD r []).zipIdx = l
  induction l generalizing c with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [← ih, ← update_map, value_map]
    simp
theorem cells_map (r) : L.cells far (φ ∘ a) q t r = φ ∘ L.cells far a q t r := by
  induction r with
  | zero => exact start_map ..
  | succ r ih => rw [cells, cells, ih, take_map]
theorem opens_map (r) : L.opens far (φ ∘ a) q t r = (L.opens far a q t r).map φ := by
  unfold opens
  simp only [List.map_map, cells_map]
  exact List.map_congr_left fun x _ => by simp [value_map]
theorem take_congr {t'} {r} (hr : r < L.rounds) (h : ∀ j < L.asked[r]!, t (L.served r + j) = t' (L.served r + j)) (c : ℕ → M) :
    L.take far a t r c = L.take far a t' r c := by
  unfold take
  refine List.foldl_ext _ _ _ fun c x hx => ?_
  have := List.snd_lt_of_mem_zipIdx hx
  rw [L.length_round far hr] at this
  simp only [h x.2 (by omega)]
theorem cells_congr {t'} {r} (hr : r ≤ L.rounds) (h : ∀ j < L.served r, t j = t' j) : L.cells far a q t r = L.cells far a q t' r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [served_succ hr] at h
    rw [cells, cells, ih (by omega) fun j hj => h j (by omega), L.take_congr far a t hr fun j hj => h _ (by omega)]
theorem opens_length (r) : (L.opens far a q t r).length = L.each r := by
  unfold opens each
  split
  · rename_i hr; simp only [List.length_map, List.length_zipIdx]; exact L.length_round far hr
  · rfl
theorem opens_served {r} (hr : r ≤ L.rounds) : ((List.range r).flatMap (L.opens far a q t)).length = L.served r := by
  induction r with
  | zero => simp [served]
  | succ r ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega), served_succ hr]; simp [opens_length, each, show r < L.rounds from hr]
theorem formulas_length : (L.formulas far q t).length = L.masks + 1 := by
  rw [formulas, List.range_succ, List.flatMap_append, List.length_append, opens_served _ _ _ _ _ le_rfl, served_of_le le_rfl]
  simp [opens_length, each]

end Refine.GlazeLasting.Layout
