import Block.Active.Proof.Wire.Core
/-! # Rows that are read, and the matrices that they give -/
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {a : ℕ} {l : List (Party G)} {u : Matrices} {T : Rows G}

theorem value_some {X Y : Type} {μ : PMF Y} {T : X → Option Y} {x y} (h : T x = some y) : value μ T x = .pure (y, T) := by
  rw [value, h, Option.elim, PMF.pure_map, ← h, update_eq_self]
theorem value_none {X Y : Type} {μ : PMF Y} {T : X → Option Y} {x} (h : T x = none) :
    value μ T x = μ.map fun y => (y, update T x (some y)) := by rw [value, h]; rfl
theorem mem_value {X Y : Type} {μ : PMF Y} {T : X → Option Y} {x r} (h : r ∈ (value μ T x).support) :
    (r.2 x = some r.1 ∧ ∀ p, p ≠ x → r.2 p = T p) ∧ ∀ y, T x = some y → r.1 = y := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  refine ⟨⟨by simp, fun p c => by simp [c]⟩, fun z hz => ?_⟩
  rw [hz] at hy; exact (PMF.mem_support_pure_iff ..).1 hy
/-- The matrices after the rows `f` are written. -/
def written (f : Party G → Matrix) : List (Party G) → Matrices → Matrices
  | [], u => u
  | j :: l, u => written f l fun k => if G.point j = k + 1 then f j else u k
theorem plant_set {f : Party G → Matrix} (h : ∀ j ∈ l, T (row a j) = some (f j)) : plant a l u T = .pure (written f l u, T) := by
  induction l generalizing u with
  | nil => rfl
  | cons j l ih => rw [plant, value_some (h j List.mem_cons_self), PMF.pure_bind, ih fun i hi => h i (List.mem_cons_of_mem _ hi)]; rfl
theorem written_other {f : Party G → Matrix} {k : Fin 128} (h : ∀ j ∈ l, G.point j ≠ k + 1) : written f l u k = u k := by
  induction l generalizing u with
  | nil => rfl
  | cons j l ih => rw [written, ih fun i hi => h i (List.mem_cons_of_mem _ hi), if_neg (h j List.mem_cons_self)]
theorem written_at {f : Party G → Matrix} {k : Fin 128} {j} (hj : j ∈ l) (hk : G.point j = k + 1)
    (inj : ∀ i ∈ l, G.point i = G.point j → i = j) : written f l u k = f j := by
  induction l generalizing u with
  | nil => cases hj
  | cons i l ih =>
    rw [written]
    by_cases m : j ∈ l
    · exact ih m fun i hi => inj i (List.mem_cons_of_mem _ hi)
    · obtain rfl : j = i := (List.mem_cons.1 hj).resolve_right m
      rw [written_other fun i hi e => m (inj i (List.mem_cons_of_mem _ hi) (e.trans hk.symm) ▸ hi), if_pos hk]
theorem point_inj (hG : G.Ok) {ρ} {i j : Party G} (hi : i ∈ G.on ρ) (hj : j ∈ G.on ρ) (e : G.point i = G.point j) : i = j :=
  (hG.2 ρ).1.injOn hi hj e
/-- On one committee, the matrix at the point of `j` is its row. -/
theorem nth_written (hG : G.Ok) {ρ} (f : Party G → Matrix) {j} (hj : j ∈ G.on ρ) :
    nth (written f ((G.on ρ).sort (· ≤ ·)) u) (G.point j - 1) = f j := by
  have := hG.1 j
  rw [nth, dif_pos (by omega)]
  exact written_at ((mem_sort _).2 hj) (by dsimp only; omega) fun i hi => point_inj hG ((mem_sort _).1 hi) hj
/-- After a read, the rows of the list are set, other rows are kept, and the result is written from the rows. -/
theorem mem_plant {r} (h : r ∈ (plant a l u T).support) : (∀ p y, T p = some y → r.2 p = some y) ∧
    (∀ p, (∀ j ∈ l, p ≠ row a j) → r.2 p = T p) ∧ ∃ f : Party G → Matrix, (∀ j ∈ l, r.2 (row a j) = some (f j)) ∧ r.1 = written f l u := by
  induction l generalizing u T with
  | nil => cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨fun _ _ => id, fun _ _ => rfl, 0, nofun, rfl⟩
  | cons j l ih =>
    obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨e, same⟩ := mem_value hy
    obtain ⟨h1, h2, f, h3, h4⟩ := ih h
    have hj : r.2 (row a j) = some y.1 := h1 _ _ e.1
    refine ⟨fun p z hz => h1 p z ?_, fun p hp => ?_, fun i => (r.2 (row a i)).getD 0, fun i hi => ?_, ?_⟩
    · by_cases c : p = row a j
      · subst c; rw [e.1, same z hz]
      · rw [e.2 p c, hz]
    · rw [h2 p fun i m => hp i (List.mem_cons_of_mem _ m), e.2 p (hp j List.mem_cons_self)]
    · rcases List.mem_cons.1 hi with rfl | hi
      · simp only [hj, Option.getD_some]
      · simp only [h3 i hi, Option.getD_some]
    · have agree (l' : List (Party G)) (hl : ∀ i ∈ l', i ∈ l) (v) : written f l' v = written (fun i => (r.2 (row a i)).getD 0) l' v := by
        induction l' generalizing v with
        | nil => rfl
        | cons i l' ih' =>
          rw [written, written, ih' fun i hi => hl i (List.mem_cons_of_mem _ hi), h3 i (hl i List.mem_cons_self)]; rfl
      rw [h4, agree l fun _ => id, written, hj]; rfl
theorem plant_rows (hG : G.Ok) {ρ r} (h : r ∈ (plant a ((G.on ρ).sort (· ≤ ·)) u T).support) {j} (hj : j ∈ G.on ρ) :
    r.2 (row a j) = some (nth r.1 (G.point j - 1)) := by
  obtain ⟨-, -, f, h3, h4⟩ := mem_plant h
  rw [h4, nth_written hG f hj, h3 j ((mem_sort _).2 hj)]
end MoulinBlock.EngineWire
