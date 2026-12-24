import Refine.GlazeLasting.Statement.Sponges
import Refine.GlazeProof.Proof.Runs
/-! # Draws as the kept values among the first candidates -/
noncomputable section
namespace Refine.GlazeLasting.Many
open Rust Classical
open Common (Bytes)
open Mldsa (read)
open Glaze (Flow firstKept draws draws_length)

def cand (f : Flow) (t : ℕ) : Option ZQ := candidate (read f (17 * t) 17)
/-- The kept values among the first n candidates. -/
def kept (f : Flow) (n : ℕ) : List ZQ := (List.range n).filterMap (cand f)
theorem kept_succ (f : Flow) (n : ℕ) : kept f (n + 1) = kept f n ++ (cand f n).toList := by
  rw [kept, List.range_succ, List.filterMap_append, kept]; cases h : cand f n <;> simp [h]
theorem kept_prefix (f : Flow) {a b : ℕ} (h : a ≤ b) : kept f a <+: kept f b := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [kept_succ]; exact ih.trans (List.prefix_append _ _)
theorem kept_none (f : Flow) (j t : ℕ) (h : ∀ u < t, cand f (j + u) = none) : kept f (j + t) = kept f j := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, kept_succ, h t (by omega), ih fun u hu => h u (by omega)]; simp
theorem at_cand (f : Flow) (j t : ℕ) : candidate (read f (17 * j + 17 * t) 17) = cand f (j + t) := by rw [cand, Nat.mul_add]
theorem draw_some {f : Flow} {j x p} (h : drawQ f (17 * j) = some (x, p)) : ∃ i, p = 17 * i ∧ kept f i = kept f j ++ [x] := by
  unfold drawQ firstKept at h
  split at h
  · rename_i e
    have h := Option.some.inj h
    refine ⟨j + Nat.find e + 1, by rw [← (Prod.mk.inj h).2]; ring, ?_⟩
    have s : cand f (j + Nat.find e) = some x := by rw [← at_cand, ← (Prod.mk.inj h).1]; exact (Option.some_get _).symm
    rw [kept_succ, s, kept_none f j _ fun u hu => by have := Nat.find_min e hu; rw [at_cand] at this; simpa using this]; rfl
  · cases h
theorem draws_kept {f : Flow} {c p} (h : draws (drawQ f) c 0 = some p) : ∃ j, p.2 = 17 * j ∧ kept f j = p.1 := by
  induction c generalizing p with
  | zero => cases h; exact ⟨0, rfl, rfl⟩
  | succ c ih =>
    rw [draws] at h
    cases e : draws (drawQ f) c 0 with
    | none => simp [e] at h
    | some q =>
      obtain ⟨j, h1, h2⟩ := ih e
      cases e' : drawQ f q.2 with
      | none => simp [e, e'] at h
      | some r =>
        simp [e, e'] at h
        rw [h1] at e'
        obtain ⟨i, g1, g2⟩ := draw_some (x := r.1) (p := r.2) e'
        exact ⟨i, by rw [← h]; exact g1, by rw [← h, g2, h2]⟩
theorem draws_isSome {f : Flow} {c n} (h : c ≤ (kept f n).length) : (draws (drawQ f) c 0).isSome := by
  induction c with
  | zero => rfl
  | succ c ih =>
    obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 (ih (by omega))
    obtain ⟨j, h1, h2⟩ := draws_kept e
    have l := draws_length e
    have ex : ∃ t, (candidate (read f (17 * j + 17 * t) 17)).isSome := by
      by_contra c'
      have : kept f (j + n) = kept f j := kept_none f j n fun u _ => by
        rw [← at_cand]; exact Option.not_isSome_iff_eq_none.1 fun s => c' ⟨u, s⟩
      have := (kept_prefix f (show n ≤ j + n by omega)).length_le
      rw [‹kept f (j + n) = _›, h2, l] at this
      omega
    rw [draws, e]
    simp [h1, drawQ, firstKept, ex]
theorem drawsQ_of {f : Flow} {c n} (h : c ≤ (kept f n).length) : drawsQ f c = some ((kept f n).take c) := by
  obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 (draws_isSome h)
  obtain ⟨j, -, h2⟩ := draws_kept e
  have l := draws_length e
  rw [drawsQ, e, Option.map_some, ← h2]
  rw [← h2] at l
  refine congrArg some ?_
  rcases le_total j n with g | g
  · rw [List.prefix_iff_eq_take.1 (kept_prefix f g), l]
  · have p := kept_prefix f g
    have := p.length_le
    rw [List.take_of_length_le (by omega), p.eq_of_length (by omega)]
theorem enough {f : Flow} {c v} (h : drawsQ f c = some v) : ∃ n, ∀ m, n ≤ m → c ≤ (kept f m).length := by
  obtain ⟨q, e, -⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨j, -, h2⟩ := draws_kept e
  exact ⟨j, fun m hm => by have := (kept_prefix f hm).length_le; rw [h2, draws_length e] at this; exact this⟩

/-! ## A block holds eight candidates -/
theorem read_part (f : Flow) (a n i w : ℕ) (h : i + w ≤ n) : ((read f a n).drop i).take w = read f (a + i) w := by
  refine List.ext_getElem (by simp [Mldsa.read]; omega) fun j h1 h2 => ?_
  simp [Mldsa.read, Nat.add_assoc]
theorem read_length (f : Flow) (a n : ℕ) : (read f a n).length = n := List.length_ofFn
theorem kept_block (f : Flow) (k : ℕ) : kept f (8 * (k + 1)) = kept f (8 * k) ++ keptZ (read f (136 * k) 136) := by
  rw [kept, show 8 * (k + 1) = 8 * k + 8 by omega, List.range_add, List.filterMap_append, kept, keptZ,
    read_length, show 136 / 17 = 8 from rfl, GlazeJoined.cut, List.filterMap_map, List.filterMap_map]
  refine congrArg _ (List.filterMap_congr fun i hi => ?_)
  have := List.mem_range.1 hi
  simp only [Function.comp, cand]
  rw [read_part _ _ _ _ _ (by omega)]
  congr 2; ring
theorem keptZ_le (f : Flow) (a : ℕ) : (keptZ (read f a 136)).length ≤ 8 := by
  rw [keptZ, read_length, show 136 / 17 = 8 from rfl]
  exact (List.length_filterMap_le _ _).trans (by simp [GlazeJoined.cut])

/-! ## All lanes -/
theorem mapM_of {α β : Type} {g : α → Option β} {h : α → β} : ∀ {l : List α}, (∀ x ∈ l, g x = some (h x)) → l.mapM g = some (l.map h)
  | [], _ => rfl
  | x :: l, e => by simp [List.mapM_cons, e x (by simp), mapM_of fun y hy => e y (List.mem_cons_of_mem _ hy)]
theorem mapM_some {α β : Type} {g : α → Option β} : ∀ {l : List α} {y}, l.mapM g = some y → ∀ x ∈ l, ∃ v, g x = some v
  | [], _, _ => by simp
  | a :: l, y, e => by
    rw [List.mapM_cons] at e
    cases ea : g a with
    | none => simp [ea] at e
    | some v =>
      cases el : l.mapM g with
      | none => simp [ea, el] at e
      | some w => exact List.forall_mem_cons.2 ⟨⟨v, ea⟩, mapM_some el⟩
theorem all_enough {c : ℕ} : ∀ {fs : List Flow}, (∀ f ∈ fs, ∃ v, drawsQ f c = some v) → ∃ K, ∀ f ∈ fs, ∀ m, K ≤ m → c ≤ (kept f m).length
  | [], _ => ⟨0, by simp⟩
  | f :: fs, h => by
    obtain ⟨v, e⟩ := h f (by simp)
    obtain ⟨a, ha⟩ := enough e
    obtain ⟨b, hb⟩ := all_enough fun g hg => h g (List.mem_cons_of_mem _ hg)
    exact ⟨a + b, List.forall_mem_cons.2 ⟨fun m hm => ha m (by omega), fun g hg m hm => hb g hg m (by omega)⟩⟩
theorem room {d : ℕ → ℕ} {m c left : ℕ} (hm : m ≤ 4) (h1 : ∀ j < m, d j ≤ c) (h2 : ∀ j, m ≤ j → j < 4 → d j = 0)
    (hs : left + (d 0 + d 1 + d 2 + d 3) = m * c) : (∀ l < m, c ≤ d l + left) ∧ ((∀ l < m, d l = c) → left = 0) := by
  have := h1 0; have := h1 1; have := h1 2; have := h1 3; have := h2 0; have := h2 1; have := h2 2; have := h2 3
  refine ⟨fun l hl => ?_, fun h => ?_⟩
  · interval_cases m <;> interval_cases l <;> omega
  · have := h 0; have := h 1; have := h 2; have := h 3
    interval_cases m <;> omega

end Refine.GlazeLasting.Many
