import Refine.Frazil.Proof.Joined.Key.Heard
import Refine.Frazil.Proof.Keygen.Tree
/-! # The gifts of a holder have the lengths of their wires -/
noncomputable section
namespace Refine.Frazil.Joined.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Classical
open frazil.profile (Profile)
open frazil.keygen (Layout)
open seed_engine.program (Plan Program Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Keygen hiding Serves Sized
open Refine.SeedEngine.Large (Fp)
open Refine.SeedEngine (Fq)
variable {σ : Frazil.Source} {p : Profile} {l : Layout} {r : Run} {h : Held}

/-- The gift g goes to a wire that is given after round d, with as many points. -/
def Meets (p : Profile) (l : Layout) (d : ℕ) (g : Wire × Data) : Prop := ∃ n, (g.1, n) ∈ gives p l d ∧
  if d = 14 then ∃ v : List Fq, g = small g.1 v ∧ v.length = n else ∃ v : List Fp, g = large g.1 v ∧ v.length = n
def Level.At (T : Level) (d : ℕ) : Prop := (T.width, T.rows.length) = shape d ∧ ∀ row ∈ T.rows, row.length = T.width
theorem meets_large {d n : ℕ} {w : Wire} {v : List Fp} (hd : d ≠ 14) (m : (w, n) ∈ gives p l d) (e : v.length = n) : Meets p l d (large w v) :=
  ⟨n, m, by rw [if_neg hd]; exact ⟨v, rfl, e⟩⟩
theorem add_at {T : Level} (h : ∀ row ∈ T.rows, row.length = T.width) (x y) : (T.add x y).width = T.width ∧
    (T.add x y).rows.length = T.rows.length + 1 ∧ ∀ row ∈ (T.add x y).rows, row.length = (T.add x y).width :=
  ⟨rfl, by simp [Level.add], fun row m => by
    rcases List.mem_append.1 m with m | m
    · exact h row m
    · simp at m; simp [m, leaves, Level.add]⟩
theorem take_at {T : Level} (h : ∀ row ∈ T.rows, row.length = T.width) (x) : (T.take x).width = (T.width + 1) / 2 ∧
    (T.take x).rows.length = T.rows.length ∧ ∀ row ∈ (T.take x).rows, row.length = (T.take x).width :=
  ⟨rfl, by simp [Level.take], fun row m => by
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 m
    simp [joinedOf, Level.take, h _ (List.getElem_mem hi)]⟩
theorem pieces_meet {α : Type} (hp : Loose p) {n : ℕ} (hn : 25 ≤ n) {parts : List (Wire × Public)} (e : parts.length = p.n.val) {v : List α}
    (hv : v.length = n) : ∀ x ∈ inPieces p n parts v, (x.1, x.2.length) ∈ sized p n (parts.map (·.1)) := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hx
  have := Keygen.Proof.size_facts hp hn (k := k) (e ▸ hk)
  have m := Keygen.Proof.mem_sized (p := p) (fun x : Wire × Public => x.1) n hk
  rwa [List.length_take, List.length_drop, hv, min_eq_left (by omega)]
theorem three (a : Factors) (n : ℕ) : (a.val[0], n) ∈ a.val.map (·, n) ∧ (a.val[1], n) ∈ a.val.map (·, n) ∧ (a.val[2], n) ∈ a.val.map (·, n) :=
  ⟨List.mem_map_of_mem (List.getElem_mem _), List.mem_map_of_mem (List.getElem_mem _), List.mem_map_of_mem (List.getElem_mem _)⟩
theorem zip3 (a : Factors) (x y z : ℕ) : a.val.zip [x, y, z] = [(a.val[0], x), (a.val[1], y), (a.val[2], z)] := by
  obtain ⟨u, v, w, e⟩ := List.length_eq_three.1 (show a.val.length = 3 by simp)
  simp [e]
theorem zip2 (a : Array Wire 2#usize) (x y : ℕ) : a.val.zip [x, y] = [(a.val[0], x), (a.val[1], y)] := by
  obtain ⟨u, v, e⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
  simp [e]

theorem sized_fst (n : ℕ) (v : List Wire) : (sized p n v).map (·.1) = v := List.ext_getElem (by simp [sized]) (by simp [sized])
theorem pieces_fst {α : Type} (n : ℕ) (parts : List (Wire × Public)) (v : List α) (f : Wire → List α → Wire × Data) (hf : ∀ a b, (f a b).1 = a) :
    ((inPieces p n parts v).map fun x => f x.1 x.2).map (·.1) = parts.map (·.1) := List.ext_getElem (by simp [inPieces]) (by simp [inPieces, hf])
theorem values_cover {d : ℕ} {x} (e : values σ p l r h d = .ok x) :
    (gives p l d).map (·.1) = ((factorsAt l d).toList.flatMap (·.val)) ++ x.2.map (·.1) := by
  have a : (((factorsAt l d).toList.flatMap fun a => a.val.map (·, formCount d)).map (·.1)) = (factorsAt l d).toList.flatMap (·.val) := by
    cases factorsAt l d <;> simp [Function.comp_def]
  unfold gives
  rw [List.map_append, a]
  congr 1
  unfold values at e
  split at e
  · unfold need at e; split at e <;> cases e; rfl
  · unfold need at e; dsimp only at e; split at e <;> cases e
    simp only [List.map_append, sized_fst, pieces_fst _ _ _ large fun _ _ => rfl, zip3]; rfl
  · cases e; simp only [zip2]; rfl
  · split at e <;> cases e; rfl
  · cases e; rfl
  · cases e
    obtain ⟨u, v, z⟩ := List.length_eq_two.1 (show l.verdict.1.val.length = 2 by simp)
    simp [z, List.range_succ, large]
  · unfold need at e; split at e <;> cases e; rfl
  · split at e <;> cases e
    simp only [sized_fst, pieces_fst _ _ _ small fun _ _ => rfl]
  · cases e
    split <;> first | rfl | contradiction | simp_all
theorem values_meet (hp : Loose p) (S : Keygen.Sized p l) {d : ℕ} (gamma : d = 3 → (points r l.gamma.2).length = 128)
    (lv : Level.At h.level (d - 1)) {x} (e : values σ p l r h d = .ok x) : (∀ g ∈ x.2, Meets p l d g) ∧
      if d = 1 ∨ d = 6 then Level.At x.1.level d else x.1.level = h.level := by
  unfold values at e
  split at e
  · unfold need at e; split at e <;> cases e
    refine ⟨by simp, ?_⟩
    obtain ⟨a, b⟩ := lv
    obtain ⟨a1, a2⟩ : h.level.width = 9 ∧ h.level.rows.length = 0 := Prod.mk.inj a
    simp only [true_or, if_true, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil, List.nil_append]
    refine ⟨by simp [Level.add, a1, a2, shape], ?_⟩
    exact (add_at (add_at (add_at (add_at (add_at (add_at b ..).2.2 ..).2.2 ..).2.2 ..).2.2 ..).2.2 ..).2.2
  · unfold need at e; dsimp only at e; split at e <;> cases e
    refine ⟨fun g hg => ?_, by simp⟩
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
      exact meets_large (by omega) (List.mem_append_right _ (List.mem_append_left _
        (pieces_meet hp (by norm_num) S.2.1 (by simp [coefficients]) y hy))) rfl
    · have z := zip3 l.gamma.1 2816 2816 128
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      have m {w n} (m : (w, n) ∈ l.gamma.1.val.zip [2816, 2816, 128]) : (w, n) ∈ gives p l 2 := List.mem_append_right _ (List.mem_append_right _ m)
      rcases hg with rfl | rfl | rfl
      exacts [meets_large (n := 2816) (by omega) (m (by simp [z])) (by simp [weighted, coefficients]),
        meets_large (n := 2816) (by omega) (m (by simp [z])) (by simp [coefficients]), meets_large (n := 128) (by omega) (m (by simp [z])) (by simp)]
  · cases e
    refine ⟨fun g hg => ?_, by simp⟩
    have z := zip2 l.spread.1 256 1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    exacts [meets_large (n := 256) (by omega) (List.mem_append_right _ (by simp [z])) (by simp [gamma rfl]),
      meets_large (n := 1) (by omega) (List.mem_append_right _ (by simp [z])) rfl]
  · split at e <;> cases e
    exact ⟨fun g hg => by obtain rfl := List.mem_singleton.1 hg; exact meets_large (n := 2) (by omega) (List.mem_append_right _ (by simp)) rfl, by simp⟩
  · cases e
    refine ⟨by simp, ?_⟩
    simp only [or_true, if_true, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil, List.nil_append]
    exact ⟨by simp [Level.add, shape], (add_at (add_at (add_at (add_at (by simp) ..).2.2 ..).2.2 ..).2.2 ..).2.2⟩
  · cases e
    refine ⟨fun g hg => ?_, by simp⟩
    obtain ⟨u, v, z⟩ := List.length_eq_two.1 (show l.verdict.1.val.length = 2 by simp)
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton, z] at hg
    rcases hg with rfl | rfl <;> exact meets_large (n := 1) (by omega) (List.mem_append_right _ (by simp [z])) rfl
  · unfold need at e; split at e <;> cases e; simp
  · split at e <;> cases e
    refine ⟨fun g hg => ?_, by simp⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hg
    exact ⟨_, List.mem_append_right _ (pieces_meet hp (by norm_num) S.2.2.1 (by simp [Keygen.image]) y hy), by rw [if_pos rfl]; exact ⟨_, rfl, rfl⟩⟩
  · cases e
    rename_i a _ _ _ b _ _ _
    exact ⟨by simp, by rw [if_neg (not_or.2 ⟨a, b⟩)]⟩

theorem between_meets (hp : Loose p) (S : Keygen.Sized p l) (gamma : r.done.val = 3 → (points r l.gamma.2).length = 128)
    (lv : Level.At h.level (r.done.val - 1)) {z} (e : between σ p l r h = .ok z) :
    ∃ gs : List (Wire × Data), z.2 = gs.foldl give r ∧ (∀ g ∈ gs, Meets p l r.done.val g) ∧
      ∀ w ∈ (gives p l r.done.val).map (·.1), w ∈ gs.map (·.1) := by
  unfold between at e
  generalize r.done.val = d at *
  dsimp only at e
  cases ev : values σ p l r h d with
  | error _ => rw [ev] at e; cases e
  | ok x =>
    rw [ev] at e; cases e
    obtain ⟨a, b⟩ := values_meet hp S gamma lv ev
    refine ⟨_, rfl, fun g hg => (List.mem_append.1 hg).elim (a g) fun hg => ?_, fun w hw => ?_⟩
    swap
    · rw [values_cover ev, List.mem_append] at hw
      rw [List.map_append, List.mem_append]
      refine hw.symm.imp_right fun hw => ?_
      cases ef : factorsAt l d with
      | none => simp [ef] at hw
      | some y =>
        obtain ⟨u, v, s, e⟩ := List.length_eq_three.1 (show y.val.length = 3 by simp)
        simpa [ef, e, large] using hw
    cases ef : factorsAt l d with
    | none => simp [ef] at hg
    | some y =>
      have range : 1 ≤ d ∧ d ≤ 4 ∨ 6 ≤ d ∧ d ≤ 11 := by
        unfold factorsAt at ef
        split at ef
        · omega
        split at ef
        · omega
        split at ef
        · omega
        · cases ef
      have at' : Level.At ((keptAt l d).elim x.1.level fun w => x.1.level.take (points r w)) d := by
        unfold keptAt
        by_cases c : d = 1 ∨ d = 6
        · rw [if_pos c] at b; rw [if_neg (by omega), if_neg (by omega)]; exact b
        · rw [if_neg c] at b
          have t (v) : Level.At (x.1.level.take v) d := by
            obtain ⟨t1, t2, t3⟩ := take_at (b ▸ lv.2 : ∀ row ∈ x.1.level.rows, row.length = x.1.level.width) v
            refine ⟨?_, t3⟩
            have s := lv.1
            rw [← b] at s
            rw [t1, t2, (Prod.mk.inj s).1, (Prod.mk.inj s).2]
            have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          split
          · exact t _
          · rw [if_pos (by omega)]; exact t _
      have len := Keygen.Proof.forms_length at'.2
      rw [(Prod.mk.inj at'.1).1, (Prod.mk.inj at'.1).2] at len
      obtain ⟨m0, m1, m2⟩ := three y (formCount d)
      have up {w} (m : (w, formCount d) ∈ y.val.map (·, formCount d)) : (w, formCount d) ∈ gives p l d :=
        List.mem_append_left _ (by simpa [ef] using m)
      simp only [ef, Option.elim, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      exacts [meets_large (by omega) (up m0) ((List.length_map _).trans len), meets_large (by omega) (up m1) ((List.length_map _).trans len),
        meets_large (by omega) (up m2) ((List.length_map _).trans len)]

end Refine.Frazil.Joined.Key
