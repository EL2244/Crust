import Refine.Glaze.Proof.History.Requests
import Refine.Glaze.Proof.Pack
import Refine.Glaze.Proof.Tree
/-! # Readers on the bytes that an honest party writes -/
noncomputable section
namespace Refine.Glaze.Honest
open Rust Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (read intProduct)

open Parse
variable {α β : Type} {s : Bytes}

theorem read_length (f : Flow) (i n : ℕ) : (read f i n).length = n := by simp [Mldsa.read]
theorem digest_length (H l x) : (digest H l x).length = 64 := read_length _ _ _
theorem putF_len (x : List F) : (putF x).length = 6 * x.length := by simp [putF, List.length_flatMap, Nat.mul_comm]
theorem two_length (n : ℕ) : (two n).length = 2 := le_length _ _

theorem take_app {n : ℕ} {a : Bytes} (h : a.length = n) : take n (a ++ s) = some (a, s) :=
  take_some.2 ⟨by simp [← h], by simp [← h], by simp [← h]⟩
theorem num_app {n v : ℕ} (h : v < 256 ^ n) : num n (le n v ++ s) = some (v, s) :=
  num_some.2 ⟨by simp [le_length], by rw [List.take_left' (le_length _ _), number_le, Nat.mod_eq_of_lt h], List.drop_left' (le_length _ _)⟩
theorem two_app {v : ℕ} (h : v < 2 ^ 16) : num 2 (two v ++ s) = some (v, s) := num_app (by omega)
theorem chunk {w : ℕ} : ∀ (x : List (List α)) (i : ℕ), (∀ b ∈ x, b.length = w) → (hi : i < x.length) →
    (x.flatten.drop (w * i)).take w = x[i]
  | a :: x, 0, h, _ => by simp [List.take_left' (h a (by simp))]
  | a :: x, i + 1, h, hi => by
    have := h a (by simp)
    rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' this]
    simpa using chunk x i (fun b hb => h b (by simp [hb])) (by simpa using hi)
theorem flatten_length {w : ℕ} (x : List (List α)) (h : ∀ b ∈ x, b.length = w) : x.flatten.length = x.length * w := by
  induction x with
  | nil => simp
  | cons a x ih => simp [h a (by simp), ih fun b hb => h b (by simp [hb]), Nat.succ_mul, Nat.add_comm]
theorem many_app {w n : ℕ} {x : List Bytes} (hn : x.length = n) (h : ∀ b ∈ x, b.length = w) :
    many w n (x.flatten ++ s) = some (x, s) := by
  refine map_some.2 ⟨x.flatten, take_app (hn ▸ flatten_length x h), ?_⟩
  refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact chunk x i h h2
theorem val_lt (v : F) : v.val < 256 ^ 6 := (ZMod.val_lt v).trans (by decide)
theorem elements_app {n : ℕ} {x : List F} (hn : x.length = n) : elements n (putF x ++ s) = some (x, s) := by
  have e : putF x = (x.map fun v => le 6 v.val).flatten := by simp [putF, List.flatMap]
  have m : (x.map fun v => le 6 v.val).map number = x.map ZMod.val := by
    rw [List.map_map]; exact List.map_congr_left fun v _ => (number_le _ _).trans (Nat.mod_eq_of_lt (val_lt v))
  unfold elements
  refine bind_some.2 ⟨_, s, e ▸ many_app (by simp [hn]) (by simp [le_length]), ?_⟩
  rw [m, if_pos (by simpa using fun v _ => ZMod.val_lt v)]
  exact pure_some.2 ⟨by simp [Function.comp_def], rfl⟩
theorem string_app {x : Bytes} (h : x.length < 2 ^ 32) : string (le 4 x.length ++ x ++ s) = some (x, s) :=
  bind_some.2 ⟨_, _, by rw [List.append_assoc]; exact num_app (by omega), take_app rfl⟩
theorem all_many {w n : ℕ} {x : List Bytes} (hn : x.length = n) (h : ∀ b ∈ x, b.length = w) : (many w n).all x.flatten = .ok x :=
  Parse.all_ok.2 (by simpa using many_app (s := []) hn h)
theorem all_elements {n : ℕ} {x : List F} (hn : x.length = n) : (elements n).all (putF x) = .ok x :=
  Parse.all_ok.2 (by simpa using elements_app (s := []) hn)

/-! ## Lists over a set -/
variable {set : List ℕ}
theorem map_at [Inhabited β] (f : ℕ → β) {l : ℕ} (h : l < set.length) : (set.map f)[l]! = f set[l]! := by
  simp [getElem!_pos, h]
theorem at_mem {l : ℕ} (h : l < set.length) : set[l]! ∈ set := by simp [getElem!_pos, h]
theorem at_place {i : ℕ} (h : i ∈ set) : set.idxOf i < set.length ∧ set[set.idxOf i]! = i := by
  have := List.idxOf_lt_length_of_mem h
  exact ⟨this, by simp [getElem!_pos, this]⟩
theorem map_place [Inhabited β] (f : ℕ → β) {i : ℕ} (h : i ∈ set) : (set.map f)[set.idxOf i]! = f i := by
  rw [map_at f (at_place h).1, (at_place h).2]
theorem range_map (g : ℕ → β) (f : ℕ → β) (h : ∀ l < set.length, g l = f set[l]!) : (List.range set.length).map g = set.map f :=
  List.ext_getElem (by simp) fun l h1 h2 => by
    have hl : l < set.length := by simpa using h2
    simp [h l hl, getElem!_pos, hl]
theorem place_iff (hn : set.Nodup) {i l : ℕ} (hi : i ∈ set) (hl : l < set.length) : l = set.idxOf i ↔ set[l]! = i := by
  refine ⟨fun e => e ▸ (at_place hi).2, fun e => ?_⟩
  rw [← e, getElem!_pos set l hl, hn.idxOf_getElem]
theorem thirds (a b c : ℕ → Bytes) (j : Fin 3) :
    (List.range set.length).map (fun l => (set.flatMap fun i => [a i, b i, c i])[3 * l + j.val]!) = set.map (![a, b, c] j) := by
  refine range_map _ _ fun l hl => ?_
  have e := chunk (w := 3) (set.map fun i => [a i, b i, c i]) l (by simp) (by simpa using hl)
  have : (set.flatMap fun i => [a i, b i, c i])[3 * l + j.val]! =
      ((((set.map fun i => [a i, b i, c i]).flatten).drop (3 * l)).take 3)[j.val]! := by
    simp [List.flatMap, List.getElem!_eq_getElem?_getD, j.isLt]
  rw [this, e]
  fin_cases j <;> simp [getElem!_pos, hl]
theorem mapM_some (f : α → Option β) (g : ℕ → α) (v : ℕ → β) (h : ∀ i ∈ set, f (g i) = some (v i)) :
    (set.map g).mapM f = some (set.map v) := by
  induction set with
  | nil => rfl
  | cons a set ih => simp [List.mapM_cons, h a (by simp), ih fun i hi => h i (by simp [hi])]
theorem mapM_ok (f : α → Except Abort β) (g : ℕ → α) (v : ℕ → β) (h : ∀ i ∈ set, f (g i) = .ok (v i)) :
    (set.map g).mapM f = .ok (set.map v) := by
  induction set with
  | nil => rfl
  | cons a set ih => simp [List.mapM_cons, h a (by simp), ih fun i hi => h i (by simp [hi]), bind, Except.bind, pure, Except.pure]
theorem opens_ok (p : Pool) {made commits : List Bytes} (h : ∀ l < p.set.length, made[l]! = commits[l]!) :
    p.opens made commits = .ok () := by
  unfold Pool.opens
  rw [List.find?_eq_none.2 fun l hl => by simp [h l (List.mem_range.1 hl)]]

end Refine.Glaze.Honest
