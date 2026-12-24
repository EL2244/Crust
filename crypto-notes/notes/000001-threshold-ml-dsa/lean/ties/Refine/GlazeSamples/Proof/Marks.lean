import Refine.GlazeSamples.Statement.Pool
import Refine.GlazeSamples.Statement.Check
import Refine.GlazeLasting.Statement.Late
import Refine.GlazeSamples.Statement.Desk
import Refine.GlazeLasting.Statement.Calls
import Refine.GlazeJoined.Statement.Rules
import Refine.GlazeLasting.Proof.Rules
import Refine.GlazeJoined.Proof.Rules.Adds
import Refine.GlazeSamples.Proof.Check
import Refine.GlazeSamples.Proof.Params
import Refine.GlazeLasting.Proof.Check.Meaning
import Refine.Glaze.Proof.Base
import Refine.GlazeSamples.Proof.Desk
import Refine.GlazeLasting.Proof.Joins
/-! # Folds that write verdicts, and places of provers -/
noncomputable section
namespace Refine.GlazeSamples.Sign.Rules
open Classical
open GlazeJoined (verified)

/-- A fold that writes one verdict at each of distinct places keeps each of them. -/
theorem kept {α : Type} (f : α × ℕ → Option Bool) (key : α → ℕ) : ∀ (x : List α) (n : ℕ) (v y : List Bool), (x.map key).Nodup →
    (x.zipIdx n).foldlM (fun v a => (f a).map (v.set (key a.1))) v = some y → y.length = v.length ∧ (∀ k ∉ x.map key, y[k]? = v[k]?) ∧
      ∀ i a, x[i]? = some a → key a < v.length → y[key a]? = f (a, n + i)
  | [], _, _, _, _, h => by cases h; exact ⟨rfl, fun _ _ => rfl, nofun⟩
  | a :: x, n, v, y, nd, h => by
    simp only [List.zipIdx_cons, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨b, hb, rfl⟩, h⟩ := h
    obtain ⟨fresh, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨l, out, each⟩ := kept f key x (n + 1) _ y nd h
    rw [List.length_set] at l each
    refine ⟨l, fun k hk => ?_, fun i c hc lt => ?_⟩
    · rw [out k fun m => hk (List.mem_cons_of_mem _ m), List.getElem?_set_ne fun e : key a = k => hk (e ▸ List.mem_cons_self)]
    · rcases i with _ | i
      · cases hc; rw [out _ fresh, List.getElem?_set_self lt, Nat.add_zero, hb]
      · rw [each i c hc lt, Nat.add_right_comm, Nat.add_assoc]
theorem back {place size s : ℕ} (h : place < size) (h1 : 1 ≤ s) (h2 : s < size) : (place + size - s) % size = if s ≤ place then place - s else place + size - s := by
  split
  · rw [show place + size - s = place - s + size by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)
theorem firsts {α β : Type} : ∀ (x : List α) (y : List β), ((x.zip y).map Prod.fst).Sublist x
  | [], _ => by simp
  | _, [] => by simp
  | a :: x, _ :: y => (firsts x y).cons_cons a
theorem fold_len {α} (f : α → Option Bool) (key : α → ℕ) : ∀ (x : List α) (v y : List Bool), x.foldlM (fun v a => (f a).map (v.set (key a))) v = some y → y.length = v.length
  | [], _, _, h => by cases h; rfl
  | a :: x, v, y, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨b, -, rfl⟩, h⟩ := h
    rw [fold_len f key x _ y h, List.length_set]
end Refine.GlazeSamples.Sign.Rules
