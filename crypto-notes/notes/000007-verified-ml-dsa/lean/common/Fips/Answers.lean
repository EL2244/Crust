import Game.Oracles
import Fips.PartsEq
import Fips.Rounding
/-! What programs over the hash functions can return. -/
namespace MlDsa.Fips
open Skel Standards.Fips204

def All {α : Type} (p : α → Prop) : Orc α → Prop
  | .ret x => p x
  | .ask _ k => ∀ a, All p (k a)
  | .coin _ k => ∀ b, All p (k b)
variable {α β : Type} {p : α → Prop} {r : β → Prop} {T : Orc α}
theorem All.top (T : Orc α) : All (fun _ => True) T := by induction T <;> simp_all [All]
theorem All.congr (h : All p T) {f g : α → Orc β} (e : ∀ a, p a → f a = g a) : T >>= f = T >>= g := by
  induction T with
  | ret x => exact e x h
  | ask q k ih => exact congrArg (Prog.ask q) (funext fun a => ih a (h a))
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun a => ih a (h a))
theorem All.bind (h : All p T) {f : α → Orc β} (e : ∀ a, p a → All r (f a)) : All r (T >>= f) := by
  induction T with
  | ret x => exact e x h
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact fun a => ih a (h a)
theorem All.loop {f : α → Orc β} (h : ∀ a, All r (f a)) : ∀ (l : List α) (acc : List β), (∀ b ∈ acc, r b) →
    All (fun s => s.length = l.length + acc.length ∧ ∀ b ∈ s, r b) (List.mapM.loop f l acc)
  | [], acc, k => ⟨by simp, fun b m => k b (List.mem_reverse.1 m)⟩
  | a :: l, acc, k => (h a).bind fun b hb => by
    have := All.loop h l (b :: acc) (List.forall_mem_cons.2 ⟨hb, k⟩)
    rwa [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at this
theorem All.mapM {f : Nat → Orc β} {n : Nat} (h : ∀ a, All r (f a)) : All (fun s => s.length = n ∧ ∀ b ∈ s, r b) ((List.range n).mapM f) := by
  have := All.loop h (List.range n) [] nofun
  rwa [List.length_range] at this
theorem loop_congr {f g : α → Orc β} : ∀ {l : List α} (acc : List β), (∀ a ∈ l, f a = g a) → List.mapM.loop f l acc = List.mapM.loop g l acc
  | [], _, _ => rfl
  | a :: l, acc, h => by
    rw [List.mapM.loop, List.mapM.loop, h a List.mem_cons_self]
    exact congrArg _ (funext fun b => loop_congr _ fun x m => h x (List.mem_cons_of_mem _ m))
theorem mapM_congr {f g : α → Orc β} {l : List α} (h : ∀ a ∈ l, f a = g a) : l.mapM f = l.mapM g := loop_congr [] h
theorem all_hash (d x n) : All (fun y => y.length = n ∧ ∀ b ∈ y, b < 256) (hash d x n) :=
  (All.mapM (r := fun _ => True) fun _ => All.top _).bind fun ys h => ⟨by
    have : (ys.flatMap Chunk.bytes).length = ys.length * 64 := by
      clear h; induction ys with
      | nil => rfl
      | cons y ys ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Chunk.bytes, List.length_map, List.length_finRange]; omega
    rw [List.length_take, this, h.1]; omega, fun b m => by
    obtain ⟨y, -, m⟩ := List.mem_flatMap.1 (List.mem_of_mem_take m)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    exact (y i).isLt⟩
variable [ParameterSet]
theorem halves_range {s : List Nat} {x : Int} (m : x ∈ halves s) : -(η : Int) ≤ x ∧ x ≤ η := by
  obtain ⟨z, -, e⟩ := List.mem_filterMap.1 m
  split at e
  · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact y.2
  · cases e
theorem entries_range {s : List (List Int)} (h : ∀ a ∈ s, ∀ x ∈ a, -(η : Int) ≤ x ∧ x ≤ η) (i j : Nat) : -(η : Int) ≤ s[i]![j]! ∧ s[i]![j]! ≤ η := by
  by_cases hj : j < s[i]!.length
  · by_cases hi : i < s.length
    · rw [getElem!_pos _ j hj]; exact h _ (by rw [getElem!_pos _ i hi]; exact List.getElem_mem hi) _ (List.getElem_mem hj)
    · rw [getElem!_neg _ i hi] at hj; cases hj
  · rw [getElem!_neg _ j hj]; show -(η : Int) ≤ 0 ∧ (0 : Int) ≤ η; omega
omit [ParameterSet] in
theorem flatMap_rows (s : List (List Int)) (f : List Int → List Nat) {n : Nat} (h : s.length = n) :
    s.flatMap f = (List.range n).flatMap fun i => f s[i]! := by
  subst h
  rw [← List.flatMap_map (fun i => s[i]!) f]
  exact congrArg (List.flatMap f) (List.ext_getElem (by simp) fun i a _ => by simp [a])
end MlDsa.Fips
