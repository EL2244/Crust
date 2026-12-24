import Bridge.Statement
import Lang.MachineFacts
import Fips204.Proof.Sample
import Fips204.Proof.Forms
import OnLists.DsaEq
/-! Bytes as numbers; values of programs; the hash calls. -/
namespace Bridge
open Threshold

abbrev nat (x : Octets) : Bytes := x.nat

@[simp] theorem nat_append (a b : Octets) : nat (a ++ b) = nat a ++ nat b := List.map_append
@[simp] theorem length_nat (a : Octets) : (nat a).length = a.length := List.length_map _
theorem take_nat (a : Octets) (n : ℕ) : (nat a).take n = nat (a.take n) := List.map_take.symm
theorem drop_nat (a : Octets) (n : ℕ) : (nat a).drop n = nat (a.drop n) := List.map_drop.symm
theorem nat_inj {a b : Octets} : nat a = nat b ↔ a = b := (List.map_injective_iff.2 Fin.val_injective).eq_iff
theorem nat_flatMap {α : Type} (l : List α) (f : α → Octets) : nat (l.flatMap f) = l.flatMap fun a => nat (f a) := List.map_flatMap
theorem getD_nat (a : Octets) (i : ℕ) : (nat a).getD i 0 = (a.getD i 0).val := by
  simp only [nat, Octets.nat, List.getD_eq_getElem?_getD, List.getElem?_map]; cases a[i]? <;> rfl

variable {α β : Type} {O : XQ → E2E.Y}
theorem gives_bind {T : Orc α} {f : α → Orc β} {y : β} : Gives O (T >>= f) y ↔ ∃ x, Gives O T x ∧ Gives O (f x) y := Gives.bind_iff
theorem gives_pure {a y : α} : Gives O (pure a : Orc α) y ↔ y = a := Iff.rfl
theorem gives_iff {T : Orc α} {a : α} (h : Gives O T a) (y : α) : Gives O T y ↔ y = a := ⟨fun k => k.unique h, fun k => k ▸ h⟩
theorem gives_mapM {f : α → Orc β} {g : α → β} (l : List α) (h : ∀ a ∈ l, Gives O (f a) (g a)) : Gives O (l.mapM f) (l.map g) := by
  induction l with
  | nil => exact rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact gives_bind.2 ⟨_, h a (by simp), gives_bind.2 ⟨_, ih fun b hb => h b (by simp [hb]), rfl⟩⟩

theorem gives_hash (d : Dom) (x : Bytes) (n : ℕ) :
    Gives O (hash d x n) (nat (List.ofFn fun i : Fin n => O (d, x, i / 64) (.ofNat 64 i))) := by
  have all (k : ℕ) : ((List.range k).flatMap fun j => Chunk.bytes (O (d, x, j))) =
      (List.range (64 * k)).map fun i => (O (d, x, i / 64) (.ofNat 64 i)).val := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append, List.flatMap_singleton]
      congr 1
      refine List.ext_getElem (by simp [Chunk.bytes]) fun i h _ => ?_
      have hi : i < 64 := by simpa [Chunk.bytes] using h
      have e1 : (64 * k + i) / 64 = k := by omega
      have e2 : Fin.ofNat 64 (64 * k + i) = ⟨i, hi⟩ := Fin.ext (by simp only [Fin.val_ofNat]; omega)
      simp only [Chunk.bytes, List.getElem_map, List.getElem_range, List.getElem_finRange, e1, e2]; rfl
  have g := Lang.hash_gives O d x n
  rw [Lang.stream, all, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)] at g
  refine (gives_iff g _).2 ?_
  exact List.ext_getElem (by simp [nat, Octets.nat]) fun i _ _ => by simp [nat, Octets.nat]
theorem hash256 (x : Octets) (n : ℕ) (y : Bytes) : Gives O (hash .shake256 (nat x) n) y ↔ y = nat ((xof O).h x n) :=
  gives_iff (gives_hash _ _ _) y

end Bridge
