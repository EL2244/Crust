import Bridge.Twin
import Level
import Bridge.Layers
import Fips.Twin
import Fips.SignEq
/-! Bytes as numbers and back; values of programs. -/
namespace Bridge
open MlDsa PQ.Spec

def byt (x : Bytes) : List Byte := x.map (.ofNat 8)

@[simp] theorem byt_nat (b : List Byte) : byt (nat b) = b := by simp [byt, nat, Function.comp_def]
@[simp] theorem byt_append (x y : Bytes) : byt (x ++ y) = byt x ++ byt y := List.map_append
@[simp] theorem nat_append (a b : List Byte) : nat (a ++ b) = nat a ++ nat b := List.map_append
@[simp] theorem length_nat (a : List Byte) : (nat a).length = a.length := List.length_map _
@[simp] theorem length_byt (a : Bytes) : (byt a).length = a.length := List.length_map _
theorem take_nat (a : List Byte) (n : Nat) : (nat a).take n = nat (a.take n) := List.map_take.symm
theorem drop_nat (a : List Byte) (n : Nat) : (nat a).drop n = nat (a.drop n) := List.map_drop.symm
theorem nat_inj {a b : List Byte} : nat a = nat b ↔ a = b := ⟨fun h => by rw [← byt_nat a, h, byt_nat], congrArg _⟩
theorem nat_flatMap {α : Type} (l : List α) (f : α → List Byte) : nat (l.flatMap f) = l.flatMap fun a => nat (f a) := List.map_flatMap
theorem nat_byt {x : Bytes} (h : ∀ b ∈ x, b < 256) : nat (byt x) = x := by
  rw [nat, byt, List.map_map]
  exact (List.map_congr_left fun b hb => Nat.mod_eq_of_lt (h b hb)).trans (List.map_id _)
theorem nat_lt (a : List Byte) : ∀ b ∈ nat a, b < 256 := OnLists.nats_lt a
theorem rho_nat {pk : List Byte} (h : 32 ≤ pk.length) : Fips.rho (nat pk) = nat (pk.take 32) :=
  (Fips.rho_eq (by rwa [length_nat]) fun b m => nat_lt _ b (List.mem_of_mem_take m)).trans (take_nat ..)
theorem getD_nat (a : List Byte) (i : Nat) : (nat a).getD i 0 = (a.getD i 0).toNat := by
  simp only [nat, List.getD_eq_getElem?_getD, List.getElem?_map]; cases a[i]? <;> rfl

variable {α β : Type} {O : XQ → Chunk}
theorem gives_bind {T : Orc α} {f : α → Orc β} {y : β} : Gives O (T >>= f) y ↔ ∃ x, Gives O T x ∧ Gives O (f x) y := Gives.bind_iff
theorem gives_pure {a y : α} : Gives O (pure a : Orc α) y ↔ y = a := Iff.rfl
theorem gives_mapM {f : α → Orc β} {g : α → β} (h : ∀ a y, Gives O (f a) y ↔ y = g a) (l : List α) (y : List β) :
    Gives O (l.mapM f) y ↔ y = l.map g := by
  induction l generalizing y with
  | nil => exact Iff.rfl
  | cons a l ih => simp only [List.mapM_cons, gives_bind, h, ih, gives_pure, exists_eq_left, List.map_cons]

/-- The matrix, and the hints, as lists of polynomials. -/
def matrix (A : List (List Nat)) : List (List Dsa.Poly) :=
  (List.range P.k).map fun r => (List.range P.l).map fun s => Dsa.poly fun j => (A[P.l * r + s]![j]! : Nat)
def hints (h : Nat → Nat → Bool) : List Dsa.Poly := (List.range P.k).map fun i => Dsa.poly fun j => if h i j then 1 else 0

end Bridge
