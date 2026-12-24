import Model.Skel.First
import Model.QM.FS
/-! Functions of a table of low degree, and decision trees. -/
namespace Threshold.Target
open Skel Skel.Q Classical
variable {T S S' ι : Type}

/-- A sum of terms that each fix at most d entries of the table. -/
inductive Deg : Nat → ((T → S) → Rat) → Prop
  | const (d) (c : Rat) : Deg d fun _ => c
  | add {d f g} : Deg d f → Deg d g → Deg d fun F => f F + g F
  | pin {d f} (x : T) (s : S) : Deg d f → Deg (d + 1) fun F => if F x = s then f F else 0
/-- A mixture of decision trees of depth k, with values from 0 to c. -/
inductive Tree : Nat → Rat → ((T → S) → Rat) → Prop
  | leaf (k) {c x : Rat} : 0 ≤ x → x ≤ c → Tree k c fun _ => x
  | add {k c c' f g} : Tree k c f → Tree k c' g → Tree k (c + c') fun F => f F + g F
  | read {k c} (x : T) (g : S → (T → S) → Rat) : (∀ s, Tree k c (g s)) → Tree (k + 1) c fun F => g (F x) F
  | more {k k' c c' f} : Tree k c f → k ≤ k' → c ≤ c' → Tree k' c' f

variable {d e k : Nat} {c : Rat} {f g : (T → S) → Rat}
theorem Deg.congr (h : Deg d f) (e : ∀ F, g F = f F) : Deg d g := (funext e : g = f) ▸ h
theorem Tree.congr (h : Tree k c f) (e : ∀ F, g F = f F) : Tree k c g := (funext e : g = f) ▸ h
theorem Deg.more (h : Deg d f) (l : d ≤ e) : Deg e f := by
  induction h generalizing e with
  | const _ c => exact .const _ c
  | add _ _ a b => exact .add (a l) (b l)
  | pin x s _ a =>
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    exact .pin x s (a (by omega))
theorem Deg.smul (a : Rat) (h : Deg d f) : Deg d fun F => a * f F := by
  induction h with
  | const _ c => exact .const _ (a * c)
  | add _ _ x y => exact (x.add y).congr fun _ => Rat.mul_add ..
  | pin x s _ y => exact (y.pin x s).congr fun F => by split <;> simp [*]
theorem Deg.mul (h : Deg d f) (h' : Deg e g) : Deg (d + e) fun F => f F * g F := by
  induction h with
  | const _ c => exact (h'.smul c).more (by omega)
  | add _ _ x y => exact (x.add y).congr fun _ => Rat.add_mul ..
  | pin x s _ y => exact ((y.pin x s).more (by omega)).congr fun F => by split <;> simp [*]
theorem Deg.lsum (l : List ι) {φ : ι → (T → S) → Rat} (h : ∀ i ∈ l, Deg d (φ i)) : Deg d fun F => lsum l (φ · F) := by
  induction l with
  | nil => exact .const _ 0
  | cons i l ih => exact (h i List.mem_cons_self).add (ih fun j m => h j (List.mem_cons_of_mem _ m))
theorem Deg.E (D : Dist ι) {φ : ι → (T → S) → Rat} (h : ∀ i, D.Supp i → Deg d (φ i)) : Deg d fun F => D.E (φ · F) :=
  Deg.lsum D.atoms (φ := fun p F => p.2 * φ p.1 F) fun p m => by
    by_cases z : p.2 = 0
    · exact (Deg.const d 0).congr fun _ => by rw [z, Rat.zero_mul]
    · exact (h p.1 ⟨p.2, m, Rat.lt_of_le_of_ne (D.nn p m) (Ne.symm z)⟩).smul _
theorem Deg.read {u : List S} (hu : Full u) (x : T) {φ : S → (T → S) → Rat} (h : ∀ s, Deg d (φ s)) :
    Deg (d + 1) fun F => φ (F x) F :=
  (Deg.lsum u (φ := fun s F => if F x = s then φ s F else 0) fun s _ => (h s).pin x s).congr fun F =>
    (lsum_ite_eq hu.nodup (hu.all (F x)) (φ · F)).symm
theorem Tree.bounds (h : Tree k c f) (F : T → S) : 0 ≤ f F ∧ f F ≤ c := by
  induction h with
  | leaf _ a b => exact ⟨a, b⟩
  | add _ _ a b => constructor <;> grind
  | read x g _ a => exact a _
  | more _ _ l a => exact ⟨a.1, Rat.le_trans a.2 l⟩
theorem Tree.smul {a : Rat} (ha : 0 ≤ a) (h : Tree k c f) : Tree k (a * c) fun F => a * f F := by
  induction h with
  | leaf _ x y => exact .leaf _ (Rat.mul_nonneg ha x) (Rat.mul_le_mul_of_nonneg_left y ha)
  | add _ _ x y => exact ((x.add y).more (Nat.le_refl _) (le_of_eq' (Rat.mul_add ..).symm)).congr fun _ => Rat.mul_add ..
  | read x g _ y => exact .read x (fun s F => a * g s F) y
  | more _ l l' y => exact y.more l (Rat.mul_le_mul_of_nonneg_left l' ha)
theorem Tree.lsum (l : List ι) {w : ι → Rat} {φ : ι → (T → S) → Rat} (h : ∀ i ∈ l, Tree k (w i) (φ i)) :
    Tree k (lsum l w) fun F => lsum l (φ · F) := by
  induction l with
  | nil => exact .leaf _ Rat.le_refl Rat.le_refl
  | cons i l ih => exact (h i List.mem_cons_self).add (ih fun j m => h j (List.mem_cons_of_mem _ m))
theorem Tree.E (D : Dist ι) (hc : 0 ≤ c) {φ : ι → (T → S) → Rat} (h : ∀ i, D.Supp i → Tree k c (φ i)) :
    Tree k c fun F => D.E (φ · F) :=
  (Tree.lsum D.atoms (w := fun p => p.2 * c) (φ := fun p F => p.2 * φ p.1 F) fun p m => by
    by_cases z : p.2 = 0
    · exact (Tree.leaf k (x := 0) Rat.le_refl (by rw [z, Rat.zero_mul]; exact Rat.le_refl)).congr fun _ => by rw [z, Rat.zero_mul]
    · exact (h p.1 ⟨p.2, m, Rat.lt_of_le_of_ne (D.nn p m) (Ne.symm z)⟩).smul (D.nn p m)).more (Nat.le_refl _)
    (D.E_le_const (f := fun _ => c) hc fun _ _ => Rat.le_refl)
theorem Tree.comp (φ : T → S' → S) (h : Tree k c f) : Tree k c fun G : T → S' => f fun x => φ x (G x) := by
  induction h with
  | leaf _ a b => exact .leaf _ a b
  | add _ _ a b => exact a.add b
  | read x g _ a => exact .read x (fun s' G => g (φ x s') fun x => φ x (G x)) fun s' => a _
  | more _ l l' a => exact a.more l l'
end Threshold.Target
