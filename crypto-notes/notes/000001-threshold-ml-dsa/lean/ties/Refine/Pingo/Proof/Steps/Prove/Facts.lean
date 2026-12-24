import Refine.Pingo.Proof.Steps.Prove.Parts
/-! # Small facts for Prove -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Pv
theorem ints_self {N : Usize} {n : ℕ} (a : Std.Array I64 N) (h : N.val = n) : IntsAre a.val fun i : Fin n => (a.val[i.val]!).val := by
  have l : a.val.length = n := a.property.trans h
  exact List.ext_getElem (by simp [l]) fun i h1 _ => by
    simp only [ints, List.getElem_map, List.getElem_ofFn]; rw [getElem!_pos]
theorem bitSum_cast {T f : ℕ} (j : Fin T) (b : Sets T f → Bool) :
    value (without j fun U => ((b U).toNat : ℤ)) = (Coin.bitSum j b : ℕ) := by
  simp only [Coin.bitSum, value, without, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
theorem mask_cast {T f : ℕ} (j : Fin T) (b : Fin 13 → Sets T f → Bool) (x : Squares.Secrets) (h : ∀ l, x.sums l = (Coin.bitSum j (b l) : ℕ)) :
    x.mask = (Coin.mask j b : ℕ) := by
  simp only [Squares.Secrets.mask, h, Coin.mask, Coin.maskBit, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natCast_mod]
theorem path_length (nm leaf) (n d p : ℕ) (l : List Dig) (h : path (nodeOf nm) leaf n d p = pure l) : l.length = n := by
  have tr : ∀ d p, ∃ x, tree (nodeOf nm) leaf d p = pure x := fun d => by
    induction d with
    | zero => exact fun p => ⟨_, rfl⟩
    | succ d ih =>
      intro p
      obtain ⟨a, ha⟩ := ih (2 * p); obtain ⟨b, hb⟩ := ih (2 * p + 1)
      exact ⟨_, by rw [tree, ha, hb]; rfl⟩
  have all : ∀ n d p, ∃ l : List Dig, l.length = n ∧ path (nodeOf nm) leaf n d p = pure l := fun n => by
    induction n with
    | zero => exact fun d p => ⟨[], rfl, rfl⟩
    | succ n ih =>
      intro d p
      obtain ⟨a, ha⟩ := tr d (p ^^^ 1); obtain ⟨l, h1, h2⟩ := ih (d + 1) (p / 2)
      exact ⟨a :: l, by simp [h1], by rw [path, ha, h2]; rfl⟩
  obtain ⟨l', h1, h2⟩ := all n d p
  cases h.symm.trans h2
  exact h1
theorem window {r : Coin.Row} (d : Coin.Score) (s : List U16) (o : List ℕ) (h : nats s = o) (n m : ℕ) (hn : s.length = n) (hm : n = m) :
    r.InWindow (Coin.total d Finset.univ fun a : Fin n => (s[a.val]!).val) ↔ r.InWindow (Coin.total d Finset.univ fun a : Fin m => (o[a.val]! : Coin.Score)) := by
  subst hm h
  have : (fun a : Fin n => (((s[a.val]!).val : ℕ) : Coin.Score)) = fun a : Fin n => ((nats s)[a.val]! : Coin.Score) := funext fun a => by
    rw [nats_get _ _ (by omega), getElem!_pos s _ (by omega)]
  rw [this]
theorem at_map {A B : Type} {f : A → B} {l : List B} {a : List A} (h : l = a.map f) {k : ℕ} {z} (hz : a[k]? = some z) (hk : k < l.length) :
    l[k] = f z := by
  subst h
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hz
  exact List.getElem_map ..
end Pv

end Refine.Pingo
