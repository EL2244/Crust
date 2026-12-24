import Moulin.JBoxDef
import Moulin.JInj
import Moulin.Refines
import Kem.Honest
import Oracle.Octets
/-! The codec and the KEM meet the premises of the model. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical

/-- The length of n vectors, from the list of their lengths. -/
def pairsLen (n : Nat) (l : List Nat) : Nat := ((List.range n).map fun k => lenP (l.getD (2 * k) 0) + 3 * l.getD (2 * k + 1) 0).sum
theorem pairsLen_succ (n : Nat) (l : List Nat) : pairsLen (n + 1) l = lenP (l.getD 0 0) + 3 * l.getD 1 0 + pairsLen n (l.drop 2) := by
  unfold pairsLen
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  congr 2
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.succ_eq_add_one]
  rw [show 2 * (k + 1) = 2 + 2 * k by omega, Nat.add_assoc 2]
theorem pairsLen_le (n : Nat) (l : List Nat) : pairsLen n l + (l.drop (2 * n)).sum ≤ 6 * l.sum := by
  induction n generalizing l with
  | zero => simp [pairsLen]; omega
  | succ n ih =>
    have := ih (l.drop 2)
    rw [List.drop_drop, show 2 + 2 * n = 2 * (n + 1) by omega] at this
    rw [pairsLen_succ]
    match l with
    | [] => simp [lenP] at this ⊢; omega
    | [a] => simp [lenP] at this ⊢; omega
    | a :: b :: l => simp [lenP] at this ⊢; omega
def sizes (v : E2E.Vec) : List Nat := [v.p.length, v.q.length]
theorem pairsLen_sizes (vs : List E2E.Vec) (r : List Nat) :
    pairsLen vs.length (vs.flatMap sizes ++ r) = (vs.flatMap body).length ∧ (vs.flatMap sizes ++ r).drop (2 * vs.length) = r := by
  induction vs with
  | nil => exact ⟨rfl, rfl⟩
  | cons v vs ih =>
    have e : (v :: vs).flatMap sizes ++ r = v.p.length :: v.q.length :: (vs.flatMap sizes ++ r) := rfl
    rw [e, List.length_cons, pairsLen_succ, List.flatMap_cons, List.length_append, length_body]
    exact ⟨congrArg (_ + ·) ih.1, ih.2⟩
def vecsOf (m : Inner) : List E2E.Vec := m.1.sum :: m.1.ent :: m.1.tell :: m.1.give :: ids.flatMap fun j => [m.1.plain j, m.1.kept j]
theorem length_vecsOf (m : Inner) : (vecsOf m).length = 516 := by
  have : ∀ l : List Place, (l.flatMap fun j => [m.1.plain j, m.1.kept j]).length = 2 * l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp only [List.length_cons, List.length_nil]; omega
  simp only [vecsOf, List.length_cons, this, ids, List.length_finRange]
theorem shape_eq (m : Inner) : m.shape = (vecsOf m).flatMap sizes ++ m.2.map (·.2.length) := by
  simp only [Inner.shape, vecsOf, ids, List.flatMap_cons, List.flatMap_assoc, List.flatMap_nil, List.append_nil, List.append_assoc, sizes]
theorem encM_eq (m : Inner) : encM m = (vecsOf m).flatMap body ++ m.2.flatMap fun x => x.2.map (· % 256) := by
  simp only [encM, vecsOf, List.flatMap_cons, List.flatMap_assoc, List.flatMap_nil, List.append_nil, List.append_assoc]
theorem le_byte {n x b : Nat} (h : b ∈ le n x) : b < 256 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
  exact Nat.mod_lt _ (by decide)
theorem encP_byte {b : Nat} : ∀ l : List FP, b ∈ encP l → b < 256
  | [], h => nomatch h
  | [_], h => le_byte h
  | _ :: _ :: l, h => (List.mem_append.1 h).elim le_byte (encP_byte l)
theorem body_byte {b : Nat} {v : E2E.Vec} (h : b ∈ body v) : b < 256 :=
  (List.mem_append.1 h).elim (encP_byte _) fun h => let ⟨_, _, h⟩ := List.mem_flatMap.1 h; le_byte h

def codec : Codec where
  enc := encM
  len := lenM
  len_eq m := by
    have h := pairsLen_sizes (vecsOf m) (m.2.map (·.2.length))
    rw [length_vecsOf, ← shape_eq] at h
    show _ = pairsLen 516 m.shape + (m.shape.drop (2 * 516)).sum
    rw [h.1, h.2, encM_eq, List.length_append, List.length_flatMap (l := m.2)]
    simp only [List.length_map]
  len_le l := pairsLen_le 516 l
  byte m b h := by
    rw [encM_eq] at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h
      exact body_byte h
    · obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
      exact Nat.mod_lt _ (by decide)
theorem kem_good {γ : Rat} (h : Spread γ) : ∃ δ, K.toKem.Good δ γ :=
  ⟨_, (PF.mass_map _ _).trans (Orc.octets_mass 64), fun _ => (PF.mass_map _ _).trans (@PF.unifT_mass _ _ ⟨fun _ => 0⟩),
    fun _ hx => by obtain ⟨s, _, rfl⟩ := Dist.supp_map hx; exact Kem.check_keyGen s, Rat.le_refl, fun x hx c => by
      refine Eq.mp ?_ (h x hx c)
      exact congrArg (· ≤ γ) (congrArg (Dist.Pr _) (funext fun _ => decide_eq_decide.2 Iff.rfl))⟩
end Threshold.Moulin
