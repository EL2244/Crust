import Model.PF2.Defs
import Model.PF.Prod
/-! Lengths of lists of challenges, and masses. -/
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.PF

theorem flatP_len {α : Type} (l : List (α × α)) : (flatP l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => unfold flatP at ih ⊢; rw [List.flatMap_cons, List.length_append, ih]; simp only [List.length_cons, List.length_nil]; omega
theorem mapM_len {α : Type} : ∀ (o : List (Option α)) {l : List α}, o.mapM id = some l → l.length = o.length
  | [], l, h => by cases h; rfl
  | none :: o, l, h => by simp [List.mapM_cons] at h
  | some a :: o, l, h => by
    cases e : o.mapM id with
    | none => simp [List.mapM_cons, e] at h
    | some m =>
      have : l = a :: m := by simpa [List.mapM_cons, e] using h.symm
      rw [this, List.length_cons, List.length_cons, mapM_len o e]
theorem o_len {α : Type} (o : List (Option (α × α))) : (((o.mapM id).map flatP).getD []).length ≤ 2 * o.length := by
  cases e : o.mapM id with
  | none => exact Nat.zero_le _
  | some l => simp only [Option.map_some, Option.getD_some, flatP_len, mapM_len o e]; exact Nat.le_refl _
theorem nonces_le3 {I : List Nat} (h : Shape I) : (nonces I).length ≤ 3 := by
  have := h.2.2.1; simp only [nonces, List.length_map, List.length_dropLast]; omega
theorem wt_len (I ts : List Nat) (c : List (Sig.NP Int)) : (withKits I ts c).length = c.length := by
  simp only [withKits, List.length_map, List.length_zipIdx]
theorem wt_ts {I ts : List Nat} {c : List (Sig.NP Int)} (h : c.length ≤ 2 * ts.length) {x} (m : x ∈ withKits I ts c) : x.2.1 / 2 ∈ ts := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
  have l : y.2 < c.length := by have := List.snd_lt_of_mem_zipIdx hy; omega
  have i : y.2 / 2 < ts.length := by omega
  have e : (2 * ts.getD (y.2 / 2) 0 + y.2 % 2) / 2 = ts.getD (y.2 / 2) 0 := by omega
  show (2 * ts.getD (y.2 / 2) 0 + y.2 % 2) / 2 ∈ ts
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i]; exact List.getElem_mem i
theorem uP_mass : unifP.mass = 1 := unifNat_mass (by decide)
theorem fineL_mass : rowL.fine.mass = 1 :=
  mass_bind (unifNat_mass (by decide)) fun _ => (mass_map _ _).trans (draws_mass (unifNat_mass (by decide)) _ _)
theorem kit_mass : kitDraw.mass = 1 :=
  mass_bind (unifNat_mass (by decide)) fun _ => mass_bind (draws_mass fineL_mass _ _) fun _ => (mass_map _ _).trans (draws_mass uP_mass _ _)
theorem setKit_idem (old : Nat → KitDraw) (ts : List Nat) (er : List KitDraw) : setKit (setKit old ts er) ts er = setKit old ts er := by
  funext t; unfold setKit; split <;> rfl

end E2E.PF2
