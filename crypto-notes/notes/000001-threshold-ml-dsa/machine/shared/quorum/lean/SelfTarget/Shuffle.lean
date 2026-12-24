import SelfTarget.ShuffleB
import SelfTarget.ThinSym
/-! Swap-or-not on the listed points is near a uniform injection (Hoang, Morris and Rogaway). -/
namespace Threshold.Target
open Skel Skel.Dist Classical
open E2E (unifT)
open MM (FinT univ card)
variable {n : Nat} [NeZero n]

theorem shuffle_back (l : List (Round n)) (x : Fin n) : shuffle l.reverse (shuffle l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons ρ l ih =>
    rw [List.reverse_cons, Sn.shuffle_cons, shuffle, List.foldl_append]
    exact (congrArg (swapOr · ρ) (ih _)).trans (Sn.swap_swap x ρ)
theorem Sn.free_cons (y : Fin n) (xs : List (Fin n)) (π : Fin n → Fin n) : Sn.free (y :: xs) π = (Sn.free xs π).erase (π y) := by
  rw [Sn.free, Sn.free, List.Nodup.erase_eq_filter (MM.nodup_univ.filter _), List.filter_filter]
  refine List.filter_congr fun b _ => ?_
  have e : Sn.taken (y :: xs) π b ↔ b = π y ∨ Sn.taken xs π b := by simp [Sn.taken, eq_comm (a := b)]
  rw [show Sn.taken (y :: xs) π b = (b = π y ∨ Sn.taken xs π b) from propext e]
  by_cases p : b = π y <;> by_cases q : Sn.taken xs π b <;> simp [p, q]
theorem Sn.inj_cons {T V : Type} [i : DecidableEq T] [j : DecidableEq V] (v₀ : V) (x : T) (l : List T) (u : List V) (f : (T → V) → Rat) :
    (inj v₀ (x :: l) u).E f = (unif u).E fun v => (inj v₀ l (u.erase v)).E fun F => f (setAt F x v) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  obtain rfl : j = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  simp only [inj, E_bind, E_map]
/-- The points of xs follow the rounds, and those of ys are drawn among the free places. -/
theorem Sn.hybrid (v₀ : Fin n) {l : List (Fin n)} (R : Nat) {r c : Rat} (hc : 0 < c) {f : (Fin n → Fin n) → Rat} (hf : Test f)
    (loc : Local l f) (ys xs : List (Fin n)) (hn : ys.Nodup) (hd : ∀ y ∈ ys, y ∉ xs) (hl : ∀ z ∈ l, z ∈ xs ∨ z ∈ ys)
    (hr : ((xs.length + ys.length + n : Nat) : Rat) / (2 * n) ≤ r) :
    ((iid (unifT (Round n)) R).E fun ρ => (inj v₀ ys (Sn.free xs (shuffle ρ))).E fun ι => f fun z => if z ∈ xs then shuffle ρ z else ι z) ≤
      (iid (unifT (Round n)) R).E (fun ρ => f (shuffle ρ)) + ys.length * ((r ^ R / c + n * c) / 4) := by
  induction ys generalizing xs with
  | nil =>
    simp only [inj, E_pure, List.length_nil, Rat.natCast_ofNat, Rat.zero_mul, Rat.add_zero]
    exact le_of_eq' (E_congr _ fun ρ => loc _ _ fun z hz => if_pos ((hl z hz).resolve_right List.not_mem_nil))
  | cons y ys ih =>
    have hy := hd y List.mem_cons_self
    have hn' := List.nodup_cons.1 hn
    have n0 : 0 ≤ ((2 : Rat) * n)⁻¹ := inv_nonneg' (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
    have a := Sn.one_more xs hy hc (r := r) (Φ := fun π v => (inj v₀ ys ((Sn.free xs π).erase v)).E fun ι =>
        f fun z => if z ∈ xs then π z else setAt ι y v z)
      (Rat.le_trans (by
        rw [Rat.div_def, Rat.div_def]
        exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by omega)) n0) hr)
      (fun π π' v e => by
        have z : Sn.free xs π = Sn.free xs π' := List.filter_congr fun b _ => by
          rw [show Sn.taken xs π b = Sn.taken xs π' b from
            propext ⟨fun ⟨x, hx, p⟩ => ⟨x, hx, e x hx ▸ p⟩, fun ⟨x, hx, p⟩ => ⟨x, hx, (e x hx).symm ▸ p⟩⟩]
        rw [z]
        exact E_congr _ fun ι => congrArg f (funext fun x => ite_congr rfl (e x) fun _ => rfl))
      (fun π v => ⟨E_test_nonneg _ fun _ => hf _, E_test_le_one _ fun _ => hf _⟩) R
    have b := ih (y :: xs) hn'.2 (fun z hz m => (List.mem_cons.1 m).elim (fun e => hn'.1 (e ▸ hz)) (hd z (List.mem_cons_of_mem _ hz)))
      (fun z hz => by have := hl z hz; simp only [List.mem_cons] at this ⊢; grind)
      (by rw [List.length_cons] at hr ⊢; rwa [show xs.length + 1 + ys.length = xs.length + (ys.length + 1) by omega])
    simp only [Sn.free_cons] at b
    rw [E_congr _ (g := fun ρ => (inj v₀ ys ((Sn.free xs (shuffle ρ)).erase (shuffle ρ y))).E fun ι =>
      f fun z => if z ∈ xs then shuffle ρ z else setAt ι y (shuffle ρ y) z) fun ρ => E_congr _ fun ι => congrArg f (funext fun z => by
        by_cases p : z = y <;> by_cases q : z ∈ xs <;> simp [setAt, p, q])] at b
    simp only [Sn.inj_cons, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
    refine Rat.le_trans a ?_
    generalize (r ^ R / c + n * c) / 4 = e at b ⊢
    generalize (iid (unifT (Round n)) R).E (fun ρ => f (shuffle ρ)) = x at b ⊢
    generalize (iid (unifT (Round n)) R).E _ = w at b ⊢
    grind
theorem shuffle_near (v₀ : Fin n) {l : List (Fin n)} (hl : l.Nodup) (R : Nat) {c : Rat} (hc : 0 < c) {f : (Fin n → Fin n) → Rat}
    (hf : Test f) (loc : Local l f) : (inj v₀ l (univ (Fin n))).E f ≤ (iid (unifT (Round n)) R).E (fun ρ => f (shuffle ρ)) +
      l.length * ((((l.length + n : Nat) : Rat) / (2 * n)) ^ R / c + n * c) / 4 := by
  have a := Sn.hybrid v₀ R hc hf loc l [] hl (fun _ _ => List.not_mem_nil) (fun _ h => .inr h) (by rw [List.length_nil, Nat.zero_add]; exact Rat.le_refl)
  have m : (iid (unifT (Round n)) R).mass = 1 := by
    clear a
    induction R with
    | zero => simp [iid, mass]
    | succ R ih =>
      unfold mass at ih ⊢
      simp only [iid, E_bind, E_map, ih]
      exact mass_one (α := Round n)
  have z : ∀ π : Fin n → Fin n, Sn.free [] π = univ (Fin n) := fun π => by simp [Sn.free, Sn.taken]
  simp only [z, List.not_mem_nil, if_false] at a
  rw [E_const, m, Rat.one_mul] at a
  refine Rat.le_trans a (le_of_eq' ?_)
  rw [Rat.div_def _ 4, Rat.div_def _ 4, Rat.mul_assoc]
end Threshold.Target
