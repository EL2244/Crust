import Refine.GlazeJoined.Statement.Rules
import Refine.Glaze.Proof.Pack
/-! # The masks of the responses cancel -/
noncomputable section
namespace Refine.GlazeJoined.Masks
open Aeneas Aeneas.Std Rust Classical Finset
open Fips204 (R)
open Mldsa (intProduct read)
open Glaze (stream unpack pack)

/-- A sum over all pairs of values that change sign with the order is zero. -/
theorem cancel {G : Type} [AddCommGroup G] (s : List ℕ) (hn : s.Nodup) (v : ℕ → ℕ → G) (hv : ∀ i ∈ s, ∀ j ∈ s, v i j = -v j i) (h0 : ∀ i, v i i = 0) :
    (s.map fun i => (s.map (v i)).sum).sum = 0 := by
  simp only [← List.sum_toFinset _ hn]
  rw [sum_sigma']
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) (fun x hx => ?_) (fun x _ ne q => ?_) (fun x hx => ?_) fun _ _ => rfl
  all_goals simp only [mem_sigma, List.mem_toFinset] at *
  · rw [hv _ hx.1 _ hx.2, neg_add_cancel]
  · exact ne (by rw [show x.2 = x.1 from congrArg Sigma.fst q, h0])
  · exact hx.symm
theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) (l : List α) (h : ∀ a ∈ l, f a = some (g a)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, h a (by simp), ih fun b m => h b (List.mem_cons_of_mem _ m)]; rfl

theorem adds : Adds := by
  intro H Γ set κ y label c D hn h
  let mask (i j x : ℕ) : Residue := (number (read (stream H "glaze-joined/mask" [(κ i).pairs[j]!, label]) (10 * x) 10) : ℕ)
  let term (x i j : ℕ) : Residue := if i < j then mask i j x else if j < i then -mask i j x else 0
  let value (i x : ℕ) : Residue := ((((y i)[x / 256]!)[x % 256]! : ℤ) : Residue) +
    (((intProduct (κ i).share[x / 256]! c)[x % 256]! : ℤ) : Residue) * (D : Residue)⁻¹ + (set.map (term x i)).sum
  let sent (i : ℕ) : List ℕ := (List.range (Γ.l * 256)).map fun x => (value i x).val
  refine ⟨set.map sent, ?_, fun x hx => ?_⟩
  · rw [Option.mem_def, List.mapM_map]
    refine mapM_some _ _ _ fun i hi => ?_
    obtain ⟨a, b, d, -⟩ := h i hi
    have e : Pool.respond H Γ (κ i) label c (y i) = pack 20 (sent i) := by unfold Pool.respond; rw [a, b, d]
    have := Glaze.unpack_pack 20 (sent i) fun v m => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
      exact (ZMod.val_lt _).trans (by norm_num)
    rwa [show (sent i).length = Γ.l * 256 by simp [sent], ← e] at this
  · have one (i : ℕ) : (((sent i)[x]! : ℕ) : Residue) = value i x := by
      rw [getElem!_pos _ _ (by simpa [sent] using hx)]; simp [sent]
    have zero : (set.map fun i => (set.map (term x i)).sum).sum = 0 := cancel set hn _ (fun i hi j hj => by
      have : mask i j x = mask j i x := by simp only [mask, (h i hi).2.2.2 j hj]
      simp only [term, this]
      split_ifs <;> first | omega | simp) fun i => by simp [term]
    rw [Nat.cast_list_sum, Int.cast_list_sum, Int.cast_list_sum, List.map_map, List.map_map, List.map_map, List.map_map, ← List.sum_map_mul_right,
      ← List.sum_map_add, ← add_zero (List.sum (List.map (fun i => _ + _) set)), ← zero, ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun i _ => one i)

end Refine.GlazeJoined.Masks
