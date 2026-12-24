import Sponge.ShortDef
import Sponge.Path
import Sponge.Count
/-! Distinct bytes of a lazy oracle are uniform. -/
namespace MlDsa.Sponge
open Skel Skel.Dist Skel.Prog Classical
open Problems (Y bytesOf unifT)
open Orc (under)

variable {X α : Type} [DecidableEq X] {n : Nat}
theorem lazy_cells (C : List ((X × Fin n) × Fin 256)) (h : (C.map (·.1)).Nodup) (T : Prog X (Fin n → Fin 256) α) (g : α → Rat) {κ : Rat}
    (hκ : 0 ≤ κ) (hT : ∀ O, (under O T).E g ≤ if ∀ c ∈ C, O c.1.1 c.1.2 = c.2 then κ else 0) :
    (T.run (lazy (FinSum.univ (Fin n → Fin 256))) []).E (fun r => g r.1) * 256 ^ C.length ≤ κ := by
  have ne : FinSum.univ (Fin n → Fin 256) ≠ [] := Problems.PF.univ_ne
  have p : ∀ k, (0 : Rat) ≤ 256 ^ k := fun k => Rat.pow_nonneg (by decide)
  have top : ∀ τ (v : Rat), (∀ O : X → Fin n → Fin 256, (∀ x y, look τ x = some y → O x = y) → (under O T).E g ≤ v) →
      (T.run (lazy (FinSum.univ (Fin n → Fin 256))) τ).E (fun r => g r.1) ≤ v := fun τ v hv => by
    have := Orc.lazy_le_of_under ne T (.ret () : Prog X (Fin n → Fin 256) Unit) τ g (fun _ => v) fun O hO => by
      rw [Orc.under_ret]; exact hv O hO
    simpa [Prog.run] using this
  have key : ∀ m τ, (C.filter fun c => look τ c.1.1 = none).length = m →
      (T.run (lazy (FinSum.univ (Fin n → Fin 256))) τ).E (fun r => g r.1) * 256 ^ m ≤ κ := fun m => by
    induction m using Nat.strongRecOn with
    | _ m ih =>
    intro τ hn
    cases e : C.filter fun c => look τ c.1.1 = none with
    | nil =>
      rw [e] at hn; cases hn
      rw [List.length_nil, Rat.pow_zero, Rat.mul_one]
      exact top τ κ fun O _ => Rat.le_trans (hT O) (by split; exact Rat.le_refl; exact hκ)
    | cons c₀ l =>
      have mm : c₀ ∈ C.filter fun c => look τ c.1.1 = none := e ▸ List.mem_cons_self
      have x0 : look τ c₀.1.1 = none := by simpa using (List.mem_filter.1 mm).2
      let D := C.filter fun c => c₀.1.1 = c.1.1
      let R := C.filter fun c => c₀.1.1 ≠ c.1.1 ∧ look τ c.1.1 = none
      have len : D.length + R.length = m := by
        rw [← hn]
        exact filter_split C fun c => by
          by_cases z : c₀.1.1 = c.1.1
          · simp [← z, x0]
          · simp [z]
      have pos : 0 < D.length := List.length_pos_of_mem (List.mem_filter.2 ⟨(List.mem_filter.1 mm).1, by simp⟩)
      have ag := unif_agree (D.map fun c => (c.1.2, c.2)) (by
        rw [List.map_map]
        refine FinSum.nodup_map_of_injOn _ ((FinSum.nodup_of_map _ h).filter _) fun a ha b hb z => ?_
        refine FinSum.injOn_of_nodup_map _ h a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1 ?_
        exact Prod.ext ((of_decide_eq_true (List.mem_filter.1 ha).2).symm.trans (of_decide_eq_true (List.mem_filter.1 hb).2)) z)
      rw [List.length_map] at ag
      have one : ∀ y, (T.run (lazy (FinSum.univ (Fin n → Fin 256))) ((c₀.1.1, y) :: τ)).E (fun r => g r.1) * 256 ^ R.length ≤
          κ * ind (decide (∀ c ∈ D.map fun c => (c.1.2, c.2), y c.1 = c.2)) := fun y => by
        by_cases z : ∀ c ∈ D.map fun c => (c.1.2, c.2), y c.1 = c.2
        · rw [@decide_eq_true _ (_) z, ind_true, Rat.mul_one]
          refine ih _ (by omega) _ (congrArg List.length (List.filter_congr fun c _ => ?_))
          by_cases w : c₀.1.1 = c.1.1 <;> simp [look, w]
        · rw [@decide_eq_false _ (_) z, ind_false, Rat.mul_zero]
          have := Rat.mul_le_mul_of_nonneg_right (top ((c₀.1.1, y) :: τ) 0 fun O hO => by
            have k := hT O
            rwa [if_neg fun a => z (List.forall_mem_map.2 fun c hc => by
              rw [← a c (List.mem_filter.1 hc).1, ← of_decide_eq_true (List.mem_filter.1 hc).2, hO _ y (by simp [look])])] at k)
            (p R.length)
          rwa [Rat.zero_mul] at this
      have b := E_mono (unif (FinSum.univ (Fin n → Fin 256))) one
      rw [E_mul_right, E_mul_left] at b
      rw [run_lazy_presample ne T τ c₀.1.1, E_lazy_none x0, ← len, Nat.add_comm, pow_add', ← Rat.mul_assoc]
      refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right b (p _)) ?_
      rw [Rat.mul_assoc]
      have := Rat.mul_le_mul_of_nonneg_left ag hκ
      rw [Rat.mul_one] at this
      refine Rat.le_trans (le_of_eq' ?_) this
      unfold Dist.Pr Problems.unifT
      generalize unif (FinSum.univ (Fin n → Fin 256)) = d
      congr 2
      exact E_congr _ fun x => congrArg ind (decide_eq_decide.2 Iff.rfl)
  exact key _ [] (congrArg List.length (List.filter_eq_self.2 fun _ _ => rfl))

/-- A law of mass 1 that gives no value more than its share is uniform. -/
theorem uniform_of {β : Type} [FinSum.FinT β] (d : Dist β) (h1 : d.mass = 1) (h : ∀ x, d.pmf x * (FinSum.card β : Nat) ≤ 1) (f : β → Rat) :
    d.E f = (unifT β).E f := by
  have s := fun f => E_eq_sum_pmf d FinSum.nodup_univ (fun x _ => FinSum.mem_univ x) f
  have z := lsum_eq_zero (u := FinSum.univ β) (f := fun x => 1 - d.pmf x * (FinSum.card β : Nat)) (fun x _ => by have := h x; grind) (by
    have a := s fun _ => (FinSum.card β : Nat)
    rw [E_const, h1, Rat.one_mul] at a
    rw [lsum_sub, ← a, lsum_const, Rat.mul_one]
    exact le_of_eq' (Rat.sub_self))
  rw [s, unifT, E_unif, ← lsum_mul_left]
  refine lsum_congr fun x hx => ?_
  have e := z x hx
  have c : ((FinSum.card β : Nat) : Rat) ≠ 0 := fun k => by rw [k] at e; grind
  have : d.pmf x = ((FinSum.card β : Nat) : Rat)⁻¹ := by
    have := Rat.mul_inv_cancel _ c
    generalize ((FinSum.card β : Nat) : Rat)⁻¹ = i at this ⊢
    generalize ((FinSum.card β : Nat) : Rat) = k at this e
    have w : d.pmf x * k * i = i := by rw [show d.pmf x * k = 1 by grind, Rat.one_mul]
    rwa [Rat.mul_assoc, this, Rat.mul_one] at w
  rw [this]; rfl

/-- k chunks that are read from distinct bytes. -/
theorem law_unif {k : Nat} (T : Prog X (Fin n → Fin 256) (Fin k → Y)) (cell : Fin k × Fin 64 → X × Fin n)
    (hc : ∀ a b, cell a = cell b → a = b) (hT : ∀ O, Gives O T fun i b => O (cell (i, b)).1 (cell (i, b)).2) (G : (Fin k → Y) → Rat) :
    (T.run (lazy (FinSum.univ (Fin n → Fin 256))) []).E (fun r => G r.1) = (unifT (Fin k → Y)).E G := by
  have ne : FinSum.univ (Fin n → Fin 256) ≠ [] := Problems.PF.univ_ne
  rw [← uniform_of ((T.run (lazy (FinSum.univ (Fin n → Fin 256))) []).map (·.1)) ?_ fun v => ?_, E_map]
  · have := Orc.lazy_eq_of_under ne T (.ret () : Prog X (Fin n → Fin 256) Unit) [] (fun _ => 1) (fun _ => 1) fun O _ => by
      rw [Orc.gives_under (hT O), Orc.under_ret]
    rw [Dist.mass, E_map, this]; exact E_pure ..
  · have := lazy_cells ((FinSum.univ (Fin k × Fin 64)).map fun c => (cell c, v c.1 c.2))
      (by rw [List.map_map]; exact FinSum.nodup_map_of_injOn _ FinSum.nodup_univ fun a _ b _ => hc a b) T
      (fun y => if y = v then 1 else 0) (κ := 1) (by decide) fun O => by
        rw [Orc.gives_under (hT O)]
        split
        · rename_i e
          rw [if_pos (List.forall_mem_map.2 fun c _ => congrFun (congrFun e c.1) c.2)]
        · split
          · decide
          · exact Rat.le_refl
    rw [List.length_map, show (FinSum.univ (Fin k × Fin 64)).length = 64 * k by
      rw [← FinSum.card, FinSum.card_prod, FinSum.card_fin, FinSum.card_fin, Nat.mul_comm]] at this
    rw [Dist.pmf, E_map, FinSum.card_fun, FinSum.card_fun, FinSum.card_fin, FinSum.card_fin, FinSum.card_fin, ← Nat.pow_mul, Rat.natCast_pow]
    exact this
end MlDsa.Sponge
