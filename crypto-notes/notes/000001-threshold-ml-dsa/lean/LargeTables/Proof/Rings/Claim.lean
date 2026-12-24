import LargeTables.Proof.Rings.Rows
import SeedEngine.Proof.CheckLevel

/-! # The claim of the check on points that fit: its polynomials, and the sums of the terms of all holders -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
open scoped TensorProduct
namespace Setting
variable {G : Setting} {ρ : G.Rg} {S : Finset G.H} {y : G.H → G.Pts} {w : G.Slotted}
theorem Ok.two_lt (ok : G.Ok) : 2 * G.f' < #(univ : Finset G.H) := by have := ok.holders; rw [card_univ]; omega
theorem f_le : G.f ≤ G.f' := by have : 0 < Fintype.card G.σ := Fintype.card_pos_iff.2 ⟨G.base⟩; unfold f'; omega
/-- Points that fit have the values that interpolation gives. -/
theorem Fit.through {U : G.Among} (h : ∀ ρ x, U ρ x → (G.kind ρ).Fits S G.f' (y · ρ x)) (hS : G.f' < #S) : Fit U S y (through S y) :=
  fun ρ x hx => (h ρ x hx).has hS
namespace Program
variable {P : G.Program}
theorem checked (g : P.Good) {x : G.Held ρ} (h : P.slice x ≠ 0) (h' : ∀ t, x ≠ .form t) : P.Checked ρ x := g.rowsIn.slice ρ x h h'
theorem first_X (y : G.Pts) (c : G.Coins) (s : G.σ) (n : ℕ) : (P.first ρ y c).X s n = (∑ z, ((P.symbols z).zipIdx.map fun t =>
    if P.entry ρ z t.2 = n ∧ t.1.2.1 = s then ((c.weigh (P.pair ρ z) * P.scale ρ z) ⊗ₜ (t.1.1 * t.1.2.2.1 y) : (G.kind ρ).Wide) else 0).sum) +
    if n = P.atX ρ then (G.kind ρ).join (y ρ <| .x₀ ·) else 0 := by
  simp only [first, row_eq, List.zipIdx_map, List.map_map, Function.comp_def, Symbol.at, Prod.map, id]
theorem first_Y (y : G.Pts) (c : G.Coins) (n : ℕ) : (P.first ρ y c).Y n =
    (((P.lead ρ n).bind fun z => (P.symbols z.1)[z.2]?).map fun t => (G.kind ρ).right (t.2.2.2 y)).getD 0 +
    if n = P.atY ρ then (G.kind ρ).join (y ρ <| .y₀ ·) else 0 := by
  simp only [first, row_eq, List.getElem?_map]
  rcases P.lead ρ n with _ | z
  · rfl
  · simp only [Option.bind_some]; cases (P.symbols z.1)[z.2]? <;> rfl
variable (g : P.Good) (hρ : ρ ∈ P.rings) (h : Fit P.Checked S y w)
include g hρ h
theorem first_has (c : G.Coins) (n : ℕ) :
    (∀ s, (G.kind ρ).Has (G.kind ρ).rightHom S G.f' (fun j => (P.first ρ (y j) c).X s n) fun a => (P.first ρ (w a) c).X s n) ∧
    (G.kind ρ).Has (G.kind ρ).rightHom S G.f' (fun j => (P.first ρ (y j) c).Y n) fun a => (P.first ρ (w a) c).Y n := by
  simp only [first_X, first_Y]
  refine ⟨fun s => (Ring.Has.sum _ fun z _ => Ring.Has.list_sum _ fun t ht => Ring.Has.ite _ (Kind.has_tmul _
    (((g.rowsIn.low z t.1 (List.fst_mem_of_mem_zipIdx ht)).1.has h).const_mul _)) (.zero ..)).add
    (Ring.Has.ite _ (Kind.has_join fun t => h ρ _ (checked g (by simp [slice, hρ]) nofun)) (.zero ..)),
    Ring.Has.add ?_ (Ring.Has.ite _ (Kind.has_join fun t => h ρ _ (checked g (by simp [slice, hρ]) nofun)) (.zero ..))⟩
  rcases e : (P.lead ρ n).bind fun z => (P.symbols z.1)[z.2]? with _ | t
  · exact .zero ..
  · obtain ⟨z, -, e⟩ := Option.bind_eq_some_iff.1 e
    exact Kind.has_right ((g.rowsIn.low z.1 t (List.mem_of_getElem? e)).2.has h)
theorem mask_has {i : ℕ} {m : Fin 14} (hm : m.val < 2 * (P.blocks ρ).getD i 0 - 2) :
    (G.kind ρ).Has (G.kind ρ).up S G.f' (fun j => mask ρ (y j) i m) fun a => mask ρ (w a) i m := by
  unfold mask; split_ifs
  exacts [Kind.has_glue fun t => h ρ _ (checked g (by simp only [slice]; rw [if_pos ⟨hρ, m, hm, rfl⟩]; exact one_ne_zero) nofun), .zero ..]
theorem folded_has (v : G.Seen) {i : ℕ} (hi : i ≤ (P.blocks ρ).length) :
    (∀ s n, (G.kind ρ).Has (G.kind ρ).rightHom S G.f' (fun j => (P.folded ρ (y j) v i).X s n) fun a => (P.folded ρ (w a) v i).X s n) ∧
    (∀ n, (G.kind ρ).Has (G.kind ρ).rightHom S G.f' (fun j => (P.folded ρ (y j) v i).Y n) fun a => (P.folded ρ (w a) v i).Y n) ∧
    ∀ s, (G.kind ρ).Has (G.kind ρ).up S G.f' (fun j => (P.folded ρ (y j) v i).Z s) fun a => (P.folded ρ (w a) v i).Z s := by
  induction i with
  | zero => exact ⟨fun s n => (first_has g hρ h _ n).1 s, fun n => (first_has g hρ h _ n).2, fun _ => .zero ..⟩
  | succ i ih =>
    obtain ⟨a, b, c⟩ := ih (by omega)
    exact ⟨fun s => Kind.has_fold _ _ _ (a s), Kind.has_fold _ _ _ b, fun s => ((c s).const_mul _).add (Ring.Has.sum _ fun m hm =>
      ((Ring.Has.ite _ (mask_has g hρ h (mem_filter.1 hm).2) (.zero ..)).add (.const ..)).const_mul _)⟩
end Program

/-- The weighted points of all holders give the value at a slot. -/
theorem sum_wide {d : ℕ} {a : G.H → (G.kind ρ).Wide} {m : G.σ → (G.kind ρ).Wide} (h : (G.kind ρ).Has (G.kind ρ).rightHom univ d a m)
    (hd : d < #(univ : Finset G.H)) (s : G.σ) : ∑ j, (G.kind ρ).right (weight ρ j s) * a j = m s := h.slot subset_rfl hd s
theorem sum_whole {d : ℕ} {a : G.H → G.Λ ρ} {m : G.σ → G.Λ ρ} (h : (G.kind ρ).Has (G.kind ρ).up univ d a m)
    (hd : d < #(univ : Finset G.H)) (s : G.σ) : ∑ j, weight ρ j s • a j = m s := by
  simp only [Algebra.smul_def]; exact h.slot subset_rfl hd s
namespace Program
variable {P : G.Program} (ok : G.Ok) (g : P.Good) (hρ : ρ ∈ P.rings) (h : Fit P.Checked univ y w) (v : G.Seen)
include ok g hρ h
/-- The terms of a level sum to the true reply. -/
theorem level_sum {i : ℕ} {m : Fin 14} (hm : m.val < 2 * (P.blocks ρ).getD i 0 - 2) :
    ∑ j, (P.levelTerm j (y j) v i ρ m).getD 0 = P.trueLevel w v ρ i m := by
  have hi : i < (P.blocks ρ).length := by
    by_contra c; rw [List.getD_eq_default _ _ (not_lt.1 c)] at hm; omega
  have two := ok.two_lt
  obtain ⟨a, b, -⟩ := folded_has g hρ h v hi.le
  simp only [levelTerm, hρ, hm, and_self, if_true, Option.getD_some, trueLevel, sum_sub_distrib]
  rw [sum_whole (mask_has g hρ h hm) (by omega), sum_comm]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [← map_sum, sum_wide (Ring.Has.sum _ fun n _ => (Kind.has_fold _ _ _ (a s) n).mul (Kind.has_fold _ _ _ b n)) (by omega)]
/-- The points of Y give its values. -/
theorem open_sum (s : G.σ) : ∑ j, (G.kind ρ).right (weight ρ j s) * (P.final ρ (y j) v).Y 0 = P.trueOpen w v ρ s :=
  sum_wide ((folded_has g hρ h v le_rfl).2.1 0) (by have := ok.two_lt; omega) s
/-- The terms of Blind sum to S less the value of μ_*. -/
theorem blind_sum (o : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) :
    ∑ j, P.blindTerm j (y j) v o ρ = P.blindSum w v o ρ - (G.kind ρ).glue (w G.base ρ <| .last ·) := by
  have two := ok.two_lt
  obtain ⟨a, -, c⟩ := folded_has g hρ h v le_rfl
  simp only [blindTerm, lastPoint, hρ, if_true, sum_sub_distrib, blindSum, blindAt, mul_sum, map_sum]
  rw [sum_whole (Kind.has_glue fun t => h ρ (.last t) (checked g (by simp [slice, hρ]) nofun)) (by omega), sum_comm]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  simp only [mul_left_comm _ ((G.kind ρ).right _)]
  rw [← map_sum]
  exact congrArg _ (sum_wide ((Kind.has_join fun t => h ρ (.blind t) (checked g (by simp [slice, hρ]) nofun)).mul
    (((a s 0).const_mul (o ρ s)).sub (Kind.has_eps (c s)))) (by omega) s)
end Program
end Setting
end LargeTables
