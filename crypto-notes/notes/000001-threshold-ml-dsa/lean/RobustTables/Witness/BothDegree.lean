import RobustTables.Proof.Both.RowsShape
import RobustTables.Witness.BothMet
import RobustTables.Proof.RunPasses.Shares
import SeedEngine.Proof.SharingTools

/-! # A control on values: with no fold the entry has degree three

The row for the entry multiplies a blind by the tested wire, which is a sum of products. Along three wires its third difference is not zero, and the third difference of each row of
degree two is zero. So the row needs its inputs. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Quad Claim Checks Affine)
open RobustTables.Rowing (forms)
namespace Cubic

/-! ## Third differences -/
section Differences
variable {η T K : Type} [CommRing K]
/-- The third difference of a function of three values. -/
def third (F : K → K → K → K) : K := F 1 1 1 - F 1 1 0 - F 1 0 1 - F 0 1 1 + F 1 0 0 + F 0 1 0 + F 0 0 1 - F 0 0 0
/-- A function of degree one in three values. -/
def Flat (F : K → K → K → K) : Prop := ∃ k x y z, ∀ α β γ, F α β γ = k + α * x + β * y + γ * z
theorem Flat.third {F : K → K → K → K} (h : Flat F) : third F = 0 := by
  obtain ⟨k, x, y, z, e⟩ := h; simp only [Cubic.third, e]; ring
theorem Flat.third_mul {F G : K → K → K → K} (h : Flat F) (h' : Flat G) : Cubic.third (fun α β γ => F α β γ * G α β γ) = 0 := by
  obtain ⟨k, x, y, z, e⟩ := h; obtain ⟨k', x', y', z', e'⟩ := h'; simp only [Cubic.third, e, e']; ring
theorem third_add (F G : K → K → K → K) : third (fun α β γ => F α β γ + G α β γ) = third F + third G := by simp only [third]; ring
theorem third_eval {v : K → K → K → η} {q : Quad η K} (h : q.All fun φ => Flat fun α β γ => φ (v α β γ)) : third (fun α β γ => q.eval (v α β γ)) = 0 := by
  obtain ⟨l, φ⟩ := q
  obtain ⟨h, h'⟩ := h
  simp only [Quad.eval, third_add, h'.third, add_zero]
  induction l with
  | nil => simp [third]
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, third_add]
    rw [(h y List.mem_cons_self).1.third_mul (h y List.mem_cons_self).2, ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) h', add_zero]
theorem flat_form {v : K → K → K → T → K} (h : ∀ y, Flat (v · · · y)) {φ : (T → K) → K}
    (m : φ ∈ (Submodule.span K (insert 1 (Set.range fun y u => u y)) : Submodule K ((T → K) → K))) : Flat fun α β γ => φ (v α β γ) := by
  induction m using Submodule.span_induction with
  | mem φ m => exact m.elim (fun e => ⟨1, 0, 0, 0, fun _ _ _ => by simp [e]⟩) fun ⟨y, e⟩ => e ▸ h y
  | zero => exact ⟨0, 0, 0, 0, fun _ _ _ => by simp⟩
  | add _ _ _ _ a a' =>
    obtain ⟨k, x, y, z, e⟩ := a; obtain ⟨k', x', y', z', e'⟩ := a'
    exact ⟨k + k', x + x', y + y', z + z', fun _ _ _ => by simp only [Pi.add_apply, e, e']; ring⟩
  | smul c _ _ a =>
    obtain ⟨k, x, y, z, e⟩ := a
    exact ⟨c * k, c * x, c * y, c * z, fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, e]; ring⟩
theorem flat_affine {v : K → K → K → T → K} (h : ∀ y, Flat (v · · · y)) {φ : (T → K) × (ℕ → K) → K}
    (m : Affine (Submodule.span K (insert 1 (Set.range fun y u => u y))) φ) (i : ℕ → K) : Flat fun α β γ => φ (v α β γ, i) := by
  obtain ⟨a, ha, l, e⟩ := m
  obtain ⟨k, x, y, z, e'⟩ := flat_form h ha
  exact ⟨k + l i, x, y, z, fun _ _ _ => by simp only [e, e']; ring⟩
theorem eval_range (n : ℕ) (φ ψ : ℕ → η → K) (χ : η → K) (v : η) :
    Quad.eval ⟨(List.range n).map fun k => (φ k, ψ k), fun v => -χ v⟩ v = SeedEngine.inner n (φ · v) (ψ · v) - χ v := by
  rw [Quad.eval, List.map_map, sub_eq_add_neg, SeedEngine.inner]
  rfl
end Differences

variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} (b : Name) (j : p.Party) (u : J.R.Sight) (e : J.R.Λ)
/-- The part of the tested wire in the slot `s`, if the check has no fold. -/
def tested (s : X.R.Slot) (v : J.Held) : J.Y.Λ := SeedEngine.inner 2816 ((startOn b u v).X s) ((startOn b u v).Y s) - (startOn b u v).Z s
/-- The row for the entry, with the tested wires in place of the inputs. -/
def direct : Quad (J.Held × (ℕ → J.Y.Λ)) J.Y.Λ :=
  ⟨univ.toList.map fun s => (fun v => weightAt b j s * v.1 (.inr (.blind b u.name none s)), fun v => tested b u s v.1), (onEntry b j u e).2.rest⟩
theorem direct_eq (flat : J.R.blocks b = none) (v : J.Held) (y : ℕ → J.Y.Λ) :
    (direct b j u e).eval (v, y) = (onEntry b j u e).2.eval (v, fun i => ((onEntry b j u e).1[i]?.map (·.eval v)).getD 0) := by
  simp only [direct, onEntry, flat, Quad.eval.eq_1 ⟨List.map _ (List.zipIdx _), _⟩, Quad.eval.eq_1 ⟨List.map _ (Finset.toList _), _⟩, List.map_map, comp_def]
  congr 1
  rw [← List.zipIdx_map_fst 0 (univ.toList), List.map_map, List.zipIdx_map_fst]
  refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
  rw [List.getElem?_map, List.mk_mem_zipIdx_iff_getElem?.1 hz, Option.map_some, Option.map_some, Option.getD_some, eval_range]
  rfl
variable (a : Name) (c : Fin 256)
/-- A hand with three values: on a blind, on a place of the nonce and on a place of the key. -/
def probe (α β γ : J.Y.Λ) : J.Held
  | .inr (.blind _ _ _ s) => if s = J.R.slotOf a then α else 0
  | .inl (.first a' i) => if a' = a ∧ i = finProdFinEquiv (0, c) then β else 0
  | .inr (.key₁ s i) => if s = J.R.slotOf a ∧ i = 0 then γ else 0
  | _ => 0
theorem flat_probe (y : J.WireOf .word) : Flat (probe a c · · · y) :=
  ⟨0, probe a c 1 0 0 y, probe a c 0 1 0 y, probe a c 0 0 1 y, fun α β γ => by
    rcases y with (_ | _) | (_ | _ | _ | _ | _ | _ | _ | _) <;> simp only [probe] <;> (try split_ifs) <;> simp⟩
theorem tested_probe (ha : a ∈ X.attempts b) : ∃ z, ∀ α β γ, tested b u (J.R.slotOf a) (probe a c α β γ) = J.ι (u.weight a c) * β * γ - z := by
  refine ⟨(startOn b u 0).Z (J.R.slotOf a), fun α β γ => ?_⟩
  simp only [tested, startOn]
  rw [Passes.inner_two (n := 2816) _ _ _ _ _ (by norm_num)]
  simp only [probe, true_and, mul_zero, sum_const_zero, add_zero, zero_add, mul_ite, sum_ite_eq', mem_univ, if_true, Pi.zero_apply]
  congr 2
  have z (c' : Fin 256) : finProdFinEquiv ((0 : Fin (5 * 256)).divNat, (0 : Fin (5 * 256)).modNat + c') = finProdFinEquiv ((0 : Fin 5), c') := by
    congr 2
    exact zero_add c'
  rw [sum_eq_single_of_mem a (by simp [ha]) fun a' _ ne => sum_eq_zero fun c' _ => by simp [Course.raised, nonce₁, probe, ne],
    sum_eq_single_of_mem c (mem_univ _) fun c' _ ne => by simp only [Course.raised, nonce₁, probe, z]; simp [ne]]
  simp only [Course.raised, nonce₁, probe, z]
  simp
theorem third_direct (flat : J.R.blocks b = none) (ha : a ∈ X.attempts b) (y : ℕ → J.Y.Λ) :
    third (fun α β γ => (direct b j u e).eval (probe a c α β γ, y)) = weightAt b j (J.R.slotOf a) * J.ι (u.weight a c) := by
  obtain ⟨z, hz⟩ := tested_probe b u a c ha
  have value (α β γ) : (direct b j u e).eval (probe a c α β γ, y) = weightAt b j (J.R.slotOf a) * α * (J.ι (u.weight a c) * β * γ - z) - J.ι e := by
    simp only [direct, onEntry, flat, Quad.eval, List.map_map, comp_def, sum_map_toList, probe, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq', mem_univ, if_true, hz]
    ring
  simp only [third, value]
  ring
end Cubic
open Cubic

variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
/-- **With no fold the entry needs its inputs.** Take a batch with no fold and a view in which some value of round 1 has a weight other than zero. The row with the tested wires in
place of the inputs has the value of the row on true inputs. No row of degree two has this value on all hands, for any fixed inputs. So a statement that holds this row is not
admitted. -/
theorem input_needed (ok : J.Ok C) {b : Name} (flat : J.R.blocks b = none) (j : p.Party) {u : J.R.Sight} (e : J.R.Λ) {a : Name} {c : Fin 256} (ha : a ∈ X.attempts b)
    (hw : u.weight a c ≠ 0) :
    (∀ v y, (direct b j u e).eval (v, y) = (onEntry b j u e).2.eval (v, fun i => ((onEntry b j u e).1[i]?.map (·.eval v)).getD 0)) ∧
    (∀ q : Quad (J.Held × (ℕ → J.Y.Λ)) J.Y.Λ, q.All (Affine ((J.accounting C).forms .word)) → ∀ y, ∃ v, q.eval (v, y) ≠ (direct b j u e).eval (v, y)) ∧
    ∀ S : J.Statement, direct b j u e ∈ (S .word).rows → ¬ Admitted C S := by
  have two (q : Quad (J.Held × (ℕ → J.Y.Λ)) J.Y.Λ) (h : q.All (Affine ((J.accounting C).forms .word))) (y) : ∃ v, q.eval (v, y) ≠ (direct b j u e).eval (v, y) := by
    by_contra n
    push Not at n
    have z := third_eval (v := fun α β γ => (probe a c α β γ, y)) (q := q)
      ⟨fun x hx => ⟨flat_affine (flat_probe a c) (h.1 x hx).1 y, flat_affine (flat_probe a c) (h.1 x hx).2 y⟩, flat_affine (flat_probe a c) h.2 y⟩
    simp only [n, third_direct b j u e a c flat ha] at z
    exact hw (ok.rings.2.2 ((((Points.isUnit_weight (J.R.slotsΛ.slot _) _ _).map J.ι).mul_right_eq_zero.1 z).trans (map_zero _).symm))
  refine ⟨direct_eq b j u e flat, two, fun S hS ad => ?_⟩
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem (List.mem_append_right ((S .word).inner.mapIdx fun i q => q.less i) hS)
  obtain ⟨v, hv⟩ := two _ (ad.2.1 .word (_, i) (List.mk_mem_zipIdx_iff_getElem?.2 ((List.getElem?_eq_getElem hi).trans (congrArg some h)))) 0
  exact hv rfl
/-- **The premises of this control are met** among 4 holders, for each scheme and length of digests. After each first reply, coins with all weights 1 give such a view. -/
theorem input_needed_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁), p.N = 4 ∧ p.f = 1 ∧ ∀ (Γ : Adaptive.Records.Scheme) (n : ℕ),
    ∃ (b a : Name) (U : Sets p.Party p.f) (J : X.Joint), JointFits J ∅ U Γ n ∧ J.R.blocks b = none ∧ a ∈ X.attempts b ∧
      ∀ (g g' : J.R.Dg) (y : J.R.Reply), ∃ z : J.R.Coins, ∀ c, Course.Sight.weight ⟨g, g', [(y, z)]⟩ a c ≠ 0 := by
  obtain ⟨p, X, _, _, -, hN, hf, -, -, all⟩ := joint_flat_met
  refine ⟨p, X, ‹_›, ‹_›, hN, hf, fun Γ n => ?_⟩
  obtain ⟨b, a, U, J, -, -, fits, -, flat, ha, -⟩ := all Γ n
  exact ⟨b, a, U, J, fits, flat, ha, fun _ _ _ => ⟨1, fun _ => by simp [Course.Sight.weight]⟩⟩

end RobustTables.Witness
