import Sponge.FiveGamesA
import Oracle.GenBaseA
/-! The simulator keeps short paths and asks for short strings. -/
namespace Threshold.Sponge.Five
open Skel

theorem short_of (d : Dom) (M : Bytes) : M.length < 168 * ((padded d M).length / rate d M + 1) := by
  have k : ∀ r s (N : Bytes), 0 < r → 0 < s ∧ s < 128 → (Keccak.pad r s N).length / r = N.length / r + 1 := fun r s N h g => by
    rw [length_pad h g, Nat.mul_div_cancel _ h]
  by_cases h : d = .shake128 ∧ 168 ≤ M.length
  · rw [(rate_long h).2, k _ _ _ (rate_pos' d M) (by decide), (rate_long h).1, List.length_drop]
    split <;> omega
  · rw [(rate_plain h).1, (rate_plain h).2]
    cases d <;> simp only [Sponge.padded, Sponge.rate] <;> rw [k _ _ _ (by decide) (by decide)] <;> (try rw [List.length_append]) <;> omega
theorem ends_map {Q A α β : Type} {P : β → Prop} {f : α → β} (h : ∀ a, P (f a)) (T : Prog Q A α) : Ends P (T.map f) := by
  induction T with
  | ret a => exact h a
  | ask q k ih => exact ih
  | coin d k ih => exact fun b _ => ih b
theorem step_brief (L : Nat) (s p) : Ends (fun r => ∀ n ∈ r.2.nodes, n ∈ s.nodes ∨ n.2.length ≤ L) (step L s p) ∧
    (step L s p).Budget (fun x => if x.2.1.length < 168 * (L + 1) ∧ x.2.2 < 3 * L + 4 then 0 else 1) 0 := by
  obtain ⟨_ | _, x⟩ := p <;> rw [step] <;> split
  · exact ⟨fun _ => .inl, trivial⟩
  · exact ⟨fun _ _ _ => .inl, fun _ _ => trivial⟩
  · exact ⟨fun _ => .inl, trivial⟩
  · cases e : capped L s x with
    | none => exact ⟨fun _ _ _ => .inl, fun _ _ => trivial⟩
    | some q =>
      have l : q.length ≤ L := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
      refine ⟨fun u _ => ends_map (fun _ => List.forall_mem_cons.2 ⟨.inr l, fun _ => .inl⟩) _, fun u _ => Orc.budget_map ?_ _⟩
      rcases z : parse q with _ | ⟨d, M, i⟩
      · trivial
      rw [← path_parse z, path_length] at l
      refine Orc.budget_map ((LazyTools.budget_mapM_mem (k := 0) _ fun j hj => ?_).mono (Nat.le_of_eq (Nat.zero_mul _))) _
      have a := short_of d M
      have b := Nat.mul_le_mul_right i (rate_le d M).2.1
      have c := (List.mem_range'_1.1 hj).2
      exact ⟨Nat.le_of_eq (if_pos ⟨by dsimp only; omega, by dsimp only; omega⟩), fun _ => trivial⟩
theorem lift_free {C R α : Type} {xof : XQ → C} {get : R → Option E2E.Y} {c : C → Nat} {d : XQ → Nat} (h : ∀ x, d x = 0 → c (xof x) = 0)
    {T : Orc α} (hT : T.Budget d 0) : (lift xof get T).Budget c 0 := by
  induction T with
  | ret a => trivial
  | coin e k ih => exact fun x hx => ih x (hT x hx)
  | ask p k ih =>
    rw [lift]
    refine ⟨Nat.le_of_eq (h p (Nat.le_zero.1 hT.1)), fun a => ?_⟩
    dsimp only
    split
    · exact (ih _ ((hT.2 _).mono (Nat.sub_le ..))).mono (Nat.zero_le _)
    · exact fun x _ => x.elim
theorem brief (L : Nat) : Brief L := ⟨fun s p => (step_brief L s p).1, fun xof get T A c q k h hq hk => by
  refine Orc.budget_map ((via_budget (c := c) (c' := c) (b := 0) (fun _ _ => ?_) (fun s p => ?_) A hk hq _).mono (by omega)) _
  · exact ⟨Nat.le_refl _, fun _ => trivial⟩
  · exact Orc.budget_map (lift_free (fun x e => h x (Classical.not_not.1 fun n => by rw [if_neg n] at e; cases e)) (step_brief L s p).2) _⟩
end Threshold.Sponge.Five
