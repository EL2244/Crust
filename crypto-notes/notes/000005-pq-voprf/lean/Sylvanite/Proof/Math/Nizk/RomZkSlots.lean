import Sylvanite.Spec.Math.Nizk.RomZkSlots
import Sylvanite.Proof.Math.Nizk.RomZkTrace
import Sylvanite.Proof.Math.Nizk.RomZkSlot
/-! The prover's calls after `h₀` have distinct tags. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
namespace Comp
variable {Q : Type} {R : Q → Type} {α β S : Type} {slot : Q → S}

theorem Slots.weaken {c : Comp Q R α} {A B : Set S} (h : Slots slot c A) (hAB : A ⊆ B) :
    Slots slot c B := by
  induction h generalizing B with
  | pure a A => exact .pure a B
  | query q k A hq _ ih => exact .query q k B (hAB hq) fun r => ih r (Set.sdiff_subset_sdiff_left hAB)

theorem Slots.seq {c : Comp Q R α} {f : α → Comp Q R β} {A B C : Set S} (h : Slots slot c A)
    (hf : ∀ a, Slots slot (f a) B) (hd : ∀ s ∈ A, s ∉ B) (hA : A ⊆ C) (hB : B ⊆ C) :
    Slots slot (c >>= f) C := by
  induction h generalizing C with
  | pure a A => exact (hf a).weaken hB
  | query q k A hq _ ih =>
    refine .query q _ C (hA hq) fun r => ih r (fun s hs => hd s hs.1)
      (Set.sdiff_subset_sdiff_left hA) fun s hs => ⟨hB hs, ?_⟩
    rintro rfl
    exact hd _ hq hs

end Comp

namespace Nizk.Iop
open Sylvanite.Comp (Slots)
variable {St Wit Coins Msg Part Leaf X D : Type} (P : Iop St Wit Coins Msg Part Leaf X)

theorem slots_leaves (f : ℕ → Leaf) (n : ℕ) :
    Slots slotOf ((List.range n).mapM fun x => (romOracle (St := St) (Msg := Msg) (D := D)
      (X := X)).hash (.leaf (2 ^ P.logN + x) (f x)))
      {s | ∃ i, s = .tree i ∧ 2 ^ P.logN ≤ i ∧ i < 2 ^ P.logN + n} := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    rw [List.range_succ, List.mapM_append]
    refine ih.seq (B := {.tree (2 ^ P.logN + n)}) (fun a => ?_) ?_ ?_ ?_
    · simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
      exact .query _ _ _ rfl fun _ => .pure _ _
    · rintro _ ⟨i, rfl, h1, h2⟩ h; cases h; omega
    · rintro _ ⟨i, rfl, h1, h2⟩; exact ⟨i, rfl, h1, by omega⟩
    · rintro _ rfl; exact ⟨_, rfl, by omega, by omega⟩

theorem slots_build (ds : ℕ → D) :
    Slots slotOf (Merkle.build (fun i a b => (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)
      (X := X)).hash (.node i a b)) P.logN ds) {s | ∃ i, s = .tree i ∧ i < 2 ^ P.logN} := by
  have key : ∀ k, k ≤ 2 ^ P.logN - 1 → ∀ u₀ : ℕ → D,
      Slots slotOf ((List.range k).foldlM (m := Comp _ (Ans St Msg Leaf D X))
        (fun (u : ℕ → D) k => do
          let i := 2 ^ P.logN - 1 - k
          let d ← (romOracle (St := St) (Msg := Msg) (Leaf := Leaf) (X := X)).hash
            (.node i (u (2 * i)) (u (2 * i + 1)))
          pure (Function.update u i d)) u₀)
        {s | ∃ i, s = .tree i ∧ 2 ^ P.logN - k ≤ i ∧ i < 2 ^ P.logN} := by
    intro k
    induction k with
    | zero => exact fun _ _ => .pure _ _
    | succ k ih =>
      intro hk u₀
      rw [List.range_succ, List.foldlM_append]
      refine (ih (by omega) u₀).seq (B := {.tree (2 ^ P.logN - 1 - k)}) (fun a => ?_) ?_ ?_ ?_
      · exact .query _ _ _ rfl fun _ => .pure _ _
      · rintro _ ⟨i, rfl, h1, h2⟩ h; cases h; omega
      · rintro _ ⟨i, rfl, h1, h2⟩; exact ⟨i, rfl, by omega, h2⟩
      · rintro _ rfl; exact ⟨_, rfl, by omega, by omega⟩
  exact (key _ le_rfl _).weaken (by rintro _ ⟨i, h, _, h2⟩; exact ⟨i, h, h2⟩)

theorem slots_rounds (st w c) (r : ℕ) (h : D) (ms : List Msg) (xs : List X) :
    Slots slotOf (P.rounds romOracle st w c r h ms xs)
      {s | ∃ i, xs.length ≤ i ∧ i < xs.length + r ∧ (s = .chal i ∨ s = .chain (i + 1))} := by
  induction r generalizing h ms xs with
  | zero => exact .pure _ _
  | succ r ih =>
    refine .query _ _ _ ⟨xs.length, le_rfl, by omega, .inl rfl⟩ fun x => ?_
    show Slots slotOf (if P.ok st (ms ++ [P.msg st w c (xs ++ [x])]) (xs ++ [x]) then
      romOracle.hash (.absorb xs.length h (P.msg st w c (xs ++ [x]))) >>= fun h' =>
        P.rounds romOracle st w c r h' (ms ++ [P.msg st w c (xs ++ [x])]) (xs ++ [x])
      else pure none) _
    split_ifs
    · refine .query _ _ _ ⟨⟨xs.length, le_rfl, by omega, .inr rfl⟩, by simp [slotOf]⟩ fun h' =>
        (ih h' _ _).weaken ?_
      rintro s ⟨i, h1, h2, h3⟩
      simp only [List.length_append, List.length_singleton] at h1 h2
      refine ⟨⟨⟨i, by omega, by omega, h3⟩, ?_⟩, ?_⟩ <;>
        rcases h3 with rfl | rfl <;> simp [slotOf] <;> omega
    · exact .pure _ _

theorem slots_findNonce (h : D) (r s₀ : ℕ) :
    Slots slotOf (P.findNonce (romOracle (St := St) (Msg := Msg) (Leaf := Leaf)) h r s₀)
      {s | ∃ i, s₀ ≤ i ∧ i < s₀ + r ∧ s = .nonce i} := by
  induction r generalizing s₀ with
  | zero => exact .pure _ _
  | succ r ih =>
    refine .query _ _ _ ⟨s₀, le_rfl, by omega, rfl⟩ fun x => ?_
    show Slots slotOf (if P.grind x then pure (some (s₀, x)) else
      P.findNonce romOracle h r (s₀ + 1)) _
    split_ifs
    · exact .pure _ _
    · refine (ih _).weaken ?_
      rintro s ⟨i, h1, h2, rfl⟩
      exact ⟨⟨i, by omega, by omega, rfl⟩, by simp [slotOf]; omega⟩

variable [Inhabited D] [Inhabited X]

theorem slots_body (st w c) (h₀ : D) : Slots slotOf (P.body st w c h₀) P.slots := by
  refine (P.slots_leaves _ _).seq (B := {s | s ∈ P.slots ∧ ∀ i, s = .tree i → i < 2 ^ P.logN})
    (fun ds => ?_) ?_ ?_ fun _ h => h.1
  · refine (P.slots_build _).seq (B := {s | s ∈ P.slots ∧ ∀ i, s ≠ .tree i}) (fun tr => ?_) ?_ ?_
      fun _ h => ⟨h.1, fun i hi => absurd hi (h.2 i)⟩
    · refine .query _ _ _ ⟨by simp [slots, slotOf], by simp [slotOf]⟩ fun h₁ => ?_
      refine (P.slots_rounds st w c P.n h₁ [] []).seq
        (B := {s | ∃ i, 0 ≤ i ∧ i < 0 + P.maxNonce ∧ s = .nonce i}) (fun o => ?_) ?_ ?_ ?_
      · rcases o with _ | ⟨h, ms, xs⟩
        · exact .pure _ _
        · refine (P.slots_findNonce h _ 0).seq (B := ∅) (fun o => ?_) (by simp) le_rfl (by simp)
          rcases o with _ | ⟨s, x⟩
          · exact .pure _ _
          · dsimp only
            split <;> exact .pure _ _
      · rintro s ⟨i, -, -, rfl | rfl⟩ <;> simp
      · rintro s ⟨i, -, h, rfl | rfl⟩ <;> simp [slots, slotOf] at h ⊢ <;> omega
      · rintro s ⟨i, -, h, rfl⟩; simp [slots, slotOf] at h ⊢; omega
    · rintro _ ⟨i, rfl, h⟩ h'; exact h'.2 i rfl
    · rintro _ ⟨i, rfl, h⟩
      exact ⟨by simp only [slots, Set.mem_ofPred_eq]; omega, fun j hj => by cases hj; exact h⟩
  · rintro _ ⟨i, rfl, h1, h2⟩ h
    have := h.2 i rfl; omega
  · rintro _ ⟨i, rfl, h1, h2⟩
    simp only [slots, Set.mem_ofPred_eq]; omega

end Nizk.Iop
end Sylvanite
