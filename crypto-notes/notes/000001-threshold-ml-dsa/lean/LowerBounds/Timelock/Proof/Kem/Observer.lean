import LowerBounds.Timelock.Proof.Kem.Wrap
/-! The observer as a program, with its calls counted. -/

namespace LowerBounds.Timelock.Kem

open Finset LowerBounds.Timelock LowerBounds.Timelock.Count
open scoped Classical

variable {K Pb Rho Ct Sk Adv Rel Θs Msg Rw Wr O O' Q Y : Type*}

theorem run_mapT (H : Q → Y) (f : O → O') (P : Tree Q Y O) : Tree.run H (mapT f P) = f (Tree.run H P) := by
  simp only [mapT, run_bind, Tree.run]
theorem calls_mapT (H : Q → Y) (f : O → O') (P : Tree Q Y O) : Tree.calls H (mapT f P) = Tree.calls H P := by
  simp only [mapT, calls_bind, Tree.calls, List.append_nil]
theorem AtMost.mapT {f : O → O'} {P : Tree Q Y O} {n : ℕ} (h : AtMost P n) : AtMost (mapT f P) n :=
  AtMost.bind (b := 0) h fun _ => trivial



theorem encapsAll_run (Γ : K → Pb) (θ : Encaps Pb Rho Ct Sk) (ρ : Pb → Rho) : ∀ (l : List Pb) (acc),
    Tree.run (answer Γ θ) (encapsAll (K := K) ρ l acc) = (fun ek => if ek ∈ l then some (θ.1 ek (ρ ek)) else acc.1 ek,
      fun ek => if ek ∈ l then some (θ.2 ek (ρ ek)) else acc.2 ek)
  | [], acc => by simp [encapsAll, Tree.run]
  | e :: l, acc => by
    simp only [encapsAll, Tree.run, answer, encapsAll_run Γ θ ρ l, ctOf, keyOf]
    refine Prod.ext (funext fun ek => ?_) (funext fun ek => ?_) <;> by_cases h1 : ek ∈ l <;> by_cases h2 : ek = e <;>
      simp [h1, h2, Function.update_of_ne]

theorem encapsAll_dep (ρ : Pb → Rho) : ∀ (l : List Pb) (acc : (Pb → Option Ct) × (Pb → Option Sk)),
    AtMost (encapsAll (K := K) ρ l acc) (2 * l.length)
  | [], _ => trivial
  | _ :: l, _ => ⟨by simp, fun _ => ⟨by simp; omega, fun _ => (encapsAll_dep ρ l _).mono (by simp; omega)⟩⟩


theorem recording_run (H : Query K Pb Rho Ct → Y) : ∀ P : Tree (Query K Pb Rho Ct) Y O,
    Tree.run H (recording P) = (Tree.run H P, xs (Tree.calls H P))
  | .ret _ => rfl
  | .ask q k => by
    simp only [recording, Tree.run, run_mapT, recording_run H (k (H q)), Tree.calls, xs, List.filterMap_cons]
    cases xOf q <;> rfl

theorem recording_dep : ∀ {P : Tree (Query K Pb Rho Ct) Y O} {n : ℕ}, AtMost P n → AtMost (recording P) n
  | .ret _, _, _ => trivial
  | .ask _ _, _, h => ⟨h.1, fun a => (recording_dep (h.2 a)).mapT⟩


theorem inTurn_run (H : Q → Y) : ∀ ts : List (Tree Q Y (List K)), Tree.run H (inTurn ts) = (ts.map (Tree.run H)).flatten
  | [] => rfl
  | T :: ts => by simp only [inTurn, run_bind, run_mapT, inTurn_run H ts, List.map_cons, List.flatten_cons]

theorem inTurn_dep (b : ℕ) : ∀ ts : List (Tree Q Y (List K)), (∀ T ∈ ts, AtMost T b) → AtMost (inTurn ts) (ts.length * b)
  | [], _ => trivial
  | T :: ts, h => (AtMost.bind (h T (by simp)) fun _ => (inTurn_dep b ts fun T' hT => h T' (by simp [hT])).mapT).mono
      (by rw [List.length_cons, Nat.succ_mul]; omega)


theorem keyPairs_run (Γ : K → Pb) (θ : Encaps Pb Rho Ct Sk) : ∀ l : List K,
    Tree.run (answer Γ θ) (keyPairs l) = l.map fun x => (x, Γ x)
  | [] => rfl
  | x :: l => by simp only [keyPairs, Tree.run, answer, run_mapT, keyPairs_run Γ θ l, List.map_cons]

theorem keyPairs_dep : ∀ l : List K, AtMost (keyPairs (Pb := Pb) (Rho := Rho) (Ct := Ct) (Sk := Sk) l) l.length
  | [] => trivial
  | _ :: l => ⟨by simp, fun _ => by simpa using (keyPairs_dep l).mapT⟩



theorem decapsAll_dep (tb : List (K × Pb)) (cts : Pb → Option Ct) : ∀ (l : List Pb) (acc : Pb → Option Sk),
    AtMost (decapsAll (Rho := Rho) tb cts l acc) l.length
  | [], _ => trivial
  | ek :: l, acc => by
    unfold decapsAll
    split
    · exact ⟨by simp, fun _ => by simpa using decapsAll_dep tb cts l _⟩
    · exact (decapsAll_dep tb cts l acc).mono (by simp)

theorem decapsAll_run (Γ : K → Pb) (θ : Encaps Pb Rho Ct Sk) (ρ : Pb → Rho) (xl : List K) (cts : Pb → Option Ct) :
    ∀ (l : List Pb) (acc : Pb → Option Sk), (∀ ek ∈ l, cts ek = some (θ.1 ek (ρ ek))) →
      Tree.run (answer Γ θ) (decapsAll (xl.map fun x => (x, Γ x)) cts l acc) =
        fun ek => if ek ∈ l ∧ ∃ x ∈ xl, Γ x = ek then some (θ.2 ek (ρ ek)) else acc ek
  | [], acc, _ => by funext ek; simp [decapsAll, Tree.run]
  | e :: l, acc, h => by
    have he := h e (by simp)
    have ih := fun acc => decapsAll_run Γ θ ρ xl cts l acc fun ek hek => h ek (by simp [hek])
    rcases hf : pairFor (xl.map fun x => (x, Γ x)) e with _ | t
    · have hn : ¬ ∃ x ∈ xl, Γ x = e := by
        rintro ⟨x, hx, rfl⟩
        have := List.find?_eq_none.1 hf (x, Γ x) (List.mem_map.2 ⟨x, hx, rfl⟩); simp at this
      simp only [decapsAll, hf, ih]
      funext ek
      by_cases h2 : ek = e
      · subst h2; simp [hn]
      · simp [h2]
    · have ht := List.find?_some hf
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
      have hx2 : Γ x = e := by simpa using ht
      simp only [decapsAll, hf, he, Tree.run, answer, hx2, decaps_enc, keyOf, ih]
      funext ek
      by_cases h2 : ek = e
      · subst h2; have : ∃ x ∈ xl, Γ x = ek := ⟨x, hx, hx2⟩; simp [this]
      · simp [h2, Function.update_of_ne h2]

namespace Scheme
variable (Z : Scheme K Pb Rho Ct Sk Adv Rel Θs Msg Rw Wr)



theorem idx_len (R m v : ℕ) (hv : v ≤ R) : (idx R m v).length ≤ (R - 1) * m := by
  rw [idx, length_toList, card_product, card_univ, Fintype.card_fin]
  refine Nat.mul_le_mul_right _ ?_
  have := card_le_card_of_injOn (s := univ.filter fun j : Fin (R + 1) => 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ v - 1) (t := Icc 1 (R - 1))
    Fin.val (fun j hj => by simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj; simp; omega)
    Fin.val_injective.injOn
  simpa using this


theorem test_dep (k Td : ℕ) (hk : ∀ v p out, (Z.keys v p out).length ≤ k) (hD : ∀ v p rs l ct, AtMost (Z.decrypt v p rs l ct) Td)
    (j p rs out c) : AtMost (Z.test j p rs out c) (2 * k + Td) :=
  AtMost.bind ((encapsAll_dep _ _ _).mono (by have := hk j p out; omega)) fun _ => (recording_dep (hD _ _ _ _ _)).mapT

theorem observer_dep (k Td qA R m v : ℕ) (hk : ∀ v p out, (Z.keys v p out).length ≤ k) (hD : ∀ v p rs l ct, AtMost (Z.decrypt v p rs l ct) Td)
    (hA : ∀ p, AtMost (Z.derive p) qA) (hv : v ≤ R) (hR : 1 ≤ R) (hm : 1 ≤ m) (cs p rs ct) :
    AtMost (Z.observer R m v (qA + (R - 1) * m * Td) cs p rs ct) (2 * (qA + R * m * (2 * k + Td))) := by
  have h := AtMost.bind (recording_dep (hA p)) fun r0 : List Pb × List K => AtMost.bind
    ((inTurn_dep (2 * k + Td) ((idx R m v).map fun ji => Z.test ji.1 p rs r0.1 (cs ji.1 ji.2)) fun T hT => by
      obtain ⟨ji, -, rfl⟩ := List.mem_map.1 hT; exact Z.test_dep k Td hk hD _ _ _ _ _).mono (n' := (R - 1) * m * (2 * k + Td))
      (Nat.mul_le_mul_right _ (by rw [List.length_map]; exact idx_len R m v hv))) fun xl =>
    AtMost.bind ((keyPairs_dep ((r0.2 ++ xl).take (qA + (R - 1) * m * Td))).mono (n' := qA + (R - 1) * m * Td) (List.length_take_le _ _)) fun tb =>
      ((decapsAll_dep tb ct.1 (Z.keys v p r0.1) fun _ => none).mono (hk v p r0.1)).mapT (f := Z.unwrap v p (Z.keys v p r0.1) ct.1 ct.2)
  refine h.mono ?_
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (R' * m * k), Nat.zero_le (m * Td), Nat.zero_le (R' * m * Td), Nat.mul_le_mul_right k hm]
end Scheme

end LowerBounds.Timelock.Kem
