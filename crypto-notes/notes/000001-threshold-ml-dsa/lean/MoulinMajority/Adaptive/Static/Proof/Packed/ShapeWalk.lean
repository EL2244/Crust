-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ShapeWalk`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeCount
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeSubs
import MoulinMajority.Adaptive.Static.Proof.Programs.BatchReads
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G}

def coinsLast (K : ℕ) (_ : Submodule Fp Affine) (D : Submodule Fp Affine) (o : ℕ → Option (ℕ → Affine)) : Prop :=
  (∀ i, K ≤ i → o i = none) ∧ ∀ i f, o i = some f → ∀ k, f k ∈ D

theorem fitted_of_masked {c : List (Relation Affine)} {r : List (Fp × Affine)} (hm : ∀ x ∈ c, x.mask ≠ none)
    (hr : r.length = c.length) : List.Forall₂ Fitted c r := by
  induction c generalizing r with
  | nil => cases r with
    | nil => exact .nil
    | cons _ _ => simp at hr
  | cons x c ih => cases r with
    | nil => simp at hr
    | cons y r => exact .cons (fun h => absurd h (hm x (by simp))) (ih (fun x hx => hm x (by simp [hx])) (by simpa using hr))

theorem prog_one : prog t 1 = noiseAndMasks (attemptGroups t) fun g j => out t 4 (3 * polysPerVector t + 764 * g + j) := rfl

variable (F : Facts t) (hc : CoinsProf)
include F hc

theorem reads_walk : ∀ m, 1 ≤ m → m ≤ 7 → ∃ A B, A ≤ plainSub t (place t false (m + 4)) ∧ B ≤ keptSub t (place t true 7) ∧
    (prog t m).Reads (coinsLast (attemptGroups t)) A B := by
  intro m h1 h7
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨plainSub t (place t false 5), keptSub t (place t true 7), le_rfl, le_rfl, ?_⟩
      rw [prog_one]
      refine Prog.reads_coins (attemptGroups t) _ (one_plain _) fun i hi j hj => ?_
      have := out_plain (t := t) (n := 4) (j := 3 * polysPerVector t + 764 * i + j) (by norm_num) (by
        rw [zeroed_4]
        have : 764 * (i + 1) ≤ 764 * attemptGroups t := Nat.mul_le_mul_left _ hi
        omega)
      exact this
    obtain ⟨A, B, hA, hB, hR⟩ := ih (by omega) (by omega)
    have hn : m + 4 ∈ Icc 4 11 := by simp; omega
    obtain ⟨k, hp, -, -⟩ := claims_prof F hc hn
    rw [Nat.add_sub_cancel] at hp
    have hk := (kinds_of F hc).1 (m + 4) (by simp; omega)
    rw [hp] at hR
    set r := (List.range (claimsAt t (m + 4)).length).map fun j => ((0 : Fp), out t (m + 4) j) with hr
    have e : prog t (m + 1) = k r := by rw [prog.eq_2, hp]
    have hf : List.Forall₂ Fitted (claimsAt t (m + 4)) r :=
      fitted_of_masked (fun x hx => by rw [hk x hx]; simp) (by rw [hr]; simp)
    refine ⟨_, _, sup_le (hA.trans (plain_mono (place_mono t false (by omega)))) ?_,
      sup_le hB ?_, by rw [e]; exact hR.2 r hf⟩
    · rw [Submodule.span_le]
      rintro h ⟨z, hz, -, rfl⟩
      have hz2 := List.of_mem_zip hz |>.2
      rw [hr, List.mem_map] at hz2
      obtain ⟨j, hj, hzj⟩ := hz2
      rw [← hzj]
      rw [List.mem_range, claims_len F hc hn, if_neg (by omega), Nat.add_zero] at hj
      have := out_plain (t := t) (n := m + 4) (j := j) (by omega) hj
      rw [show m + 1 + 4 = m + 4 + 1 by omega]
      exact this
    · rw [Submodule.span_le]
      rintro h ⟨z, hz, ⟨b, hb, rfl⟩, rfl⟩
      rw [hk z.1 (List.of_mem_zip hz).1] at hb
      cases hb

theorem claims_read {n : ℕ} (hn : n ∈ Icc 5 11) : ∀ x ∈ claimsAt t n, x.v ∈ plainSub t (place t false n) ∧
    ∀ z ∈ x.pairs, z.1 ∈ plainSub t (place t false n) ∧ z.2 ∈ plainSub t (place t false n) := by
  simp only [Finset.mem_Icc] at hn
  obtain ⟨A, B, hA, -, hR⟩ := reads_walk F hc (n - 4) (by omega) (by omega)
  obtain ⟨k, hp, -, -⟩ := claims_prof F hc (n := n) (by simp; omega)
  rw [hp] at hR
  rw [show n - 4 + 4 = n by omega] at hA
  intro x hx
  obtain ⟨hv, hz⟩ := hR.1 x hx
  exact ⟨hA hv, fun z h => ⟨hA (hz z h).1, hA (hz z h).2⟩⟩
omit F hc in
theorem forall₂_range {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {g : ℕ → β}, (∀ i (hi : i < l.length), R (l[i]) (g i)) →
    List.Forall₂ R l ((List.range l.length).map g)
  | [], _, _ => .nil
  | x :: l, g, h => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    exact .cons (h 0 (by simp)) (forall₂_range fun i hi => h (i + 1) (by simp; omega))

omit hc in
theorem got_kept (γ : ℕ → Broadcast G) {s j : ℕ} (hs : s < t.slots) (hj : j < 244 * attemptGroups t) :
    (got t γ s j).2 ∈ keptSub t (place t true 7) := by
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (one_kept _))
  split_ifs with h
  · exact Submodule.zero_mem _
  · refine F.tie_kept ?_ hs (by rw [place_true_7]; omega)
    rw [tiedOf11]; omega
theorem ends_kept (γ : ℕ → Broadcast G) {s : ℕ} (hs : s < t.slots) {x : Coins} (he : ends t γ s = some x) :
    ∀ i f, x i = some f → ∀ n, f n ∈ keptSub t (place t true 7) := by
  obtain ⟨A, B, -, hB, hR⟩ := reads_walk F hc 7 (by norm_num) le_rfl
  obtain ⟨k, hp, hmask, -⟩ := claims_prof F hc (n := 11) (by simp)
  have hm := (kinds_of F hc).2
  rw [show (11 : ℕ) - 4 = 7 from rfl] at hp
  rw [hp] at hR
  unfold ends at he
  rw [hp] at he
  dsimp only at he
  set r := (List.range (claimsAt t 11).length).map (got t γ s) with hr
  have hlen : (claimsAt t 11).length = 244 * attemptGroups t := by
    rw [claims_len F hc (by simp)]; simp; ring
  have hf : List.Forall₂ Fitted (claimsAt t 11) r := by
    refine forall₂_range fun i hi => ?_
    intro hn
    have hi' : i < 2 * attemptGroups t := by
      have e := congrArg (fun l => l[i]?) hm
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at e
      rw [hn] at e
      by_contra c
      rw [List.getElem?_append_right (by simp; omega)] at e
      have : i - 2 * attemptGroups t < 242 * attemptGroups t := by omega
      simp [this] at e
    show (got t γ s i).2 = (got t γ s i).1 • 1
    simp only [got, if_pos hi', zero_add]
  have hR' := hR.2 r hf
  cases h : k r with
  | done y =>
    rw [h] at he hR'
    simp only [Option.some.injEq] at he
    subst he
    intro i f hi n
    have := hR'.2 i f hi n
    refine (sup_le hB ?_) this
    rw [Submodule.span_le]
    rintro v ⟨z, hz, -, rfl⟩
    have hz2 := (List.of_mem_zip hz).2
    rw [hr, List.mem_map] at hz2
    obtain ⟨j, hj, hzj⟩ := hz2
    rw [← hzj]
    rw [List.mem_range, hlen] at hj
    exact got_kept F γ hs hj
  | fail => rw [h] at he; cases he
  | step c k' => rw [h] at he; cases he
end MoulinMajority.Adaptive.Packed
