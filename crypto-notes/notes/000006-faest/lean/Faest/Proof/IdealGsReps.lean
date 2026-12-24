import Faest.Proof.IdealGsBase
/-! Values that repeat an earlier value. -/
namespace Faest.Ideal.Gs.Ev
open Prog hiding pure bind
variable {κ n : Nat} {ι V : Type} [DecidableEq V]

/-- Entries of the second list that are in the first or occur earlier. -/
def reps : List V → List V → Nat
  | _, [] => 0
  | acc, v :: vs => (if v ∈ acc then 1 else 0) + reps (v :: acc) vs

theorem le_reps (l acc A : List V) (hA : A.Nodup) (h1 : ∀ a ∈ A, a ∈ acc ∧ a ∈ l)
    (h2 : ∀ x ∈ l, x ∉ acc → 2 ≤ l.count x) : l.length + A.length ≤ 2 * reps acc l := by
  induction l generalizing acc A with
  | nil =>
    cases A with
    | nil => simp
    | cons a A => exact nomatch (h1 a (List.mem_cons_self ..)).2
  | cons v vs ih =>
    have h2' : ∀ x ∈ vs, x ∉ v :: acc → 2 ≤ vs.count x := fun x hx hn => by
      have := h2 x (List.mem_cons_of_mem _ hx) fun h => hn (List.mem_cons_of_mem _ h)
      have hne : v ≠ x := fun h => hn (h ▸ List.mem_cons_self ..)
      rwa [List.count_cons_of_ne hne] at this
    simp only [reps, List.length_cons]
    split
    · have := ih (v :: acc) (A.erase v) (hA.erase v) (fun a ha => by
        have ha' := (hA.mem_erase_iff).1 ha
        exact ⟨List.mem_cons_of_mem _ (h1 a ha'.2).1, (List.mem_cons.1 (h1 a ha'.2).2).resolve_left ha'.1⟩) h2'
      have := List.length_erase (l := A) (a := v)
      split at this <;> omega
    · rename_i hv
      have := ih (v :: acc) (v :: A) (List.nodup_cons.2 ⟨fun h => hv (h1 v h).1, hA⟩) (fun a ha => by
        rcases List.mem_cons.1 ha with rfl | ha
        · have := h2 a (List.mem_cons_self ..) hv
          rw [List.count_cons_self] at this
          exact ⟨List.mem_cons_self .., List.count_pos_iff.1 (by omega)⟩
        · refine ⟨List.mem_cons_of_mem _ (h1 a ha).1, (List.mem_cons.1 (h1 a ha).2).resolve_left fun h => hv ?_⟩
          exact h ▸ (h1 a ha).1) h2'
      simp only [List.length_cons] at this
      omega

theorem le_reps_of_even {l : List V} (h : ∀ x, l.count x % 2 = 0) : l.length ≤ 2 * reps [] l :=
  le_reps l [] [] List.nodup_nil (fun _ h => nomatch h) fun x hx _ => by
    have := h x; have := List.count_pos_iff.2 hx; omega

theorem reps_moment {P : List (BitVec n)} {m : Nat} (hm : P.length ≤ m) (hn : m < 2 ^ n)
    (key : ι → BitVec κ) (Q : ι → List (BitVec n)) (ψ : ι → List (BitVec n) → V) {N : Nat} {γ p z : Rat} (hz : 1 ≤ z)
    (p0 : 0 ≤ p) (γ0 : 0 ≤ γ) (js : List ι)
    (hQ : ∀ j ∈ js, (Q j).Nodup ∧ (∀ x ∈ Q j, x ∈ P) ∧ (2 ^ n / (2 ^ n - m)) ^ (Q j).length ≤ γ ∧
      ∀ acc : List V, acc.length ≤ N →
        (mapList (fun _ => bits n) (Q j) : Prog Sig.empty _).expect (fun l => ind (ψ j l ∈ acc)) ≤ p)
    (hd : js.Pairwise fun i j => ∀ x ∈ Q i, x ∉ Q j) {t : Tab κ n} (h : WF t) (hP : Within t P)
    (hf : ∀ e ∈ t, ∀ j ∈ js, e.x ∉ Q j) (acc : List V) (hN : acc.length + js.length ≤ N) :
    cexp t (fun E => z ^ reps acc (js.map fun j => ψ j ((Q j).map (E.enc (key j))))) ≤
      (1 + (z - 1) * γ * p) ^ js.length := by
  have c0 : 0 ≤ 1 + (z - 1) * γ * p := by
    have := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ z - 1 by grind) γ0) p0; grind
  induction js generalizing t acc with
  | nil => simp only [List.map_nil, reps, Rat.pow_zero, cexp_const h, List.length_nil]; exact Rat.le_refl
  | cons j js ih =>
    have hk := List.pairwise_cons.1 hd
    obtain ⟨q1, q2, q3, q4⟩ := hQ j (List.mem_cons_self ..)
    have w0 (l) : 0 ≤ 1 + (z - 1) * ind (ψ j l ∈ acc) := by
      have := Rat.mul_nonneg (show 0 ≤ z - 1 by grind) (ind_nonneg (ψ j l ∈ acc)); grind
    have e1 : (fun E : Cipher κ n => z ^ reps acc ((j :: js).map fun j => ψ j ((Q j).map (E.enc (key j))))) = fun E =>
        (fun l (E : Cipher κ n) => (1 + (z - 1) * ind (ψ j l ∈ acc)) *
          z ^ reps (ψ j l :: acc) (js.map fun j => ψ j ((Q j).map (E.enc (key j))))) ((Q j).map (E.enc (key j))) E := by
      funext E
      simp only [List.map_cons, reps]
      split
      · rename_i hA; rw [ind_true hA, Nat.add_comm, Rat.pow_succ]; grind
      · rename_i hA; rw [ind_false hA, Nat.zero_add]; grind
    have e2 := cexp_reveal h (key j) (Q j) fun l _ => 1 + (z - 1) * ind (ψ j l ∈ acc)
    have cp := Rat.pow_nonneg (n := js.length) c0
    simp only [List.length_cons] at hN
    rw [e1, cexp_reveal h (key j) (Q j) fun l (E : Cipher κ n) => (1 + (z - 1) * ind (ψ j l ∈ acc)) *
          z ^ reps (ψ j l :: acc) (js.map fun j => ψ j ((Q j).map (E.enc (key j))))]
    refine Rat.le_trans (expect_mono_on (all_reveal h (key j) (Q j)) (g := fun r => (1 + (z - 1) * γ * p) ^ js.length *
      cexp r.2 fun _ => 1 + (z - 1) * ind (ψ j r.1 ∈ acc)) fun r ⟨hw, _, u, hu, _, hu'⟩ => ?_) ?_
    · rw [cexp_mul_left, cexp_const hw, Rat.mul_comm]
      refine Rat.mul_le_mul_of_nonneg_right (ih (fun i hi => hQ i (List.mem_cons_of_mem _ hi)) hk.2 hw
        (fun e he => ?_) (fun e he i hi => ?_) _ (by simp only [List.length_cons]; omega)) (w0 _)
      · rw [hu] at he
        rcases List.mem_append.1 he with he | he
        · exact q2 _ (hu' e he).2
        · exact hP e he
      · rw [hu] at he
        rcases List.mem_append.1 he with he | he
        · exact hk.1 i hi _ (hu' e he).2
        · exact hf e he i (List.mem_cons_of_mem _ hi)
    · rw [expect_mul_left, ← e2, cexp_add, cexp_mul_left, cexp_const h, List.length_cons, Rat.pow_succ]
      refine Rat.mul_le_mul_of_nonneg_left ?_ cp
      have w := cexp_win h hP hm hn (U := (Q j).map fun x => (key j, x))
        (nodup_map_of_inj q1 fun a b h => (Prod.mk.inj h).2)
        (fun u hu => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu; exact q2 x hx)
        (fun e he hm => by
          obtain ⟨x, hx, h'⟩ := List.mem_map.1 hm
          exact hf e he j (List.mem_cons_self ..) ((Prod.mk.inj h').2 ▸ hx))
        (F := fun l => ind (ψ j l ∈ acc)) fun _ => ind_nonneg _
      simp only [List.map_map, List.length_map, mapList_const_map, Function.comp_def] at w
      have w2 := Rat.le_trans w (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right q3 (expect_nonneg _ fun _ => ind_nonneg _))
        (Rat.mul_le_mul_of_nonneg_left (q4 acc (by omega)) γ0))
      have := Rat.mul_le_mul_of_nonneg_left w2 (show 0 ≤ z - 1 by grind)
      grind

end Faest.Ideal.Gs.Ev
