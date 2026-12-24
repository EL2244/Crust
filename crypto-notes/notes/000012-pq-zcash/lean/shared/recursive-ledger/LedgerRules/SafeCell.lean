import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
/-! Cells of one bundle, abstractly: the value ring, the root automaton, tiling by ranges. -/
namespace LedgerRules.Safe
open List

theorem sum_chain (sI sO d : Nat → Int) (c : Nat) (step : ∀ j ≤ c, (sO j - sI j - d j) % 2 ^ 64 = 0)
    (link : ∀ j < c, sI (j + 1) = sO j) : (sO c - sI 0 - ((range (c + 1)).map d).sum) % 2 ^ 64 = 0 := by
  induction c with
  | zero => simpa using step 0 (Nat.le_refl _)
  | succ c ih =>
    have a := ih (fun j h => step j (by omega)) (fun j h => link j (by omega))
    have b := step (c + 1) (Nat.le_refl _)
    rw [link c (by omega)] at b
    rw [range_succ, map_append, sum_append]; simp only [map_cons, map_nil, sum_cons, sum_nil]; omega

theorem roots_good {W : Type} (G : W → Prop) (rho : Nat → W) (owed : Nat → Bool) (c : Nat)
    (up : ∀ j ≤ c, owed j = false → G (rho j) ∨ ∃ i, j = i + 1 ∧ owed i = false ∧ rho j = rho i)
    (down : ∀ j < c, owed j = true → rho (j + 1) = rho j) (last : owed c = false) : ∀ j ≤ c, G (rho j) := by
  have u : ∀ j ≤ c, owed j = false → G (rho j) := by
    intro j; induction j with
    | zero => intro a b; rcases up 0 a b with h | ⟨_, h, _⟩; exact h; omega
    | succ j ih =>
      intro a b; rcases up _ a b with h | ⟨i, h, e, r⟩; exact h
      cases h; rw [r]; exact ih (by omega) e
  intro j hj
  induction hk : c - j generalizing j with
  | zero => exact u j hj (by rw [show j = c by omega]; exact last)
  | succ k ih =>
    cases e : owed j with
    | false => exact u j hj e
    | true => rw [← down j (by omega) e]; exact ih (j + 1) (by omega) (by omega)

theorem subperm_flatMap {α β : Type} {J R : List α} (f : α → List β) (h : J <+~ R) : J.flatMap f <+~ R.flatMap f := by
  obtain ⟨l, p, s⟩ := h
  refine ⟨l.flatMap f, p.flatMap_right f, ?_⟩
  clear p; induction s with
  | slnil => exact .slnil
  | cons a _ ih => rw [flatMap_cons]; exact ih.trans (sublist_append_right ..)
  | cons_cons a _ ih => rw [flatMap_cons, flatMap_cons]; exact ih.append_left _

/-- From ranges that are equal or disjoint, a sublist of disjoint ranges with the same union. -/
theorem tile {ρ : Type} (r : ρ → List Nat) (R : List ρ) (nd : ∀ a ∈ R, (r a).Nodup)
    (h : ∀ a ∈ R, ∀ b ∈ R, ∀ j ∈ r a, j ∈ r b → r a = r b) :
    ∃ Ds, Ds <+ R ∧ (Ds.flatMap r).Nodup ∧ ∀ a ∈ R, ∀ j ∈ r a, j ∈ Ds.flatMap r := by
  induction R with
  | nil => exact ⟨[], .slnil, by simp, by simp⟩
  | cons a R ih =>
    obtain ⟨Ds, s, n, c⟩ := ih (fun b hb => nd b (.tail _ hb)) fun b hb d hd => h b (.tail _ hb) d (.tail _ hd)
    by_cases e : ∃ j ∈ r a, j ∈ Ds.flatMap r
    · obtain ⟨j, ja, jd⟩ := e
      obtain ⟨b, hb, jb⟩ := mem_flatMap.1 jd
      refine ⟨Ds, s.cons a, n, fun x hx i hi => ?_⟩
      rcases mem_cons.1 hx with rfl | hx
      · exact mem_flatMap.2 ⟨b, hb, h x (.head _) b (.tail _ (s.subset hb)) j ja jb ▸ hi⟩
      · exact c x hx i hi
    · refine ⟨a :: Ds, s.cons_cons a, ?_, fun x hx i hi => ?_⟩
      · rw [flatMap_cons]; exact nodup_append.2 ⟨nd a (.head _), n, fun i hi k hk q => e ⟨i, hi, q ▸ hk⟩⟩
      · rw [flatMap_cons, mem_append]
        exact (mem_cons.1 hx).imp (fun (q : x = a) => q ▸ hi) fun q => c x q i hi

theorem one_holds {ρ : Type} (r : ρ → List Nat) (p : ρ → Bool) (j : Nat) (Ds : List ρ) (n : (Ds.flatMap r).Nodup)
    (h : ∀ a ∈ Ds, p a = true → j ∈ r a) : (Ds.filter p).length ≤ 1 := by
  induction Ds with
  | nil => simp
  | cons a Ds ih =>
    rw [flatMap_cons, nodup_append] at n
    have ih := ih n.2.1 fun b hb => h b (.tail _ hb)
    rw [filter_cons]; split
    · next e =>
      have : Ds.filter p = [] := filter_eq_nil_iff.2 fun b hb q =>
        n.2.2 j (h a (.head _) e) j (mem_flatMap.2 ⟨b, hb, h b (.tail _ hb) q⟩) rfl
      simp [this]
    · exact ih
end LedgerRules.Safe
