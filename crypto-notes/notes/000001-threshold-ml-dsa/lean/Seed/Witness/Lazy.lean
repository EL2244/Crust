import Seed.Proof.LazyMany
/-! # Lazy tables: the notions are not empty, and the rules reach the terms of a bound -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Lazy
open Classical Common Finset Seed.Lz Seed.Keys Seed.Timelock Seed.Setup

abbrev Closed := Prog Empty fun _ => Unit
/-- n + 1 cells of one bit each. -/
abbrev bits (n : ℕ) : Cells (Fin (n + 1) → ZMod 2) := .table (Fin (n + 1)) (.one (ZMod 2))
variable {n c e : ℕ}

/-- A brief program reads at most c cells on the path of d. -/
theorem misses {D β : Type} {cells : Cells D} (d : D) {t : Reader cells Empty (fun _ => Unit) β} (ht : Brief c t) :
    ∃ s : Finset cells.Z, #s ≤ c ∧
      ∀ d', (∀ z ∈ s, cells.get d' z = cells.get d z) → onTable cells d' t = onTable cells d t := by
  induction t generalizing c with
  | ret a => exact ⟨∅, by simp, fun _ _ => rfl⟩
  | draw l k ih => exact ht.1.elim
  | ask x k ih =>
    rcases x with y | z
    · exact y.elim
    · obtain ⟨c, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by have : 1 ≤ c := ht.2.1; omega⟩
      obtain ⟨s, hs, h⟩ := ih (cells.get d z) (c := c) ⟨ht.1 _, ht.2.2 _⟩
      refine ⟨insert z s, (card_insert_le _ _).trans (by omega), fun d' hd => ?_⟩
      show onTable cells d' (k (cells.get d' z)) = onTable cells d (k (cells.get d z))
      rw [hd z (mem_insert_self _ _)]
      exact h d' fun y hy => hd y (mem_insert_of_mem hy)
/-- The sum of all cells is not known after fewer reads than cells. -/
theorem not_reads (h : c ≤ n) : ¬ Reads (bits n) c fun d => (pure (∑ i, d i) : Closed _) := fun ⟨t, ht, e⟩ => by
  obtain ⟨s, hs, hd⟩ := misses (cells := bits n) 0 ht
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), (⟨i, ()⟩ : (bits n).Z) ∉ s := by
    by_contra hc
    have : #(univ : Finset (Fin (n + 1))) ≤ #s := card_le_card_of_injOn (fun i => (⟨i, ()⟩ : (bits n).Z))
      (fun i _ => by_contra fun a => hc ⟨i, a⟩) fun a _ b _ hab => congrArg Sigma.fst hab
    simp at this; omega
  have := hd (Pi.single i 1) fun ⟨j, _⟩ hz => by
    have : j ≠ i := fun e => hi (e ▸ hz)
    show (Pi.single i 1 : Fin (n + 1) → ZMod 2) j = 0
    simp [this]
  rw [← e, ← e] at this
  have h2 : ∑ j, (Pi.single i 1 : Fin (n + 1) → ZMod 2) j = ∑ j, (0 : Fin (n + 1) → ZMod 2) j := by injection this
  simp at h2

/-- The reduction that answers each call by f of its table. -/
def answering (f : (Fin (n + 1) → ZMod 2) → ZMod 2) (𝒜 : Prog Unit (fun _ => ZMod 2) (ZMod 2)) : Closed (ZMod 2) :=
  whole _ >>= fun d => 𝒜.via fun _ => pure (f d)
/-- Puts the sum of all cells in the place of the first. -/
def sumFirst (n : ℕ) : (Fin (n + 1) → ZMod 2) ≃ (Fin (n + 1) → ZMod 2) where
  toFun d := Function.update d 0 (∑ i, d i)
  invFun d := Function.update d 0 (d 0 - ∑ i : Fin n, d i.succ)
  left_inv d := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.sum_univ_succ]
  right_inv d := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.sum_univ_succ]
/-- A reduction that answers by the sum of all cells has the distribution of one that reads one cell, and is not local
with fewer reads than cells. -/
theorem sum_not_local (h : e + (c + e) ≤ n) :
    (∀ 𝒜, (answering (n := n) (∑ i, · i) 𝒜).Same (answering (n := n) (· 0) 𝒜)) ∧
      ¬ Local (bits n) (whole _) (fun _ => c) e (answering (n := n) (∑ i, · i)) := by
  refine ⟨fun 𝒜 => ?_, fun hl => ?_⟩
  · simpa [answering, sumFirst] using Prog.Same.sample_unif_equiv (sumFirst n)
      fun d => (𝒜.via fun _ => pure (d 0) : Closed _)
  · obtain ⟨L, hL, eq⟩ := lazily hl
    refine not_reads h ⟨L.reader (call ()), brief_bind hL.1 fun s => ?_, fun d => ?_⟩
    · rcases s with s | b
      · simp only [Sum.elim_inl, serve_call]
        exact brief_bind (hL.2.1 () s) hL.2.2
      · exact brief_pure b
    · exact congrFun (eq_of_heq (Prog.draw.inj (eq (call ()))).2.2) d

variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop) [Fintype S]
  [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] [Fintype C] [Fintype Lb]
/-- The first IND-CCA term of the lock's bound is the advantage of two brief lazy reductions, one over the other. -/
theorem lock_term {N : ℕ} (hN : ∀ s, #(p.committee s) ≤ N) :
    ∃ (L₁ : Ek → Word × C → Lazy (freshCells Lb C) (Timelock.Call Lb C) Timelock.Call.Reply C (fun _ => Word) Bool Bool)
      (L₂ : Lazy ((gameCells K Y p).prod ((keyCells S V Lb C).prod (.one (Fin 205 → Zp)))) (p.LockCall K Lb C)
        (LockCall.Reply Y) (Timelock.Call Lb C) Timelock.Call.Reply Bool Bool),
      (∀ ek x, (L₁ ek x).Brief (fun _ => 8) 1) ∧
      L₂.Brief (cost (fun | .game y => !isHash y | x => x matches .keys ..) (gameReads V N + 2) 1) 0 ∧ ∀ 𝒜 real,
        cca k (Timelock.toCca k (toTimelock k keyed 𝒜)) real = cca k (fun ek x => (L₁ ek x).run (L₂.run 𝒜)) real := by
  choose L₁ b₁ e₁ using fun ek x => lazily (toCca_lazy (Lb := Lb) k ek x)
  obtain ⟨L₂, b₂, e₂⟩ := lazily (toTimelock_lazy (K := K) (Y := Y) (Lb := Lb) k keyed hN)
  refine ⟨L₁, L₂, b₁, b₂, fun 𝒜 real => ?_⟩
  simp only [cca, odds, fun ek x =>
    (same_run (.refl _) (e₁ ek x _)).trans (run_same (L₁ ek x) (same_run (.refl _) (e₂ 𝒜))) Unit]
end Seed.Witness.Lazy
