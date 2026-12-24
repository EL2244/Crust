import SeedEngine.Proof.Game.Tape
/-! A true reply reads no piece of an opened coin but its own, and a bound along a run in the mean over fresh pieces. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen]

/-- The world with other pieces of the opened coins. -/
def recoin (W : G.World) (k : G.Sets → Bool → G.K.Λ) : G.World := ⟨W.toHand, fun U => { W.side U with coin := k U }⟩

section Free
variable (P : G.Program) (W : G.World) (k : G.Sets → Bool → G.K.Λ) (v : G.Seen)

theorem listed_recoin (x : G.Priv) (d : G.Replies) (z : ℕ → G.K.Λ) (y : G.Spot) :
    P.listed (recoin W k) x v d z y = P.listed W x v d z y := by cases y <;> rfl

theorem prods_recoin (c : G.Rg) (o : Option G.H) (l : G.Line) :
    (P.row c o (recoin W k) v l).prods = (P.row c o W v l).prods := by
  cases l with
  | place p => rfl
  | claim n => rfl
  | coin b => cases c <;> rfl
  | layer j i => cases c <;> rfl
  | leaves j => cases c <;> rfl

theorem entries_recoin (c : G.Rg) (o : Option G.H) : P.entries c o (recoin W k) v = P.entries c o W v := by
  funext s
  simp only [Program.entries, prods_recoin]

theorem folded_recoin (c : G.Rg) (o : Option G.H) (i : ℕ) :
    (P.folded c o (recoin W k) v i).X = (P.folded c o W v i).X ∧ (P.folded c o (recoin W k) v i).Y = (P.folded c o W v i).Y := by
  induction i with
  | zero =>
    simp only [Program.folded, Program.batch, Program.products, entries_recoin]
    exact ⟨rfl, trivial⟩
  | succ i ih => simp only [Program.folded, Triple.next, ih.1, ih.2, and_self]

theorem term_recoin (o : Option G.H) {y : G.Spot} (hy : ∀ b, y ≠ .coin b) : P.term o (recoin W k) v y = P.term o W v y := by
  cases y with
  | coin b => exact absurd rfl (hy b)
  | level c i m =>
    simp only [Program.term, Triple.part, (folded_recoin P W k v c o i).1, (folded_recoin P W k v c o i).2]
    rfl
  | opened c s => simp only [Program.term, (folded_recoin P W k v c o _).1]
  | _ => rfl

theorem actual_coin (x : G.H → G.Priv) (z : ℕ → G.K.Λ) (b : Bool) :
    actual P W x v z (.coin b) = ∑ U, (W.side U).coin b := one_mul _

theorem actual_recoin (k' : G.Sets → Bool → G.K.Λ) (x : G.H → G.Priv) (z : ℕ → G.K.Λ) (y : G.Spot)
    (h : ∀ b, y = .coin b → ∀ U, k U b = k' U b) : actual P (recoin W k) x v z y = actual P (recoin W k') x v z y := by
  by_cases hy : ∃ b, y = .coin b
  · obtain ⟨b, rfl⟩ := hy
    rw [actual_coin, actual_coin]
    exact sum_congr rfl fun U _ => h b rfl U
  · have hy' : ∀ b, y ≠ .coin b := fun b e => hy ⟨b, e⟩
    unfold actual
    split
    · rw [listed_recoin, listed_recoin]
    · rw [term_recoin P W k v none hy', term_recoin P W k' v none hy']
end Free

/-- An exchange of coordinates between two uniform values keeps the first one uniform. -/
theorem mean_exchange {A C : Type} [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] (g : A × C → A × C) (hg : Involutive g)
    (f : A → ℝ≥0∞) : mean (unif A) (fun a => mean (unif C) fun c => f (g (a, c)).1) = mean (unif A) f := by
  rw [← mean_unif_prod (fun x : A × C => f (g x).1)]
  refine (mean_unif_equiv hg.toPerm fun x => f x.1).trans ?_
  rw [mean_unif_prod]; simp only [mean_const]

/-- Let each answer leave the hidden part of the state uniform, and let a potential rise, in the mean over the hidden part, by at
most `δ` times the rise of a count. Then the same holds along any program. -/
theorem refresh {Q σ C α : Type} {R : Q → Type} [Fintype C] [Nonempty C] (h : (x : Q) → σ → PMF (R x × σ)) (put : C → σ → σ)
    (A : σ → ℝ≥0∞) (n : σ → ℕ) (δ : ℝ≥0∞)
    (hinv : ∀ x s (F : R x × σ → ℝ≥0∞), mean (unif C) (fun c => mean (h x (put c s)) F) =
      mean (unif C) fun c => mean (h x (put c s)) fun r => mean (unif C) fun c' => F (r.1, put c' r.2))
    (hstep : ∀ x s, mean (unif C) (fun c => mean (h x (put c s)) fun r => A r.2) ≤
      A s + mean (unif C) fun c => mean (h x (put c s)) fun r => (n r.2 - n s : ℕ) * δ)
    (hn : ∀ x s, ∀ r ∈ (h x s).support, n s ≤ n r.2) (np : ∀ c s, n (put c s) = n s) (Ap : ∀ c s, A (put c s) = A s)
    (p : Prog Q R α) (s : σ) :
    mean (unif C) (fun c => mean (lawWith h p (put c s)) fun r => A r.2) ≤
      A s + mean (unif C) fun c => mean (lawWith h p (put c s)) fun r => (n r.2 - n s : ℕ) * δ := by
  induction p using Prog.induction_do generalizing s with
  | hp a => simp only [mean_lawWith_pure, Ap, mean_const]; exact le_self_add
  | hs β l k ih =>
    simp only [mean_lawWith_sample_seq]
    rw [mean_comm, mean_comm (unif C) l, ← mean_const l (A s), ← mean_add]
    exact mean_mono _ fun b _ => ih b s
  | hc x k ih =>
    simp only [mean_lawWith_call_seq]
    have run : ∀ (u : σ) (a : R x), ∀ r ∈ (lawWith h (k a) u).support, n u ≤ n r.2 := fun u a =>
      lawWith_inv (Inv := fun t => n u ≤ n t) (fun y t ht r hr => ht.trans (hn y t r hr)) (k a) le_rfl
    have e := hinv x s fun r => mean (lawWith h (k r.1) r.2) fun u => (n u.2 - n r.2 : ℕ) * δ
    simp only [np] at e
    calc _ = _ := hinv x s _
      _ ≤ mean (unif C) fun c => mean (h x (put c s)) fun r => A r.2 +
            mean (unif C) fun c' => mean (lawWith h (k r.1) (put c' r.2)) fun u => (n u.2 - n r.2 : ℕ) * δ :=
          mean_mono _ fun c _ => mean_mono _ fun r _ => ih r.1 r.2
      _ ≤ A s + (mean (unif C) fun c => mean (h x (put c s)) fun r => (n r.2 - n s : ℕ) * δ) +
            mean (unif C) fun c => mean (h x (put c s)) fun r =>
              mean (lawWith h (k r.1) r.2) fun u => (n u.2 - n r.2 : ℕ) * δ := by
          simp only [mean_add]
          rw [← e]; gcongr; exact hstep x s
      _ ≤ _ := by
          rw [add_assoc, ← mean_add]; gcongr
          refine mean_mono _ fun c _ => ?_
          rw [← mean_add]
          refine mean_mono _ fun r hr => ?_
          rw [add_comm, ← mean_add_const]
          refine mean_mono _ fun u hu => ?_
          have h₁ := hn x _ r hr
          have h₂ := run _ _ u hu
          rw [np] at h₁
          rw [← add_mul, ← Nat.cast_add]
          gcongr; omega

end SeedEngine.Proof.Game
