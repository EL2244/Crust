import Nunatak.Engine.Keygen.Proof.Bind.Rare
/-! # The claims that join the others

A win on a named instance is a win on one of the clean pairs or an unbound instance, and a clean pair is one run of the byte game. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Bind
open Classical Finset Function Common Nunatak.Protocol Nunatak.Whole
variable {G : FieldQ} {κ : Kem} {Yb α : Type} {L : ℕ}

/-- The union bound over a finite set of events of one run. -/
theorem pr_exists_le {Q ι : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R α) (I : Finset ι) (A : ι → α → Prop) :
    E.Pr ((fun a => ∃ i ∈ I, A i a) <$> p) ≤ ∑ i ∈ I, E.Pr (A i <$> p) := by
  simp only [Env.Pr]
  rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) ?_
  simp only [Env.law_map, ← mean_ind_true, mean_map]
  exact mean_ind_exists_le ..
variable [Fintype Yb] [Nonempty Yb] (c : Party) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ)
/-- An adversary with at most `n` starts leaves at most `n` runs. -/
theorem play_length (new) {B : Adversary G κ Yb α} {n : ℕ} (hn : B.Calls isStart n) :
    Leaves (fun y => y.2.length ≤ n) (B.serve (hostOn c C nm Mac F expandA dg new) []) :=
  leaves_mono (leaves_serve_calls (Inv := fun m (s : Runs G κ Yb L) => s.length + m ≤ n)
    (fun x s m l i => leaves_mono (host_length c C nm Mac F expandA dg new x s) fun y e => by omega) hn (by simp))
    fun _ ⟨_, h⟩ => le_self_add.trans h

theorem reduces_of (one : OnePair) : Reduces := by
  intro G κ Yb _ _ L C nm Mac F expandA c dg B n hn
  have bd := binds G κ Yb L C nm Mac F expandA c dg _ B n hn
  replace hn : B.Calls isStart n := .of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h) hn
  let p := B.serve (hostOn c C nm Mac F expandA dg fun _ => draws) []
  let A (k₁ k₂ : ℕ) (y : ((ℕ × Party) × Prop) × Runs G κ Yb L) : Prop :=
    (y.1.2 ∧ y.1.1.1 = pair c k₁ k₂ y.1.1.2) ∧ Clean c (y.2.map Run.note) (pair c k₁ k₂)
  have a := Env.pr_le_add_of_imp (Env.random Call.law) p (A := fun y => Wins c y.1 (y.2.map Run.note))
    (B := fun y => ∃ k₁ ∈ range n, ∃ k₂ ∈ range n, A k₁ k₂ y) (C := fun y => Unbound c (y.2.map Run.note)) fun y hy h => by
      refine (Classical.em _).elim .inr fun nu => .inl ?_
      have l := law_leaves _ (play_length c C nm Mac F expandA dg _ hn) y hy
      obtain ⟨k₁, l₁, k₂, l₂, x⟩ := wins_clean (law_leaves _ (play_inv c C nm Mac F expandA dg _ B) y hy) h nu
      exact ⟨k₁, mem_range.2 (l₁.trans_le l), k₂, mem_range.2 (l₂.trans_le l), x⟩
  have e (k₁ k₂ : ℕ) : (Env.random Call.law).Pr (A k₁ k₂ <$> p) =
      Wire.realPr C nm Mac F c expandA (onePair c C nm Mac F expandA dg (pair c k₁ k₂) (within (pair c k₁ k₂) B)) := by
    rw [← one, chance_eq, within, serve_map, Functor.map_map]
  have b := (pr_exists_le (Env.random Call.law) p (range n) fun k₁ y => ∃ k₂ ∈ range n, A k₁ k₂ y).trans
    (sum_le_sum fun k₁ _ => (pr_exists_le (Env.random Call.law) p (range n) (A k₁)).trans_eq (sum_congr rfl fun k₂ _ => e k₁ k₂))
  rw [chance_eq] at bd
  rw [chance_eq, add_assoc]
  exact a.trans (add_le_add b bd)

theorem realizes_of (one : OnePair) (counts : Counts) (wire : Wire.RealizesRead) : Realizes := by
  intro G κ Yr Yb _ _ _ _ rd L C nm Mac F expandA c dg B K d q hE h₁ hd hq
  obtain ⟨n₁, n₂, n₃⟩ := counts G κ Yb L C nm Mac (Wire.readBy rd F) expandA c dg B K d q h₁ hd hq
  have := wire G κ Yr Yb rd L C nm Mac F expandA c _ 1 (d + 2) (q + 301 * d) hE n₁ n₂ n₃
  rw [sum_range_one] at this
  dsimp only
  rw [one]
  exact this
end Nunatak.Engine.Keygen.Bind
