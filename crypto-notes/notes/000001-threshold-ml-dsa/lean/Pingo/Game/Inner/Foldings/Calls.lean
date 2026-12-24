import Pingo.Game.Inner.Foldings.Good

/-! # Pingo: the answers of stage 10 to the calls of a folding, and what stage 11 keeps of the proved values -/
noncomputable section
namespace Pingo.Game.FoldHop
open Classical Finset Function
open Common Coin Relation Ledger
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s : St Γ}
  {ct : Dig} {j : Place Γ} {y : Dig × Serial × Layout Γ} {k : Serial} {π : Salt × (Leaf → ℤ) × (Later → ℤ)}

/-- The vectors with a new entry. -/
def Vecs.put (v : Vecs Γ) (ct : Dig) (j : Place Γ) (u : (ℕ → F) × (ℕ → F)) : Vecs Γ :=
  fun c j' => if (c, j') = (ct, j) then u else v c j'
theorem ten_weights (hy : l.place ct = some y) (hk : l.proved ct j = some (k, π)) {P val} (hv : s.vals ct j = some (P, val)) (w φ v) :
    stage C key part 10 l (.weights ct j w) (s.refold φ v id) =
      let μ m := maskAt C s y.2.2 ct k j m (φ (ct, k, y.2.2.S j, m))
      let g := claim (Γ := Γ) P (val.map Int.cast) (μ none) w
      pure (Folding.sent (2 ^ 8) g.X g.Y (levels μ 0), s.refold φ (v.put ct j (g.X, g.Y)) id) := by
  have : (s.refold φ v id).vals ct j = some (P, val) := hv
  simp only [stage, Nat.reduceLT, reduceIte, base, truth, layoutFor, hy, hk, this, Option.map_some, Option.bind_some,
    Option.elim_some, Option.bind_eq_bind, Option.pure_def, map_pure]
  rfl
theorem ten_coin (hy : l.place ct = some y) (hk : l.proved ct j = some (k, π)) (x φ v) :
    stage C key part 10 l (.coin ct j x) (s.refold φ v id) =
      let n := (l.folded ct j).length
      let X := Folding.halve (2 ^ (8 - n)) x (v ct j).1; let Y := Folding.halve (2 ^ (8 - n)) x (v ct j).2
      pure (if h : n + 1 < 9 then .inl (Folding.sent (2 ^ (7 - n)) X Y
          (levels (fun m => maskAt C s y.2.2 ct k j m (φ (ct, k, y.2.2.S j, m))) ⟨_, h⟩)) else .inr (X 0),
        s.refold φ (v.put ct j (X, Y)) id) := by
  simp only [stage, Nat.reduceLT, reduceIte, base, truth, layoutFor, hy, hk, Option.map_some, Option.bind_some,
    Option.elim_some, map_pure]
  rfl

theorem frame_self (s : St Γ) : s.refold 0 s.vecs (fun _ => s.vals) = s := by rw [St.refold, moved_zero]
theorem vals_kept {x : Inner Γ} (n : ¬ Folds x) {t : Fips} (h : ∀ ct j, l.proved ct j ≠ none → s.vals ct j ≠ none) :
    ∀ r ∈ (lawWith fipsRo (stage C key part 11 l x s) t).support, ∀ ct j,
      proved (⟨x, r.1.1⟩ :: l) ct j ≠ none → r.1.2.vals ct j ≠ none := by
  by_cases p : Proves x
  · cases x <;> try exact p.elim
    rename_i c k i
    refine Ends.law (P := fun r : (Inner.prove c k i).Ans × St Γ => ∀ ct j,
      proved (⟨.prove c k i, r.1⟩ :: l) ct j ≠ none → r.2.vals ct j ≠ none) ?_ t
    simp only [stage, Nat.reduceLT, reduceIte, proves]
    refine .elim (fun _ => .pure h) fun o _ => .seq _ fun salt => .seq _ fun z => .pure ?_
    split_ifs; · exact h
    generalize Squares.Secrets.entries _ _ _ = e
    cases e; · exact h
    simp only [Option.elim_some]
    split_ifs; swap; · exact h
    intro ct j e
    rw [proved_hit] at e
    by_cases q : (ct, j) = (c, i)
    · simp [q]
    · rw [if_neg (Ne.symm q)] at e
      simpa only [if_neg q] using h ct j e
  · intro r hr ct j e
    rw [proved_skip (x := x) _ _ fun q => p (by subst q; trivial)] at e
    rw [← frame_self s, stage_frame C key part l n s _ _ _ fun q => (p q).elim, mem_lawWith_map] at hr
    obtain ⟨z, -, rfl⟩ := hr
    exact h ct j e
end Pingo.Game.FoldHop
