import Pingo.Game.Inner.Directions.Touch

/-! # Pingo: the call prove, which draws the direction and records it -/
noncomputable section
namespace Pingo.Game.Direction
open Classical Function MeasureTheory
open Common Relation Ledger JointTest JointTest.Proof
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {e : Notes Γ}
  {s s' : St Γ} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge}

/-- The answer and the new state, from the entries. -/
def sent (s : St Γ) (ct : Dig) (j : Place Γ) (y : Relation.Public) (r : Shared ℤ) (salt : Salt) (x : Option (Shared ℤ)) :
    Option (Salt × (Leaf → ℤ) × (Later → ℤ)) × St Γ :=
  x.elim (none, s) fun val => let v := val.masked r
    if v.Lengths Γ.row then (some (salt, v.leaf, v.later),
      { s with vals := fun c j' => if (c, j') = (ct, j) then some (y, val) else s.vals c j' }) else (none, s)
theorem cell_sent (s : St Γ) (ct j y r salt x) : (sent s ct j y r salt x).2.cell = s.cell := by
  cases x
  · rfl
  · simp only [sent, Option.elim_some]; split_ifs <;> rfl
theorem sent_early (s : St Γ) (ct j y r salt z v) (T : Tapes Γ) (x : Option (Shared ℤ)) :
    let u : Truth Γ := { (s.early v).toTruth with tapes := T }
    let R : Option (Salt × (Leaf → ℤ) × (Later → ℤ)) × Truth Γ := x.elim (none, u) fun val => let v := val.masked r
      if v.Lengths Γ.row then (some (z, v.leaf, v.later),
        { u with vals := fun c j' => if (c, j') = (ct, j) then some (y, val) else u.vals c j' }) else (none, u)
    (R.1.map fun y => (salt, y.2), ({ s.early v with toTruth := { R.2 with tapes := (s.early v).tapes } } : St Γ)) =
      ((sent s ct j y r salt x).1, (sent s ct j y r salt x).2.early v) := by
  cases x
  · rfl
  · simp only [sent, Option.elim_some]; split_ifs <;> rfl

theorem Moves.prove {ct k j} (h : Inv C l e) (ok : l.Allows C T pick (.prove ct k j)) :
    Moves C l (.prove ct k j) e s (stage C key part 6 l (.prove ct k j)) (stage C key part 7 l (.prove ct k j)) := by
  intro t φ ψ H
  obtain ⟨-, -, ⟨pid, b, L⟩, p, sc, -⟩ := id ok
  replace p : l.place ct = some (pid, b, L) := p
  obtain ⟨⟨c, o⟩, sc⟩ := Option.ne_none_iff_exists'.1 sc
  obtain ⟨-, -, -, w, tw, -⟩ := h.legal.backed (Has.of_mem (scored_mem sc))
  replace tw : l.twist pid b k j = some w := tw
  replace sc : l.scored pid b k j = some (c, o) := sc
  have n := h.proved ok p
  simp only [stage, proves, Game.base, truth, layoutFor, p, tw, sc, Option.bind_some, Option.map_some, Option.elim_some,
    Nat.reduceLT, Nat.reduceLeDiff, false_and, if_true, if_false, mean_lawWith_map, mean_lawWith_sample_seq, Option.bind_eq_bind,
    Option.pure_def]
  rw [mean_cells (pid, b, k, j), n]
  cases q : s.late pid b k j with
  | none =>
    have q' : s.cell (pid, b, k, j) = none := q
    simp only [q', cellLaw, Option.elim_none, mean_pure, apart, att_early, Option.bind_none, mean_lawWith_pure, Option.map_none,
      mean_const]
    refine le_trans (le_of_eq ?_) (H _ e s t (h.cons ok))
    symm
    rw [mean_cells (pid, b, k, j), q', cellLaw, Option.elim_none, mean_pure, apart]
  | some a =>
    have q' : s.cell (pid, b, k, j) = some a := q
    let ρ := Relation.masks j (masksAt (s.at C L) L ⟨pid, b, L.S j, ct, k, 0⟩ j)
    let out (salt : Salt) (x : Fin 257 → ℤ) (ϱ : ℤ) := sent s ct j (publicOf c w o) ρ salt
      ((⟨(part (L.S j) (L.team b)).kappa, x, a.u, ϱ, a.score, ρ.sums⟩ : Squares.Secrets).entries Γ.row (publicOf c w o))
    have step (salt : Salt) (r : Seen Γ) (ϱ : ℤ) : mean (unif Salt) (fun z => mean (cellsOf e s) fun v =>
        φ (((out salt r.1 ϱ).1, (out salt r.1 ϱ).2.early (update v (pid, b, k, j) (some (secretOf a z r)))), t)) ≤
        ψ (out salt r.1 ϱ, t) := by
      have hc : (out salt r.1 ϱ).2.cell = s.cell := cell_sent ..
      generalize out salt r.1 ϱ = u at hc ⊢
      have I := h.cons (a := u.1) ok
      refine le_trans (le_of_eq ?_) (H u.1 (update e (pid, b, k, j) (some r)) u.2 t ⟨I.legal, fun i m => ?_⟩)
      · rw [mean_cells' (e := e) (s := s) (pid, b, k, j) fun i q => ⟨by rw [hc], update_of_ne q ..⟩, hc, q', update_self]
        simp only [cellLaw, Option.elim_some, mean_bind, mean_map, mean_pure, apart]
      · by_cases m' : i = (pid, b, k, j)
        · subst m'; exact ⟨ct, L, ok.place p, has_cons.2 (.inl rfl)⟩
        · exact I.noted i (by rwa [update_of_ne m'] at m)
    simp only [q', mean_cellLaw, apart, att_early, Option.bind_some, Option.elim_some, mean_lawWith_sample_seq, mean_lawWith_pure,
      finish, mean_bind, mean_map]
    calc _ = mean (unif Salt) fun salt => mean a.held fun r => mean (Γ.draws.radius r.2) fun ϱ =>
          mean (unif Salt) fun z => mean (cellsOf e s) fun v =>
            φ (((out salt r.1 ϱ).1, (out salt r.1 ϱ).2.early (update v (pid, b, k, j) (some (secretOf a z r)))), t) := by
          rw [mean_comm (unif Salt)]
          refine mean_congr _ fun r _ => (mean_out ..).trans (mean_congr _ fun salt _ => .trans ?_ (mean_out ..))
          refine mean_congr _ fun z _ => mean_congr _ fun v _ => ?_
          refine mean_congr _ fun ϱ _ => congrArg φ ?_
          exact congrArg (·, t) (sent_early s ct j _ ρ salt z _ _ _)
      _ ≤ mean (unif Salt) fun salt => mean a.held fun r => mean (Γ.draws.radius r.2) fun ϱ => ψ (out salt r.1 ϱ, t) :=
          mean_mono _ fun salt _ => mean_mono _ fun r _ => mean_mono _ fun ϱ _ => step salt r ϱ
      _ = _ := rfl
end Pingo.Game.Direction
