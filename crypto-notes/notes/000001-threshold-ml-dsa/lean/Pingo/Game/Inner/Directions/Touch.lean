import Pingo.Game.Inner.Directions.Blind

/-! # Pingo: the calls leaf, cells and score, where the draw of the direction moves past another draw -/
noncomputable section
namespace Pingo.Game.Direction
open Classical Function MeasureTheory
open Common Relation Ledger JointTest JointTest.Proof
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {e : Notes Γ}
  {s s' : St Γ} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge} {pid : Dig} {b k : Serial} {j : Place Γ}

theorem mean_cellLaw (a : Late Γ) (g) : mean (cellLaw (some a) none) g =
    mean a.held fun r => mean (unif Salt) fun salt => g (some (secretOf a salt r)) := by
  simp only [cellLaw, Option.elim_some, Option.elim_none, mean_bind, mean_map]; exact mean_comm ..
theorem put_early (s : St Γ) (v) (T : Tapes Γ) (a : Secret Γ) :
    ({ s.early v with toTruth := { Truth.put { (s.early v).toTruth with tapes := T } pid b k j a with tapes := (s.early v).tapes } } : St Γ) =
      s.early (update v (pid, b, k, j) (some a)) := by simp only [Truth.put, St.early, update_apply]
theorem att_early (s : St Γ) (v c) : (s.early (update v (pid, b, k, j) c)).att pid b k j = c := update_self ..
theorem others_keep (s : St Γ) (a) (i : Idx Γ) (h : i ≠ (pid, b, k, j)) : (s.keep pid b k j a).cell i = s.cell i := if_neg h
theorem self_keep (s : St Γ) (a) : (s.keep pid b k j a).cell (pid, b, k, j) = some a := if_pos rfl

theorem Moves.leaf (f : Facts Γ C part) (h : Inv C l e) (ok : l.Allows C T pick (.leaf pid b k j)) :
    Moves C l (.leaf pid b k j) e s (stage C key part 6 l (.leaf pid b k j)) (stage C key part 7 l (.leaf pid b k j)) := by
  intro t φ ψ H
  have n : e (pid, b, k, j) = none := h.twist (twist_eq_none.2 fun w m => by
    obtain ⟨-, c, L, hL, -, -, -, hk⟩ := h.legal.backed m
    obtain ⟨L', hL', -, -, -, all⟩ := h.legal.backed c
    cases hL.symm.trans hL'; exact ok.1 (all k hk))
  simp only [stage, Game.base, truth, Nat.reduceLT, if_true, if_false, mean_lawWith_map, mean_lawWith_sample_seq, mean_lawWith_sample,
    mean_lawWith_pure, put_early]
  rw [f.draws.apart]
  simp only [mean_bind', mean_pure']
  rw [mean_comm]
  refine mean_mono _ fun u _ => le_trans (le_of_eq ?_) (H _ e _ t (h.cons ok))
  rw [mean_cells' (e := e) (s := s) (pid, b, k, j) fun i q => ⟨others_keep s _ i q, rfl⟩, self_keep, n, mean_cellLaw, mean_comm]
  exact mean_congr _ fun r _ => mean_comm ..

theorem mean_out {α β γ : Type} (p : PMF α) (q : PMF β) (r : PMF γ) (g : α → β → γ → ℝ≥0∞) :
    mean p (fun a => mean q fun b => mean r (g a b)) = mean r fun c => mean p fun a => mean q fun b => g a b c := by
  rw [mean_comm r]; exact mean_congr _ fun _ _ => mean_comm ..
theorem commit_late {a L w} (q : s.late pid b k j = some a) (φ) : mean (s.commit key part 7 L pid b k j w) φ =
    mean (lateCommit Γ key.1.2 (part (L.S j) (L.team b)) w a.u a.held) fun y =>
      φ (s.keep pid b k j { a with nonce := y.1, held := y.2 }) := by
  rw [St.commit, if_neg (by omega), q, Option.elim_some]; exact mean_map' ..
theorem commit_early {a L w} (v salt r φ) :
    mean ((s.early (update v (pid, b, k, j) (some (secretOf a salt r)))).commit key part 6 L pid b k j w) φ =
    mean (Γ.draws.commit key.1.2 (part (L.S j) (L.team b)) w (leafOf r.1 a.u) r.2) fun y =>
      φ (s.early (update v (pid, b, k, j) (some ⟨leafOf r.1 a.u, salt, y.2, y.1, a.score⟩))) := by
  rw [St.commit, if_pos (by omega), att_early, Option.elim_some, mean_map']
  simp only [secretOf, early_put]
  rfl

theorem Moves.cells {w} (h : Inv C l e) (ok : l.Allows C T pick (.cells pid b k j w)) :
    Moves C l (.cells pid b k j w) e s (stage C key part 6 l (.cells pid b k j w)) (stage C key part 7 l (.cells pid b k j w)) := by
  intro t φ ψ H
  obtain ⟨n, -, L, hL, -, -, act, -⟩ := id ok
  replace hL : l.layout pid = some L := hL
  have n := h.twist n
  simp only [stage, hL, Option.elim_some, Nat.reduceLT, if_true, if_false, mean_lawWith_map, mean_lawWith_sample_seq,
    mean_lawWith_sample]
  rw [mean_cells (pid, b, k, j), n]
  cases q : s.late pid b k j with
  | none =>
    have q' : s.cell (pid, b, k, j) = none := q
    simp only [St.commit, q, q', cellLaw, Option.elim_none, mean_pure, apart, att_early, mean_pure', ite_self, Nat.reduceLT, if_true, if_false]
    rw [mean_comm]
    refine mean_mono _ fun a _ => le_trans (le_of_eq ?_) (H a e s t (h.cons ok))
    symm
    rw [mean_cells (pid, b, k, j), q', cellLaw, Option.elim_none, mean_pure, apart]
  | some a =>
    have q' : s.cell (pid, b, k, j) = some a := q
    simp only [q', mean_cellLaw, apart, commit_late q, commit_early]
    refine le_trans (le_of_eq ?_) (mean_mono _ fun y hy => mean_mono _ fun o _ => H o e _ t (h.cons ok))
    simp only [mean_cells' (e := e) (s := s) (pid, b, k, j) fun i q => ⟨others_keep s _ i q, rfl⟩, self_keep, n, mean_cellLaw]
    have c := mean_lateCommit (A := key.1.2) (x := part (L.S j) (L.team b)) w a.u a.held fun y r => mean (unif (Pad 10)) fun o =>
      mean (unif Salt) fun salt => mean (cellsOf e s) fun v =>
        φ ((o, s.early (update v (pid, b, k, j) (some ⟨leafOf r.1 a.u, salt, r.2, y, a.score⟩))), t)
    refine .trans (mean_congr _ fun r _ => (mean_out ..).trans (mean_congr _ fun y _ => mean_out ..)) (c.symm.trans ?_)
    exact mean_congr _ fun y _ => mean_comm ..

theorem Moves.score {c} (h : Inv C l e) (ok : l.Allows C T pick (.score pid b k j c)) :
    Moves C l (.score pid b k j c) e s (stage C key part 6 l (.score pid b k j c)) (stage C key part 7 l (.score pid b k j c)) := by
  intro t φ ψ H
  have n := h.scored ok.1
  obtain ⟨L, hL⟩ : ∃ L, l.layout pid = some L := let ⟨_, L, _, p, _⟩ := ok.2.2.1; ⟨L, place_layout p⟩
  simp only [stage, Game.base, truth, scores, layoutFor, hL, Option.elim_some, Option.bind_some, Nat.reduceLT, if_true, if_false,
    mean_lawWith_map]
  rw [mean_cells (pid, b, k, j), n]
  cases q : s.late pid b k j with
  | none =>
    have q' : s.cell (pid, b, k, j) = none := q
    simp only [q', cellLaw, Option.elim_none, mean_pure, apart, att_early, Option.map_none, mean_lawWith_pure]
    refine le_trans (le_of_eq ?_) (H _ e s t (h.cons ok))
    symm
    rw [mean_cells (pid, b, k, j), q', cellLaw, Option.elim_none, mean_pure, apart]
  | some a =>
    have q' : s.cell (pid, b, k, j) = some a := q
    simp only [q', mean_cellLaw, apart, att_early, Option.map_some, Option.elim_some, mean_lawWith_sample_seq, mean_lawWith_pure,
      secretOf, put_early, update_idem, mean_map]
    refine le_trans (le_of_eq ?_) (mean_mono _ fun y hy => H _ e _ t (h.cons ok))
    simp only [mean_cells' (e := e) (s := s) (pid, b, k, j) fun i q => ⟨others_keep s _ i q, rfl⟩, self_keep, n, mean_cellLaw]
    exact .trans (mean_congr _ fun r _ => mean_out ..) (mean_lateScore (x := part (L.S j) (L.team b)) c a.held fun y r =>
      mean (unif Salt) fun salt => mean (cellsOf e s) fun v => φ ((Coin.shown y (Coin.mask j (bitsAt (s.at C L) L pid b k j)),
        s.early (update v (pid, b, k, j) (some ⟨leafOf r.1 a.u, salt, r.2, a.nonce, y⟩))), t)).symm
end Pingo.Game.Direction
