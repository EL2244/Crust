import ExactSeeds.Prep.Statement.KeyProgram
/-! # Controls that show limits of the claims on key generation -/
noncomputable section
namespace ExactSeeds.Prep.Key.Limits
open Classical Finset Function Common KeyBatch Key.Design
open SeedEngine (Setting)
variable {G : Setting} [G.Chosen] {c g : ℕ}

/-- **The adversary names digest and points.** The ideal step passes a first party under each new digest, and keeps the points `y`. -/
theorem any_points (M : G.Program → G.Matching) (L : Reading G) (expandA : Rho → Mat) {s : G.Func} {v i n rid r R} {k : Rho × Pair}
    (going : s.stand i n = .going rid r) (record : s.records rid = some R) (drawn : v rid = some k) (live : ¬ R.spoiled)
    (first : R.first = none) (d : G.Dg) (new : s.made d = none) (shown : G.Replies)
    (holds : L.shows R.req.prog shown = (k.1, image (expandA k.1) k.2)) (y : G.Outs) :
    ∃ s', generating M L expandA (.judge i n (some (d, shown, y))) (s, v) = pure ((), s', v) ∧
      (∃ out, s'.stand i n = .passed out ∧ out.digest = d) ∧ ∃ R' ∈ s'.records rid, R'.first = some (d, y) := by
  refine ⟨_, rfl, ?_⟩
  simp only [going, record, drawn, live, first, new, holds, Option.elim, not_false_eq_true, true_and, if_true, Setting.put, update_self,
    Setting.Func.note]
  exact ⟨⟨_, rfl, rfl⟩, _, rfl, rfl⟩
/-- **A failed verdict draws.** A verdict of *pass* after the last round asks for a draw, whether it passes or fails. -/
theorem draw_unseen (K : Link G c g) (M : G.Program → G.Matching) (s rid) (y : Page G c g) (i n d e got z)
    (late : y.R.req.prog.span ≤ y.R.stage) (new : y.seen = none) :
    ¬ (unspoiled K M s rid (.judge i n (some (d, e, got, z))) y).Calls (fun | .draw _ => true | _ => false) 0 := by
  simp only [unspoiled, if_pos late, asks, if_pos new]
  exact fun h => Nat.not_succ_le_zero 0 h.1
/-- **Too few cubes.** The test before the seed then refuses all values. -/
theorem few_cubes (D : Design) (h : D.c < 10 * D.g) (y : D.Order) (e) : ¬ (program y).test D.times.high e := fun t =>
  absurd ((t.2 rfl).1.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))) h.not_ge
/-- **One round of inputs.** Each column modulo `q` in use enters after the differences open. -/
theorem one_round (D : Design) (ok : D.Ok) (y : D.Order) (x : In D.n D.ι) (u : D.Used x.1) (w : x.1.1 = .wide) :
    D.times.diff < (program y).round (.enter x) := by
  have s : D.since (.inl x) = some _ := if_pos ⟨u, by rw [w]; exact x.2.2⟩
  have t : (program y).round (.enter x) = D.times.enter x.1.1 := congrArg (·.getD 0) s
  rw [t, w]
  exact ok.times.2.2.1
end ExactSeeds.Prep.Key.Limits
