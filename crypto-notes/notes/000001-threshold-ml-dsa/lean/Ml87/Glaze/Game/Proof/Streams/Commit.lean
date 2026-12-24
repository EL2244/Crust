import Ml87.Glaze.Game.Proof.Streams.Layers
import Ml87.Glaze.Game.Proof.Streams.Hides
-- A copy of `Glaze.Game.Proof.Streams.Commit` at the constants of ML-DSA-87.
/-! # Commit on a tape -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {g : Fix Γ} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ}
  {os : Party Γ.ρ → Option Opening} {u : Supply N} {pair : Party Γ.ρ → B32} {sent : Party Γ.ρ → Option Four} {k : Public} {run : ℕ}
  {id : B32} {S : Finset (Party Γ.ρ)} {b : ℕ}

theorem asks_commit (a) : Asks Reading (P.draws.operate k i (.commit id S b) a) := by
  obtain ⟨v, t⟩ := a
  rw [Draws.operate]
  refine fun sd => ⟨trivial, fun cm => Asks.bind (p := each _ _) (.each fun n => Asks.bind (p := ask _) ⟨trivial, fun _ => trivial⟩ fun w => ?_)
    fun _ => trivial⟩
  rcases w with _ | w
  · trivial
  rcases t.listed (id, number b n) with _ | p
  · trivial
  · exact fun _ => ⟨trivial, fun _ => trivial⟩
theorem asks_tape (a) : Asks Reading (operate u k i (.commit id S b) a) := by
  obtain ⟨⟨v, t⟩, m⟩ := a
  rw [operate]
  refine Asks.bind (.each fun n => Asks.bind (p := ask _) ⟨trivial, fun _ => trivial⟩ fun _ => trivial) fun q d =>
    ⟨trivial, fun cm => Asks.bind (p := each _ _) (.each fun n => ?_) fun _ => trivial⟩
  cases d.2 n
  · trivial
  · exact ⟨trivial, fun _ => trivial⟩
/-- With fixed answers, a fair reader of a drawn tape gives the draws of Commit. -/
theorem tape_same (fair : N.Fair) (ev : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Two (Hashes Γ) Ask.Ans x) (a) (m : ℕ) :
    (sample N.law >>= fun x => (operate ({ tape := some x } : Supply N) k i (.commit id S b) (a, m)).via fun x => pure (ev x) : Open N _).Same
      ((fun r => (r.1, r.2, m)) <$> (P.draws.operate k i (.commit id S b) a).via fun x => pure (ev x)) := by
  obtain ⟨v, t⟩ := a
  let q (n : Fin Γ.ρ.K) : Option ((Entry × P.draws.Fixed) × Twist Γ.R) :=
    do pure (← t.listed (id, number b n), (← ev (.inr (.twist id (number b n)))) i)
  let l (n : Fin Γ.ρ.K) : PMF (Option ((ℤ × P.draws.Latent) × Pair)) :=
    (q n).elim (pure none) fun y => some <$> P.draws.committed #S k.1.2 (Γ.Δ.rest v.key S i) y.1 y.2
  let pad (sd : B32) (n : Fin Γ.ρ.K) (d : Option ((ℤ × P.draws.Latent) × Pair)) : Pad 11 :=
    d.elim 0 fun y => cells (image k.1.2 y.2) + (ev (.inl (.inr (.cellPad id i b sd n))) : Pad 11)
  have left (sd n) (d : Option ((ℤ × P.draws.Latent) × Pair)) : ((d.elim (pure 0) fun y => (cells (image k.1.2 y.2) + ·) <$>
      call (R := Two (Hashes Γ) Ask.Ans) (.inl (.inr (.cellPad id i b sd n)))).via fun x => pure (ev x) : Open N _) = pure (pad sd n d) := by
    cases d <;> rfl
  simp only [operate, Draws.operate, via_bind, via_each, via_map, via_sample, via_pure, ask, ora, left, via_call, map_pure, each_pure,
    pure_bind, Option.elim_some, _root_.map_bind]
  refine (Prog.Same.sample_bind _ _ _).symm.trans ?_
  rw [fair #S ((card_le_univ S).trans_eq (Fintype.card_fin _))]
  refine (Prog.Same.sample_bind _ _ _).trans (.right _ fun sd => (Prog.Same.sample_bind _ _ _).trans ?_)
  refine .trans ?_ (.left (same_each (f := fun n => (fun d => (d, pad sd n d)) <$> sample (l n)) fun n => ?_) _)
  · rw [each_map, bind_map_left]
    exact (Prog.Same.right _ fun d => .sample_pure _ _).trans (.left (same_draws l).symm _)
  · simp only [l, q]
    rcases ev (.inr (.twist id (number b n))) with _ | w
    · cases t.listed (id, number b n) <;> exact .sample_pure _ _
    rcases t.listed (id, number b n) with _ | p
    · exact .sample_pure _ _
    · exact .sample_map _ _ _
theorem top_tape (fair : N.Fair) (m : ℕ) (a) :
    (sample N.law >>= fun x => top₀ g bad i os ({ tape := some x } : Supply N) pair sent k (.commit id S b) ((a.1, m), a.2)).Same
      ((fun r => (r.1, (r.2.1, m), r.2.2)) <$> top₁ N g bad i os pair sent k (.commit id S b) a) := by
  simp only [top₀, top₁, serve_reading₀ (asks_tape _), serve_reading (asks_commit _), Functor.map_map, ← _root_.map_bind]
  exact ((tape_same fair _ a.1 m).map _).trans (.of_eq (Functor.map_map ..))
theorem calm_tape (a) : Calm (top₀ g bad i os u pair sent k (.commit id S b) a) := by
  rw [top₀, serve_reading₀ (asks_tape _)]
  exact .map (.map (.via (fun _ => .pure _) _))

theorem matches_commit (fair : N.Fair) (id b) : Matches N g bad i os run (.inr (.commit id b)) := by
  intro s a S hS
  obtain ⟨e₁, e₀⟩ := body_inner (N := N) (g := g) (bad := bad) (os := os) (run := run) (x := .inr (.commit id b)) (s := s) rfl a
  have still (e : control s.1.1 i run (.inr (.commit id b)) s.1.2.1 = pure (.refused, s.1.2.1)) :=
    unused (S := S) fun u => by rw [e₀, e₁, inner_easy (by rw [e]; trivial)]
  cases e : s.1.2.1.pools id with
  | none => exact still (by simp only [control, e])
  | some p =>
    by_cases m : p.tag ≠ none ∧ b < p.blocks ∧ p.stage b = .fresh
    swap
    · exact still (by simp only [control, e, if_neg m])
    simp only [supplied, LawfulMonad.bind_assoc, bind_map_left]
    rw [← LawfulMonad.bind_assoc]
    have c : control s.1.1 i run (.inr (.commit id b)) s.1.2.1 =
        (fun r : Dig × _ => (.commit r.1 r.2, s.1.2.1.staged id p b (.committed r.1))) <$> op (.commit id p.set b) := by
      simp only [control, e, if_pos m]; rfl
    simp only [e₀, e₁, inner₀, inner₁, c, op, serve_map, serve_call, Functor.map_map]
    refine (used (E := fun r => Spent r.1.2 r.2.2.2 (.commit (id, i, b))) (hides_commit N (id, i, b)) (fun h => ?_)
      (fun _ => .map (calm_tape _)) ?_ (.map (.all (P := fun _ => True) _ fun _ => trivial) fun r _ => ?_)).mono fun _ _ => After.of rfl
    · have := hS _ h rfl
      simp only [Spent, level, e, Option.elim_some, m.2.2, rank] at this
      omega
    · rw [← _root_.map_bind]
      exact ((top_tape fair 0 (_, _)).map _).trans (.of_eq (Functor.map_map ..))
    · simp only [Spent, level, Ledger.staged, update_self, Option.elim_some, rank, le_refl]

end Glaze.Game.Streams
