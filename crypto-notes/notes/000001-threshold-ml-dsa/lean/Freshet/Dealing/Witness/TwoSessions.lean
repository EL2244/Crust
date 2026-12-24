import Freshet.Dealing.Witness.Coordinator
import Freshet.Dealing.Statement.Carries
import Freshet.Dealing.Statement.OneFinal
/-! # Freshet, the preparation: two sessions on one view

The coordinator of `Dealing.Witness.Coordinator` runs one session. Here it runs two, one after the other (`twice`), so the
reduction `toViews` names two tables and plays both sessions in one views game.

* `TwoSessions`: in each valid setting all honest parties send a finalize vote in both sessions, on any two blocks of their views.
* `VotesLose`, a control: if both sessions vote on one block, the views game under `toViews` is lost, but for the loss of the
  dealing. So the joined bounds do not count such a finalization as a win.
* `SharedView`, a control with lots that are 0: the output passes the verifier and is valid in the views game, which is lost
  by the votes alone if both sessions vote on one block. Two blocks of one view can both get all honest finalize
  votes, one in each session, and either can be the one that is finalized. This is a limit of the game, whose records of votes
  are kept by session.
* `TwoBlocks`, a control: if the sessions vote on different blocks, the views game is lost too, unless the first session holds
  the key of the second. At the design's widths this has a chance of at most `K (1 + eS)/2^1000`. With lots that are 0 it is sure, and
  the views game is then won on a run that forges nothing.
* `RecordKept`: the rule of `OneFinal` holds on such runs exactly if the blocks are equal or share no record, as blocks of two
  epochs do. With equal blocks the run meets all premises of that claim. -/
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-- **The coordinator for two sessions.** It prepares session `κ'` and takes both votes on `M'` in its view `v'`. Then it runs
`coordinator` in session `κ`, on the same outline and entries, and outputs the finalization of `M`. -/
def twice (κ' : Fin G.U) (v' : Fin G.V) (M' : Bytes) (κ : Fin G.U) (π₀ : Plan G) (entries : Entries G) (v : Fin G.V)
    (M : Bytes) (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig) : Adversary G := fun i => do
  let _ ← prepare κ' π₀ entries
  let _ ← votes κ' v' M'
  coordinator κ π₀ entries v M who bad i
/-- The design with two sessions of one key from range 0, lots that are 0 and the scheme `preimage` for identity keys. -/
def zeroTwo : Setting := { design 2 1 [] (fun _ => 0) with
  share := .pure 0, nonce := .pure 0, Γ := preimage, shape := fun _ _ => 0 }

/-- **Both sessions reach finalize votes.** In each valid setting, for each outline, each table that passes the parties' test
with entries for `v` and `v'`, and blocks of these views, for sure: each honest party sent a finalize vote on `M` in session `κ`
and one on `M'` in session `κ'`, and the output on `M` is no forgery. The counts of moves are stated. -/
def TwoSessions : Prop := ∀ (G : Setting), G.Valid → ∀ (κ κ' : Fin G.U) (π : Plan G) (entries : Entries G) (v v' : Fin G.V)
  (M M' : Bytes) (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig), κ ≠ κ' → Outline π → π.Entries entries → (entries v).isSome →
  (entries v').isSome → G.view M = G.global κ v → G.view M' = G.global κ' v' →
  let 𝒜 := twice κ' v' M' κ π entries v M who bad
  (∀ i, (𝒜 i).Calls Move.isHash (2 * G.K * G.D + G.N + 10)) ∧
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) (2 * G.N * (G.N + G.K + 8))) ∧
  chance 𝒜 (fun e => e.F.M = M ∧ (∀ l ∉ G.C, (e.s.proc κ l).v3 v = some M ∧ (e.s.proc κ' l).v3 v' = some M') ∧
    ¬ e.Forged) = 1

/-- **Finalizations of one block lose the views game.** In each setting that meets `Fit`, at real widths too, let the coordinator run one
session, or two sessions that vote on one block. Then the run ends with consent for sure, and the views game under
`toViews` is won with chance at most the loss of the dealing. -/
def VotesLose : Prop := ∀ (G : Setting), G.Fit → ∀ (κ : Fin G.U) (π : Plan G) (entries : Entries G) (v : Fin G.V) (M : Bytes)
  (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig), Outline π → π.Entries entries → (entries v).isSome → G.view M = G.global κ v →
  (chance (coordinator κ π entries v M who bad) Ending.Consented = 1 ∧
    Views.chance G.views Views.fewFinal (toViews (coordinator κ π entries v M who bad)) ≤
      lossDeal G (G.K * G.D + G.N + 8 + G.N * (G.N + G.K + 9) * G.perMove)) ∧
  ∀ κ' v', κ ≠ κ' → (entries v').isSome → G.view M = G.global κ' v' →
    chance (twice κ' v' M κ π entries v M who bad) Ending.Consented = 1 ∧
    Views.chance G.views Views.fewFinal (toViews (twice κ' v' M κ π entries v M who bad)) ≤
      lossDeal G (2 * G.K * G.D + G.N + 10 + 2 * G.N * (G.N + G.K + 8) * G.perMove)

/-- **Two sessions on one view, with lots that are 0.** The setting meets `Fit`, and both sessions serve a view with two different
blocks. Take any blocks `M` and `M'` of this view, in either order of the sessions. For sure the output on `M` passes with an
honest vouch, and each of the 17 honest parties finalized `M` in one session and `M'` in the other. With the rule of consent
struck out, `toViews` wins the views game but for `2^-200`. With the rule, and `M' = M`, it wins with chance at most `2^-200`. -/
def SharedView : Prop := zeroTwo.Fit ∧ #(zeroTwo.Cᶜ) = 17 ∧ ∃ π entries v who bad,
  (∃ M M', M ≠ M' ∧ ∀ κ, zeroTwo.view M = zeroTwo.global κ v ∧ zeroTwo.view M' = zeroTwo.global κ v) ∧
  ∀ κ κ' M M', κ ≠ κ' → zeroTwo.view M = zeroTwo.global κ v → zeroTwo.view M' = zeroTwo.global κ' v →
    let 𝒜 : Adversary zeroTwo := twice κ' v M' κ π entries v M who bad
    chance 𝒜 (fun e => e.Passed ∧ e.F.M = M ∧
      ∀ l ∉ zeroTwo.C, (e.s.proc κ l).v3 v = some M ∧ (e.s.proc κ' l).v3 v = some M') = 1 ∧
    1 - 1 / 2 ^ 200 ≤ Views.chance zeroTwo.views (fun _ _ => True) (toViews 𝒜) ∧
    (M' = M → Views.chance zeroTwo.views Views.fewFinal (toViews 𝒜) ≤ 1 / 2 ^ 200)

/-- **Two blocks of one view.** Let the sessions vote on any two blocks, and let the output be on the block of session `κ`. The
reduction sends it to the first session that holds the card's key. If `κ` comes first, the run ends with consent for sure, and the views
game is won with chance at most the loss of the dealing. If `κ'` comes first, it must not hold the same key. So consent fails with
chance at most `K (1 + eS)/2^1000` if the first part of a key lot has width 64 or more, as in each row of the design, and the bound grows by this. This premise is needed. In `zeroTwo` both sessions hold the key 0. If `κ'` comes
first there and the blocks differ, `toViews` wins the views game but for `2^-200` on a run that forges nothing. -/
def TwoBlocks : Prop :=
  (∀ (G : Setting), G.Fit → ∀ (κ κ' : Fin G.U) (π : Plan G) (entries : Entries G) (v v' : Fin G.V) (M M' : Bytes)
    (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig), κ ≠ κ' → Outline π → π.Entries entries → (entries v).isSome →
    (entries v').isSome → G.view M = G.global κ v → G.view M' = G.global κ' v' →
    let 𝒜 := twice κ' v' M' κ π entries v M who bad
    let win := Views.chance G.views Views.fewFinal (toViews 𝒜)
    let loss := lossDeal G (2 * G.K * G.D + G.N + 10 + 2 * G.N * (G.N + G.K + 8) * G.perMove)
    (κ < κ' → chance 𝒜 Ending.Consented = 1 ∧ win ≤ loss) ∧
    ∀ (W : Widths) (eS μ : ℝ), G.views.S.Fit W eS μ → 64 ≤ W.s1 →
      1 - chance 𝒜 Ending.Consented ≤ G.K * (1 + eS) / 2 ^ 1000 ∧ win ≤ loss + G.K * (1 + eS) / 2 ^ 1000) ∧
  (∀ w ∈ Rows.rows, 64 ≤ w.widths.s1) ∧
  ∃ π entries v who bad, (∃ M M', M ≠ M' ∧ ∀ κ, zeroTwo.view M = zeroTwo.global κ v ∧ zeroTwo.view M' = zeroTwo.global κ v) ∧
    ∀ κ κ' M M', κ' < κ → M ≠ M' → zeroTwo.view M = zeroTwo.global κ v → zeroTwo.view M' = zeroTwo.global κ' v →
    let 𝒜 : Adversary zeroTwo := twice κ' v M' κ π entries v M who bad
    chance 𝒜 (fun e => e.Passed ∧ ¬ e.Forged) = 1 ∧ 1 - 1 / 2 ^ 200 ≤ Views.chance zeroTwo.views Views.fewFinal (toViews 𝒜)

/-- The blocks begin with one number of a view (8 bytes) and one note behind its length, as the specification's record reads them. -/
def sameView (M M' : Bytes) : Prop := M.take (9 + (M.getD 8 0).val) = M'.take (9 + (M'.getD 8 0).val)
/-- **The record is kept on honest runs, and it can fail.** In each valid setting, both blocks end with `N - 2f` honest finalize votes
under a key. The rule of one vote holds for sure if the blocks are equal or share no record, and it fails for sure if they differ
and share one. At each committee in the form of a chain, such a run on blocks of view 1 under two notes keeps the rule for
`sameView`, and a run on two blocks under one note breaks it. -/
def RecordKept : Prop :=
  (∀ (G : Setting), G.Valid → ∀ (same : Bytes → Bytes → Prop) (κ κ' : Fin G.U) (π : Plan G) (entries : Entries G) (v v' : Fin G.V)
    (M M' : Bytes) (who : Fin G.D ↪ Party G) (bad : G.Γ.Sig), κ ≠ κ' → Outline π → π.Entries entries → (entries v).isSome →
    (entries v').isSome → G.view M = G.global κ v → G.view M' = G.global κ' v' →
    chance (twice κ' v' M' κ π entries v M who bad) (fun e =>
      (∃ pk pk', G.N - 2 * G.f ≤ #(e.s.finalizers e.a pk M) ∧ G.N - 2 * G.f ≤ #(e.s.finalizers e.a pk' M')) ∧
      (e.s.OneVote same ↔ M = M' ∨ ¬ same M M' ∧ ¬ same M' M)) = 1) ∧
  ∀ (N : ℕ) (C : Finset (Fin N)) (K : ℕ) (pre : Bytes), 4 ≤ N → N ≤ 128 → #C = (N - 1) / 3 → 1 ≤ K →
    let G := committee N C 2 K pre 1 (fun _ => 0)
    let M (note rest : Fin 256) : Bytes := [0, 0, 0, 0, 0, 0, 0, 1, 1, note, rest]
    ∃ (π : Plan G) (entries : Entries G) (v : Fin G.V), ∀ who bad,
    let run (M' : Bytes) : Adversary G := twice (0 : Fin 2) v M' (1 : Fin 2) π entries v (M 7 0) who bad
    let both (M' : Bytes) (e : Ending G) : Prop :=
      ∃ pk pk', G.N - 2 * G.f ≤ #(e.s.finalizers e.a pk (M 7 0)) ∧ G.N - 2 * G.f ≤ #(e.s.finalizers e.a pk' M')
    chance (run (M 8 0)) (fun e => both (M 8 0) e ∧ e.s.OneVote sameView) = 1 ∧
    chance (run (M 7 1)) (fun e => both (M 7 1) e ∧ ¬ e.s.OneVote sameView) = 1
end Freshet.Dealing.Witness.Coordinator
