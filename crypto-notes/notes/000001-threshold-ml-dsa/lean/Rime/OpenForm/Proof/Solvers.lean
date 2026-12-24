import Rime.OpenForm.Statement.Solvers
import Rime.OpenForm.Proof.Top
import Rime.OpenForm.Proof.Refill
import Rime.Proof.LateKeys
import Rime.Proof.LateKeys.Count
import Rime.Proof.Costs.AskTop
import Rime.Proof.End.Faces.Wide
import Rime.Proof.ExpandA.Top
/-! # The rows of the reductions hold for the open form -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Shared.Games Shared.GamesRime Common Common.Hop Rime.Bound Rime.Keygen
open Rime.Open (setting signer)
variable {ℓ : Line} {W : World ℓ.n}
theorem made_cut (weak : Bool) (j : ℕ) : Shaped (Costs.toStreamsCut ℓ W weak) Tries.Call.isOra (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) (16 * ℓ.K + 7) j False := by
  obtain ⟨ans, Inv, a, b, -⟩ := made_streams ℓ W weak j
  obtain ⟨-, b, -⟩ := Sess.otherShapes.2.1 ℓ W weak
  refine ⟨ans, fun _ => True, ⟨fun s x o => ?_, a.2⟩, ⟨b.first, fun x s o h => ?_, b.last⟩, fun _ _ => trivial, False.elim⟩
  · cases x <;> first | exact a.1 s _ o | cases o
  · obtain ⟨s, _ | _⟩ := s <;> cases x <;> first | exact b.host _ (s, false) o h | exact b.host _ (s, true) o h | trivial
theorem rowCut {U : PieceSet (setting ℓ W)} {i} (h : Keygen.Fit (signer ℓ W) U i (Sess.work ℓ)) (r : ℕ) : RowCut U i r := fun weak => by
  have k := two_le_width (setting ℓ W); have k' : 1 ≤ width (setting ℓ W) := by omega
  refine ((Shaped.comp' tools lasts k' (Wide.leads_planted tools h r False) (.comp' tools lasts k' (leads_tries U k False) (made_cut weak _))).mono
    (le_of_eq ?_) fun _ d => ⟨d.1, d.2.1⟩).solver' tools lasts (fun A => ?_) ?_ False.elim False.elim
  · simp [Wide.atop]
  · simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
  · omega
theorem rows : Rows := fun ℓ hℓ W U i y f ok =>
  let ⟨a, b⟩ := Wide.claims.2.2.2.2.2.1.1 ℓ hℓ W U i y f ok
  ⟨a, fun r => ⟨(b r).1, Wide.rowKemLate tools lasts Keygen.claims.2.2.2.2.1 (fitOpen hℓ f) r, (b r).2, rowCut (fitOpen hℓ f) r,
    Wide.endRows.1 ℓ hℓ W U i y f ok r⟩⟩
theorem sends_wide {G : Setting} {T : Signer G} (C : Whole.Coding T) {A : Wide.Both C} {N : ℕ}
    (h : Sends (Wide.Ask.isOra Whole.Ask.isOra) A N) : Sends Wide.mark ((Wide.toWide C).run A) (1 * (N + 2)) := by
  refine sends_on tools (Inv := fun _ => True) (Wide.wide_reads C) ⟨fun _ => trivial, fun x s u _ => ?_, fun _ _ _ => trivial⟩ h
  rcases x with p | ⟨(y | rho) | ⟨x, f⟩, h⟩
  exacts [(u rfl).elim, (u rfl).elim, (u rfl).elim, ⟨Bool.toNat_le _, fun _ => trivial⟩]
theorem sent : Sent := fun ℓ W w A N h => one_mul (2 * N + 2) ▸ sends_wide _ ((claims.2.2.2 ℓ W w).2.2 A N h).1
section
variable {U : PieceSet (setting ℓ W)} {i : Fin ℓ.n} (h : Keygen.Fit (signer ℓ W) U i (Sess.work ℓ)) (r : ℕ) {B : Inner ℓ W} {N : ℕ}
  (s : Sends Wide.mark B N)
include h s
theorem sends_dealt : Sends Dealt.Call.isOra (dealtStage U i r B) (1 * (N + 2)) := (Wide.leads_planted tools h r False).sends tools s
theorem asks_streams (weak : Bool) (y) :
    Law.Calls (fun _ => true) ((Sess.toStreams ℓ W weak).run (triesStage U i r B) y) (2 * ℓ.K * (2 ^ ℓ.n * (N + 4) + 2)) := by
  obtain ⟨a, -, d⟩ := Sess.otherShapes.2.1 ℓ W weak
  have z := sends_dealt h r s
  unfold triesStage
  generalize dealtStage U i r B = D at z ⊢
  have := sends_on tools a d ((leads_tries U le_rfl False).sends tools z) y
  rwa [one_mul] at this
theorem asks_session (j y) : Law.Calls (fun _ => true) (sessionForger U i r B j y) (N + 6) := by
  obtain ⟨_, b⟩ := (made_signer W.identity j 1).reads
  obtain ⟨u, -, v⟩ := Sess.otherShapes.1 ℓ W U
  have z := sends_dealt h r s
  unfold sessionForger
  generalize dealtStage U i r B = D at z ⊢
  have a := sends_on tools u v z
  have d := sends_on tools b (signer_steps W.identity j) a y
  exact Law.calls_mono d (by omega)
theorem asks_identity (j y) : Law.Calls (fun _ => true) (identityForger B j y) (N + 6) ∧
    Law.Calls (fun _ => true) (identityForgerHeads B j y) (N + 8) := by
  have k := (asksKey tools Keygen.claims.2.2.2.2.1 Keygen.claims.2.2.2.2.2 h 0).1 j
  have z : Sends Call.isOra (keyStage B) (1 * (N + 2)) := (Wide.leads_mat _ 2).sends tools s
  obtain ⟨ans, e⟩ := (Whole.shape _ (signer ℓ W)).2
  have t : (Whole.toRec (signer ℓ W)).Steps Call.isOra (onBelow (!Call.isOra ·)) (fun _ => True) 1 :=
    ⟨fun _ => trivial, fun x s o _ => by cases x <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  unfold identityForger identityForgerHeads
  generalize keyStage B = D at z ⊢
  exact ⟨Law.calls_mono (k D _ z y) (by beta_reduce; omega), Law.calls_mono (k _ _ (sends_on tools e t z) y) (by beta_reduce; omega)⟩
end
section
variable (c : Win) (U : PieceSet (setting ℓ W)) (i : Fin ℓ.n) (r : ℕ) (B : Inner ℓ W)
theorem asks_late (j l x) : Law.Calls (fun _ => true) (kemDistinguisher c U i r B j l x) (2 * (ℓ.n - 1)) := by
  unfold kemDistinguisher runStage
  generalize keyStage B = D
  exact Costs.decapsLate _ (signer ℓ W) c U i r j l D x
theorem asks_early (j) (l : Fin W.qRun) (x) : Law.Calls (fun _ => true)
    ((toPair W.kem (ℓ.n ^ 2) j l).run ((toKem (signer ℓ W) c U i).run (runStage U i r B)) x) (2 * (ℓ.n - 1)) := by
  unfold runStage
  generalize keyStage B = D
  exact Costs.asks.2.1 _ (signer ℓ W) c U i r j l D x
theorem asks_prf (κ) : Law.Calls (fun _ => true) (prfDistinguisher c U i r B κ)
    (W.qOff + 3 * Sess.work ℓ * W.qC + 2 * ℓ.n * W.qRun + 64) := by
  unfold prfDistinguisher runStage
  generalize keyStage B = D
  have := Costs.asks.2.2.1 ℓ W c U i r κ D ()
  rw [one_mul] at this
  exact this
end
theorem asked : Asked := by
  intro ℓ hℓ W U i _ f _ c r
  have h := fitOpen hℓ f
  refine ⟨fun j l => ⟨fun B x => ?_, fun B x => ?_⟩, fun κ B => @asks_prf ℓ W c U i r B κ, fun weak B N s y => ?_,
    fun j => ⟨fun B N s y => ?_, fun B N s y => ?_⟩, fun j B N s y => ?_⟩ <;> beta_reduce
  · exact @asks_late ℓ W c U i r B j l x
  · exact @asks_early ℓ W c U i r B j l x
  · exact @asks_streams ℓ W U i h r B N s weak y
  · exact (@asks_identity ℓ W U i h B N s j y).1
  · exact (@asks_identity ℓ W U i h B N s j y).2
  · exact @asks_session ℓ W U i h r B N s j y
theorem solvers : Solvers := ⟨Wide.claims.2.2.2.2.2.2, sent, rows,
  ⟨fun _ _ _ _ _ _ => Tool.Hyb.cca_late .., fun ℓ W weak => (Costs.streamsCut ℓ W weak).1, fun D => ⟨Refill.twin D, Refill.judged D⟩⟩, asked⟩
end Rime.Tie.OpenTie.Outer
