import MoulinUnaided.Proof.Many.Last
import MoulinUnaided.Witness.Main
/-! # A forgery under the second key -/
noncomputable section
namespace MoulinUnaided.Witness
open Common Common.Threshold Common.Channels Moulin Classical Function Many
open IdealSigner (Oracle)

/-- It names a first key generation and leaves it alone, and then plays `forger` on a second one. -/
def second (msg : Bytes) : Adversary (many 2 caps) (Forgery τ) := fun x => do
  let _ ← call (Move.ideal (S := many 2 caps) none (.inl (.name 9 gen named0))); (forger msg x).via toMany
/-- **The goal is reached under the second key**, and the reduction that bets on the first key never wins. -/
def SecondKey : Prop := ∀ msg, 0 < forgeryMany 2 caps {1} (second msg) ∧ forgery caps {1} (atKey 0 {1} (second msg)) = 0
/-- A false variant of `ManyKeys`: one guess serves for all adversaries. -/
def OneGuess : Prop := ∀ G Q C (A : Adversary (many G Q) (Forgery τ)), forgeryMany G Q C A ≤ forgery Q C (atKey 0 C A)

theorem avoids (msg x) : (forger msg x).Calls (Touches (· = 9) ·) 0 := by
  have one {y : Move (scheme caps)} (h : ¬ Touches (· = 9) y) : (call y : Relay _).Calls (Touches (· = 9) ·) 0 :=
    .call_zero (o := (Touches (· = 9) ·)) (decide_eq_false h) 0
  have g (n y) : (go n (.inr y)).Calls (Touches (· = 9) ·) 0 := (one id).map
  have r {n y t L} (h : (go n y).Calls (Touches (· = 9) ·) 0) : (round n y ⟨0, t, none, L⟩).Calls (Touches (· = 9) ·) 0 :=
    .bind h fun _ => .bind (one (by rintro ⟨⟩)) fun _ => .pure _ 0
  have v {n y p} : (vow n y p).Calls (Touches (· = 9) ·) 0 := .bind (g ..) fun _ => .bind (one id) fun _ => .bind (g ..) fun _ => .pure _ 0
  have k : keygen.Calls (Touches (· = 9) ·) 0 := .bind (one (by rintro (⟨⟨⟩⟩ | ⟨_, ⟨⟩, _⟩))).map fun _ =>
    .bind (r (one (by rintro ⟨_, ⟨⟩, ⟨⟩⟩)).map) fun _ => .bind (r (g ..)) fun _ => .bind v fun _ => .bind (r (g ..)) fun _ => .bind v fun _ =>
      .bind (g ..) fun _ => .pure _ 0
  have o (z) : (oracle z).Calls (Touches (· = 9) ·) 0 := one id
  exact .bind k fun _ => .bind (o _) fun _ => .bind (.via (k := 0) (o := fun _ => false) o (.none _ 0)) fun _ =>
    .bind (o _) fun _ => .pure _ 0
theorem plays_second (msg) : Sim (Goes (g := 1) (· ∈ ({1} : Finset ℕ)) (· = 9)) ((capped _ caps).play {1} (second msg))
    ((model caps).play {1} (forger msg)) := by
  have fit' : gen.Fit (· ∈ ({1} : Finset ℕ)) := by
    rw [show (· ∈ ({1} : Finset ℕ)) = bad from funext fun _ => propext Finset.mem_singleton]; exact fit
  rw [many_play, scheme_play]
  refine .same (p := .draw Stock.key fun b => .draw Stock.key fun a => (second msg (seen {1})).serve (capped _ caps).answer (first {1} [a, b]))
    (.draw _ fun b => ?_) fun σ h t => ?_
  swap
  · simp only [lawWith, each, PMF.bind_eq', PMF.pure_eq', PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]; rfl
  have left {α β} {T : α → β → Prop} {k : Pair → Ora α} {q : Ora β} (h : ∀ a, Sim T (k a) q) : Sim T (.draw Stock.key k) q :=
    have := Sim.same (T := fun b a => T a b) ⟨(Sim.draw _ h).2, (Sim.draw _ h).1⟩ (Prog.Same.sample_const Stock.key q).symm
    ⟨this.2, this.1⟩
  refine left fun a => ?_
  have T := ((tied_first (G := 2) (Q := caps) (g := 0) (C := {1}) (k := [a, b]) fun _ _ => rfl).renumber (sid := 9) rfl 0).accept
    (N := named0) rfl fit' (show 1 ≤ 2 by decide) (update_self ..)
  rw [second, serve_seq, serve_call, ideal_yes (c := none) (tidy_first _).corrupt (by simp)
    (v := ((), (all 2 caps (· ∈ ({1} : Finset ℕ))).name 9 gen named0 (.empty, ⟨[a, b], 0⟩), .init _)) rfl, pure_bind]
  simp only [all, nameUpTo_eq]
  rw [if_pos ⟨rfl, fit', by decide⟩, if_pos (show Prep.empty.named 9 = none from rfl)]
  refine along ⟨⟨_, _, T⟩, ⟨rfl, rfl, by funext; simp [first, Log.Corrupt], by funext; simp [first, Log.Started], by funext; simp [first, Log.Noted]⟩,
    ⟨fun _ _ _ => rfl, fun o h => ⟨(update_of_ne h ..).symm, rfl, fun _ _ => .rfl⟩, fun _ _ => .refl, rfl, rfl⟩, fun _ _ => rfl, rfl, rfl, rfl,
    fun _ _ => rfl, fun o h e => ?_, by simp [first, Log.Started], fun o t N _ h e => ?_⟩ _ (avoids ..)
  · exact e.elim (· rfl |>.elim) fun ⟨_, _, e⟩ => nomatch (update_of_ne h ..).symm.trans e
  · exact nomatch (update_of_ne h ..).symm.trans e
theorem secondKey : SecondKey := fun msg => by
  refine ⟨(forges msg).trans_eq (Sim.pr ((plays_second msg).bind fun ⟨a, w⟩ ⟨b, r⟩ ⟨e, t⟩ => by cases e; exact t.goal _) _).symm, ?_⟩
  have P := (plays (C := {1}) 0 (second msg)).also ((plays_second msg).surely (P := fun a => ∀ o, a.2.shared.1.1.drawn o ≠ none →
    a.2.shared.1.2.number o = 1) fun _ _ t o d => t.2.number o (fun e => d (t.2.idle o e)) (.inl d))
  refine le_antisymm (((P.2 (fun r => (model caps).unanswered 4 r.1 r.2) (fun _ => .ret False) ?_).pr _).trans_eq ?_) ENNReal.toReal_nonneg
  · rintro ⟨f, r⟩ ⟨_, w⟩ ⟨⟨rfl, u, H⟩, one⟩
    simp only [Model.unanswered, Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left]
    refine (Prog.Never.bind (Leaves.of_forall (fun _ => Prog.Never.bind (Leaves.of_forall (fun _ => Prog.Never.ret ?_) _)) _)).le _
    rintro ⟨⟨-, b, -⟩, -⟩
    obtain ⟨i, -, b⟩ := b.resolve_left id
    obtain ⟨n, -, -, nt⟩ := party₁.1 b
    obtain ⟨c, o, st, sc, ours⟩ := H.rours _ _ _ nt
    obtain ⟨c', st', d, -⟩ := H.tidy.noted _ _ _ (H.rnoted _ _ _ nt)
    cases H.tidy.once _ _ _ _ st st'
    exact absurd ((Ours.unique ours (H.tidy.rooted o (d o sc))).trans (one o (d o sc))) (by decide)
  · have := ((Prog.Never.bind (Leaves.of_forall (fun _ => Prog.Never.ret not_false) ((capped _ caps).play {1} (second msg)))).le (.ret False)).pr
      (.random Oracle.law)
    refine le_antisymm (this.trans_eq ?_) ENNReal.toReal_nonneg
    rw [Env.Pr, Env.law_random]; simp [lazy]
theorem guessNeeded : ¬ OneGuess := fun h => absurd ((h 2 caps {1} (second [])).trans_eq (secondKey []).2) (not_le.2 (secondKey []).1)
end MoulinUnaided.Witness
