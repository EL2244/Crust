import Block.Proof.Many.Last
import Block.Witness.Main
/-! # A forgery under the second key, and the tests of names -/
noncomputable section
namespace Block.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided.Many Classical Function Many
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

/-- It names a first try of key generation and leaves it alone, and then plays `forger` on a second one. -/
def second (msg : Bytes) : Adversary (many 2 caps) (Forgery τ) := fun x => do
  let _ ← call (Move.ideal (S := many 2 caps) none (.inl (.name 9 gen named0))); (forger msg x).via toMany
omit kit in
/-- **The goal is reached under the second key**, and the reduction that bets on the first key never wins. -/
def SecondKey : Prop := ∀ [Kit] msg, 0 < forgeryMany 2 caps {1} (second msg) ∧
  forgery caps {1} (atKey 0 {1} (second msg)) = 0
omit kit in
/-- A false variant of `ManyKeys`: one guess serves for all adversaries. -/
def OneGuess : Prop := ∀ [Kit] G Q C (A : Adversary (many G Q) (Forgery τ)), forgeryMany G Q C A ≤ forgery Q C (atKey 0 C A)
omit kit in
/-- **The tests of names leave room for blocks**: the relay of `Delivers`, which has a coin drawn, names a block and signs, passes them, and
each share is the home of infinitely many names. An adversary that draws a good name with certainty passes them too. -/
def Homed : Prop := (∀ [Kit] a msg, Block.Keeps (relay a msg)) ∧ (∀ old, {sid | home sid = old}.Infinite) ∧
  ∀ [Kit], Block.Keeps (Q := caps) fun _ => .draw (.pure 1) fun sid => go 0 (.inl (.other (.coin sid 0)))
omit kit in
/-- Control: **the tests bite.** A party that stores the share `old` joins a session under any name in the scheme with one key, and under no
name with another home in the scheme with many. The resource with many keys names no block there. -/
def Refuses : Prop := ∀ [Kit] G Q i n sid old (m : Machine), (m.stored old).isSome → home sid ≠ old →
  let x : Command τ ⊕ In := .inl (.other (.coin sid old))
  (protocol Q).step i n x () m = (do Machine.enter sid; pure ((none, [.token ()]), m)) ∧ (manyProtocol G Q).step i n x () m = m.quiet ∧
  ∀ (b : Prep) bad h S k N, b.nameUpTo G Q bad sid (.batch old h S k) N = b

abbrev Off (x : Move (scheme caps)) : Bool := Touches (· = 9) x ∨ Stray x
theorem keeps_of {α : Type} {p : Relay α} (h : p.Calls Off 0) : Law.Calls (Stray ·) p 0 := by
  induction p with
  | ret => trivial
  | draw d k ih => exact fun b _ => ih b (h b)
  | ask x k ih =>
    have e : ¬ (Touches (· = 9) x ∨ Stray x) := fun c => absurd h.1 (by simp [Off, c])
    exact ⟨by simp [(not_or.1 e).2], fun r => by simpa only [Nat.zero_sub] using ih r (by simpa only [Nat.zero_sub] using h.2 r)⟩
theorem off_one {y : Move (scheme caps)} (h : ¬ Touches (· = 9) y) (h' : ¬ Stray y) : (call y : Relay _).Calls Off 0 :=
  .call_zero (o := Off) (decide_eq_false (not_or.2 ⟨h, h'⟩)) 0
theorem off_go (n y) : (go n (.inr y)).Calls Off 0 := (off_one id (by rintro ⟨_, _, ⟨⟩, _⟩)).map
theorem off_round {n y s t a L} (e : s ≠ 9) (h : (go n y).Calls Off 0) : (round n y ⟨s, t, a, L⟩).Calls Off 0 :=
  .bind h fun _ => .bind (off_one (by exact e) id) fun _ => .pure _ 0
theorem off_vow {n y p} : (vow n y p).Calls Off 0 :=
  .bind (off_go ..) fun _ => .bind (off_one id id) fun _ => .bind (off_go ..) fun _ => .pure _ 0
theorem off_keygen : keygen.Calls Off 0 := .bind (off_one (by rintro (⟨⟨⟩⟩ | ⟨_, ⟨⟩, _⟩)) (by exact fun h => h trivial)).map fun _ =>
  .bind (off_round (by decide) (off_one (by rintro ⟨_, ⟨⟩, ⟨⟩⟩) (by rintro ⟨_, _, ⟨⟩, _⟩)).map) fun _ => .bind (off_round (by decide) (off_go ..)) fun _ => .bind off_vow fun _ =>
    .bind (off_round (by decide) (off_go ..)) fun _ => .bind off_vow fun _ => .bind (off_go ..) fun _ => .pure _ 0
theorem off_oracle (z) : (oracle z).Calls Off 0 := off_one id id
theorem avoids (msg x) : (forger msg x).Calls Off 0 :=
  .bind off_keygen fun _ => .bind (off_oracle _) fun _ => .bind (.via (k := 0) (o := fun _ => false) off_oracle (.none _ 0)) fun _ =>
    .bind (off_oracle _) fun _ => .pure _ 0
theorem home_one : home 1 = 0 := by simp [home, Nat.unpair]
theorem off_sign (a key dq msg) : (sign a key dq msg).Calls Off 0 :=
  .bind (off_one (by rintro ⟨_, ⟨⟩, ⟨⟩⟩) (by rintro ⟨_, _, ⟨⟩, h⟩; exact h home_one)).map fun _ => .bind (off_one (by exact fun h : home 1 = 9 => nomatch home_one.symm.trans h) id).map fun _ =>
    .bind (off_one (by rintro (⟨⟨⟩⟩ | ⟨_, ⟨⟩, ⟨⟩⟩)) (by exact fun h => h home_one)).map fun _ =>
    .bind (off_round (by decide) (off_one (by rintro ⟨_, ⟨⟩, ⟨⟩⟩) (by rintro ⟨_, _, ⟨⟩, _⟩)).map) fun _ => .bind off_vow fun _ => .bind (off_go ..) fun _ =>
    .bind (off_round (by decide) (off_one (by rintro ⟨_, ⟨⟩, ⟨⟩⟩) (by rintro ⟨_, _, ⟨⟩, _⟩)).map) fun _ => .bind (off_round (by decide) (off_go ..)) fun _ =>
    .bind (off_round (by decide) (off_go ..)) fun _ => .bind (off_round (by decide) (off_go ..)) fun _ =>
    .bind (.via (k := 0) (o := fun _ => false) off_oracle (.none _ 0)) fun _ => .bind (off_one (by rintro ⟨_, ⟨⟩, _⟩) (by rintro ⟨_, _, ⟨⟩, _⟩)).map fun _ =>
    .bind (off_go ..) fun _ => .pure _ 0
omit kit in
theorem homed : Homed := ⟨fun _ _ _ => keeps_of (.bind off_keygen fun _ => .bind (off_sign ..) fun _ => .pure _ 0),
  fun old => Set.infinite_of_injective_forall_mem (f := Nat.pair old) (fun _ _ e => (Nat.pair_eq_pair.1 e).2) fun n => by simp [home],
  fun _ _ m => by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact keeps_of (off_one (by rintro ⟨_, ⟨⟩, ⟨⟩⟩) (by rintro ⟨_, _, ⟨⟩, h⟩; exact h home_one)).map⟩
omit kit in
theorem refuses : Refuses := fun _ _ _ _ _ _ _ st h =>
  ⟨by simp only [Machine.step, Machine.start, st, if_true], if_pos ⟨_, _, rfl, h⟩, fun _ _ _ _ _ _ => if_neg fun c => h c.2.2.2.2⟩
theorem plays_later {α : Type} {A : Adversary (scheme caps) α} (off : ∀ x, Law.Calls Off (A x) 0) :
    Sim (Goes (g := 1) (· ∈ ({1} : Finset ℕ)) (· = 9)) ((capped _ caps).play {1} fun x => do
      let _ ← call (Move.ideal (S := many 2 caps) none (.inl (.name 9 gen named0))); (A x).via toMany) ((model caps).play {1} A) := by
  have fit' : gen.Fit (· ∈ ({1} : Finset ℕ)) := by
    rw [show (· ∈ ({1} : Finset ℕ)) = bad from funext fun _ => propext Finset.mem_singleton]; exact fit
  rw [many_play, scheme_play]
  refine .same (p := .draw Stock.key fun b => .draw Stock.key fun a => (do
      let _ ← call (Move.ideal (S := many 2 caps) none (.inl (.name 9 gen named0))); (A (seen {1})).via toMany).serve (capped _ caps).answer (first {1} [a, b]))
    (.draw _ fun b => ?_) fun σ h t => ?_
  swap
  · simp only [lawWith, each, PMF.bind_eq', PMF.pure_eq', PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]; rfl
  have left {α β} {T : α → β → Prop} {k : Pair → Ora α} {q : Ora β} (h : ∀ a, Sim T (k a) q) : Sim T (.draw Stock.key k) q :=
    have := Sim.same (T := fun b a => T a b) ⟨(Sim.draw _ h).2, (Sim.draw _ h).1⟩ (Prog.Same.sample_const Stock.key q).symm
    ⟨this.2, this.1⟩
  refine left fun a => ?_
  have T := ((tied_first (G := 2) (Q := caps) (g := 0) (C := {1}) (k := [a, b]) fun _ _ => rfl).renumber (sid := 9) rfl 0).accept
    (N := named0) rfl fit' (show 1 ≤ 2 by decide) (update_self ..) nofun
  rw [serve_seq, serve_call, ideal_yes (c := none) (tidy_first _).corrupt (by simp)
    (v := ((), (all 2 caps (· ∈ ({1} : Finset ℕ))).name 9 gen named0 (.empty, ⟨[a, b], 0⟩), .init _)) rfl, pure_bind]
  simp only [all, nameUpTo_eq]
  rw [if_pos ⟨rfl, fit', show ((0, 0, 0) + (1, 0, 0) : ℕ × ℕ × ℕ) ≤ (2, 0, 1) by decide, trivial, trivial⟩, if_pos (show Prep.empty.named 9 = none from rfl)]
  refine along ⟨⟨_, _, T⟩, ⟨rfl, rfl, by funext; simp [first, Log.Corrupt], by funext; simp [first, Log.Started], by funext; simp [first, Log.Noted]⟩,
    ⟨fun _ _ _ => rfl, fun o h => ⟨(update_of_ne h ..).symm, rfl, fun _ _ => .rfl, fun _ _ => .rfl, fun _ _ => rfl⟩, fun _ _ => .refl, rfl, rfl⟩, fun _ _ => rfl, rfl, rfl, rfl,
    fun _ _ => rfl, fun o h e => ?_, by simp [first, Log.Started], fun o t N _ h e => ?_, rfl⟩ _ (off _)
  · exact e.elim (· rfl |>.elim) fun ⟨_, _, e⟩ => nomatch (update_of_ne h ..).symm.trans e
  · exact nomatch (update_of_ne h ..).symm.trans e
theorem plays_second (msg) : Sim (Goes (g := 1) (· ∈ ({1} : Finset ℕ)) (· = 9)) ((capped _ caps).play {1} (second msg))
    ((model caps).play {1} (forger msg)) := plays_later fun _ => (avoids ..).law
omit kit in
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
omit kit in
theorem guessNeeded : ¬ OneGuess := fun h => letI := MoulinTracked.Signer.lines18
  absurd ((h 2 caps {1} (second [])).trans_eq (secondKey []).2) (not_le.2 (secondKey []).1)
end Block.Witness
