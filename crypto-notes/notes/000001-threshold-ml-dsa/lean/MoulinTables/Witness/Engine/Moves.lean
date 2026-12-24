import MoulinTables.Witness.Engine.Pins
import MoulinTables.Statement.Engine.Translator

/-! # The game on the engine answers, shows and counts what it says, in three rounds

`Witness/Engine/Pins` fixes the games on keys and on digests. These claims fix the game of `Main.onEngine`, on each memory and for each corrupt set. -/
set_option exponentiation.threshold 600
noncomputable section
namespace MoulinTables.Run.Moves
open Common Common.KeyOnly Finset Classical SeedEngine SeedEngine.Setting Wire
open _root_.MoulinTables.Run.Frame
open Pins (after)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : ℕ) {Q Z β α : Type} {A : Q → Type} {B : Z → Type}
  (E : Ports F C C' Q A Z β B) (key : Key) (υ : F.Dg → F.Rounds) (s : F.Home)

/-- **The last test.** The stock verifier accepts, the key stands and the message is not signed, whatever else was committed or signed. -/
theorem last_test : ∃ host : Key → (F.Dg → F.Rounds) → (x : Bytes ⊕ F.Turn C C' Z) → F.Home → F.Code Q A (Two (fun _ => Out) (Turn.Reply β B) x × F.Home),
    (∀ key υ s, (∀ z, host key υ (.inl z) s = (·, s) <$> hashed z) ∧ ∀ x, host key υ (.inr x) s = turn N E key υ x s) ∧ ∀ P,
    play N E P = (aside (fun _ => unif Out) <| aside Table.law do
      let key ← sample (ideal Stock.key); let υ ← sample (unif (F.Dg → F.Rounds))
      let ((msg, σ), s) ← P.serve (host key υ) {}
      pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)) :=
  ⟨fun key υ => fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn N E key υ x s, fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => by
    unfold play; congr! 8⟩
/-- **A message is signed only by a list on which all honest signers have sent.** -/
theorem signed_by_all (C C' : Finset p.Party) (k : Public) (K : Book p) (x : MoulinTables.Call p) : Leaves (fun y => y.2.signed = K.signed ∨
    ∃ j l, x = .list j l ∧ y.2.signed = l.msg :: K.signed ∧ ∀ i ∈ l.signers, i ∉ C → { list := l } ∈ y.2.called i) (K.act C C' N k x) := by
  cases x
  case list j l =>
    simp only [Book.act]
    split_ifs with _ h
    · exact fun _ => .inr ⟨j, l, rfl, rfl, fun i a b => h i (mem_sdiff.2 ⟨a, b⟩)⟩
    all_goals exact .inl rfl
  all_goals
    simp only [Book.act, Option.elim]
    repeat' first | exact .inl rfl | exact fun _ => .inl rfl | split | refine after _ fun _ => ?_ | (dsimp only; split_ifs)
/-- **Lists and later requests are taken** on each message and on each reported number, whatever other lists the party has open. A later request first picks the
challenges, and is answered if Pick admits each of them. -/
theorem taken (C C' : Finset p.Party) (k : Public) (K : Book p) (j : p.Party) :
    (∀ l : Listing p, l.signers ⊆ p.preparers → #l.signers = p.T → j ∈ l.signers → l.positions ≠ [] → l.positions.length ≤ 16 → l.items.Nodup →
      K.mark j (.coin l.coin) = some .free → (∀ y ∈ l.items, K.mark j y = some .free) → (∀ x ∈ l.positions, K.took j x.attempt = x.commit) →
      Leaves (·.1.isSome) (K.act C C' N k (.list j l))) ∧
    ∀ n o toss reply more, K.lists j n = some o → reply.length = o.chals.length - o.sent → o.chals.length + more ≤ o.view.list.positions.length →
      0 < reply.length + more → ∃ f, (∀ picks, none ∉ picks → Leaves (·.1.isSome) (f picks)) ∧ K.act C C' N k (.step j n toss reply more) =
        (List.range' o.chals.length more).mapM (pick k o.view.list (if o.view.steps = [] then toss else o.view.toss)) >>= f := by
  refine ⟨fun l a b c d e f g h i => ?_, fun n o toss reply more h a b c => ?_⟩
  · simp only [Book.act]
    rw [if_pos ⟨a, b, c, d, e, f, g, h, i⟩]
    split_ifs
    · exact fun _ => rfl
    · rfl
  · simp only [Book.act, h, Option.elim_some]
    rw [if_pos ⟨a, b, c⟩]
    refine ⟨_, fun picks hp => ?_, rfl⟩
    simp only [if_neg hp, Option.elim]
    repeat' first | exact rfl | split | refine after _ fun _ => ?_
/-- **The adversary names the points of `C⁺` on the key,** as a function of the public key. -/
theorem named (a b) (h : ¬ s.desk.book.keyed) (t : KeyTest key.2) : Leaves (fun y => ∀ j i l, (y.2.mine j).s₁ i l =
    F.R.ptsQ.fill (F.R.lanes.x i) C'.1 (key.2.1 l) ((a (some key.pub)).s₁ i · l) j) (turn N E key υ (.key a b) s) := by
  simp only [turn, if_neg h, if_pos t, Option.isSome_some, if_true]
  exact after _ fun _ _ _ _ => rfl
/-- **The public key shows** if it passes its test, at the first call and later. -/
theorem key_shown (a b) : Leaves (·.1 = if s.desk.book.keyed then s.desk.book.key else if KeyTest key.2 then some key.pub else none)
    (turn N E key υ (.key a b) s) := by
  simp only [turn]
  split_ifs
  all_goals first | rfl | exact after _ fun _ => rfl
/-- **Once the streams are named and the key stands,** a read shows the pieces, and each salt and each start gets the engine's reply. Calls of the
engine and of the hash always pass. -/
theorem answered : (s.desk.book.key ≠ none → (∀ j, (·.1) <$> turn N E key υ (.draw j) s = port (E.draw j)) ∧ (s.fixed →
      (∀ rid, turn N E key υ (.read rid) s = pure (some (υ rid), s)) ∧ ∀ j x, (·.1) <$> turn N E key υ (.start j x) s = port (E.start j x))) ∧
    (∀ z, turn N E key υ (.engine z) s = (·, s) <$> port (E.pass z)) ∧ ∀ z, turn N E key υ (.hash z) s = (·, s) <$> look (.hash z) := by
  refine ⟨fun h => ⟨fun j => ?_, fun f => ⟨fun _ => ?_, fun j x => ?_⟩⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [turn, if_neg h, Functor.map_map, id_map']
  · simp only [turn, if_pos (And.intro f h)]
  · simp only [turn, if_pos (And.intro f h), Functor.map_map, id_map']
/-- **Messages leave.** A party that waits sends its Commit while the cap allows it, a list that is taken sends its message, the true accept seed is
taken at a showing, and a call for a shift is admitted. -/
theorem sent (j : p.Party) : (∀ a, s.desk.Waits j a → s.desk.book.tries < N → Leaves (·.1.isSome) (turn N E key υ (.commit j a) s)) ∧
    (∀ l, Leaves (fun y => y.1.1.isSome → y.1.2.isSome) (turn N E key υ (.late (.list j l)) s)) ∧
    (∀ n i κ, s.desk.kitAt j n i = some κ → Leaves (·.1) (turn N E key υ (.show j n i ((s.mine j).accept κ)) s)) ∧
    ∀ κ l i, Frame.Late (.plus κ l i : MoulinTables.Call p) ∧ s.desk.Admits (.plus κ l i) := by
  refine ⟨fun a w cap => ?_, fun l => ?_, fun n i κ h => ?_, fun _ _ _ => ⟨trivial, trivial⟩⟩
  · simp only [turn, if_pos (And.intro w (Or.inr cap))]
    exact after _ fun _ => after _ fun _ => rfl
  · simp only [turn, Frame.Late, Desk.Admits, and_self, if_true]
    refine after _ fun ⟨⟨r, _⟩, _⟩ => ?_
    cases r with
    | none => exact fun h => nomatch h
    | some r => exact after _ fun _ _ => rfl
  · simp only [turn]
    rw [if_pos ⟨κ, h, rfl⟩]
    trivial
/-- **Calls of `H` are no moves.** An adversary with `h` calls of `H` and `m` other calls and moves meets the counts. -/
theorem counted_apart (P : F.MailPlayer C C' α) (h m : ℕ) (a : P.Calls Sum.isLeft h) (b : P.Calls Sum.isRight m) : MailCalls P h m m m m := by
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  all_goals exact b.of_le fun x e => by cases x <;> first | rfl | cases e
/-- **The end term** is key-only forgery beside `2^-224`, at `2^140` calls of the hash and `2^125` moves. -/
theorem end_term (C C' : Finset p.Party) (D : MoulinTables.Adversary p (Bytes × Sig)) (h m : ℕ) (a : h ≤ 2 ^ 140) (b : m ≤ 2 ^ 125) :
    endTerm C C' N D h m ≤ World.rom.nma65 true (forger C C' N D) + 1 / 2 ^ 224 := by
  have a' : (h : ℝ) ≤ 2 ^ 140 := by exact_mod_cast a
  have b' : (m : ℝ) ≤ 2 ^ 125 := by exact_mod_cast b
  have e : MoulinCores.bits 512 = 1 / 2 ^ 512 := by rw [MoulinCores.bits, Real.rpow_neg zero_le_two, Real.rpow_ofNat, one_div]
  rw [endTerm, e]
  refine add_le_add le_rfl ?_
  calc _ ≤ ((2 : ℝ) ^ 140 + 2 ^ 18 * (2 ^ 125 + 1)) ^ 2 * (1 / 2 ^ 512) := by gcongr
    _ ≤ _ := by norm_num
end MoulinTables.Run.Moves
