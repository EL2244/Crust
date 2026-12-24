import MoulinCores.Statement.Engine.Joined
import Common.Tools.Calls
import Common.Tools.Prog

/-! # The game on the engine answers, shows and counts what it says

A bound on a game says less if a move is barred, a reply is hidden or the last test asks for more. These claims fix the game of
`Main.joinedOnEngine`, on each memory and for each corrupt set. -/
noncomputable section
namespace MoulinCores.Run.Moves
open Common Common.KeyOnly Finset Classical SeedEngine SeedEngine.Setting Wire
open _root_.MoulinCores.Run.Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (ν : Vec 5 Short → PMF Pair) (N : Counts)
  {Q Z β α : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B) (key : Key) (s : F.Home C C')

theorem after {Q β γ : Type} {R : Q → Type} {P : γ → Prop} (x : Prog Q R β) {f : β → Prog Q R γ} (h : ∀ a, Leaves P (f a)) : Leaves P (x >>= f) := by
  induction x with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem mapped {Q β γ : Type} {R : Q → Type} {P : γ → Prop} (g : β → γ) {x : Prog Q R β} (h : Leaves (fun a => P (g a)) x) : Leaves P (g <$> x) := by
  induction x with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem either {Q γ : Type} {R : Q → Type} {P : γ → Prop} {c : Prop} {_ : Decidable c} {x y : Prog Q R γ} (a : Leaves P x) (b : Leaves P y) :
    Leaves P (if c then x else y) := by split <;> assumption
/-- **The first values and the last test.** The adversary gets the values that key generation opens on the true key. It wins if the stock verifier
accepts, the key stands and the message is not signed, whatever else was signed. -/
theorem last_test : ∃ host : Key → (x : Bytes ⊕ F.Turn Z) → F.Home C C' → F.Code Q A (Two (fun _ => Out) (Turn.Reply β B) x × F.Home C C'),
    (∀ key s, (∀ z, host key (.inl z) s = (·, s) <$> hashed z) ∧ ∀ x, host key (.inr x) s = turnWith ν N E key x s) ∧ ∀ P,
    playShown ν N E P = (aside (fun _ => unif Out) <| aside Table.law do
      let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
      let ((msg, σ), s) ← (P w).serve (host key) {}
      pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)) :=
  ⟨fun key => fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turnWith ν N E key x s, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => by
    unfold playShown; congr! 8⟩
/-- **A message is signed only by an attempt on which all honest signers have handed it to Top.** -/
theorem signed_by_all (K : Book p) (pk : PK) (n : ℕ) (r : MoulinCores.Request p) (x : Act p) : Leaves (fun y => y.2.signed = K.signed ∨
    ∃ i j msg, x = .top i j msg ∧ y.2.signed = msg :: K.signed ∧ ∀ l ∈ p.signers r.crew, l ∉ C → y.2.tops (n, i) l = some msg) (K.act C N pk n r x) := by
  cases x
  case top i j msg =>
    simp only [Book.act]
    split_ifs with _ h
    · exact fun _ => .inr ⟨i, j, msg, rfl, rfl, fun l a b => by simpa using h l (mem_sdiff.2 ⟨a, b⟩)⟩
    · exact fun _ => .inl rfl
    · exact .inl rfl
  all_goals
    simp only [Book.act]
    repeat' first | with_reducible refine either ?_ ?_ | with_reducible refine mapped _ ?_ | with_reducible refine after _ fun _ => ?_ | split
    all_goals
      first | refine Or.inl ?_ | refine fun _ => Or.inl ?_
      rfl
/-- **The steps after the message are taken** on each message and each reported value, whatever other attempts the signer has open. -/
theorem taken (K : Book p) (pk : PK) (n i : ℕ) (r : MoulinCores.Request p) (j : p.Party) (v : View) :
    let ok (x : Act p) := Leaves (·.1.isSome) (K.act C N pk n r x)
    (K.phase j (n, i) = some (.ready, v) → ∀ msg, ok (.top i j msg)) ∧ (K.phase j (n, i) = some (.topped, v) → ∀ w, ok (.hear i j w)) ∧
      (∀ t, K.phase j (n, i) = some (.after t, v) → ∀ ψ D, ok (.tell i j ψ D)) ∧
      (K.phase j (n, i) = some (.releasing, v) → K.held j (.nonce (r.nonce i)) = some (.bound (n, i)) → ok (.release i j)) := by
  refine ⟨fun h msg => ?_, fun h w => ?_, fun t h ψ D => ?_, fun h g => ?_⟩
  all_goals simp only [Book.act, h, Option.map_some, if_true]
  · exact mapped _ (either (fun _ => rfl) fun _ => rfl)
  · exact after _ fun _ => after _ fun _ => rfl
  · rfl
  · rw [if_pos g]
    exact mapped _ (either (fun _ => rfl) rfl)
/-- **The steps after the message, drops and restarts are admitted** from each memory, and Release is while the cap on tests is not reached. -/
theorem admitted (W : Desk F.rings) (n i : ℕ) (j : p.Party) : let ok (x) := Late x ∧ W.Admits N x
    (∀ m, ok (.act n (.top i j m))) ∧ (∀ w, ok (.act n (.hear i j w))) ∧ (∀ κ, ok (.act n (.open i j κ))) ∧ (∀ ψ D, ok (.act n (.tell i j ψ D))) ∧
      (#W.tested < N.tests → ok (.act n (.release i j))) ∧ ok (.act n (.close i j)) ∧ (∀ y, ok (.drop j y)) ∧ ok (.restart j) :=
  ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun h => ⟨trivial, .inr h⟩,
    ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
/-- **The public key shows** if it passes its test, at the first call and later. -/
theorem key_shown (a b) : Leaves (·.1 = if s.desk.book.keyed then s.desk.book.key else if KeyTest key.2.1 then some key.pub else none)
    (turnWith ν N E key (.key a b) s) := by
  simp only [turnWith, turn]
  split_ifs
  all_goals first | rfl | exact after _ fun _ => rfl
/-- **Moves are answered.** Once the key stands each salt gets the engine's reply, calls of the engine and starts on other strings pass, weights show once an attempt is rounded, a signer whose tests hold joins up to
the cap on attempts, and a run that is told to fail acts in the book. -/
theorem answered (j : p.Party) : (s.desk.book.key ≠ none → (·.1) <$> turnWith ν N E key (.draw j) s = port (E.draw j)) ∧
    (∀ z, turnWith ν N E key (.engine z) s = (·, s) <$> port (E.pass z)) ∧
    (∀ x, turnWith ν N E key (.start j (.inr x)) s = (·, s) <$> port (E.start j (.inr x) 0)) ∧
    (∀ a ∈ s.desk.book.rounded, ∀ v, Leaves (·.1.isSome) (turnWith ν N E key (.hash (.weights a v)) s)) ∧
    (∀ o, ((s.list o).local' N C (.act (s.number o) (.join j))).1.isSome → (s.list o).desk.book.tries ≤ N.tries → (s.join N C j o).isSome) ∧
    ∀ m n, s.runs j m = some n → Leaves (·.2.desk.book = (s.local' N C (.act n (.fail j))).2) (turnWith ν N E key (.fail j m) s) := by
  refine ⟨fun h => ?_, fun _ => rfl, fun _ => rfl, fun a h v => ?_, fun o a b => ?_, fun m n h => ?_⟩
  · simp only [turnWith, turn, if_neg h, Functor.map_map, id_map']
  · simp only [turnWith, turn]
    rw [if_pos (show s.desk.Answers (.weights a v) from h)]
    exact fun _ => rfl
  · simp only [Front.join, if_pos (And.intro a b), Option.isSome_some]
  · simp only [turnWith, turn, h, Option.elim_some]; rfl
/-- **Calls of `H` are no moves.** An adversary with `h` calls of `H` and `m` other calls and moves meets the counts. -/
theorem counted_apart (P : F.MailPlayer C C' α) (h m : ℕ) (a : P.Calls Sum.isLeft h) (b : P.Calls Sum.isRight m) : MailCalls P h m m m := by
  refine ⟨a, ?_, ?_, ?_⟩
  all_goals exact b.of_le fun x e => by cases x <;> first | rfl | cases e
end MoulinCores.Run.Moves
