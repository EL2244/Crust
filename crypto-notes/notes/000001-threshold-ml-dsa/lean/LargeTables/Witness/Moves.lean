import LargeTables.Statement.Programs.Ends
/-! # What the game on the engine shows, takes and counts, and what wins it

The witnesses under `Witness/Honest` play single courses. These claims hold on each state. -/
set_option exponentiation.threshold 600
noncomputable section
namespace LargeTables.Witness.Moves
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Wire Run Run.Frame
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F Q A Z β B)

theorem after {α γ : Type} {P : γ → Prop} (c : Prog Q A α) {f : α → Prog Q A γ} (h : ∀ a, Leaves P (f a)) : Leaves P (c >>= f) := by
  induction c with
  | ret a => exact h a
  | draw _ _ ih | ask _ _ ih => exact ih
/-- **The last test.** Two stored keys win, and with one key a valid signature wins if its own message is not signed. -/
theorem last_test : ∃ last : Bytes × Sig → F.Home → Prog (Q ⊕ Bytes) (Two A fun _ => Out) Prop,
    (∀ dealer ν P, play C C' N E dealer ν P = runs C C' N E dealer ν P >>= fun r => last r.1 r.2) ∧
    ∀ y s k, s.desk.book.key = some k → let valid := accepts (fun z => call (R := Two A fun _ => Out) (.inr z)) 55 k.pk y.1 y.2
      (s.split → last y s = (fun _ => True) <$> valid) ∧ (¬ s.split → y.1 ∉ s.desk.book.signed → last y s = valid) := by
  refine ⟨fun y s => match s.desk.book.key with
    | some k => do pure (s.split ∨ (← accepts (fun z => call (R := Two A fun _ => Out) (.inr z)) 55 k.pk y.1 y.2) ∧ y.1 ∉ s.desk.book.signed)
    | none => pure False, fun _ _ _ => ?_, fun _ _ _ e => ⟨fun h => by simp [e, h], fun a b => by simp [e, a, b]⟩⟩
  unfold play
  refine congrArg _ (funext fun r => ?_)
  dsimp only
  cases r.2.desk.book.key <;> simp only
/-- A dealt key that passes its test shows, each request for a salt gets the engine's reply, and the matrix shows once its seed is fixed. -/
theorem answered (dealt M own last ν j) (key : KeyOnly.Key) (t : KeyTest key.2) (s : F.Home) :
    Leaves (·.1 = some key.pub) (turn C C' N E (some key) M own last ν .key s) ∧
    Prod.fst <$> turn C C' N E dealt M own last ν (.draw j) s = port (E.draw j) ∧
    (s.seeded → turn C C' N E dealt M own last ν .matrix s = pure (some M, s)) := by
  refine ⟨if_pos t, ?_, fun h => by simp only [Frame.turn, if_pos h]⟩
  simp [Frame.turn]
/-- A list of key generation shows with its MAC for each other honest holder. -/
theorem macs (s : F.Home) (j l o₁ o₂ y) : Prod.fst <$> s.list (Q := Q) (A := A) C j l o₁ o₂ y =
    (fun m => some (y, m)) <$> each p.N fun i => if i ∈ Cᶜ.erase j then Frame.look (.mac l j i y) else pure 0 := by
  simp only [Home.list, bind_pure_comp, Functor.map_map]
/-- The premise on corrupt sets takes each set inside `C⁺`. -/
theorem any_set (X : F.Rules) (h : Setup F X ∅ C') (sub : C ⊆ C') : Setup F X C C' := ⟨h.profile, h.frame, h.rules, sub, h.sets.2⟩
/-- **A message is signed only by a list on which all honest signers have sent,** and a list of up to the profile's number of positions on free items is taken. -/
theorem lists (k : Public) (K : Book p) (j) (l : Listing p) :
    Leaves (fun y => y.2.signed = K.signed ∨ ∀ i ∈ l.signers, i ∉ C → { list := l } ∈ y.2.called i) (K.act C N k (.list j l)) ∧
    (#l.signers = p.T → j ∈ l.signers → l.positions ≠ [] → l.positions.length ≤ p.most → l.items.Nodup → (∀ y ∈ l.all, K.mark j y = some .free) →
      (∀ x ∈ l.positions, K.took j x.attempt = x.commit) → Leaves (·.1.isSome) (K.act C N k (.list j l))) := by
  refine ⟨?_, fun a b c d e f g => ?_⟩ <;> simp only [Book.act]
  · split_ifs with _ h
    · exact fun _ => .inr fun i a b => h i (mem_sdiff.2 ⟨a, b⟩)
    all_goals exact .inl rfl
  · rw [if_pos ⟨a, b, c, d, e, f, g⟩]
    split_ifs
    · exact fun _ => rfl
    · rfl
variable {R : Rings p} (W : Desk R) {X : Type} {Y : X → Type} (hashed : Bytes → With R X Y Out) (ν : Shares → PMF Pair)
/-- On messages a holder that waits sends its Commit below the cap, a release after the first that the book takes shows, and a showing that is taken frees the later attempts. -/
theorem sent (j a n i k numbers count π) :
    (W.book.mark j (.attempt a) = some .waits → (j, a) ∉ W.committed → W.book.tries < N → Prod.fst <$> W.move C N hashed ν (.commit j a) =
      sample (ν ((W.mine j).shares j a)) >>= fun y => some <$> (W.mine j).send C j [] W.matrix y (.commit a)) ∧
    (∀ o, W.book.next j n numbers count = some o → o.view.counts.length ≠ 1 → 
      Prod.fst <$> W.move C N hashed ν (.release j n numbers count π) = some <$> (W.mine j).send C j o.chals W.matrix 0 (.release o.view)) ∧
    Leaves (fun r => r.1 → r.2.book = W.book.free j n i) (W.move C N hashed ν (.show j n i k)) := by
  refine ⟨fun a b c => ?_, fun o e h => ?_, ?_⟩ <;> simp only [Desk.move]
  · rw [if_pos ⟨a, b, .inr c⟩]
    simp
  · simp only [e, Option.elim_some, h, and_false, if_false, pure_bind, if_true, Functor.map_map]
  · cases W.shown j n i
    · exact False.elim
    · refine after _ fun _ => ?_
      show _ → _
      split_ifs
      exacts [fun _ => rfl, False.elim]
/-- A call of `H` and a request for a salt count once each, apart. -/
theorem counted_apart (x j) : Frame.Player.Calls (F := F) (Z := Z) (β := β) (B := B) (.ask (.inl x) fun _ => .ask (.inr (.draw j)) fun _ => .ret ()) 1 0 0 1 := by
  simp [Frame.Player.Calls, Law.Calls]
/-- At `2^128` calls and `2^133` moves, the end term is at most forgery under the stock signer and `2^-198`. -/
theorem end_term (L pre S D) (h m : ℕ) (a : h ≤ 2 ^ 128) (b : m ≤ 2 ^ 133) : lastTerm L pre S D h m ≤ World.rom.euf65 false L (stock pre S D) + 1 / 2 ^ 198 := by
  have a : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast a
  have b : (m : ℝ) ≤ 2 ^ 133 := by exact_mod_cast b
  have : ((h : ℝ) + 2 ^ 18 * (m + 1)) ^ 2 ≤ (2 ^ 128 + 2 ^ 18 * (2 ^ 133 + 1)) ^ 2 := by gcongr
  refine (min_le_left ..).trans ?_
  simp only [stockTerm, MoulinCores.bits, Real.rpow_neg two_pos.le, Real.rpow_ofNat]
  linarith
end LargeTables.Witness.Moves
