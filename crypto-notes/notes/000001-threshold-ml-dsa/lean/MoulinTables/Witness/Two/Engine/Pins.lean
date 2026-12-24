import MoulinTables.Statement.Two.Engine.Digested
import Common.Tools.Calls
import Common.Tools.Prog
import MoulinTables.Witness.Engine.Pins

/-! # The counts and the moves of the games on keys, layers and digests leave the adversary free, in two rounds

A bound on a game says less if a count can not be met or a move is barred. These claims fail under such a change, for each corrupt set. -/
noncomputable section
namespace MoulinTables.Two.Run.Pins
open Common Common.KeyOnly Finset SeedEngine SeedEngine.Setting _root_.MoulinTables.Two.Wire Opened
open _root_.MoulinTables.Two.Run.Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L) {α : Type}

/-- **Each adversary with at most `n` calls and moves of any kinds meets all counts at `n`.** -/
theorem counts_met (n : ℕ) : let c : Tally := ⟨n, n, n, n, n, n, n, n, n⟩
    (∀ P : KeyedPlayer V α, P.Calls (fun _ => true) n → KeyedCalls P c) ∧ (∀ P : L.Player α, P.Calls (fun _ => true) n → L.Calls P c n) ∧
    ∀ P : G.Player α, P.Calls (fun _ => true) n → G.Calls P c n n := by
  have any {Q : Type} {R : Q → Type} {P : Prog Q R α} (h : P.Calls (fun _ => true) n) (o) : P.Calls o n := h.of_le fun _ _ => rfl
  have layer (P : L.Player α) (h : P.Calls (fun _ => true) n) : L.Calls P ⟨n, n, n, n, n, n, n, n, n⟩ n :=
    ⟨any h _, any h _, any h _, any h _, any h _, any h _, any h _, fun o => (ite_self n).symm ▸ any h _, any h _⟩
  refine ⟨fun P h => ⟨any h _, any h _, any h _, any h _, any h _, any h _, any h _, fun o => (ite_self n).symm ▸ any h _⟩, layer, fun P h => ⟨layer _ ?_, any h _⟩⟩
  rw [← one_mul n]
  refine Prog.Calls.via (fun x => ?_) h
  rcases x with _ | _ | _ | _
  all_goals first | exact Prog.Calls.call_one _ | exact Prog.Calls.sample _ _
/-- **The moves of the game on digests.** They are also moves on layers. A read under another label, or under a key that is not hidden, is one of them. -/
theorem moves_allowed : (∀ x, Digests.Allows L x → L.Allows x) ∧ (∀ a b c, Digests.Allows L (.key a b c)) ∧ (∀ j, Digests.Allows L (.draw j)) ∧
    (∀ j x, Digests.Allows L (.start j x)) ∧ (∀ j n y, Digests.Allows L (.collect j n y)) ∧ (∀ j a, Digests.Allows L (.commit j a)) ∧
    (∀ x, (∀ κ l i, x ≠ .plus κ l i) → Digests.Allows L (.late x)) ∧ (∀ z, (∀ j a x, z ≠ .stream j a x) → Digests.Allows L (.engine (.inl z))) ∧
    (∀ j a x, x ≠ L.label ∨ a ∉ hiddenKeys {(F.setting C C').plus} → Digests.Allows L (.engine (.inl (.stream j a x)))) ∧
    (∀ k a e, Digests.Allows L (.engine (.inr (.pad k (.commit a) e)))) ∧ (∀ x j a, Digests.Allows L (.engine (.inr (.seed x j a)))) ∧
    ∀ s, Digests.Allows L (.engine (.inr (.stream s))) := by
  refine ⟨fun _ h => h.1, ?_, ?_, ?_, ?_, ?_, fun x h => ?_, fun z h => ?_, fun _ _ _ h => ⟨h, trivial⟩, ?_, ?_, ?_⟩
  rotate_left 5
  · cases x <;> first | exact ⟨trivial, trivial⟩ | exact (h _ _ _ rfl).elim
  · cases z <;> first | exact ⟨trivial, trivial⟩ | exact (h _ _ _ rfl).elim
  all_goals (intros; exact ⟨trivial, trivial⟩)
/-- **The calls of `Hash` whose labels hold no view stay.** -/
theorem hash_allowed (z) (b : ∀ v i j k, z ≠ .body v i j k) (l : ∀ v i j k, z ≠ .lock v i j k) : Digests.Allows L (.hash z) := by
  cases z <;> first | exact ⟨trivial, trivial⟩ | exact (b _ _ _ _ rfl).elim | exact (l _ _ _ _ rfl).elim
/-- **The calls after Commit reach the book of the signers,** from each memory. A party takes `w*` once it has sent its Commit. -/
theorem late_admitted (W : Desk F.R) (j : p.Party) : let ok (x) := Frame.Late x ∧ W.Admits x
    (∀ l, ok (.list j l)) ∧ (∀ n t m, ok (.step j n t m)) ∧ (∀ n, ok (.close j n)) ∧ (∀ y, ok (.spend j y)) ∧ ok (.restart j) ∧
      ∀ a w, (j, a) ∈ W.committed → ok (.take j a w) :=
  ⟨fun _ => ⟨trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fun _ _ h => ⟨trivial, h⟩⟩
/-- **A party that waits sends its Commit** on digests while the cap allows it. -/
theorem commit_sent (N : ℕ) (key : Key) (j : p.Party) (a : Name) (s : F.Home) (k : L.Rings) (w : s.desk.Waits j a) (cap : s.desk.book.tries < N) :
    Leaves (·.1.isSome) (G.turn N key (.commit j a) (s, k)) := by
  simp only [Digests.turn, Layers.turn, if_pos (And.intro w (Or.inr cap))]
  simp only [Common.via_bind]
  repeat first | exact rfl | refine MoulinTables.Run.Pins.after _ fun _ => ?_
/-- **The last test of the game on digests.** The stock verifier accepts, the key stands and the message is not signed, whatever else was signed. -/
theorem last_test (N : ℕ) : ∃ host : Key → (x : Bytes ⊕ Digests.Move L) → F.Home × L.Rings → G.Code (Two (fun _ => Out) G.Reply x × F.Home × L.Rings),
    (∀ key x s, host key (.inr (.inl x)) s = G.turn N key x.1 s) ∧ ∀ P : KeyShown → G.Player (Bytes × Sig),
    G.play N P = (aside L.law <| aside G.law <| aside (fun _ => unif Out) <| aside Table.law do
      let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2)
      let ((msg, σ), s, _) ← (P w).serve (σ := F.Home × L.Rings) (host key) ({ fixed := True }, fun _ => none)
      pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)) := by
  refine ⟨?_, ?_, fun P => ?_⟩
  case refine_3 => rw [Digests.play]
  exact fun _ _ _ => rfl

end MoulinTables.Two.Run.Pins
