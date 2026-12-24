import OutsideTables.Known.Proof.Orders
import OutsideTables.Statement.Engine.Joined
import Common.Tools.Calls

/-! # Pins on single steps: what counts as signed, the cap, and the counts of calls

A bound stays true if its game is made easier. These statements fail if a message counts as signed too soon, if the cap is lower than stated, if a move is barred, or
if a count of calls admits no move. -/
noncomputable section
namespace OutsideTables.Pins
open Common Common.KeyOnly Finset Function Classical Wire Wire.Known
variable {p : Profile} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ}

def Quiet (B B' : Book p) : Prop := B'.key = B.key ∧ B'.signed = B.signed ∧ ∀ i l, View.list l ∈ B'.called i → View.list l ∈ B.called i
theorem quiet {B B' : Book p} (a : B'.key = B.key) (b : B'.signed = B.signed) (c : B'.called = B.called) : Quiet B B' := ⟨a, b, fun _ _ h => c ▸ h⟩
theorem quiet_calls {B B' : Book p} {j v} (a : B'.key = B.key) (b : B'.signed = B.signed)
    (c : B'.called = update B.called j (insert v (B.called j))) (hv : ∀ l, v ≠ .list l) : Quiet B B' := ⟨a, b, fun i l h => by
  rw [c, update_apply] at h; split at h
  · subst i; exact h.resolve_left fun e => hv l e.symm
  · exact h⟩
theorem list_quiet (B : Book p) (j n) (g : Open p → Option (Book p)) (h : ∀ o, ∀ B' ∈ g o, Quiet B B') : Quiet B (B.onList j n g).2 := by
  unfold Book.onList
  rcases B.lists j n with _ | o
  · exact quiet rfl rfl rfl
  · rcases e : g o with _ | B'
    · simp only [Option.elim, e]; exact quiet rfl rfl rfl
    · simp only [Option.elim, e]; exact h o B' e
theorem act_quiet (gate : Prop) (k) (x : Call p) (hx : ∀ j n m l y, x ≠ .list j n m l y) (B : Book p) : Leaves (fun r => Quiet B r.2) (B.act C Cs cap gate k x) := by
  have q : Quiet B B := quiet rfl rfl rfl
  cases x
  case list => exact (hx _ _ _ _ _ rfl).elim
  case mask j n i =>
    simp only [Book.act]
    generalize pick k = c
    rcases B.lists j n with _ | o
    · exact q
    rw [Option.elim_some]
    rcases o.seeds with _ | e
    · exact quiet rfl rfl rfl
    dsimp only
    split_ifs
    swap
    · exact quiet rfl rfl rfl
    refine leaves_bind (leaves_true _) fun π _ => ?_
    rcases π with _ | π
    · exact quiet rfl rfl rfl
    dsimp only
    generalize Book.records _ n = r
    rcases r with _ | r
    · exact quiet_calls rfl rfl rfl (by intro _ e; cases e)
    rw [Option.elim_some]
    split_ifs
    · exact leaves_map (leaves_all _ fun _ => quiet_calls rfl rfl rfl (by intro _ e; cases e))
    · exact quiet_calls rfl rfl rfl (by intro _ e; cases e)
  case seeds | «open» | answer | respond | «show» =>
    refine list_quiet B _ _ _ fun o B' e => ?_
    repeat' split at e
    all_goals cases e
    all_goals first | exact quiet rfl rfl rfl | exact quiet_calls rfl rfl rfl (by intro _ e; cases e)
  case ask n i =>
    rw [Book.act]
    rcases B.records n with _ | r
    · exact q
    rw [Option.elim_some]
    rcases r.masks i with _ | y
    · exact q
    rw [Option.elim_some]
    split
    exacts [leaves_map (leaves_all _ fun _ => quiet rfl rfl rfl), q]
  case spend j y =>
    show Quiet B (Prod.snd (_, _))
    dsimp only; split <;> exact quiet rfl rfl rfl
  all_goals simp only [Book.act]
  all_goals repeat' split
  all_goals first | exact quiet rfl rfl rfl | exact leaves_map (leaves_all _ fun _ => quiet rfl rfl rfl)
/-- **A message counts as signed only when all honest signers of one list have approved it.** In all games, a step adds a message only at a List on it, once each honest signer
has called on this list, and a holder has called on a list only by a List of its own. A stored key stays. -/
theorem signed_step (gate : Prop) (x : Call p) (B : Book p) : Leaves (fun r => (B.key ≠ none → r.2.key = B.key) ∧
    (∀ m ∈ r.2.signed, m ∈ B.signed ∨ ∃ j n l y, x = .list j n m l y ∧ ∀ i ∈ (B.listing j n m l).signers \ Cs, View.list (B.listing j n m l) ∈ r.2.called i) ∧
    ∀ i l, View.list l ∈ r.2.called i → View.list l ∈ B.called i ∨ ∃ n m s y, x = .list i n m s y ∧ l = B.listing i n m s) (Book.step C Cs cap gate x B) := by
  unfold Book.step
  split
  swap
  · rename_i e
    split
    · split_ifs
      exacts [⟨fun _ => rfl, fun _ => .inl, fun _ _ => .inl⟩, leaves_map (leaves_all _ fun _ => ⟨fun h => (h e).elim, fun _ => .inl, fun _ _ => .inl⟩)]
    · exact ⟨fun _ => rfl, fun _ => .inl, fun _ _ => .inl⟩
  by_cases hx : ∀ j n m l y, x ≠ .list j n m l y
  · exact leaves_mono (act_quiet gate _ x hx B) fun r q => ⟨fun _ => q.1, fun _ h => .inl (q.2.1 ▸ h), fun i l h => .inl (q.2.2 i l h)⟩
  push Not at hx
  obtain ⟨j, n, m, s, y, rfl⟩ := hx
  have c (i l) (h : View.list l ∈ update B.called j (insert (.list (B.listing j n m s)) (B.called j)) i) :
      View.list l ∈ B.called i ∨ ∃ n' m' s' y', Call.list j n m s y = .list i n' m' s' y' ∧ l = B.listing i n' m' s' := by
    rw [update_apply] at h; split at h
    · subst i; exact h.symm.imp_right fun e => ⟨n, m, s, y, rfl, View.list.inj e⟩
    · exact .inl h
  simp only [Book.act]
  split_ifs with a b
  · refine leaves_map (leaves_all _ fun _ => ⟨fun _ => rfl, fun m' h => ?_, c⟩)
    rcases List.mem_cons.1 h with rfl | e
    exacts [.inr ⟨j, n, s, y, rfl, b⟩, .inl e]
  · exact ⟨fun _ => rfl, fun _ => .inl, c⟩
  · exact ⟨fun _ => rfl, fun _ => .inl, fun _ _ => .inl⟩
/-- **The cap is the stated one.** Below it each made attempt is committed, on the ideal steps and at a hand-off on the engine. -/
theorem cap_met (B : Book p) (a split) (k : B.key ≠ none) (made : .attempt a ∈ B.made) (new : a ∉ B.committed) (room : B.tries < cap) (sums : split.Sums C a) (gate) :
    Leaves (fun r => r.1 ≠ none ∧ a ∈ r.2.committed ∧ r.2.tries = B.tries + 1) (Book.step C Cs cap gate (.commit a split) B) ∧
      a ∈ (Run.Frame.counted cap B a).committed := by
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 k
  refine ⟨?_, by rw [Run.Frame.counted, if_pos ⟨new, room⟩]; exact Set.mem_insert ..⟩
  simp only [Book.step, e, Book.act, if_pos (And.intro made (And.intro new (And.intro room sums)))]
  exact leaves_map (leaves_all _ fun _ => ⟨nofun, Set.mem_insert .., rfl⟩)
/-- **Each count admits all moves.** A program with at most `n` calls of any kind meets the counts of all three games at `n`. -/
theorem counts_met {α : Type} (n : ℕ) : (∀ A : Adversary p α, Prog.Calls (fun _ => true) A n → Adversary.Calls A n n) ∧
    (∀ (R : Rings p) (A : Player R α), Prog.Calls (fun _ => true) A n → Player.Calls A n n n n) ∧
    ∀ (F : Run.Frame p) C' (A : F.MailPlayer C C' α), Prog.Calls (fun _ => true) A n → Run.Frame.MailCalls A n n n n n n := by
  have (Q R) (A : Prog Q R α) (o) (h : Prog.Calls (fun _ => true) A n) : Prog.Calls o A n := h.of_le fun _ _ => rfl
  exact ⟨fun A h => ⟨(this _ _ A _ h).law, (this _ _ A _ h).law⟩,
    fun _ A h => ⟨(this _ _ A _ h).law, (this _ _ A _ h).law, (this _ _ A _ h).law, (this _ _ A _ h).law⟩,
    fun _ _ A h => ⟨this _ _ A _ h, this _ _ A _ h, this _ _ A _ h, this _ _ A _ h, this _ _ A _ h, this _ _ A _ h⟩⟩
/-- **No move at a signer is barred.** On messages each call of `H₊` and each draw, drop, List, Mask, Open, Respond, close, spend and restart is a step of the book, and the engine's list of moves holds it. -/
theorem moves_open {F : Run.Frame p} (x : Call p) (h : match x with
      | .plus .. | .draw _ | .drop .. | .list .. | .mask .. | .open .. | .respond .. | .close .. | .spend .. | .restart _ => True | _ => False) :
    Wire.Plain x ∧ Run.Frame.Late (F := F) (.call x) ∧ ∀ C' key e s, Wire.move (R := F.R) C C' Cs cap key (.call x) (e, s) = Wire.sending C Cs cap key x 0 (e, s) := by
  cases x <;> first | exact h.elim | exact ⟨trivial, trivial, fun _ _ _ _ => if_pos trivial⟩
/-- **The engine hands these moves on.** In both games on the engine, each move of `moves_open`, each call of `G`, and each enrolment, Take, reply to List, Answer and showing is the move on messages. -/
theorem engine_open {F : Run.Frame p} {C' Q Z β A B} (E : Run.Frame.Ports F C C' Q A Z β B) (x : Move F.R) (h : match x with
      | .oracle _ | .enrol .. | .take .. | .seeds .. | .answer .. | .show .. | .call (.plus ..) | .call (.draw _) | .call (.drop ..) | .call (.list ..) | .call (.mask ..)
      | .call (.open ..) | .call (.respond ..) | .call (.close ..) | .call (.spend ..) | .call (.restart _) => True
      | _ => False) (ν key υ s) : Run.Frame.turn Cs cap E key υ (.late x) s = Run.Frame.wired C C' Cs cap key x s ∧
    Run.Frame.turnWith ν Cs cap E key υ (.late x) s = Run.Frame.wired C C' Cs cap key x s := by
  have l : Run.Frame.Late x := by
    cases x <;> first | exact h.elim | trivial | (rename_i y; cases y <;> first | exact h.elim | trivial)
  exact ⟨if_pos l, if_pos l⟩

end OutsideTables.Pins
