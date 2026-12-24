import LateApproval.Proof.Contains.Three
import LateApproval.Proof.Gate.Run
import LateApproval.Proof.Games

/-! # Three rounds around the engine: the games with a gate hold the games where List approves -/
noncomputable section
namespace LateApproval.Three.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame
open MoulinTables.Wire (Table)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {G : Gate p} {N : ℕ}
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type}

/-- A call that is no List. -/
theorem still_filled {K : Book p} (h : Filled C G K) (D : Finset p.Party) (x : MoulinTables.Call p) (b : ∀ r, Three.door.joins x r = none) :
    Filled C G (still C D N K x) := by
  have := h.step (Q := N) D x
  unfold still
  split
  · next r e => rw [e] at this; change Filled C (G.join _) _ at this; rwa [b] at this
  · exact h
theorem fold_filled (j : p.Party) (l : List Item) {K : Book p} (h : Filled C G K) :
    Filled C G (l.foldl (fun K y => still C C'.1 N K (.hold j y)) K) := by
  induction l generalizing K with
  | nil => exact h
  | cons y l ih => exact ih (still_filled h _ _ fun _ => rfl)
theorem turn_filled (s : Shares → PMF Pair) (E : Ports F C C' Q A Z β B) (key : Key) (υ) (x : F.Turn C C' Z) (t : F.Home) (h : Filled C G t.desk.book) :
    Leaves (fun r => Filled C (G.join (door.joins x r.1)) r.2.desk.book) (turnWith s N E key υ x t) := by
  cases x with
  | hash z => exact Ends.fmap _ fun _ => h
  | key named ring =>
    refine leaves_ite (fun _ => h) fun _ => ?_
    exact leaves_ite (fun _ => Ends.seq _ fun _ => h) fun _ => h
  | fix k => exact leaves_ite (fun _ => h) fun _ => Ends.fmap _ fun _ => h
  | read rid => exact h
  | draw j => exact leaves_ite (fun _ => h) fun _ => Ends.fmap _ fun g => by dsimp only; split_ifs <;> exact h
  | start j x => exact leaves_ite (fun _ => Ends.fmap _ fun g => by dsimp only; split <;> exact h) fun _ => h
  | collect j n =>
    simp only [turnWith, turn]
    cases t.runs j n with
    | none => exact h
    | some r => exact Ends.fmap _ fun out => by cases out; exacts [h, fold_filled j _ h]
  | commit j a =>
    refine leaves_ite (fun _ => Ends.seq _ fun _ => Ends.seq _ fun _ => ?_) fun _ => h
    show Filled C G (ite _ _ _)
    split_ifs <;> exact h
  | «show» j n i k =>
    show Filled C G (Home.desk (Prod.snd (ite _ _ _))).book
    split_ifs
    exacts [still_filled h _ _ fun _ => rfl, h]
  | late x =>
    refine leaves_ite (fun _ => Ends.after (Ends.served (h.step C'.1 x) _ _) fun r e => ?_) fun _ => ?_
    · obtain ⟨⟨r, K⟩, V⟩ := r
      have b := Wire.note_book t.desk (fun _ => {}) K x r
      dsimp only
      generalize t.desk.note (fun _ => {}) K x r = u at b
      obtain ⟨W', _ | ⟨j, l, c⟩⟩ := u
      · subst b; exact e
      · subst b; exact Ends.fmap _ fun _ => e
    · show Filled C (G.join (Three.door.joins x x.refuse)) _
      rw [joins_refuse]; exact h
  | engine z => exact Ends.fmap _ fun _ => h
theorem filled {α : Type} (s : Shares → PMF Pair) (E : Ports F C C' Q A Z β B) (key : Key) (υ) (P : F.Player C C' Z β B α) :
    Leaves (fun r => Filled C r.1.2 r.2.desk.book) (played s N E key υ (door.gated (door.prompt P))) := by
  unfold played
  refine door.prompt_keeps (I := fun G (t : F.Home) => Filled C G t.desk.book) ?_ (fun _ _ _ _ _ i e => i.give e) ?_ P (.first nofun)
  exacts [fun _ _ _ i => Ends.fmap _ fun _ => i, fun x _ t i => turn_filled s _ key υ x t i]

/-- The part of both games after the draws. -/
theorem last_along (s : Shares → PMF Pair) (E : Ports F C C' Q A Z β B) (key : Key) (υ) {ν : Notion}
    {P : Announcer p (Turn.Reply (F := F) (C := C) (C' := C') β B) (Bytes × Sig)}
    (h : Leaves (fun r => Excused C r.2.desk.book r.1.2 r.1.1.1 ν → r.1.1.1 ∈ r.2.desk.book.signed) (played s N E key υ (door.gated P))) :
    Along (· → ·) (do
      let ((msg, σ), t) ← played s N E key υ (door.shut P)
      pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ t.desk.book.key ≠ none ∧ msg ∉ t.desk.book.signed)) (do
      let (((msg, σ), G), t) ← played s N E key υ (door.gated P)
      pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ t.desk.book.key ≠ none ∧ ¬ Excused C t.desk.book G msg ν)) := by
  have e : played s N E key υ (door.shut P) = (fun r => (r.1.1, r.2)) <$> played s N E key υ (door.gated P) := serve_map ..
  rw [e]
  exact (Along.image h _).symm.bind fun _ ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨e, e'⟩ => by cases e'; exact .last _ e

/-- The base game is the game with the sampler of exact noise, where nothing is shown. -/
theorem play_exactly (N : ℕ) (E : Ports F C C' Q A Z β B) (P : F.Player C C' Z β B (Bytes × Sig)) :
    (playBut (exactNoise 17 p.dev · 0) N E (fun _ => pure ()) (fun K msg => msg ∈ K.signed) fun _ => P).Same (Frame.play N E P) := by
  have e (key υ) : turnWith (exactNoise 17 p.dev · 0) N E key υ = turn N E key υ := by
    funext x s
    cases x
    case commit j a => simp only [turnWith, turn, Mine.noise, Mine.shares, exactNoise, Option.elim_some, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero]
    all_goals rfl
  refine same_aside _ (same_aside _ (Prog.Same.right _ fun key => (Prog.Same.sample_const _ _).trans (.of_eq ?_)))
  simp only [played, e]
  congr! 8
/-- **The games around the engine hold the base ones.** -/
theorem contains : Contains := fun p F C C' X N ν ok hf hν => by
  have h (s key υ) (P : F.MailPlayer C C' (Bytes × Sig)) := last_along (ν := ν) s (F.mailPorts C C') key υ
    (Ends.mono (Ends.and (filled (N := N) s _ key υ P) (holds p F C C' s N key υ _ _)) fun _ h => h.1.signed h.2 ok hf hν)
  simp only [transparent _ _ _ _ door] at h
  refine ⟨fun P => ?_, fun d P => Along.envPr _ (.aside _ <| .aside _ <| .same _ fun key => .same _ fun w => .same _ fun υ => h _ key υ (P w))⟩
  exact ((play_exactly N _ P).pr _).symm.trans_le
    (Along.envPr _ (.aside _ <| .aside _ <| .same _ fun key => .same _ fun _ => .same _ fun υ => h _ key υ P))

end LateApproval.Three.Run
