import MoulinTables.Statement.Two.Engine.Specified
import MoulinTables.Witness.Two.Engine.ShownWon
import MoulinTables.Witness.Engine.Always

/-! # The game on the engine as specified can be won, in two rounds

A forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It wins exactly as often as the key passes its test, on
each build. So the bounds on the engine as specified are no statements about a game that cannot be won. -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Opened Opened.Witness
open _root_.MoulinTables.Two.Run.Frame
open MoulinCores (Valid)
open MoulinCores.Witness (steal found zero_valid)
open MoulinCores.Run.Honest (of_aside aside_sample answered)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (V : Build (F.setting C C'))

/-- The forger. -/
def keyedThief : KeyedPlayer V (Bytes × Sig) := do
  let ask := call (R := Two (fun _ : Bytes => Out) fun x : {x : F.Turn C C' V.Post // x.Stays} => x.1.Reply (p.Party → F.Mac) Build.Post.Ans)
  match (← ask (.inr ⟨.key (fun _ => {}) 0 0, trivial⟩) : Option Public) with
  | some k => steal (fun x => ask (.inl x)) k
  | none => pure ([], ⟨[], 0, 0⟩)
theorem entered_thief : entered (keyedThief V) = call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') (p.Party → F.Mac) Build.Post.Ans))
    (.inr (.fix (Classical.arbitrary _))) >>= fun _ => keyThief F C C' _ _ := by
  simp only [entered, keyedThief, keyThief, via_bind, via_call]
  congr 1; funext _; congr 1; funext k
  cases k with
  | none => rfl
  | some k => simp only [steal, challengeOf, digest, via_bind, via_call, via_pure]

theorem fixed_won {Q Z β : Type} {A : Q → Type} {B : Z → Type} (N : ℕ) (E : Ports F C C' Q A Z β B) (fix : ∀ k, E.fix k = pure ()) (k₀) :
    Always (play N E (call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') β B)) (.inr (.fix k₀)) >>= fun _ => keyThief F C C' β B))
      (Stock.key.toOuterMeasure {s | KeyTest s}) := fun σ W u => by
  have one (key : Key) (hs : key ∈ (ideal Stock.key).support) (υ : F.Dg → F.Rounds) (r)
      (hr : r ∈ (lawWith W (aside (fun _ => unif Out) (aside Table.law (do
        let ((msg, σ), s) ← (call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') β B)) (.inr (.fix k₀)) >>= fun _ => keyThief F C C' β B).serve (σ := F.Home)
          (fun | .inl z, s => (·, s) <$> Frame.hashed z | .inr x, s => turn N E key υ x s) {}
        pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)))) u).support) : r.1 ↔ KeyTest key.2 := by
    have sh : key.2 ∈ Stock.key.support := by
      simp only [KeyOnly.ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
      obtain ⟨_, -, s, hs, rfl⟩ := hs; exact hs
    obtain ⟨H, hr⟩ := of_aside _ hr
    rw [lawWith_via] at hr
    obtain ⟨T, hr⟩ := of_aside _ hr
    rw [← lawWith_via, via_via] at hr
    by_cases hk : KeyTest key.2
    · have f := epsilon_spec (p := fun s : Pair => size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image key.pub.1.2 s = key.pub.2)
        ⟨key.2, (Stock.key_short sh).1, (Stock.key_short sh).2, rfl⟩
      have v := zero_valid H (key.1, found key.pub) f.1 f.2.1 []
      have pk : Key.pub (key.1, found key.pub) = key.pub := Prod.ext rfl f.2.2
      simp only [pk, Valid, accepts, verify_fixed, pure_bind] at v
      simp only [keyThief, serve_seq, serve_call, turn, fix, port, map_pure, if_neg (not_false), if_pos hk, Option.isSome_some, if_true, via_bind,
        LawfulMonad.bind_assoc, pure_bind, via_pure] at hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      simp only [via_accepts', Frame.hashed, via_call, answered, accepts, verify_fixed, pure_bind] at hr
      simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure, bind_map_left, via_bind, via_map, via_pure,
        Frame.hashed, via_call, answered, map_pure] at hr
      rw [mem_lawWith_pure.1 hr]
      set_option maxRecDepth 20000 in exact iff_of_true ⟨of_eq_true (Prog.ret.inj v), Option.some_ne_none _, List.not_mem_nil⟩ hk
    · simp only [keyThief, serve_seq, serve_call, turn, fix, port, map_pure, if_neg (not_false), if_neg hk, Option.isSome_none, Bool.false_eq_true, if_false, via_bind,
        LawfulMonad.bind_assoc, pure_bind, via_pure, serve_pure] at hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]
      exact iff_of_false (fun y => y.2.1 rfl) hk
  rw [play, aside_sample, aside_sample, mean_lawWith_sample_seq, ← mean_ind,
    show mean Stock.key (fun s => ind (KeyTest s)) = mean (ideal Stock.key) fun key => ind (KeyTest key.2) by
      simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const]]
  refine mean_congr _ fun key hs => ?_
  rw [aside_sample, aside_sample, mean_lawWith_sample_seq]
  exact (mean_congr _ fun υ _ => (mean_congr _ fun r hr => congrArg ind (propext (one key hs υ r hr))).trans (mean_const _ _)).trans (mean_const _ _)
theorem always_won (N : ℕ) : Always (onKeys N (keyedThief V)) (Stock.key.toOuterMeasure {s | KeyTest s}) := by
  rw [onKeys, entered_thief]; exact fixed_won N _ (fun _ => rfl) _
theorem shown_exact (ν : Shares → PMF Pair) (N : ℕ) : (onKeysShown N ν fun _ => keyedThief V).Same (onKeys N (keyedThief V)) := by
  refine .trans (.of_eq ?_) (play_unread N _ _)
  unfold onKeysShown playShown
  congr 3; funext key; congr 1; funext w; congr 1; funext υ; congr 1
  simp only [entered_thief, keyThief, serve_seq, serve_call]
  congr 1; funext _; congr 1; funext r
  obtain ⟨k, s⟩ := r
  cases k with
  | none => rfl
  | some k => simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure]

/-- **The game can be won,** exactly as often as a stock key passes the key test, with exact noise and under each sampler, for each frame, build, corrupt set and cap. -/
theorem keyed_won (X : F.Rules C C') (N : ℕ) : let y := (Stock.key.toOuterMeasure {s | KeyTest s}).toReal
    V.chance X.profile (onKeys N (keyedThief V)) = y ∧ (∀ ν, V.chance X.profile (onKeysShown N ν fun _ => keyedThief V) = y) ∧ 0.66 ≤ y :=
  ⟨(always_won V N).chance V _, fun ν => Always.chance V _ fun σ h s => (congrArg (mean · _) (shown_exact V ν N σ h s)).trans (always_won V N σ h s),
    (bothWon N X).2.2⟩
/-- **The forger keeps to counts:** four calls of `H` and one other move. It calls neither set-up nor engine. -/
theorem thief_keyed : KeyedCalls (keyedThief V) ⟨4, 0, 0, 0, 0, 1, 0, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun o => ?_⟩ <;> refine ⟨by simp, ?_⟩ <;> rintro (_ | k) <;>
    simp [steal, challengeOf, digest, call, Prog.Calls, bind, pure, Prog.bind, Functor.map]

end MoulinTables.Two.Run.Witness
