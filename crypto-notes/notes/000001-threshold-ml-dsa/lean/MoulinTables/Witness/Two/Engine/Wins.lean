import MoulinTables.Statement.Two.Engine.Game
import MoulinTables.Witness.Shares
import MoulinCores.Witness.Engine.Runs.Won

/-! # Both games on the engine in two rounds can be won

A forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. It wins exactly as often as the key passes
its test, behind any ports and beside any host. So the bounds on the engine are no statements about games that cannot be won. -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame
open MoulinCores (Valid)
open MoulinCores.Witness (steal found zero_valid)
open MoulinCores.Run.Honest (of_aside aside_sample answered)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {Q Z β : Type} {A : Q → Type} {B : Z → Type}

variable (F C C' β B) in
/-- The forger. -/
def keyThief : F.Player C C' Z β B (Bytes × Sig) := do
  match (← call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') β B)) (.inr (.key (fun _ => {}) 0 0)) : Option Public) with
  | some k => steal (fun x => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') β B)) (.inl x)) k
  | none => pure ([], ⟨[], 0, 0⟩)

theorem keyThief_wins (N : ℕ) (E : Ports F C C' Q A Z β B) (W : Env Q A) :
    W.Pr (play N E (keyThief F C C' β B)) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
  have one (key : Key) (hs : key ∈ (ideal Stock.key).support) (υ : F.Dg → F.Rounds) (u : W.σ) (r)
      (hr : r ∈ (lawWith W.answer (aside (fun _ => unif Out) (aside Table.law (do
        let ((msg, σ), s) ← (keyThief F C C' β B).serve (σ := F.Home) (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn N E key υ x s) {}
        pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)))) u).support) : r.1 ↔ KeyTest key.2 := by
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
      simp only [keyThief, serve_seq, serve_call, turn, if_neg (not_false), if_pos hk, Option.isSome_some, if_true, via_bind, LawfulMonad.bind_assoc,
        pure_bind, via_pure] at hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      simp only [via_accepts', hashed, via_call, answered, accepts, verify_fixed, pure_bind] at hr
      simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure, bind_map_left, via_bind, via_map, via_pure,
        hashed, via_call, answered, map_pure] at hr
      rw [mem_lawWith_pure.1 hr]
      set_option maxRecDepth 20000 in exact iff_of_true ⟨of_eq_true (Prog.ret.inj v), Option.some_ne_none _, List.not_mem_nil⟩ hk
    · simp only [keyThief, serve_seq, serve_call, turn, if_neg (not_false), if_neg hk, Option.isSome_none, Bool.false_eq_true, if_false, via_bind,
        LawfulMonad.bind_assoc, pure_bind, via_pure, serve_pure] at hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]
      exact iff_of_false (fun y => y.2.1 rfl) hk
  have e : (W.law (play N E (keyThief F C C' β B))) True = mean (W.law (play N E (keyThief F C C' β B))) ind := by
    unfold mean
    rw [tsum_eq_single True fun b hb => by rw [ind_neg fun x => hb (eq_true x), mul_zero], ind_pos trivial, mul_one]
  refine congrArg ENNReal.toReal ?_
  rw [e, Env.law, mean_bind, ← mean_const W.start (Stock.key.toOuterMeasure _)]
  refine mean_congr _ fun u _ => ?_
  rw [mean_map, play, aside_sample, aside_sample, mean_lawWith_sample_seq, ← mean_ind,
    show mean Stock.key (fun s => ind (KeyTest s)) = mean (ideal Stock.key) fun key => ind (KeyTest key.2) by
      simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const]]
  refine mean_congr _ fun key hs => ?_
  rw [aside_sample, aside_sample, mean_lawWith_sample_seq]
  exact (mean_congr _ fun υ _ => (mean_congr _ fun r hr => congrArg ind (propext (one key hs υ u r hr))).trans (mean_const _ _)).trans (mean_const _ _)

/-- **Both games can be won,** exactly as often as a stock key passes the key test, for each frame, rules, corrupt set and cap. -/
theorem bothWon (N : ℕ) (X : F.Rules C C') : let y := (Stock.key.toOuterMeasure {s | KeyTest s}).toReal
    onMessages N X (keyThief F C C' _ _) = y ∧ onRuns N X (keyThief F C C' _ _) = y ∧ 0.66 ≤ y := by
  refine ⟨keyThief_wins .., keyThief_wins .., (ENNReal.ofReal_le_iff_le_toReal ?_).1 MoulinTables.Witness.keysPass⟩
  rw [← mean_ind]; exact mean_ind_ne_top _ _

end MoulinTables.Two.Run.Witness
