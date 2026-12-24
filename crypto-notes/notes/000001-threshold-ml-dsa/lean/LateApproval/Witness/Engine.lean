import LateApproval.Statement.Engine
import LateApproval.Witness.Wire
import MoulinTables.Witness.Engine.Wins

/-! # The games on the engine can be won

A forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. Nobody approves. It wins behind the gate, for each
notion, exactly as often as the key passes its test, under each sampler, with each first value, behind any ports and beside any host. -/
noncomputable section
namespace LateApproval.Three.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame
open MoulinTables.Wire (Table)
open MoulinTables.Run.Witness (keyThief)
open MoulinCores (Valid)
open MoulinCores.Witness (steal found zero_valid)
open MoulinCores.Wire.Witness.Wins (rob)
open MoulinCores.Run.Honest (of_aside aside_sample answered)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {Q Z β : Type} {A : Q → Type} {B : Z → Type}

/-- The forger leaves the gate as it was. -/
theorem gated_thief : door.gated (silent (keyThief F C C' β B)) = (·, ({} : Gate p)) <$> keyThief F C C' β B := by
  have e : keyThief F C C' β B = call (R := Common.Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') β B)) (.inr (.key (fun _ => {}) 0)) >>=
      fun r => (rob r).via fun z => call (R := Common.Two (fun _ => Out) (Turn.Reply (F := F) (C := C) (C' := C') β B)) (.inl z) := by
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | none => rfl
    | some k => simp only [rob, steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, via_bind, via_call, via_pure]
  rw [e, LateApproval.Witness.gated_one door rfl (fun _ => rfl), _root_.map_bind]
  exact congrArg _ (funext fun r => via_map ..)

theorem thief_wins (s : Shares → PMF Pair) (N : ℕ) (E : Ports F C C' Q A Z β B) {W : Type} (first : Key → PMF W) (ν : Notion) (ok : p.Ok) (hC : #C ≤ p.f)
    (env : Env Q A) : env.Pr (play s N E first ν fun _ => silent (keyThief F C C' β B)) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal := by
  have few : #p.preparers + #C < 2 * p.T := by have := ok.overlap; omega
  have one (key : Key) (hs : key ∈ (ideal Stock.key).support) (υ : F.Dg → F.Rounds) (u : env.σ) (r)
      (hr : r ∈ (lawWith env.answer (aside (fun _ => unif Out) (aside Table.law (do
        let (((msg, σ), G), t) ← played s N E key υ (door.gated (silent (keyThief F C C' β B)))
        pure ((← accepts Frame.hashed 55 key.pub.pk msg σ) ∧ t.desk.book.key ≠ none ∧ ¬ Excused C t.desk.book G msg ν)))) u).support) : r.1 ↔ KeyTest key.2 := by
    have sh : key.2 ∈ Stock.key.support := by
      simp only [KeyOnly.ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
      obtain ⟨_, -, s, hs, rfl⟩ := hs; exact hs
    rw [gated_thief, played, serve_map, bind_map_left] at hr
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
      simp only [keyThief, serve_seq, serve_call, turnWith, turn, if_neg (not_false), if_pos hk, Option.isSome_some, if_true, via_bind,
        LawfulMonad.bind_assoc, pure_bind, via_pure] at hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      simp only [via_accepts', Frame.hashed, via_call, answered, accepts, verify_fixed, pure_bind] at hr
      simp only [steal, challengeOf, digest, LawfulMonad.bind_assoc, pure_bind, serve_seq, serve_call, serve_pure, bind_map_left, via_bind, via_map, via_pure,
        Frame.hashed, via_call, answered, map_pure] at hr
      rw [mem_lawWith_pure.1 hr]
      set_option maxRecDepth 20000 in
        exact iff_of_true ⟨of_eq_true (Prog.ret.inj v), Option.some_ne_none _, Three.Wire.Witness.blank_book few rfl rfl _ _⟩ hk
    · simp only [keyThief, serve_seq, serve_call, turnWith, turn, if_neg (not_false), if_neg hk, Option.isSome_none, Bool.false_eq_true, if_false, via_bind,
        LawfulMonad.bind_assoc, pure_bind, via_pure, serve_pure] at hr
      obtain ⟨x, -, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]
      exact iff_of_false (fun y => y.2.1 rfl) hk
  have e (c : Prog Q A Prop) : (env.law c) True = mean (env.law c) ind := (mean_ind_true _).symm
  refine congrArg ENNReal.toReal ?_
  rw [e, Env.law, mean_bind, ← mean_const env.start (Stock.key.toOuterMeasure _)]
  refine mean_congr _ fun u _ => ?_
  rw [mean_map, play, aside_sample, aside_sample, mean_lawWith_sample_seq, ← mean_ind,
    show mean Stock.key (fun s => ind (KeyTest s)) = mean (ideal Stock.key) fun key => ind (KeyTest key.2) by
      simp only [KeyOnly.ideal, mean_bind', mean_pure', mean_const]]
  refine mean_congr _ fun key hs => ?_
  rw [aside_sample, aside_sample, mean_lawWith_sample_seq]
  refine (mean_congr _ fun w _ => ?_).trans (mean_const _ _)
  rw [aside_sample, aside_sample, mean_lawWith_sample_seq]
  exact (mean_congr _ fun υ _ => (mean_congr _ fun r hr => congrArg ind (propext (one key hs υ u r hr))).trans (mean_const _ _)).trans (mean_const _ _)

/-- **Both games on the engine can be won,** for each notion, with exact noise and with the chains and the masked values, exactly as often as a stock key passes
the key test. -/
theorem winnable (N : ℕ) (X : F.Rules C C') (ν : Notion) (d : MoulinTables.Chains) (ok : p.Ok) (hC : #C ≤ p.f) :
    let y := (Stock.key.toOuterMeasure {s | KeyTest s}).toReal
    onMessages N X ν (silent (keyThief F C C' _ _)) = y ∧ onChains N X ν d (fun _ => silent (keyThief F C C' _ _)) = y ∧ 0.66 ≤ y := by
  refine ⟨thief_wins _ _ _ _ _ ok hC _, thief_wins _ _ _ _ _ ok hC _, (ENNReal.ofReal_le_iff_le_toReal ?_).1 MoulinTables.Witness.keysPass⟩
  rw [← mean_ind]; exact mean_ind_ne_top _ _

end LateApproval.Three.Run.Witness
