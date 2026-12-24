import Rime.BoundSessions.Proof.Agreement.KeyBox
import Rime.BoundSessions.Proof.KeyGeneration.TossWhole
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Low Op Op.Reply answer ask base cell read)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Toss
export Rime.Keygen.Toss (At Inv Steady Uses data init leaves_via pr setX steady_play uses_call uses_mono uses_play uses_true uses_via)
end Rime.BoundSessions.Agreement.Keygen.Toss
namespace Rime.BoundSessions.Agreement.Keygen.Toss
export Rime.BoundSessions.Keygen.Toss (Player Whole answer_eq answer_ok ask_rest clean host host_uses low mark mark_uses ok_plain plain planted planted_plain through via_plain)
end Rime.BoundSessions.Agreement.Keygen.Toss
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Toss
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (c : Event) (y : Key × Dig × Mat)
def ending (o : Option Dealt.Output) (s : Box' T) : Low T Bool := if s.won then pure true else if s.lost then pure false else
  match o, s.group with
  | some o, some g => verdict T c (fun y => base (.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
  | _, _ => pure false
variable (B : Player T)
def run (lv : ℕ) (s : Box' T) : Low T Bool := (B ()).serve (answer C' ld lv) s >>= fun r => ending c r.1 r.2
theorem chance_boxed (lv : ℕ) : (boxed C' ld lv T c).chance B =
    (avg (unif (Key × Dig × Mat)) fun y => pr (low T) (run C' ld c B lv (setX y init))).toReal := by
  refine (chance_on ..).trans (congrArg _ ?_)
  refine (bind_true _ _).trans (congrArg _ (funext fun y => rfl))
theorem ending_plain (o) (s : Box' T) : Uses plain (ending c o s) := by
  unfold ending; split_ifs <;> try trivial
  split <;> trivial
def last (o : Option Dealt.Output) (s : Box' T) := (ending c o s).via (mark (data s))
def whole : Whole T := (B ()).serve (host C' ld) init >>= fun r => last c r.1 r.2
theorem serve_setX {h h' : (x : Op T) → Box' T → Low T (x.Reply × Box' T)} {l : Option Dealt.Output → Box' T → Low T Bool}
    (e : ∀ x s, h' x (setX y s) = (fun r => (r.1, setX y r.2)) <$> h x s) (e' : ∀ o s, ending c o s = l o s)
    (p : Prog (Op T) Op.Reply (Option Dealt.Output)) : ∀ s,
    (p.serve h' (setX y s) >>= fun r => ending c r.1 r.2) = p.serve h s >>= fun r => l r.1 r.2 := by
  induction p with
  | ret a => exact e' a
  | draw q k ih => exact fun s => congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    intro s
    show (h' x _ >>= _) >>= _ = (h x s >>= _) >>= _
    simp only [e, LawfulMonad.bind_assoc, bind_map_left, ih]
theorem run_ten : run C' ld c B 10 (setX y init) = run C' ld c B 10 init := by
  refine serve_setX c y (fun x s => ?_) (fun _ _ => rfl) _ _
  rw [answer_eq C' ld y s (ρ := call) (.inl rfl) (fun _ _ => rfl) (fun z => ?_), via_self]
  rw [via_self]
  by_cases a : ∃ r, z = .a r
  · obtain ⟨r, rfl⟩ := a; simp only [ask, Nat.reduceLeDiff, false_and, if_false]
  by_cases b : ∃ U k, z = .h (.rho U k)
  · obtain ⟨U, k, rfl⟩ := b; simp only [ask, read, Nat.reduceLeDiff, false_and, if_false]
  exact (ask_rest C' ld y (.inl rfl) s z (fun r e => a ⟨r, e⟩) fun U k e => b ⟨U, k, e⟩).1
theorem run_eleven (hh : Honest G.W.h) : run C' ld c B 11 (setX y init) = (whole C' ld c B).via (planted y) := by
  rw [whole, Common.via_bind, Common.via_serve]
  refine serve_setX c y (l := fun o s => (last c o s).via (planted y)) (fun x s => ?_) (fun o s => ?_) _ _
  · rw [host, via_via]
    refine answer_eq C' ld y s (.inr rfl) (planted_plain y _) (fun z => ?_) x
    by_cases a : ∃ r, z = .a r
    · obtain ⟨r, rfl⟩ := a; simp only [ask, Nat.reduceLeDiff, false_and, if_false, true_and, base, via_call, mark, planted]
    by_cases b : ∃ U k, z = .h (.rho U k)
    · obtain ⟨U, k, rfl⟩ := b
      simp only [ask, read, Nat.reduceLeDiff, false_and, if_false, true_and, data]
      rcases s.toss with _ | ⟨k', U', cs, ds⟩
      · rfl
      dsimp only; split
      · have e (j) (h : j ≠ G.W.h) : update k G.W.h 0 j = k j := update_of_ne h ..
        have e' (j) (h : ¬ Honest j) : update k G.W.h 0 j = k j := e j fun q => h (q ▸ hh)
        simp only [cell, via_call, mark, Option.map, planted]
        split
        · congr 1
          · congr 1; funext j; split
            · rfl
            · rw [e' j ‹_›]
          · funext d; congr 1
            · refine propext (forall_congr' fun j => ?_); split
              · exact imp_congr_right fun h => by rw [e j h]
              · rfl
            · congr 3; funext j; split
              · rw [e j ‹_ ∧ _›.2]
              · rfl
        · rfl
      · rfl
    have := ask_rest C' ld y (.inr rfl) s z (fun r e => a ⟨r, e⟩) fun U k e => b ⟨U, k, e⟩
    rw [this.1, via_plain (planted_plain y _) this.2]
  · rw [last, via_via, via_plain (planted_plain y _) (ending_plain c o s)]
theorem last_uses (o) (s : Box' T) : Uses (fun z => clean z ∧ At (data s) z) (last c o s) :=
  uses_via (uses_mono (ending_plain c o s) (ok_plain _)) (mark_uses _)
theorem whole_clean : Uses clean (whole C' ld c B) :=
  uses_play (fun x s => uses_mono (host_uses C' ld x s) fun _ h => h.1) (fun o s => uses_mono (last_uses c o s) fun _ h => h.1) _ _
theorem whole_steady : Steady (whole C' ld c B) none :=
  steady_play data Inv (fun x s => uses_mono (host_uses C' ld x s) fun _ h => h.2) (fun x s => leaves_via _ (answer_ok C' ld s x).2)
    (fun o s => uses_mono (last_uses c o s) fun _ h => h.2) _ _ _ ⟨by simp [init], by simp [init]⟩ (by simp)
end Rime.BoundSessions.Agreement.Keygen.Toss
