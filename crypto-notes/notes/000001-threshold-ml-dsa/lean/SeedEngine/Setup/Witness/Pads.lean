import SeedEngine.Setup.Witness.Echo
import SeedEngine.Setup.Proof.PromiseUnread
import SeedEngine.Setup.Proof.Honest
/-! # Control: the pads of sent keys

Nobody is corrupt, and the coordinator relays all messages as sent. If the pads are zero, it reads the key from the message of its
maker. In the ideal world this key is hidden, and the coordinator can only guess it. -/
noncomputable section
namespace SeedEngine.Setup.Witness
open Finset Classical Common Common.Hop Setting Proof
open Function hiding eval
open scoped ENNReal

/-- The pad of a sent key is zero. -/
def unpadded {G : Setting} {L : Type} : (y : L × G.Plain) → G.Code L y.2.Ans
  | (_, _, _, .inl (.send ..)) => pure (0 : G.K)
  | y => call y

/-- **No pads.** A maker sends its keys in the clear. -/
def noPad (G : Setting) (L : Type) : Parties G L := fun c s => (honest c s).via unpadded

namespace Pads
section Ideal
open Promise
variable {G : Setting} {B α β : Type} {RB : B → Type} (opens : B → Option (G.Id × G.H × G.Terms)) (S : G.Simulator B RB)

/-- After `p` has named a value, the run holds it as a hidden key of the set. -/
def guess (p : Prog (B ⊕ G.Look) (Two RB Look.Ans) G.K) (m : G.Id) (U : G.S) : Prog (B ⊕ G.Look) (Two RB Look.Ans) Prop := do
  let k ← p
  let a ← result m
  pure (∃ x ∈ a, Hidden x.terms U ∧ x.keys U = some k)

theorem guess_bind (p : Prog (B ⊕ G.Look) (Two RB Look.Ans) β) (f m U) :
    (p >>= fun a => guess (f a) m U) = guess (p >>= f) m U := (bind_assoc p f _).symm

theorem unlogged (p : G.Uses α) (w) (h : p.Calls (fun | .inl (.look _) => true | _ => false) 0) :
    p.serve logged w = (·, w) <$> p := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask c k ih =>
    rcases c with (_ | _) | c
    · exact congrArg (Prog.ask _) (funext fun r => ih r (h.2 r))
    · exact absurd h.1 (by simp)
    · exact congrArg (Prog.ask _) (funext fun r => ih r (h.2 r))

/-- A program that takes no look names a hidden key by luck alone, whatever the simulator does. -/
theorem seldom {p : Prog (B ⊕ G.Look) (Two RB Look.Ans) G.K} (hp : p.Calls Sum.isRight 0) (m U) :
    (idealWith opens S).Pr (guess p m U) ≤ 1 / Fintype.card G.K := by
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [Env.law_true]
  simp only [idealWith, func, Env.served, Env.random, mean_bind, mean_map, mean_pure]
  refine mean_le _ fun s _ => ?_
  have c : (p.serve (front opens S) s).Calls (fun | .inl (.look _) => true | _ => false) (1 * 0) :=
    Prog.Calls.serve (k := 1) (fun c t => by
      rcases c with b | c
      · have v : ((S.act b t).via fun a => (.ask (.inr a) .ret : G.Uses Unit)).Calls
            (fun | .inl (.look _) => true | _ => false) (0 * 0) :=
          Prog.Calls.via (k := 0) (o := fun _ => false) (g := fun a => (.ask (.inr a) .ret : G.Uses Unit))
            (fun a => ⟨le_rfl, fun _ => trivial⟩) (Prog.Calls.none _ 0)
        simp only [front]
        split
        · exact ⟨le_rfl, fun _ => v⟩
        · exact v
      · exact ⟨le_rfl, fun _ => trivial⟩) hp s
  have u := unguessed G ((fun r => (m, U, r.1)) <$> p.serve (front opens S) s)
  rw [unlogged _ [] c.map, Env.Pr, law_eq, ← mean_ind_true, mean_map] at u
  refine (mean_lawWith_serve host (front opens S) _ s (first G) fun r => ind r.1.1).symm.trans_le
    (le_of_eq_of_le ?_ ((ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ _) (by positivity)).2 u))
  simp only [guess, serve_seq, serve_pure, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_pure, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  refine mean_congr _ fun r _ => ?_
  exact mean_lawWith_map host (f := (·, r.1.2)) (p := look (.result m)) ..
end Ideal

open Echo (G pre)

/-- All three take each step on true messages, and holder 0 gets the MACs. The value is the message of the maker to holder 2. -/
def rest (a : Fin 3 → ZMod 16 × Fin 64) : Play ∅ (ZMod 16) (ZMod 16) :=
  .ask (.inl (.name 0 a)) fun _ => .ask (.inl (.name 1 a)) fun _ => .ask (.inl (.name 2 a)) fun _ =>
  .ask (.inl (.deal 0 fun _ => link 0)) fun s => .ask (.inl (.deal 1 fun _ => link 0)) fun _ =>
  .ask (.inl (.deal 2 fun _ => link 0)) fun _ =>
  .ask (.inl (.echo 0 (s.getD 0 0))) fun x => .ask (.inl (.echo 1 (s.getD 0 1))) fun y => .ask (.inl (.echo 2 (s.getD 0 2))) fun z =>
  .ask (.inl (.finish 0 fun l => three (x.getD 0) (y.getD 0) (z.getD 0) l 0)) fun _ => pure (s.getD 0 2 ())

/-- The event: holder 0 has stored this value as its hidden key. -/
def attack : Play ∅ (ZMod 16) Prop := pre >>= fun a => guess (rest a) 0 ()

theorem real_side (g : Fn G (G.Link Unit)) (zero : ∀ r l U j v, get g r l (.send U j v) = 0) :
    Runs (answers honest g) attack (fun _ => .unused) fun a _ => a := by
  refine runs_start rfl rfl (by simp) (by simp) fun a => ?_
  refine runs_start rfl (by simp) (by simp) (by simp) fun b => ?_
  refine runs_start rfl (by simp) (by simp) (by simp) fun c => ?_
  refine runs_sure (on_name (G := G) (i := 0) (τ := ()) (by simp [three])) ?_
  refine runs_sure (on_name (G := G) (i := 1) (τ := ()) (by simp [three])) ?_
  refine runs_sure (on_name (G := G) (i := 2) (τ := ()) (by simp [three])) ?_
  generalize naming (G := G) () _ = x
  have tw : Net.Twin g x fun _ _ => link 0 := fun _ _ _ _ _ _ _ _ => get_swap rfl rfl rfl rfl
  refine runs_sure (on_deal (G := G) (i := 0) (x := x) (by simp)) ?_
  refine runs_sure (on_deal (G := G) (i := 1) (x := x) (by simp)) ?_
  refine runs_sure (on_deal (G := G) (i := 2) (x := x) (by simp)) ?_
  refine runs_sure (on_echo (G := G) (u := derived g ⟨0, x, _, 0⟩) (by simp; rfl)) ?_
  refine runs_sure (on_echo (G := G) (u := derived g ⟨1, x, _, 0⟩) (by simp; rfl)) ?_
  refine runs_sure (on_echo (G := G) (u := derived g ⟨2, x, _, 0⟩) (by simp; rfl)) ?_
  refine runs_sure (on_finish (r := Net.takenAt g x (fun _ _ => link 0) 0) (by simp) fun l hl => ?_) ?_
  · have e : ∀ l : Fin 3, l ≠ 0 → tags g (Net.takenAt g x (fun _ _ => link 0) l) 0 = get g (Net.takenAt g x (fun _ _ => link 0) 0) l
        (.echo l 0 ((Net.takenAt g x (fun _ _ => link 0) 0).both l)) := fun l ne => by
      rw [tags, if_pos (show 0 ∈ (Net.takenAt g x (fun _ _ => link 0) l).peers from mem_erase.2 ⟨ne.symm, mem_univ _⟩),
        Net.taken_both small_ok tw l 0]
      exact get_swap rfl rfl rfl rfl
    rcases cases3 l with rfl | rfl | rfl
    exacts [absurd rfl (mem_erase.1 hl).1, e 1 (by decide), e 2 (by decide)]
  refine runs_sure (on_result (by simp; rfl)) ?_
  refine runs_pure ⟨_, rfl, fun _ _ => notMem_empty _, (mem_result_keys _ _ (mem_univ _)).trans (congrArg some ?_)⟩
  simp only [taken, padded, zero, Gets, Option.getD_some, add_zero]
  rw [if_neg (by simp [derived]), if_pos (by simp [derived])]

/-- **Without pads the coordinator surely reads a hidden key.** -/
theorem reads : (realWith (noPad G _)).law attack True = 1 := sure fun g _ => by
  have nd (y : G.Link Unit × G.Plain) : NoDraw (unpadded y) := by
    obtain ⟨_, _, _, (_ | _ | _) | _⟩ := y <;> first | exact fun _ => trivial | trivial
  have e : answers (noPad G _) g = answers honest fun y => eval g (unpadded y) := by
    funext c s; exact fixed_via g nd _
  rw [e]
  exact real_side _ fun _ _ _ _ _ => rfl

/-- **In the ideal world it names this key with chance one in 16 at most,** whatever the simulator does. -/
theorem guesses (S) : (idealWith Step.opens S).Pr attack ≤ 1 / 16 := by
  rw [attack, guess_bind]
  simpa using seldom Step.opens S (p := pre >>= rest) (by simp [pre, rest, Prog.Calls, bind, Prog.bind, pure]) 0 ()

/-- The bound of the theorem is under one half in this game. -/
theorem small_bound : bound attack < 1 / 2 :=
  bound_lt (fun _ => by simp [pre, Prog.Calls, pure]) fun _ => by simp [guess, rest, Prog.Calls, bind, Prog.bind, pure]

/-- **The theorem fails for the code without pads.** -/
theorem fails : ¬ RealizesWith noPad := fun k => by
  have c := (le_abs_self _).trans ((abs_apply_sub_le _ _ True).trans (k G small_ok Unit _ attack))
  have a := guesses (G.simulator Unit)
  have b := small_bound
  rw [reads, ENNReal.toReal_one] at c
  rw [Env.Pr] at a
  rw [Setting.ideal] at c
  linarith

end Pads
end SeedEngine.Setup.Witness
