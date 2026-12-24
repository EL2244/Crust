import RobustTables.Proof.PassesJoined.Orders

/-! # Code that the cheaters of the ideal run carry out, split into parts -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {e : Extras J C} {F : X.Front} {v : Name → Fin 256 → Short} {told : p.Party → Prop} {α β : Type}

theorem bind_congr_of {Z : Type} {V : Z → Type} {ok : Z → Prop} {P : α → Prop} {c : Prog Z V α} (h : Safely ok P c) {f f' : α → Prog Z V β}
    (k : ∀ a, P a → f a = f' a) : c >>= f = c >>= f' := by
  induction c with
  | ret a => exact k a h
  | draw l c ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x c ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h.2 r))
theorem safely_any {Z : Type} {V : Z → Type} (c : Prog Z V α) : Safely (fun _ => True) (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem followed_front (s : J.Board × Set Item × Prop) (x : J.R.Turn C) (r) : (followed s (.inr x) r).1.front = s.1.front := by
  cases x <;> simp only [followed]
  split_ifs <;> rfl
/-- The cheaters leave the named points on their board. -/
theorem inside_front (x : Bytes ⊕ J.Deed C) (s : J.Oath C × J.Board) : Safely (fun _ => True) (fun r => r.2.2.front = s.2.front) (inside U e told x s) := by
  rcases x with z | x
  · exact (safely_any _).map fun _ _ => rfl
  cases x with
  | move y =>
    rcases y with y | y
    · exact (safely_any _).map fun _ _ => rfl
    · have a : inside U e told (.inr (.move (.inr y))) s = (fun r : y.Reply × Records J => (some r.1, s.1, { (followed (s.2, ∅, False) (.inr y) r.1).1 with records := r.2 })) <$>
          port (do let r : y.Reply ← own (V := Course.Turn.Reply) y; (r, ·) <$> Knit.recorded (ports e told s.2) s.2 y r) := by
        simp only [inside, port, lift, via_map, via_bind, _root_.map_bind, Functor.map_map, bind_pure_comp]
      rw [a]
      exact (safely_any _).map fun r _ => followed_front ..
  | _ => exact (safely_any _).map fun _ _ => rfl
theorem within_map (f : α → β) (c : J.Player C α) (u : Held' J C) :
    within U w e F v told (f <$> c) u = (fun r => (f r.1, r.2)) <$> within U w e F v told c u := by
  simp only [within, lowered, serve_map, Functor.map_map]
theorem within_pure (a : α) (u : Held' J C) (h : u.2.2.2.1.front = {}) : within U w e F v told (pure a) u = pure (a, u) := by
  obtain ⟨O, L, b, ⟨_, k, o, r⟩, T⟩ := u
  cases h
  rfl
theorem within_bind (c : J.Player C α) (f : α → J.Player C β) (u : Held' J C) :
    within U w e F v told (c >>= f) u = within U w e F v told c u >>= fun r => within U w e F v told (f r.1) r.2 := by
  have k : Safely (fun _ => True) (fun r => r.2.2.front = F) (c.serve (inside U e told) (u.1, { u.2.2.2.1 with front := F })) :=
    Blame.Safely.serve (I := fun s : J.Oath C × J.Board => s.2.front = F) (fun x s i => (inside_front x s).mono (fun _ => id) fun _ a => a.trans i) c rfl
  have a : (c >>= f).serve (inside U e told) (u.1, { u.2.2.2.1 with front := F }) = c.serve (inside U e told) (u.1, { u.2.2.2.1 with front := F }) >>= fun r =>
      (f r.1).serve (inside U e told) (r.2.1, { r.2.2 with front := F }) := by
    rw [serve_seq]
    exact bind_congr_of k fun r i => by rw [← i]
  simp only [within, lowered, a, serve_seq, _root_.map_bind, bind_map_left]

end RobustTables.Passes.Onward
