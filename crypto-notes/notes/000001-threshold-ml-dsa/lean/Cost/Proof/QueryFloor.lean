import Cost.Statement.QueryFloor
import Quantum.Witness.MoreBase
import Quantum.Proof.BaseLaw
import Quantum.Lift.Proof.Floors
/-! # The counts of the quantum forms bind -/
noncomputable section
namespace Cost.Budgets
open Classical Common Quantum Superposed Val
open Data (code)

/-- A tree with no marked classical call, and with no slot or no layer, cannot tell two tables that agree off the marked calls. -/
theorem blind {Q α : Type} {R : Q → Type} {S : Regs} {c enc} {g g' : (x : Q) → R x} (off : ∀ x, ¬ c x → g x = g' x) {t : Tree S Q R α} {q d}
    (ht : t.Caps c (Once c enc) q d 0) (h : q = 0 ∨ d = 0) (ψ) :
    lawWith (fun x u => .pure (g x, u)) (t.shadow ψ) () = lawWith (fun x u => .pure (g' x, u)) (t.shadow ψ) () := by
  induction t generalizing q d ψ with
  | ret a => rfl
  | draw p k ih => exact bind_congr_support p fun b hb => ih b (ht b hb) h ψ
  | ask x k ih =>
    have no : c x = false := by have := ht.1; cases e : c x <;> simp_all
    have := ht.2
    simp only [shadow_ask, lawWith, PMF.pure_bind, off x (by simp [no])]
    exact ih _ (by simpa using this _) h ψ
  | act m op k ih => exact congrArg _ (funext fun o => ih o (ht.2 o) h _)
  | layer l f k ih =>
    have : l = ∅ := Finset.card_eq_zero.1 (by have := ht.2.1; have := ht.2.2.1; omega)
    subst this
    have step (g : (x : Q) → R x) : lawWith (fun x u => .pure (g x, u)) ((Tree.layer ∅ f k).shadow ψ) () =
        lawWith (fun x u => .pure (g x, u)) (k.shadow ψ) () := by
      choose y _ e using ht.1
      rw [shadow_layer, lawWith_bind, lawWith_every (v := fun x => enc (y x) (g _)) fun x => by
        rw [e x]; simp only [lawWith, PMF.pure_bind], PMF.pure_bind]
      exact congrArg (fun φ => lawWith _ (k.shadow φ) ()) (funext fun z => by simp [shift])
    rw [step, step]
    exact ih ht.2.2.2 (h.imp (by omega) (by omega)) ψ
theorem decode_bit (r : ZMod 2) : decode (code r) = r := Function.leftInverse_invFun (fun _ _ e => ZMod.val_injective 2 (num.inj e)) r
theorem decode_bool (b : Bool) : decode (code b) = b := Function.leftInverse_invFun (fun a b e => by cases a <;> cases b <;> simp_all [code]) b
theorem wrapped (E : Library) : (peek.wrap (wrap Unit Bool Bool One One E passing (fun _ => true) ())).shadow () =
    (More.reads (R := Two One fun _ : ℕ × Val => Val) (.ask (.inl ()) .ret)).shadow () := by
  have link : link (R' := One) E passing.ans (pair (code ()) (num 0)) = .ask (.inl ()) fun r : ZMod 2 => .ret (code r, 1 + 1 + 1) := by
    show Prog.bind (dite (Codes Unit (num 0)) _ _) _ = _
    have c : Codes Unit (num 0) := ⟨(), rfl⟩
    erw [dif_pos c]; rfl
  refine congrArg (Tree.shadow · peek.start) (congrArg₂ (Tree.layer _) (funext fun _ => ?_) (congrArg (Tree.act 1 _) (funext fun o => ?_)))
  · refine (congrArg (fun p : Low One (Val × ℕ) => Prod.fst <$> Prog.bind ((fun r => ((decode r.1 : ZMod 2), num 0)) <$> p) fun r => .ret (r.1, r.2)) link).trans ?_
    exact congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret (decode_bit r))
  · exact congrArg Tree.ret (decode_bool _)
theorem needsQuery : NeedsQuery := by
  refine ⟨More.reads_meets More.unit ⟨rfl, one_pos, fun _ => trivial⟩, fun E q d h u => ?_⟩
  obtain ⟨U, e, caps, law⟩ := u (ZMod 2) (fun | .inl _, r => r.1 | .inr _, _ => 0) fun
    | .inl _, _ => Subtype.val_injective | .inr _, hz => nomatch hz
  let g (b : Bool) : ∀ z, Fit One E 2 z
    | .inl _ => ⟨More.bit b, show (code (More.bit b)).size ≤ 2 by cases b <;> decide⟩ | .inr z => ⟨_, (E.law z.1 z.2).support_nonempty.some_mem⟩
  have a (b : Bool) : lawWith (fun x u => .pure (g b x, u)) (U.shadow ()) () = .pure (b, ()) := by
    rw [law Unit _ () fun x t _ => ⟨g b x, rfl⟩, wrapped, More.reads_shadow _ More.unit]
    refine (congrArg (PMF.bind · _) (PMF.pure_map _ _)).trans ((PMF.pure_bind _ _).trans ?_)
    refine (congrArg (lawWith _ · ()) (More.last_bit b)).trans ?_
    cases b <;> simp [lawWith]
  have := blind (g := g true) (g' := g false) (fun | .inl _, h => absurd rfl h | .inr _, _ => rfl) (caps.2 ()) h U.start
  have := (a true).symm.trans (this.trans (a false))
  simpa using congrArg (· (true, ())) this
theorem keepsSlots : KeepsSlots := fun O α' _ _ M f a q d i => by
  have : ∀ y, Nonempty (Two O.R (keeps O.Reply O.R O.library M).V y) := fun | .inl _ => inferInstance | .inr _ => ⟨num 0⟩
  have one (j k) (h : Lifted α' O.R O.library M Sum.isLeft (Floors.twice f a : O.Forger) i (fun _ => true) k j q d) : 3 ≤ q ∧ 2 ≤ d :=
    let ⟨_, _, h⟩ := Floors.caps_some (h.2.1.2 ()); let h := Floors.caps_layers.1 h; ⟨h.2.2.1, h.2.2.2.1⟩
  exact ⟨one, fun n T h H => one _ _ (H.2 i).1⟩
end Cost.Budgets
