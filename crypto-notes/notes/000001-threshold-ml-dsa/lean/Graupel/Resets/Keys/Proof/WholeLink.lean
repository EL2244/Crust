import Graupel.Resets.Keys.Proof.WholeTag
/-! # The game on both forms and the game below the layer run in step -/
noncomputable section
namespace Graupel.Resets.After.Whole
open Classical Finset Function Common
open Common (Nothing)
open Graupel.Tamper (mm mb bm away)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α β : Type}

/-! ## A layer with no private oracle -/
section
variable {Q : Type} {R : Q → Type}
/-- Passes each call on. -/
def drop : (x : Q ⊕ Empty) → Prog Q R (Two R Nothing x) | .inl x => call x | .inr e => e.elim
theorem aside_drop (ν : (e : Empty) → PMF (Nothing e)) (p : Prog (Q ⊕ Empty) (Two R Nothing) α) : aside ν p = p.via drop := by
  have kept (t) : p.serve (keeps ν) t = (·, t) <$> p.via drop := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih =>
      rcases x with x | e
      exacts [congrArg (Prog.ask x) (funext ih), e.elim]
  rw [aside, kept, mm]; exact id_map' _
end

variable (S F T N C)
/-- The answers of Game, and those of the game on both forms. -/
abbrev plain := answering S F T N C call fun p x (u : Unit) => (·, u) <$> primitives F p.keys x
def both : (x : Call S) → Play E × Unit → Prog Oracle Oracle.Ans (Reply S x × Play E × Unit)
  | .inl (.inr d), g => plain S F T N C (.inl (.inr (resolve C d g.1))) g
  | x, g => plain S F T N C x g
/-- The table, the corrupt shares and the values of the layer's polynomial. -/
abbrev Notes := Table × (Party → RQ) × (Party → RQ)
/-- The answers of the layer. -/
def relay (x : Call S) (l : Notes) : Prog (Call S) (Reply S) (Reply S x × Notes) := ((narrow S F T N C).host x l).via drop
theorem forge_eq (r : Rule E) (A : Adversary S E) : forge S F T N C r A = (Game.on Oracle.dist
    ((fun y => (y.1, y.2, ())) <$> opening F T N C call) (both S F T N C) fun f g => verdict C call r f g.1).chance A :=
  congrArg (fun h => (Game.on Oracle.dist _ h _).chance A) (funext fun x => by rcases x with (_ | _) | _ <;> rfl)
/-- The world with the threshold T, the handle h, and the shares moved by u less its part that C fixes. -/
def spread (h : Digest) (u : Party → RQ) (w : World E) : World E := { w with dealt := fun i => let p := (w.dealt i).secrets
  { w.dealt i with secrets := { p with T := T, handle := h, share := p.share + (u i - joining C u i) } } }
/-- The states of the two games and the notes of the layer, before and after the change. -/
inductive Link : Play E → Play E → Notes → Prop
  | early (b : Bool) (κ w h l) (low : ∀ i, (w.dealt i).secrets.T ≤ T) (shown : fill 0 l.1 = fill 0 κ.table) (filled : b → l.1 = κ.table)
      (fixed : ∀ i, (w.dealt i).secrets.share = away C i • ringElement κ.ok + joining C l.2.1 i) :
      Link ⟨b, false, κ, spread T C h l.2.2 w⟩ ⟨b, false, κ, w⟩ l
  | late (b κ w l) (low : ∀ i, (w.dealt i).secrets.T ≤ T) : Link ⟨b, true, κ, raised T w⟩ ⟨b, true, κ, w⟩ l
variable {S F T N C}
theorem changed_spread (T' d κ w h v u) (fixed : ∀ i, (w.dealt i).secrets.share = away C i • ringElement κ.ok + joining C v i) :
    changed F T N C (resolve C d ⟨true, false, κ, spread T C h u w⟩) κ (spread T C h u w) = raised T (changed F T' N C { d with
      handle := some (handle F T N d (d.table κ.table))
      shares := fun i => d.shares i + if d.whole then - joining C v i else u i - joining C u i } κ w) := by
  refine congrArg (fun s => (⟨_, s, []⟩ : World E)) (funext fun i => congrArg (fun x => (⟨⟨_, _, _, _, _, x, _⟩, _, _⟩ : State E)) ?_)
  dsimp only [resolve, spread, changed, Tamper.Change.share]
  split_ifs
  · rw [fixed]; abel
  · abel
theorem link_step (T') (x : Call S) {s t l} (h : Link T C s t l) {k : Reply S x × Play E × Unit → Prog Oracle Oracle.Ans β}
    {k' : (Reply S x × Notes) × Play E × Unit → Prog Oracle Oracle.Ans β}
    (next : ∀ r s t l, Link T C s t l → k (r, s, ()) = k' ((r, l), t, ())) :
    both S F T N C x (s, ()) >>= k = (relay S F T N C x l).serve (plain S F T' N C) (t, ()) >>= k' := by
  rcases x with (x | d) | c
  · have pass (u : ∀ y, x = .start y → T ≤ #y.task.signers) : (relay S F T N C (.inl (.inl x)) l).serve (plain S F T' N C) (t, ()) >>= k' =
        plain S F T' N C (.inl (.inl x)) (t, ()) >>= fun r => k' ((r.1, l), r.2) := by
      cases x
      case start y =>
        dsimp only [relay, narrow]
        rw [if_pos (u y rfl)]
        exact LawfulMonad.bind_assoc ..
      all_goals exact LawfulMonad.bind_assoc ..
    by_cases u : ∀ y, x = .start y → T ≤ #y.task.signers
    · rw [pass u]
      cases h with
      | early b κ w h l low shown filled fixed =>
        exact (bm ..).trans (Eq.trans (bind_congr fun r => next _ _ _ _ (.early b κ w h l low shown filled fixed)) (Eq.symm (bm ..)))
      | late b κ w l low =>
        refine (bm ..).trans (Eq.trans ?_ (bm ..).symm)
        refine (congrArg (· >>= _) (late_raised T w x fun y e => ⟨u y e, low _⟩)).trans ((bm ..).trans ?_)
        refine (congrArg (· >>= _) (late_dealt w x)).trans (Eq.trans ?_ (congrArg (· >>= _) (late_dealt w x)).symm)
        exact (bm ..).trans (Eq.trans (bind_congr fun r => next _ _ _ _ (.late b κ _ l low)) (Eq.symm (bm ..)))
    · push Not at u
      obtain ⟨y, rfl, u⟩ := u
      dsimp only [relay, narrow]
      rw [if_neg u.not_ge]
      cases h with
      | early b κ w h l low shown filled fixed => exact next _ _ _ _ (.early b κ w h l low shown filled fixed)
      | late b κ w l low =>
        exact (bm ..).trans ((congrArg (· >>= _) (late_few T w y u.not_ge)).trans (next _ _ _ _ (.late b κ w l low)))
  · cases h with
    | early b κ w h l low shown filled fixed =>
      cases b
      · exact next _ _ _ _ (.early _ κ w h l low shown filled fixed)
      obtain ⟨t, v, u⟩ := l
      obtain rfl : t = κ.table := filled rfl
      refine Eq.trans (congrArg (fun w => k ((), ⟨true, true, d.moved κ, w⟩, ())) (changed_spread T' d κ w h v u fixed)) ?_
      exact next _ _ _ _ (.late _ _ _ _ low)
    | late b κ w l low => cases b <;> exact next _ _ _ _ (.late _ κ w l low)
  · cases h with
    | early b κ w h l low shown filled fixed =>
      cases b
      · exact congrArg (Prog.draw _) (funext fun y => next _ _ _ _ (.early true (withParts κ y) w h (fill y.1 l.1, l.2) low shown
          (fun _ => (congrArg (fill y.1) shown :)) fixed))
      · exact next _ _ _ _ (.early _ κ w h l low shown filled fixed)
    | late b κ w l low =>
      cases b
      · exact congrArg (Prog.draw _) (funext fun y => next _ _ _ _ (.late true (withParts κ y) w (fill y.1 l.1, l.2) low))
      · exact next _ _ _ _ (.late _ κ w l low)
theorem link_run (T') (p : Prog (Call S) (Reply S) α) {k : α × Play E × Unit → Prog Oracle Oracle.Ans β}
    {k' : (α × Notes) × Play E × Unit → Prog Oracle Oracle.Ans β}
    (last : ∀ a s t l, Link T C s t l → k (a, s, ()) = k' ((a, l), t, ())) : ∀ {s t l}, Link T C s t l →
    p.serve (both S F T N C) (s, ()) >>= k = (p.serve (relay S F T N C) l).serve (plain S F T' N C) (t, ()) >>= k' := by
  induction p using Prog.induction_do with
  | hp a => exact last a _ _ _
  | hs _ q f ih => exact fun h => congrArg (Prog.draw q) (funext fun b => ih b h)
  | hc x f ih =>
    intro s t l h
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    exact link_step T' x h fun r _ _ _ h => ih r h
theorem link_verdict {r : Rule E} (blind : ∀ κ w msg, r κ (raised T w) msg ↔ r κ w msg) (f) {s t l} (h : Link T C s t l) :
    verdict C call r f s = verdict C call r f t := by
  cases h <;> simp only [verdict, blind, within_raised, Bool.false_eq_true, false_and] <;> rfl
end Graupel.Resets.After.Whole
