import Refine.RangeKeys.Proof.Game.Counts
import Refine.Nilas.Proof.Game.Rules
import RangeKeys.Proof.FewNames
/-! # Names of sessions and rules on oracles pass through the reduction -/
noncomputable section
namespace Refine.RangeKeys.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Bridge Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call first terms encodeList)
open Refine.Nilas.Code (value)
open _root_.RangeKeys (Party Op Cover Forgery Ending Full.Point Full.Move Full.host)

open Refine.Nilas.Code (leaves_serve up keeps_up calls_up bind_bind)
open _root_.RangeKeys (Only only_map only_call only_seq)
open _root_.RangeKeys.Lists (askedFull asked only_mono names_serve names_of names_to names_fmap)
variable {Y : Setting} {u n m : ℕ}

theorem asks (E) (A : Adversary Y) (h : Sends A u n m) : _root_.RangeKeys.Full.Asks (toFull E A) ((Y.n + 5) * n) m := by
  refine ⟨fun i => ?_, fun i => leaves_serve _ _ (fun r l => by simpa [Output.read] using l) _ (h i).2.2 _⟩
  exact (Prog.Calls.serve (fun x s => (relay_calls i.1 i.2 x s).2) (h i).2.1 ⟨fun _ _ => .idle, [], fun _ => none⟩).map.law

/-! ## Names -/

/-- The move names no session outside A. -/
abbrev Within (A : Finset (Fin Y.U)) (y : Full.Move Y.G (eight Y.sam)) : Prop := ∀ k ∈ askedFull y, k ∈ A
section Within
variable {A : Finset (Fin Y.U)} {κ : Fin Y.U}
theorem within_move {x : Full.Move Y.G (eight Y.sam)} (h : askedFull x = none) : Only (Within A) (move x) :=
  only_call fun k hk => by rw [h] at hk; cases hk
theorem within_ask (l x) : Only (Within {κ}) (ask κ l x) := only_call fun k hk => by cases hk; exact Finset.mem_singleton_self _
theorem within_seeds (l) : Only (Within {κ}) (move (.seeds κ l)) := only_call fun k hk => by cases hk; exact Finset.mem_singleton_self _
theorem within_get (z : Open Y) : Only (Within A) z.get := by cases z <;> exact within_move rfl
theorem within_fetch (T : Table Y.sam) (zs : List (Open Y)) : Only (Within A) (fetch T zs) := by
  induction zs generalizing T with
  | nil => trivial
  | cons z zs ih => exact only_seq (only_map _ (within_get z)) fun T => ih T
theorem within_forM {α : Type} (l : List α) (f : α → Below Y PUnit) (h : ∀ x, Only (Within A) (f x)) : Only (Within A) (l.forM f) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact only_seq (h x) fun _ => ih
theorem within_ite {α : Type} {c : Prop} [Decidable c] {p p' : Below Y α} (a : Only (Within A) p) (b : Only (Within A) p') :
    Only (Within A) (if c then p else p') := by split <;> assumption
theorem within_dite {α : Type} {c : Prop} [Decidable c] {p : c → Below Y α} {p' : ¬ c → Below Y α} (a : ∀ x, Only (Within A) (p x))
    (b : ∀ x, Only (Within A) (p' x)) : Only (Within A) (if x : c then p x else p' x) := by
  split
  · exact a _
  · exact b _
theorem within_acts (g : Group) (l : Fin Y.n) (x : Local) (c : Call) : Only (Within {κ}) (acts (Y := Y) g κ l x c) := by
  unfold acts
  dsimp only
  split
  · exact only_seq (within_forM _ _ fun e => within_ite (only_map _ (within_ask ..)) (only_map _ (within_ask ..))) fun _ => trivial
  · exact within_dite (fun _ => only_map _ (within_ask ..)) fun _ => trivial
  · refine only_seq (within_ask ..) fun v => ?_
    split
    · exact only_seq (within_seeds _) fun _ => by split <;> trivial
    · trivial
  · exact within_dite (fun _ => only_map _ (within_ask ..)) fun _ => trivial
  · exact only_seq (within_ask ..) fun v => by split <;> trivial
  · refine only_seq (within_fetch ..) fun T => ?_
    split
    · exact only_seq (within_fetch ..) fun _ => only_map _ (within_ask ..)
    · trivial
  · refine only_seq (within_fetch ..) fun T => ?_
    split
    · exact within_ite (only_map _ (within_ask ..)) trivial
    · trivial
  · exact only_seq (within_ask ..) fun v => by split <;> trivial
  · refine only_seq (within_fetch ..) fun T => only_seq (within_fetch ..) fun T => only_seq (within_fetch ..) fun T => ?_
    split
    · exact only_seq (within_ask ..) fun _ => trivial
    · exact within_ite (only_map _ (within_ask ..)) trivial
  · trivial
theorem within_deals (g : Group) (l : Fin Y.n) (R : Fresh Y) (x : Joined) (req : Bytes) : Only (Within {κ}) (deals g κ l R x req) := by
  unfold deals
  dsimp only
  split
  · trivial
  refine only_seq (within_ask ..) fun _ => ?_
  split
  swap
  · trivial
  refine only_seq (within_move rfl) fun _ => ?_
  split
  swap
  · trivial
  refine only_seq (within_move rfl) fun _ => ?_
  split
  swap
  · trivial
  exact only_seq (within_ask ..) fun _ => by split <;> trivial
theorem within_serves (g : Group) (l : Fin Y.n) (R : Fresh Y) (pub : Bytes) (x : Local) (c : Ask) :
    Only (Within {κ}) (serves g κ l R pub x c) := by
  unfold serves
  split
  · exact within_deals ..
  · exact only_map _ (within_acts ..)
theorem within_signed {σ : Type} (l : Fin Y.n) (c : Ask) (r : Told × (Fin Y.n → Vals)) (v v₀ : σ) :
    Only (Within A) (signed (fun m => move (.base (.sign l m))) c r v v₀) := by
  unfold signed
  split
  · exact only_seq (within_move rfl) fun _ => by split <;> trivial
  · trivial
end Within
theorem names (E) (A : Adversary Y) (h : Sends A u n m) :
    ∀ i, _root_.RangeKeys.Lists.Names _root_.RangeKeys.Lists.askedFull (toFull E A i) u := fun i => by
  refine names_fmap _ (names_to (names_serve _ askedFull (fun x s => ?_) _ _ ∅ (names_of (h i).1)))
  cases x with
  | point z => exact only_map _ (within_get z)
  | sign j z => exact within_ite (only_map _ (within_move rfl)) trivial
  | guess => trivial
  | ask κ l c =>
    show Only (Within {κ}) _
    simp only [relay]
    split
    · trivial
    refine only_seq (fun _ => trivial) fun R => only_seq (within_serves ..) fun _ => ?_
    split
    · trivial
    · exact within_signed ..

/-! ## Rules -/

abbrev Input (Y : Setting) := (Rho × Mat) × (Fin Y.n → Bytes)
/-- The relay, on a state that also keeps the input. -/
def keeping (x : Move Y) (s : Hall Y Local × Input Y) : Below Y (x.Reply × Hall Y Local × Input Y) :=
  (fun v => (v.1, v.2, s.2)) <$> relay s.2.1 s.2.2 x s.1
theorem serve_keeping {α : Type} (p : Prog (Move Y) Move.Reply α) (t : Hall Y Local) (i : Input Y) :
    p.serve keeping (t, i) = (fun r => (r.1, r.2, i)) <$> p.serve (relay i.1 i.2) t := by
  induction p generalizing t with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b t)
  | ask x k ih =>
    show Prog.bind (Prog.bind _ _) _ = Prog.bind (Prog.bind _ _) _
    rw [bind_bind, bind_bind]
    exact congrArg _ (funext fun v => ih v.1 v.2)
/-- The reduction as a layer. -/
def layer (E : Fin Y.G.D ↪ Party Y.G) : Layer (Input Y) (Move.Reply (Y := Y)) Output (Input Y)
    (Full.Move.Reply (G := Y.G) (X := eight Y.sam)) (Forgery Y.G) :=
  ⟨Hall Y Local × Input Y, Empty, Nothing, fun _ => .pure (), fun i => pure (i, ⟨fun _ _ => .idle, [], fun _ => none⟩, i),
    fun x s => up (keeping x s), fun o s => pure (o.read (Y.group s.2.1 (Y.listed s.2.1 s.2.2)) E)⟩
theorem serve_up {α : Type} (p : Prog (Move Y) Move.Reply α) (s : Hall Y Local × Input Y) :
    p.serve (fun x s => up (keeping x s)) s = up (p.serve keeping s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x k ih =>
    show Prog.bind _ _ = Prog.via _ (Prog.bind _ _)
    rw [Refine.Nilas.Code.via_bind]; exact congrArg _ (funext fun v => ih v.1 v.2)
theorem run_layer (E) (A : Adversary Y) : (layer E).run A = toFull E A := by
  funext i
  have e : (layer E).run A i = aside (fun _ => .pure ()) (up (toFull E A i)) := by
    show aside _ (Prog.bind (Prog.serve (fun x s => up (keeping x s)) (A i) _) _) = aside _ (Prog.via _ (Prog.bind _ _))
    rw [serve_up, serve_keeping, Refine.Nilas.Code.via_bind]
    show aside _ (Prog.bind (Prog.via _ (Prog.bind _ _)) _) = _
    rw [Refine.Nilas.Code.via_bind]; exact congrArg _ (bind_bind ..)
  rw [e, aside, keeps_up, Functor.map_map]; exact id_map _
theorem rules (E) (A : Adversary Y) (h : Sends A u n m) {v : Rules} (hv : v.Bounds Move.isPoint A) :
    (v.under id ((Y.f + 3) * n)).Bounds Full.Move.isHash (toFull E A) := by
  rw [← run_layer]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ (layer E) Move.isPoint Full.Move.isHash id (fun x s hx => ?_)
    ⟨(⟨fun _ _ => .idle, [], fun _ => none⟩, (0, 0), fun _ => [])⟩ A v _ (fun i => ?_) hv
  · cases x <;> cases hx
    next z =>
      cases z with
      | h x => exact ⟨.ask (.inl (.base (.hash x))) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
      | g e op => exact ⟨.ask (.inl (.base (.commit e op))) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
      | draw e σ => exact ⟨.ask (.inl (.draw e σ)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · show (layer E).Mine _ _ (A i) (⟨fun _ _ => .idle, [], fun _ => none⟩, i) _
    generalize ((⟨fun _ _ => .idle, [], fun _ => none⟩, i) : (layer E).σ) = s
    have hc := (h i).2.1
    revert hc
    generalize n = N
    induction A i generalizing s N with
    | ret a => exact fun _ => trivial
    | draw l k ih => exact fun hc b _ => ih b s N (hc b)
    | ask x k ih =>
      intro hc
      show ite _ _ _
      split_ifs with hx
      · exact fun r => ih r s N (by cases x <;> cases hx; exact hc.2 r)
      · rw [Bool.not_eq_true] at hx
        have c : Law.Calls (onBelow Full.Move.isHash) (up (keeping x s)) ((Y.f + 3) * x.isSent.toNat) :=
          calls_up (Prog.Calls.map (by simpa [hx] using (relay_calls s.2.1 s.2.2 x s.1).1)).law
        refine Law.spends_of_calls c (Nat.mul_le_mul_left _ hc.1) fun r k' hk => Hop.Pass.mine_mono
          (ih r.1 r.2 _ (hc.2 r.1)) (le_trans (le_of_eq ?_) hk)
        rw [Nat.mul_sub]

end Refine.RangeKeys.Code
