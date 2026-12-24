import AllLive.Statement.Adaptive
import Common.Hops.Main
import Common.Tools.Prog
/-! # What the layer and the game below hold of a state of the adaptive game -/
noncomputable section
namespace AllLive.Proof.Guess
open Classical Common Common.Hop Function Adaptive
open Finset hiding image

section Lists
variable {α β : Type} (p : α → Bool)
theorem filter_get {l : List α} {n : ℕ} {e : α} (h : l[n]? = some e) (pe : p e) : (l.filter p)[(l.take n).countP p]? = some e := by
  induction l generalizing n with
  | nil => cases h
  | cons a l ih => cases n with
    | zero => cases h; simp [pe]
    | succ n => by_cases c : p a <;> simp [c, ih h]
theorem filter_none {l : List α} {n : ℕ} (h : l[n]? = none) : (l.filter p)[(l.take n).countP p]? = none := by
  rw [List.take_of_length_le (List.getElem?_eq_none_iff.1 h), List.countP_eq_length_filter]; exact List.getElem?_length _
theorem filter_set {l : List α} {n : ℕ} {e e' : α} (h : l[n]? = some e) (pe : p e) (pe' : p e') :
    (l.set n e').filter p = (l.filter p).set ((l.take n).countP p) e' := by
  induction l generalizing n with
  | nil => cases h
  | cons a l ih => cases n with
    | zero => cases h; simp [pe, pe']
    | succ n => by_cases c : p a <;> simp [c, ih h]
theorem filter_skip {l : List α} {n : ℕ} {e e' : α} (h : l[n]? = some e) (pe : p e = false) (pe' : p e' = false) :
    (l.set n e').filter p = l.filter p := by
  induction l generalizing n with
  | nil => cases h
  | cons a l ih => cases n with
    | zero => cases h; simp [pe, pe']
    | succ n => by_cases c : p a <;> simp [c, ih h]
theorem map_skip (f : α → β) {l : List α} {n : ℕ} {e e' : α} (h : l[n]? = some e) (q : f e' = f e) : (l.set n e').map f = l.map f := by
  induction l generalizing n with
  | nil => cases h
  | cons a l ih => cases n with
    | zero => cases h; simp [q]
    | succ n => simp only [List.set_cons_succ, List.map_cons, ih h]
theorem count_filter (q : α → Bool) (l : List α) (h : ∀ a, q a → p a) : (l.filter p).countP q = l.countP q := by
  rw [List.countP_filter]; exact List.countP_congr fun a _ => by simpa using h a
end Lists

variable {G : Setting} (C : Finset G.Party)
abbrev Entry (G : Setting) := Signer G.r × Stage G.r
def hide (e : Entry G) : Entry G := if e.1.i ∈ C then e else (blank e.1.i, .spent)
theorem hide_i (e : Entry G) : (hide C e).1.i = e.1.i := by unfold hide; split <;> rfl
def strip (d : Dealt G.r G.κ) : Dealt G.r G.κ := ⟨d.record, d.parcels, 0, 0⟩
/-- The layer's state, with its own seeds `a`. -/
def mine (a : G.Party → Dig) (t : Adaptive.State G) : Adaptive.State G :=
  ⟨a, 0, fun i => if i ∈ C then t.fresh i else [], t.taken, t.s.asked, t.s.dealt.map strip,
    fun i => if i ∈ C then t.s.signers i else (t.s.signers i).map fun _ => blank i, t.s.states.map (hide C), t.s.bound.filter (·.1 ∈ C)⟩
/-- The state of the game below. -/
def theirs (t : Adaptive.State G) : State (G.under C) :=
  ⟨t.s.asked, t.s.dealt, fun i => if i ∈ C then none else t.s.signers i, t.s.states.filter (·.1.i ∉ C), t.s.bound.filter (·.1 ∉ C)⟩
abbrev Low := (G.Party → Dig) × Dig × State (G.under C)
/-- The host of the game below. -/
def low : (x : Ora G.r G.κ ⊕ Req (G.under C)) → Low C → G.Code (Reply (G.under C) x × Low C)
  | .inl z, s => (·, s) <$> call z
  | .inr x, (seeds, bytes, s) => let D (u : Use G.r) : G.Code u.Ans := H (.deal bytes u)
    (fun y => (y.1, seeds, bytes, y.2)) <$> answer (G := G.under C) (fun i => (G.κ.gen (seeds i)).1)
      (fun ek => deal D (encapsulate D ek) ek) (fun d i => load d.record i (G.κ.gen (seeds i)).2) x s
structure Inv (a b : G.Party → Dig) (t : Adaptive.State G) : Prop where
  own : ∀ i ∈ C, t.seeds i = a i
  other : ∀ i ∉ C, t.seeds i = b i
  taken : t.taken ⊆ C
  named : ∀ i x, t.s.signers i = some x → x.i = i
theorem place_mine (a t n) : place C (mine C a t) n = (t.s.states.take n).countP (·.1.i ∉ C) := by
  simp only [place, mine, ← List.map_take, List.countP_map, comp_def, hide_i]
theorem owner_mine (a t x) : owner (mine C a t).s x = owner t.s x := by
  cases x <;> simp only [owner, mine, List.getElem?_map, Option.map_map, comp_def, hide_i]
theorem serve_send {α : Type} (x : Req (G.under C)) (f : x.Rep → α) (s : Low C) :
    (f <$> send C x).serve (low C) s = (fun y => (f y.1, y.2)) <$> low C (.inr x) s := rfl
theorem serve_own {α : Type} (p : G.Code α) (s : Low C) :
    (p.via fun z => (call (Sum.inl z) : Below C _)).serve (low C) s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
theorem maps_eq {Q α β β' γ : Type} {R : Q → Type} (p : Prog Q R α) {f : β → γ} {k : α → β} {f' : β' → γ} {k' : α → β'}
    (h : ∀ y, f (k y) = f' (k' y)) : f <$> (p >>= fun y => pure (k y)) = f' <$> (p >>= fun y => pure (k' y)) :=
  (Law.bind_assoc p _ _).trans ((congrArg p.bind (funext fun y => congrArg Prog.ret (h y))).trans
    (Law.bind_assoc p (fun y => .ret (k' y)) fun z => .ret (f' z)).symm)
/-- The joint state after a move. -/
def joint {ρ : Type} (a b : G.Party → Dig) (y : ρ × Adaptive.State G) : (ρ × Adaptive.State G) × Low C :=
  ((y.1, mine C a y.2), b, y.2.bytes, theirs C y.2)
end AllLive.Proof.Guess
