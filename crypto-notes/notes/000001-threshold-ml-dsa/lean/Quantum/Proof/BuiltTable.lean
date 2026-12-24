import Quantum.Statement.Built
import Quantum.Proof.BaseLaw
import Common.OracleGames.Proof.AlikeRule
import Common.OracleGames.Proof.NestLaw
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Tables that a host fills as calls arrive, as oracles drawn aside

A reduction often keeps a random function as a table in its state. Built asks for an oracle of the reduction's own in its
place. alike_aside moves any such table aside, once each answer of the host is matched with keeps. The list with lookup,
with or without written values, is the common case. -/
noncomputable section
namespace Quantum
open Classical Common Function
variable {A B G X Y Z α β σ σ' : Type} {RA : A → Type} {RB : B → Type} {RG : G → Type} {V : Z → Type}

/-- Each call x is replaced by the program tr x. -/
def thru (tr : (x : A) → Prog B RB (RA x)) : Prog A RA α → Prog B RB α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => thru tr (k b)
  | .ask x k => (tr x).bind fun r => thru tr (k r)
theorem thru_bind (tr : (x : A) → Prog B RB (RA x)) (p : Prog A RA α) (f : α → Prog A RA β) :
    thru tr (p.bind f) = (thru tr p).bind fun a => thru tr (f a) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => simp only [Prog.bind, thru, Law.bind_assoc]; exact congrArg _ (funext ih)
theorem thru_map (tr : (x : A) → Prog B RB (RA x)) (f : α → β) (p : Prog A RA α) : thru tr (f <$> p) = f <$> thru tr p :=
  thru_bind tr p _
/-- The form with a host that has no state. -/
theorem thru_eq (tr : (x : A) → Prog B RB (RA x)) (p : Prog A RA α) :
    Prod.fst <$> p.serve (fun x (_ : Unit) => (·, ()) <$> tr x) () = thru tr p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih =>
    simp only [Prog.serve, thru, Law.map_eq, Law.bind_assoc]
    exact congrArg _ (funext ih)
theorem serve_thru (tr : (x : A) → Prog B RB (RA x)) (h : (y : B) → σ → Prog G RG (RB y × σ)) (p : Prog A RA α) (s : σ) :
    (thru tr p).serve h s = p.serve (fun x s => (tr x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x k ih => simp only [thru, Prog.serve, Law.serve_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
/-- Serving a program commutes with replacing the calls below. -/
theorem thru_serve (tr : (y : B) → Prog G RG (RB y)) (h : (x : A) → σ → Prog B RB (RA x × σ)) (p : Prog A RA α) (s : σ) :
    thru tr (p.serve h s) = p.serve (fun x s => thru tr (h x s)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x k ih => simp only [Prog.serve, thru_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
/-- Two hosts whose states are matched by rel serve each program alike. -/
theorem alike_sim {h : (x : A) → σ → Prog G RG (RA x × σ)} {h' : (x : A) → σ' → Prog G RG (RA x × σ')} (rel : σ → σ')
    (H : ∀ x s, Alike ((fun r => (r.1, rel r.2)) <$> h x s) (h' x (rel s))) (p : Prog A RA α) (s : σ) :
    Alike ((fun r => (r.1, rel r.2)) <$> p.serve h s) (p.serve h' (rel s)) := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw p k ih => exact .draw p fun b _ => ih b s
  | ask x k ih =>
    refine .trans ?_ ((H x s).bind_left fun r => (k r.1).serve h' r.2)
    simp only [Prog.serve, Law.map_eq, Law.bind_assoc]
    exact Alike.bind_right _ fun r => ih r.1 r.2
theorem alike_sim_fst {h : (x : A) → σ → Prog G RG (RA x × σ)} {h' : (x : A) → σ' → Prog G RG (RA x × σ')} (rel : σ → σ')
    (H : ∀ x s, Alike ((fun r => (r.1, rel r.2)) <$> h x s) (h' x (rel s))) (p : Prog A RA α) (s : σ) :
    Alike (Prod.fst <$> p.serve h s) (Prod.fst <$> p.serve h' (rel s)) := by
  have := (alike_sim rel H p s).fmap Prod.fst
  simp only [Law.map_eq, Law.bind_assoc] at this ⊢
  exact this
/-- A host whose state holds a table, read by rel, gives the law of an oracle drawn aside. -/
theorem alike_aside (ν : (z : Z) → PMF (V z)) {h : (x : A) → σ → Prog G RG (RA x × σ)}
    (tr : (x : A) → Prog (G ⊕ Z) (Two RG V) (RA x)) (rel : σ → (z : Z) → Option (V z))
    (H : ∀ x s, Alike ((fun r => (r.1, rel r.2)) <$> h x s) ((tr x).serve (keeps ν) (rel s))) (p : Prog A RA α) {s : σ}
    (hs : rel s = fun _ => none) : Alike (Prod.fst <$> p.serve h s) (aside ν (thru tr p)) := by
  rw [aside, serve_thru, ← hs]; exact alike_sim_fst rel H p s
/-- The same for programs with uniform coins. -/
theorem coins_aside (ν : (z : Z) → PMF (V z)) {h : (x : A) → σ → Common.Coin.Prog G RG (RA x × σ)}
    (tr : (x : A) → Prog (G ⊕ Z) (Two RG V) (RA x)) (rel : σ → (z : Z) → Option (V z))
    (H : ∀ x s, Alike ((fun r => (r.1, rel r.2)) <$> ofCoins (h x s)) ((tr x).serve (keeps ν) (rel s)))
    (p : Common.Coin.Prog A RA α) {s : σ} (hs : rel s = fun _ => none) :
    Alike (ofCoins (Prod.fst <$> p.serve h s)) (aside ν (thru tr (ofCoins p))) := by
  rw [ofCoins_map, ofCoins_serve]; exact alike_aside ν tr rel H _ hs

/-! ## A list with lookup -/
section
variable [Fintype Y] [Nonempty Y] [BEq X] [LawfulBEq X]
/-- The list as a table. -/
def looked (T : List (X × Y)) : X → Option Y := fun x => T.lookup x
omit [Fintype Y] [Nonempty Y] in
theorem looked_cons (T : List (X × Y)) (x : X) (v : Y) : looked ((x, v) :: T) = update (looked T) x (some v) := by
  funext y
  by_cases e : y = x
  · subst e; simp [looked]
  · rw [update_of_ne e]; simp [looked, List.lookup_cons, beq_false_of_ne e]
/-- A read of the list, which draws and records a value for a new point. -/
def readList (x : X) (T : List (X × Y)) : Prog G RG (Y × List (X × Y)) := match T.lookup x with
  | some v => pure (v, T)
  | none => (fun v => (v, (x, v) :: T)) <$> sample (unif Y)
def readListC (x : X) (T : List (X × Y)) : Common.Coin.Prog G RG (Y × List (X × Y)) := match T.lookup x with
  | some v => pure (v, T)
  | none => (fun v => (v, (x, v) :: T)) <$> Common.Coin.unif Y
omit [LawfulBEq X] in
theorem readListC_alike (x : X) (T : List (X × Y)) : Alike (ofCoins (readListC x T : Common.Coin.Prog G RG _)) (readList x T) := by
  unfold readListC readList
  split
  · exact .refl _
  · exact alike_unif_bind Y _
/-- The step that alike_aside asks for at a read. -/
theorem readList_keeps (x : X) (T : List (X × Y)) : (fun r => (r.1, looked r.2)) <$> (readList x T : Prog G RG _) =
    (call (R := Two RG fun _ => Y) (.inr x)).serve (keeps fun _ => unif Y) (looked T) := by
  show _ = (keeps (V := RG) (fun _ => unif Y) (.inr x) (looked T)).bind fun r => .ret (r.1, r.2)
  unfold readList keeps
  cases e : T.lookup x with
  | some v => simp only [looked, e]; rfl
  | none =>
    simp only [looked, e]
    exact congrArg (Prog.draw _) (funext fun v => congrArg (fun T => Prog.ret (v, T)) (by convert looked_cons T x v))
theorem readListC_keeps (x : X) (T : List (X × Y)) :
    Alike ((fun r => (r.1, looked r.2)) <$> ofCoins (readListC x T : Common.Coin.Prog G RG _))
      ((call (R := Two RG fun _ => Y) (.inr x)).serve (keeps fun _ => unif Y) (looked T)) :=
  readList_keeps x T ▸ (readListC_alike x T).fmap _
omit [Fintype Y] [Nonempty Y] [BEq X] [LawfulBEq X] in
/-- The step that alike_aside asks for at a call that goes on. -/
theorem pass_keeps (ν : (z : Z) → PMF (V z)) (rel : σ → (z : Z) → Option (V z)) (y : G) (s : σ) :
    (fun r => (r.1, rel r.2)) <$> ((·, s) <$> call y : Prog G RG (RG y × σ)) =
      (call (R := Two RG V) (.inl y)).serve (keeps ν) (rel s) := rfl
end
end Quantum
