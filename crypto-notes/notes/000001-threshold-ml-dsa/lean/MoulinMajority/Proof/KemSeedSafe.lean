import MoulinMajority.Model.Bytes.Game
noncomputable section
namespace MoulinMajority.KemSeed
open Classical Function Shared.Games Common
variable {G : Setup} (k : Kit G) {β γ : Type}

abbrev Rest := Bytes × List Bytes
abbrev Sq (G : Setup) := Prog ((KemCall G ⊕ Fun) ⊕ Rest) (Two (Two KemCall.Reply Fun.Ans) fun _ : Rest => Stream)
def lift (p : Sf G β) : Sq G β := p.via fun z => .ask (.inl z) .ret
def route (a : (z : KemCall G ⊕ Fun) → Sf G (Two KemCall.Reply Fun.Ans z)) (r : Rest → Sf G Stream) :
    (y : (KemCall G ⊕ Fun) ⊕ Rest) → Sf G (Two (Two KemCall.Reply Fun.Ans) (fun _ : Rest => Stream) y)
  | .inl z => a z
  | .inr e => r e
def sealed (e : Rest) : Sf G Stream := do let n ← fresh 64; .ask (.inr (.g e.1 (encode (n :: e.2)))) .ret

namespace SafeS
variable (s : Safe G)
def source : Sq G (Safe G) := .ask (.inr (label "source", [s.hedge.1, le 8 s.hedge.2])) fun u =>
  .ret { s with hedge := (s.hedge.1, s.hedge.2 + 1), u := u, pos := 0 }
def next (n : ℕ) : Sq G (Bytes × Safe G) := (fun s => (s.u.read s.pos n, { s with pos := s.pos + n })) <$>
  if 2 ^ 25 < s.pos + n then source s else pure s
def answer : (x : SecretCall G) → Sq G (x.Reply × Safe G)
  | .source => ((), ·) <$> source s
  | .nonce => next s 64
  | .seed => (fun (x, s) => (s.names.length, { s with names := s.names ++ [x] })) <$> next s 64
  | .enc h => do
    let (c, s) ← next s 32
    lift do
      let y := k.K.enc (h.elim s.pk id) (c.getD · 0)
      let some x ← h.elim (fun h => Safe.ringed (.enc h)) fun _ => pure (some ([], [])) | pure (none, s)
      let x := if true ∨ h.isRight then (y.1, List.ofFn y.2) else x
      pure (some (x.1, s.kems.length), { s with kems := s.kems ++ [x.2] })
  | .wideMask => do
    let s ← source s
    let (key, s) ← next s 64
    lift ((wideOf ·, s) <$> each 4 fun j => Safe.gAt "draw" [key, text "wide", le 2 j])
  | x => lift (Safe.answer k true s x)
end SafeS

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
theorem pbind_assoc (p : Prog Q R β) (f : β → Prog Q R γ) {δ : Type} (g : γ → Prog Q R δ) :
    (p >>= f) >>= g = p >>= fun a => f a >>= g := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem pvia_bind (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R β) (f : β → Prog Q R γ) :
    (p >>= f).via h = p.via h >>= fun a => (f a).via h := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (congrArg (Prog.bind (h x)) (funext ih)).trans (pbind_assoc (h x) _ _).symm
theorem pvia_map (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R β) (f : β → γ) : (f <$> p).via h = f <$> p.via h :=
  pvia_bind h p _
theorem pvia_self (p : Prog Q R β) : p.via (fun z => .ask z .ret) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
end

theorem lift_route (a : (z : KemCall G ⊕ Fun) → Sf G (Two KemCall.Reply Fun.Ans z)) (r : Rest → Sf G Stream) (p : Sf G β) :
    (lift p).via (route a r) = p.via a := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.bind (a x)) (funext ih)

theorem sealed_source (s : Safe G) : (SafeS.source s).via (route (fun z => .ask z .ret) sealed) = Safe.source true s := by
  simp only [SafeS.source, Safe.source, if_true, Prog.via, route, sealed, Safe.gAt]
  rfl
theorem sealed_next (s : Safe G) (n : ℕ) :
    (SafeS.next s n).via (route (fun z => .ask z .ret) sealed) = Safe.next true s n := by
  simp only [SafeS.next, Safe.next, if_true, pvia_map]
  by_cases h : 2 ^ 25 < s.pos + n
  · rw [if_pos h, if_pos h, sealed_source]
  · rw [if_neg h, if_neg h]; rfl

theorem sealed_answer (s : Safe G) (x : SecretCall G) :
    (SafeS.answer k s x).via (route (fun z => .ask z .ret) sealed) = Safe.answer k true s x := by
  cases x
  all_goals first
    | exact (lift_route _ _ _).trans (pvia_self _)
    | skip
  · simp only [SafeS.answer, Safe.answer, pvia_map, sealed_source]
  · simp only [SafeS.answer, Safe.answer, sealed_next]
  · simp only [SafeS.answer, Safe.answer, pvia_map, sealed_next]
  · simp only [SafeS.answer, Safe.answer, pvia_bind, sealed_next]
    refine congrArg _ (funext fun p => ?_)
    exact (lift_route _ _ _).trans (pvia_self _)
  · simp only [SafeS.answer, Safe.answer, pvia_bind, sealed_source, sealed_next]
    refine congrArg _ (funext fun s => congrArg _ (funext fun p => ?_))
    exact (lift_route _ _ _).trans (pvia_self _)
end MoulinMajority.KemSeed
