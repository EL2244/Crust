import SigningProofs.AuthorityMutants
/-! The one-slot join: one slot = leaf on f0 = H_lk(A, 0, j, A_prev) + rows; it files C(f0, f). The authority statement with kw = 0. -/
set_option linter.unusedSectionVars false
namespace EitherOrderSigning.FreeLink
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
inductive SlotRule | w1 | w2 | w3m | w3c | w4 | alone deriving DecidableEq
section
variable {W : Type} [DecidableEq W] (E : Env W) (G : Cls W)
/-- step 0's item f0 (t1 are l's public words); R's keys and kd lanes; f as read by mu and C; C's first input -/
structure Slot1 (E : Env W) where
  (f0 fM f c0 : W)
  l : Lw E
  tR : Nat → E.VK
  kdR : Nat → W
  r : Nat → E.Wc × E.X
def Slot1.cin (off : List SlotRule) (s : Slot1 E) : W × W := (s.c0, if .w3c ∈ off then z E else s.f)
def Slot1.ok (off : List SlotRule) (ch : Ch E) (C : W × W → W) (item : W) (s : Slot1 E) : Bool :=
  okEither [] (LFree E G [] (fun _ => z E) s.f0 s.l) && item == C (s.cin E off) && (.w4 ∈ off || s.c0 == s.f0) && (.w3m ∈ off || s.fM == s.f) &&
  (range G.T).all fun n =>
    (.w1 ∈ off || s.tR n == s.l.vk n) && (.w2 ∈ off || s.kdR n == E.kd G.pid n (s.l.vk n)) &&
    (.alone ∈ off || RW E G ch (s.kdR n) s.fM n (s.tR n) (s.r n))
/-- the run that the slots describe -/
def RunEither.of1 (x : RunEither E) (sl : Nat → Slot1 E) : RunEither E := { x with
  kw := fun _ => z E, kt := fun _ => z E, l := fun j => (sl j).l, r := fun j => ⟨(range G.T).map (sl j).kdR, (sl j).tR, (sl j).r⟩ }
/-- off a collision of C, filed slots are an accepted run whose L and R share kd: so the authority clauses and the join to the recursive design apply -/
def JoinS (off : List SlotRule) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (x : RunEither E) (sl : Nat → Slot1 E) (C : W × W → W),
  let y := x.of1 E G sl; let nat j := (hs E (y.itC E [] j), if .w3c ∈ off then z E else y.b.f E G j)
  (∀ j < y.c E, (sl j).ok E G off x.ch C (C (nat j)) ∧ (C (nat j) = C ((sl j).cin E off) → nat j = (sl j).cin E off)) →
  y.Accept E G [] ∧ ∀ j < y.c E, (y.r j).ks = (y.l j).kds E G
end
theorem joinS : JoinS [] := fun _ _ E G x sl C h => by
  refine forall₂_and.1 fun j l => ?_
  obtain ⟨a, inj⟩ := h j l
  simp only [Slot1.ok, Slot1.cin, not_mem_nil, decide_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq, all_eq_true, mem_range,
    ite_false, Prod.mk.injEq] at a inj
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := a
  obtain ⟨e1, e2⟩ := inj a2
  have k : ∀ n < G.T, ((range G.T).map (sl j).kdR).getD n (z E) = (sl j).kdR n := fun n l => by simp [l]
  refine ⟨?_, by simp only [RunEither.of1, Lw.kds, map_congr_left fun n m => (a5 n (mem_range.1 m)).1.2]⟩
  rw [okEither, all_append, e1, e2, a3, Bool.and_eq_true]
  refine ⟨a1, ?_⟩
  simp only [RunEither.of1, not_mem_nil, decide_false, Bool.false_or, all_cons, all_nil, Bool.and_eq_true, beq_iff_eq, all_eq_true, mem_range, true_and,
    and_true]
  exact ⟨fun n l => by rw [k n l, (a5 n l).1.1, (a5 n l).1.2], fun n l => by rw [k n l, ← a4]; exact (a5 n l).2⟩
open Toy SlotRule
def w0 (l : List Sp) : Lw E := { wt [] l 0 with kw := z E }
def sl0 (l : List Sp) (m : Nat) : Slot1 E := let w := w0 l; let f := (head m (cels [] one)).f E G0 0; let i := hs E (dlC E [] w.A (z E) 0 w.Ap)
  ⟨i, f, f, i, w, w.vk, fun n => E.kd (.adv 0) n (w.vk n), fun n => neg (w.vk n)⟩
/-- Hc answers only at the mu that the slot's wires name -/
def x1 (s : Slot1 E) : RunEither E := { run [] one s1 with ch := fun mu _ => if (range 2).any fun n => mu == muW E G0 (s.kdR n) (.adv 0) n s.fM then some () else none }
def bad1 : SlotRule → Slot1 E
  | w1 => { sl0 one 0 with tR := fun _ => 70, r := fun _ => neg 70 }
  | w2 => { sl0 one 0 with kdR := fun _ => .adv 5 }
  | w3m => { sl0 one 0 with fM := (sl0 one 1).f }
  | w3c => sl0 one 1
  | w4 => { sl0 [(acc 1 0 [5], false, 0, 1, [(5, 0)])] 0 with c0 := (sl0 one 0).c0 }
  | alone => { sl0 one 0 with r := fun _ => neg 999 }
theorem joinS_mut : ∀ r, ¬ JoinS [r] := fun r A =>
  absurd (A _ E G0 (x1 (bad1 r)) (fun _ => bad1 r) (fun p => h 26 [p.1, p.2]) (by cases r <;> decide +kernel)) (by cases r <;> decide +kernel)
theorem satS : (sl0 one 0).ok E G0 [] (x1 (sl0 one 0)).ch (fun p => h 26 [p.1, p.2])
    (h 26 [hs E (((x1 (sl0 one 0)).of1 E G0 fun _ => sl0 one 0).itC E [] 0), (x1 (sl0 one 0)).b.f E G0 0]) := by decide +kernel
end EitherOrderSigning.FreeLink
#print axioms EitherOrderSigning.FreeLink.joinS
#print axioms EitherOrderSigning.FreeLink.joinS_mut
#print axioms EitherOrderSigning.FreeLink.satS
