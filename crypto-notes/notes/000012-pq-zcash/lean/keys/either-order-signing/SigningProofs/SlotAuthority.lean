import SigningProofs.SlotJoin
import SigningProofs.AuthorityRecursive
/-! The authority statement on slots, from the one-slot join, with theft mutants; the join to the recursive design. -/
set_option linter.unusedSectionVars false
namespace EitherOrderSigning.FreeLink
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
section
variable {W : Type} [DecidableEq W] (E : Env W) (G : Cls W)
/-- every cell's iS = C(f0_j, f_j) is filed by a slot; C has no collision there -/
def Filed (off : List SlotRule) (x : RunEither E) (sl : Nat → Slot1 E) (C : W × W → W) : Prop :=
  let y := x.of1 E G sl; let nat j := (hs E (y.itC E [] j), if .w3c ∈ off then z E else y.b.f E G j)
  ∀ j < y.c E, (sl j).ok E G off x.ch C (C (nat j)) ∧ (C (nat j) = C ((sl j).cin E off) → nat j = (sl j).cin E off)
/-- Clean without its clause on kw, which the slots' wires supply -/
def Clean1 (y : RunEither E) (D : List (Call W)) (K : List (KC E)) : Prop :=
  (∀ j < y.c E, (y.r j).ks = (y.l j).kds E G) → y.Clean E G [] D K
/-- the trial game is won at the mu on a slot's wires -/
def ForgedS (x : RunEither E) (sl : Nat → Slot1 E) : Prop := ∃ j < x.c E, ∃ n < G.T, ∃ i ∈ x.shut, let mu := muW E G ((sl j).kdR n) G.pid n (sl j).fM
  (∀ y ∈ x.hist, y.y.i = i → y.called E G [] → y.mu E G ≠ mu) ∧ ∃ c, x.ch mu ((sl j).r n).1 = some c ∧
    let s := ((sl j).r n).2 - E.cX c (((sl j).l.row n).x - E.low (E.t i))
    E.f s - E.cY c (E.t i) = E.rep ((sl j).r n).1 ∧ (E.val (E.t i) → ∀ k, E.S k → E.Gam (s - E.cX c k))
end
/-- the authority clauses on (f0_j, f_j) and common vk -/
def AuthS (off : List SlotRule) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (x : RunEither E) sl C j p a bl, let y := x.of1 E G sl
  x.Bind E → Clean1 E G y (tgt E G [] p a bl) [] → Filed E G off x sl C → y.Holds E G [] j p a bl → ForgedS E G x sl ∨ y.Approved E G [] j a ∧
    ∀ n < G.T, ∀ i ∈ x.shut, ((sl j).l.row n).ak E G = ak E G i → ∃ u ∈ x.hist, u.y.i = i ∧ u.vk E = (sl j).tR n
theorem authS : AuthS [] := fun W _ E G x sl C j p a bl bd cl f h => by
  obtain ⟨acc, kt⟩ := joinS W E G x sl C f
  by_cases g : (x.of1 E G sl).Forged E G []
  · obtain ⟨j, l, n, ln, i, mi, w⟩ := g
    obtain ⟨o, inj⟩ := f j l
    simp only [Slot1.ok, Slot1.cin, not_mem_nil, decide_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq, ite_false, Prod.mk.injEq] at o inj
    have : (x.of1 E G sl).mu E G j n = muW E G ((sl j).kdR n) G.pid n (sl j).fM := by
      rw [RunEither.mu, (inj o.1.1.1.2).2, o.1.2]; simp [RunEither.of1, ln]
    rw [this] at w; exact .inl ⟨j, l, n, ln, i, mi, w⟩
  refine .inr ⟨(authEither W E G (x.of1 E G sl) j p a bl bd (cl kt) acc h).resolve_left g, fun n ln i mi e => ?_⟩
  have c := cok (cl kt) acc h.lt
  obtain ⟨y, my, a, b, mu⟩ := calledEither (cl kt) acc g h.lt ln mi e
  rw [RunEither.mu, (c.vk n ln).2] at mu
  obtain ⟨_, _, k, k', _⟩ := call_log (cl kt) my b (by have := (cl kt).len.1; have := h.lt; omega) mu
    (ksub h.lt ln (.tail _ (.tail _ (.head _)))) c.fc c.word c.own
  exact ⟨y, my, a, (kd_inj (cl kt).nk k' (ksub h.lt ln (.tail _ (.head _))) k.symm).trans (c.vk n ln).1.symm⟩
section
variable {W : Type} [DecidableEq W] {E : Env W} {G : Cls W} {P : Par} (w : World E) (C : W × W → W) (tab : W → Slot1 E) (b : Hd W)
/-- the slots on the recursive design: the slot of cell k is the one filed under C(f0_k, itemS_k) -/
def slotOf (P : Par) (k : Nat) : Slot1 E :=
  tab (C (E.o.H TermJoins.DL [b.As.getD k (zero E.o), zero E.o, (val E.o).n (.ofNat k), b.prev E.o k], itemS (val E.o) (b.spub E.o P k)))
variable {w C tab b} {D : List (Call W)} {Hs : Hist} {N : Slot E.o P Hs}
theorem refinesS (pf : Prof E G P w) (c : Cx E.o P D) : let x := w.run E P b fun _ => z E; let y := x.of1 E G (slotOf C tab b P)
    b.As.length ≤ 2 ^ 16 → Filed E G [] x (slotOf C tab b P) C → y.calls E G [] ⊆ D → NK (y.kcalls E G) →
    (∀ k < b.As.length, (DomainTagNumber.msg, [b.m E.o P, (val E.o).n2 (.ofNat (y.l k).lo) (.ofNat (y.l k).hi)]) ∈ D) → y.Forged E G [] ∨
    ∀ k < b.As.length, let u := (.s (b.spub E.o P k), .s (swOf E G (y.l k))); True1 E.o P Hs box (w.Sg E G P) u ∧ witC N.sc u ⊆ D :=
  fun ln f s nk ms => let ⟨acc, kt⟩ := joinS W E G _ _ C f
    refines_run pf c _ _ _ _ ln acc s ms nk fun j l _ => kt j l
end
open Toy SlotRule
def badHist : SlotRule → List (RowPress E)
  | w3m | w3c => let p := pr [] one s1 1 0 1 0 0 false; [{ p with y := { p.y with hd := head 1 (cels [] one) } }]
  | w2 => [pr [] one s1 1 0 1 0 0 false] | _ => []
def bad2 : SlotRule → Slot1 E
  | w2 => let s := sl0 one 0; let t n : Int := s.l.vk n + 1
      { s with l := { s.l with vk := t, row := fun n => { s.l.row n with x := 1 } }, tR := t, r := fun n => neg (t n) }
  | r => bad1 r
theorem clean1 (h sl D K) : Clean1 E G0 ((run [] one s1 h).of1 E G0 sl) D K := fun kt =>
  ⟨⟨rfl, rfl⟩, num, enc, ⟨Nat.two_pos, Nat.two_pos⟩, ⟨(by decide : 1 ≤ 2 ^ 64), fun _ m => by cases mem_singleton.1 m; decide⟩, nc _, nk _, fun j l _ => kt j l⟩
instance (o x sl C) : Decidable (Filed E G0 o x sl C) := inferInstanceAs (Decidable (∀ j < _, _))
theorem authS_mut : ∀ r ∈ [w1, w2, w3m, w3c, w4, alone], ¬ AuthS [r] := fun r m A => by
  rcases A _ E G0 (run [] one s1 (badHist r)) (fun _ => bad2 r) (fun p => h 26 [p.1, p.2]) 0 (cel [] s1 false 0 1 0) s1 (.adv 1)
    (fun y q _ => by clear A; revert y r; decide +kernel) (clean1 _ _ _ _) (by clear A; revert r; decide +kernel)
    ⟨Nat.one_pos, .head _, rfl, .head _⟩ with ⟨_, -, n, ln, i, mi, nc, ⟨⟩, -, q, -⟩ | ⟨a, b⟩ <;> clear A
  · beta_reduce at nc q; revert n i r; decide +kernel
  · replace a := app a; replace b := b 0 (by decide) 1 (.head _); revert r; decide +kernel
/-- all wires on: a pressed spend meets every hypothesis of authS, forges nothing and is approved -/
theorem satA : let x := run [] one s1 [pr [] one s1 1 0 1 0 0 false]; let sl := fun _ => sl0 one 0; let y := x.of1 E G0 sl
    x.Bind E ∧ Clean1 E G0 y (tgt E G0 [] (cel [] s1 false 0 1 0) s1 (.adv 1)) [] ∧ Filed E G0 [] x sl (fun p => h 26 [p.1, p.2]) ∧
    y.Holds E G0 [] 0 (cel [] s1 false 0 1 0) s1 (.adv 1) ∧ ¬ Frg [] y ∧ App [] y :=
  ⟨fun y q _ => by revert y; decide +kernel, clean1 _ _ _ _, by decide +kernel, ⟨Nat.one_pos, .head _, rfl, .head _⟩, by decide +kernel, by decide +kernel⟩
end EitherOrderSigning.FreeLink
#print axioms EitherOrderSigning.FreeLink.satA
#print axioms EitherOrderSigning.FreeLink.authS
#print axioms EitherOrderSigning.FreeLink.refinesS
#print axioms EitherOrderSigning.FreeLink.authS_mut
