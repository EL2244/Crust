import Block.Signer.Proof.Chain.Spec
import Moulin.Proof.Lines.Chain.BridgeCode
/-! # The calls on attempts, once the response is drawn at the release -/
open Common Moulin.Proof.Lines Moulin.Proof.Lines.Chain Moulin.Proof.Lines.Box
open Moulin (Fp)
set_option linter.unusedSectionVars false
noncomputable section
namespace BlockSigner.Chain.Bridge
open Classical Function Shared.Games
open Shared.Gauss (Chal)
open Shared.Gauss.Numbers (RealPair coin)
open Common.Hop (leaves_bind leaves_true leaves_map)
open Moulin.Proof.Lines.Trees (leaves_each)
variable [Kit] [Steer] {C : Caps} {m : Mode} {s : Pair} {r : Row} {pk : PK} {T : Vec 6 Fq} {t : Attempts} {set : Cover} {no : ℕ}
  {i : Slot} {τ : Attempt}

def opening (f : ℕ) (pk : PK) (set : Cover) (msg : Bytes) (aw : Fin 768 → Fp) (sh : Digits) :
    Common.P (Bytes × Vec 6 Fq × Option Pick) := do
  let mu ← digest (Chain.read set) pk msg; let w ← sample (unif (Vec 6 Fq)); let _ ← sample (unif (Fin 16 → Out))
  let p ← steer f (Chain.read set) pk.A mu (digits w aw sh); pure (mu, w, p)
theorem steer_picked (f : ℕ) (A : Mat) (mu : Bytes) (wt : Digits) :
    Leaves (fun p => ∀ x ∈ p, Picked x.c) (steer f (Chain.read set) A mu wt) := by
  unfold steer
  split_ifs
  · exact fun _ h => nomatch h
  refine leaves_bind (leaves_true _) fun ct _ => leaves_bind
    (leaves_each (E := fun c => ∃ o, c = sampleInBall o) fun j => leaves_map _ fun o => ⟨o, rfl⟩) fun c hc x hx => ?_
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact ⟨hc j, of_decide_eq_true (List.find?_some (p := fun j => decide (Filter (c j))) hj)⟩
theorem opening_picked (f msg aw sh) : Leaves (fun x => ∀ y ∈ x.2.2, Picked y.c) (opening f pk set msg aw sh) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
    leaves_bind (steer_picked ..) fun _ h => h
theorem late_next1 (hm : m ≠ .set) (h : t.get no.unpair.1 i = some τ) (made : τ.stage = .made) (room : t.mus.length < C.opens)
    (msg aw sh) : late C m s r pk T (.commit no i msg aw sh) (t, set) = (fun x => some (x.2.1,
      { t.put no.unpair.1 i { τ with stage := .opened x.1 x.2.1 x.2.2 } with mus := x.1 :: t.mus }, set)) <$>
      opening no.unpair.2 pk set msg aw sh := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := τ
  subst made
  simp only [late, h, if_pos room, if_neg hm, opening, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
theorem late_next1_none {msg aw sh} (h : ∀ τ, t.get no.unpair.1 i = some τ → τ.stage = .made → ¬ t.mus.length < C.opens) :
    late C m s r pk T (.commit no i msg aw sh) (t, set) = pure none := by
  simp only [late]
  split
  · exact if_neg (h _ ‹_› rfl)
  · rfl
theorem late_draw : late C m s r pk T (.draw no) (t, set) = if Draws C t no then
      (fun p => some (p, { t with drawn := t.drawn ++ [(no, p)] }, set)) <$> sample (unif Kit.Pub)
    else pure none := rfl
theorem late_block (a x) : late C m s r pk T (.block no a) x = Moulin.Proof.Lines.Chain.late C m s r pk T (.block no a) x := rfl
theorem late_test (c x) : late C m s r pk T (.test no i c) x = Moulin.Proof.Lines.Chain.late C m s r pk T (.test no i c) x := rfl
theorem late_release (x) : late C m s r pk T (.release no i) x = Moulin.Proof.Lines.Chain.late C m s r pk T (.release no i) x := rfl
end BlockSigner.Chain.Bridge
