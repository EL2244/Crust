import Graupel.Keygen.Links.Proof.JoinKeys
import MoulinUnaided.Proof.KeyChain.Gate
/-! # Keys from the KEM: the exchange moves into the adversary, which names the sides to cut -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Join
open Classical Function Common Common.Threshold Common.Channels Whole MoulinUnaided
open MoulinUnaided.EngineWire (Limits)
open Crossed (Side)

section
variable {K₀ K Z : Type} {π : KeyChain.Plan} {κ : Capsule K₀} {σ : Slots} [AddCommGroup K] [Fintype K] (party : Fin σ.U → π.Id)
  (F₀ : K₀ → Half κ σ (KeyChain.Context π κ σ Z) → K) (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀))
abbrev Dealer (π : KeyChain.Plan) (κ : Capsule K₀) (σ : Slots) (Z K : Type) :=
  (Side π → Option (Crossed.Held κ σ)) × Origins κ σ (KeyChain.Context π κ σ Z) K
def dealer : (y : Crossed.Asks π κ σ Z) → Dealer π κ σ Z K → Prog (Side π) (fun _ => Unit) (y.Ans π κ σ Z K × Dealer π κ σ Z K)
  | .inl y, U => (fun r => (r.1, U.1, r.2)) <$> KeyChain.publicSide F₀ w y U.2
  | .inr (s, a, u, c), U => if Crossed.Free party U.1 s a u then let p := Crossed.held s a u (w.2 a).1 c
      (·, update U.1 s p, U.2) <$> if ∃ q ∈ U.1 s.peer, q.both ≠ p.both then call s else pure () else pure ((), U)
theorem public_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (y U) :
    (KeyChain.publicSide (R := R) F₀ w y U).via h = KeyChain.publicSide F₀ w y U := by
  rcases y with _ | _ | ⟨j, c, x⟩
  any_goals rfl
  simp only [KeyChain.publicSide, byOrigin, Suite.lookup]
  cases Channels.slotOf (fun s => (w.2 s).1) j c none; · rfl
  simp only [Option.elim]; split <;> rfl
end

variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) (n : ℕ) {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key)
  (A : Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key))
omit [Fintype K₀] [Inhabited K₀] in
theorem alone_eq : OnKem.alone party G A = fun y => sample drawAll >>= fun w => Prod.fst <$>
    (kept A y).serve (within (dealer (π := J.plan) party (OnKem.half party G) w)) (fun _ => none, fun _ => none) := by
  funext y
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  rw [via_map, via_serve, serve_map, serve_serve_pair, serve_via, Functor.map_map, Functor.map_map]
  congr 2; funext x ⟨U, V⟩
  rcases x with x | y | ⟨s, a, u, c⟩
  · rfl
  · simp only [within, dealer, via_map, public_via]
    simp only [Prog.serve, Prog.via, Crossed.judge, KeyChain.siding, Prog.map_eq, Prog.bind_assoc, Prog.bind]
  · simp only [within, dealer, Prog.serve, Crossed.judge]
    split_ifs
    iterate 2
      simp only [Prog.serve, Prog.via, KeyChain.siding, KeyChain.publicSide, Prog.pure_eq, Prog.bind, *, if_true, if_false]
      rfl
    rfl
attribute [local irreducible] Cut.opened in
omit [Fintype K₀] [Inhabited K₀] in
theorem judged_same : (Crossed.judged party (OnKem.half party G) (reading L n A)).Same (sided L n (OnKem.alone party G A)) := by
  rw [alone_eq]
  refine .trans (.of_eq ?_) ((opened_draw _ _ _ _ drawAll fun w y => Prod.fst <$>
    (kept A y).serve (within (dealer (π := J.plan) party (OnKem.half party G) w)) (fun _ => none, fun _ => none)).via _)
  rw [via_bind, via_sample]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  rw [← opened_serve, via_map, via_serve, reading, serve_map, serve_serve_pair, serve_via, Functor.map_map, Functor.map_map]
  congr 2; funext x ⟨U, V⟩
  rcases x with (z | y | y) | (y | ⟨s, a, u, c⟩) | y
  iterate 3 rfl
  · simp only [beneath, dealer, via_map, public_via]
    simp only [Prog.serve, Crossed.judge, KeyChain.siding, Prog.map_eq, Prog.bind_assoc, Prog.bind]
  · simp only [beneath, dealer, Prog.serve, Crossed.judge]
    split_ifs
    iterate 2
      simp only [Prog.serve, KeyChain.siding, KeyChain.publicSide, Prog.pure_eq, Prog.bind, *, if_true, if_false]
      rfl
    rfl
  · rfl
attribute [local irreducible] Cut.opened Env.Pr collisions coinTerms Crossed.terms Crossed.faults Crossed.judged sided reading in
theorem kem_le (hK : Keys) (hC : Crossed.Claim) (inj : Injective party) : OnKem.forgery L n party G A ≤ (Env.random Outer.dist).Pr
    (aside (fun _ => unif Broad) (Crossed.apart (sided L n (OnKem.alone party G A)))) + OnKem.keyTerms L n party G A := by
  have sum {f r c P P' k k' a b : ℝ} (h₁ : f ≤ r + c) (h₂ : r ≤ P + k + a + b) (h₃ : P = P') (h₄ : k ≤ k') : f ≤ P' + (c + a + b + k') := by
    linarith
  exact sum (owned_le hK _) (hC _ _ _ _ _ _ _ J.plan κ σ party (OnKem.half party G) J.prf J.flat (reading L n A) (.random Outer.dist) inj _)
    ((((((judged_same L n party G A).serve Crossed.marking _).map _).serve _ _).map _).pr _) (clash_le _)
end Graupel.Keygen.Links.Join
