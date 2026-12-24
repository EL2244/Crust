import Graupel.Keygen.Joins.Statement.Committees
import Graupel.Keygen.Joins.Proof.Own.Calls
import Graupel.Keygen.Links.Proof.CommitteesSeated
/-! # The system of a committee is the game with no hand-over -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Function Common Common.Channels Whole MoulinUnaided MoulinUnaided.EngineWire _root_.Graupel.Keygen.Joins
open Moulin.Engine (Crs)
open Program (rest rules)
open Links.Counts (host_base via_congr)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type} {F : After J.late.Hist α} {Q : ℕ} {L : Limits} {n : ℕ} {K₀ : Type}
  {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] {party : Fin σ.U → Fin N} {G : K₀ → Written.Input (OnKem.format J) κ → Key}
  {Φ : Rooted J.late} {β γ : Type}
theorem keying_bind (p : Named.Open (Own.Later J loads F Q) J.engine (Exchange.Ans J (κ := κ) (σ := σ)) β) (f : β → Named.Open _ _ _ γ) (u) :
    keying J loads F Q party G Φ (p >>= f) u = keying J loads F Q party G Φ p u >>= fun r => keying J loads F Q party G Φ (f r.1) r.2 := by
  simp only [keying, via_bind, serve_seq, _root_.map_bind, bind_map_left]
theorem keying_eq (p : Named.Open (Own.Later J loads F Q) J.engine (Exchange.Ans J (κ := κ) (σ := σ)) β) (u) :
    keying J loads F Q party G Φ p u = p.serve (fun y => keying J loads F Q party G Φ (call y)) u := by
  induction p using Prog.induction_do generalizing u with
  | hp a => rfl
  | hs β d f ih => exact congrArg (Prog.draw d) (funext fun b => ih b u)
  | hc x f ih => simp only [keying_bind, serve_seq, serve_call, ih]
theorem answer_pub (x z s) : (committee (κ := κ) J loads F Q L n party G Φ).answer x (.inl (.inl (.base (.inl (.pub z))))) s =
    .ask z fun r => .ret (some r, s) := by
  show _ <$> keying J loads F Q party G Φ (_ <$> Named.host J.wider (rules T N C R n) L (x.at _) (Own.Later J loads F Q)
    (.inl (.inl (.base (.inl (.pub z))))) s.1.1) s.2 = _
  rw [host_base, if_pos (by rfl)]; rfl
attribute [local irreducible] constants Own.host Program.Fixed.start drawAll each matrix
theorem derived_keying (p : Named.Open (Own.Later J loads F Q) J.engine (Exchange.Ans J (κ := κ) (σ := σ)) Prop) :
    derived Φ (Crossed.real party (OnKem.half party G) J.prf J.flat (p.via Own.outward)) = sample drawAll >>= fun w => (fun r => r.1 ∧ ¬ r.2.1.2) <$>
      keying J loads F Q party G Φ p ((fun _ => none, False), w, fun _ => none, fun _ => none) := by
  simp only [derived, rooted, aside, Crossed.real, Crossed.gated, keying, via_bind, via_sample, serve_seq, serve_sample, bind_map_left,
    _root_.map_bind, via_map, serve_map, Functor.map_map]
  refine bind_congr fun w => congrArg (fun p => _ <$> Prog.serve _ (Prog.serve _ p _) _) (via_congr (fun y => ?_) (via_congr (fun y => ?_)
    (congrArg (Prog.serve _ · _) (via_congr (fun y => ?_) rfl))))
  · rcases y with y | _ | _ | _ | _ <;> rfl
  · rcases y with (_ | _ | _ | _) | ⟨⟨_, _⟩, _, _, _⟩ <;> rfl
  · rcases y with (_ | _ | _) | _ | _ <;> rfl
/-- The calls of an adversary against the system, as moves. -/
def asMove : (y : Public ⊕ (committee (κ := κ) J loads F Q L n party G Φ).Q) → Prog (committee J loads F Q L n party G Φ).Q
    (committee J loads F Q L n party G Φ).R (Two Public.Ans (committee J loads F Q L n party G Φ).R y)
  | .inl z => .ask (.inl (.inl (.base (.inl (.pub z))))) fun r => .ret (r.getD z.dist.support_nonempty.some)
  | .inr y => .ask y .ret
theorem seated_apply (A : (committee (κ := κ) J loads F Q L n party G Φ).Adversary) (s) :
    seated A ((), s) = sample (each 128 fun _ => matrix) >>= fun c => (A (filled s c)).via asMove :=
  bind_congr fun _ => via_congr (fun y => by cases y <;> rfl) (congrArg (fun W => A (⟨_, _, _, _, _, _, W⟩, _)) (funext fun j => j.elim0))
theorem keying_seated (l : N ≤ 128) (A : (committee (κ := κ) J loads F Q L n party G Φ).Adversary) (w) :
    (fun r => r.1 ∧ ¬ r.2.1.2) <$> keying J loads F Q party G Φ (Own.opened L n (seated A)) ((fun _ => none, False), w, fun _ => none, fun _ => none) =
      constants >>= fun s : Crs (Program.setup T N C R) => sample (each 128 fun _ => matrix) >>= fun c => (A (filled s c)).serve
        ((committee J loads F Q L n party G Φ).host (filled s c)) (((Program.Fixed.start L ((filled s c).at _), ((J.late.neN.default, none, F.init), []), []),
          fun _ => none), (fun _ => none, False), w, fun _ => none, fun _ => none) >>= fun r => (committee J loads F Q L n party G Φ).last r.1 r.2 := by
  rw [keying_eq, Own.opened, serve_seq, constants_serve, bind_map_left, _root_.map_bind]
  refine bind_congr fun s => ?_
  rw [seated_apply]
  simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, _root_.map_bind]
  refine bind_congr fun c => ?_
  have e := serve_twice (fun a b => (a, b)) (g := Own.host J loads F Q L n s) (h := fun y => keying J loads F Q party G Φ (call y))
    (k := (committee J loads F Q L n party G Φ).answer (filled s c)) (fun x a b => by rw [← keying_eq]; dsimp only; rw [filled_at l])
    ((A (filled s c)).via asMove)
  have host : (committee J loads F Q L n party G Φ).host (filled s c) =
      fun y u => (asMove y).serve ((committee J loads F Q L n party G Φ).answer (filled s c)) u := funext₂ fun y u => by
    cases y
    · rw [asMove, Prog.serve, answer_pub]; rfl
    · exact (serve_call ..).symm
  rw [filled_at l, host, ← serve_via, ← e, bind_map_left]
  refine bind_congr fun r => ?_
  rw [serve_map, Functor.map_map, ← keying_eq]
theorem chance_committee (l : N ≤ 128) (A : (committee (κ := κ) J loads F Q L n party G Φ).Adversary) :
    (committee J loads F Q L n party G Φ).chance A = Own.forgery L n party G (seated A) Φ := by
  rw [System.chance_eq, Own.forgery, Own.real, Own.reading_own, derived_keying]
  simp only [keying_seated l, System.run, LawfulMonad.bind_assoc, bind_map_left]
  exact (((draw_same _).symm.trans (Prog.Same.right _ fun s => Prog.Same.sample_comm _ _ _)).trans (Prog.Same.sample_comm _ _ _).symm).pr _
end Graupel.Keygen.Links.Joins
