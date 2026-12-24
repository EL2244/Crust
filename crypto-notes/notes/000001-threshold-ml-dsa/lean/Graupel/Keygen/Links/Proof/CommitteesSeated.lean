import Graupel.Keygen.Links.Proof.CommitteesAll
import Graupel.Keygen.Links.Proof.CommitteesOwn
import MoulinUnaided.Proof.EngineWire.Ideal
/-! # The system of a committee is the game with keys from the KEM -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links
open Classical Function Common Common.Threshold Common.Channels Common.Subgaussian Whole MoulinUnaided MoulinUnaided.EngineWire
open Moulin.Engine (Setup Crs nth crs distM family elt)
open Program (rest rules)
open Counts

section
variable {Q Q₁ α σ : Type} {R : Q → Type} {R₁ : Q₁ → Type}
theorem constants_serve {G : Setup} (h : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)) (s) :
    (constants (G := G)).serve h s = (·, s) <$> constants := by
  rw [← Active.constants_via (Q := Empty) (R := Empty.elim) (fun e => e.elim), serve_via,
    ← Active.constants_via (Q := Empty) (R := Empty.elim) (Q' := Q₁) (fun e => e.elim), ← serve_still]
  exact congrArg (Prog.serve · _ _) (funext fun e => e.elim)
theorem each_mix {n} (μ : PMF α) (c : Fin n → Prop) [DecidablePred c] :
    ((each n fun _ => μ).bind fun a => (each n fun _ => μ).map fun b k => if c k then a k else b k) = each n fun _ => μ := by
  rw [← pi_eq_each]
  have e := pi_bind (fun _ : Fin n => μ) fun k a => μ.map fun b => if c k then a else b
  simp only [pi_map (fun _ : Fin n => μ)] at e
  refine e.symm.trans (congrArg pi (funext fun k => ?_))
  split_ifs
  exacts [(congrArg μ.bind (funext fun a => PMF.map_const μ a)).trans μ.bind_pure, (PMF.bind_const ..).trans μ.map_id]
end

/-! ## The fixed strings -/
def plainOf {G : Setup} (s : Crs G) : Crs (Program.setup 0 0 ∅ 0) := ⟨s.a, s.ka, s.ca, s.cb, s.cm, s.Ae, nofun⟩
attribute [local irreducible] family elt Moulin.Engine.below in
theorem crs_plain (G G' : Setup) : (distM 0 (crs (G := G))).map plainOf = (distM 0 (crs (G := G'))).map plainOf := by
  have e {G : Setup} (s : Crs G) : (distM 0 (pure s)).map plainOf = PMF.pure (plainOf s) := PMF.pure_map ..
  simp only [crs, distM_seq, PMF.map_bind, e, plainOf, PMF.bind_const]
variable {T N : ℕ} {C : Finset Party} {R : ℕ}
def filled (s : Crs (Program.setup T N C R)) (c : Matrices) : Strings := (plainOf s, fun k => if h : k.val < N then s.W ⟨k, h⟩ else c k)
theorem filled_at (l : N ≤ 128) (s : Crs (Program.setup T N C R)) (c) : (filled s c).at _ = s := by
  refine congrArg (Crs.mk s.a s.ka s.ca s.cb s.cm s.Ae) (funext fun j => ?_)
  have : j.val < 128 := j.2.trans_le l
  simp [nth, filled, this]
attribute [local irreducible] crs matrix each in
theorem draw_same {Q β : Type} {R' : Q → Type} (f : Strings → Prog Q R' β) :
    (constants >>= fun s : Crs (Program.setup T N C R) => sample (each 128 fun _ => matrix) >>= fun c => f (filled s c)).Same (Strings.draw >>= f) := by
  let μ : PMF Matrices := each 128 fun _ => matrix
  calc _ = Moulin.Engine.draws crs >>= fun s : Crs (Program.setup T N C R) => sample μ >>= fun a => sample μ >>= fun b =>
        f (plainOf s, fun k => if k.val < N then a k else b k) := by
        simp only [constants, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
        refine bind_congr fun s => bind_congr fun a => bind_congr fun b => congrArg f (Prod.ext rfl (funext fun k => ?_))
        simp [filled, nth]
    Prog.Same _ (sample ((distM 0 (crs (G := Program.setup T N C R))).map plainOf) >>= fun s => sample μ >>= fun c => f (s, c)) :=
      ((draws_same _).bind fun s => ((Prog.Same.right _ fun a => (Prog.Same.sample_map μ _ fun c => f (plainOf s, c)).symm).trans
        (Prog.Same.sample_bind _ _ _).symm).trans (.of_eq (congrArg (sample · >>= _) (each_mix matrix (·.val < N))))).trans
        (Prog.Same.sample_map _ plainOf fun s => sample μ >>= fun c => f (s, c)).symm
    Prog.Same _ (Moulin.Engine.draws crs >>= fun s : Crs (Program.setup 0 0 ∅ 0) => sample μ >>= fun _ => sample μ >>= fun c => f (plainOf s, c)) :=
      crs_plain _ _ ▸ (Prog.Same.sample_map _ _ _).trans ((draws_same _).bind fun _ => Prog.Same.sample_const _ _).symm
    _ = _ := by
      simp only [Strings.draw, constants, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
      refine bind_congr fun s => bind_congr fun a => bind_congr fun b => congrArg (fun w => f (w, b)) ?_
      exact congrArg (Crs.mk s.a s.ka s.ca s.cb s.cm s.Ae) (funext fun j => j.elim0)

/-! ## The keys -/
variable {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {Q : ℕ} {L : Limits} {n : ℕ} {K₀ : Type}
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
    derived Φ (Crossed.real party (OnKem.half party G) J.prf J.flat (p.via bySide)) = sample drawAll >>= fun w => (fun r => r.1 ∧ ¬ r.2.1.2) <$>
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
    (fun r => r.1 ∧ ¬ r.2.1.2) <$> keying J loads F Q party G Φ (ownGame L n (seated A)) ((fun _ => none, False), w, fun _ => none, fun _ => none) =
      constants >>= fun s : Crs (Program.setup T N C R) => sample (each 128 fun _ => matrix) >>= fun c => (A (filled s c)).serve
        ((committee J loads F Q L n party G Φ).host (filled s c)) (((Program.Fixed.start L ((filled s c).at _), (J.late.neN.default, []), []),
          fun _ => none), (fun _ => none, False), w, fun _ => none, fun _ => none) >>= fun r => (committee J loads F Q L n party G Φ).last r.1 r.2 := by
  rw [keying_eq, ownGame, serve_seq, constants_serve, bind_map_left, _root_.map_bind]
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
  rw [System.chance_eq, Own.forgery, Own.real, (reading_eq _).2, derived_keying]
  simp only [keying_seated l, System.run, LawfulMonad.bind_assoc, bind_map_left]
  exact (((draw_same _).symm.trans (Prog.Same.right _ fun s => Prog.Same.sample_comm _ _ _)).trans (Prog.Same.sample_comm _ _ _).symm).pr _
end Graupel.Keygen.Links
