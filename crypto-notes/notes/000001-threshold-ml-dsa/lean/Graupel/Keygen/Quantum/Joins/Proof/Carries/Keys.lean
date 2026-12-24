import Graupel.Keygen.Quantum.Joins.Proof.Carries.Coins
import Graupel.Keygen.Quantum.Joins.Proof.Plan
import Graupel.Keygen.Joins.Proof.Own.Top
import Graupel.Keygen.Links.Proof.Both
/-! # The steps on keys and on the last echo, with counts on the paths that can occur -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Function Common Common.Channels Whole Links MoulinUnaided _root_.Graupel.Keygen.Joins
open MoulinUnaided.EngineWire (Limits Small Asking Move)
open Program (rules Sized)
open Links.Own (Cuts)
open Links.Join (dealer)
open Links.Joins.Own (apartChance passed)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {O α : Type} {RO : O → Type}
  {Q : ℕ} (L : Limits) (n : ℕ) {X υ : Type} {RX : X → Type}

section
variable {F : After J.late.Hist α}
/-- The messages to honest parties in rounds 0 to 22. -/
abbrev told : (Move (Links.Joins.face J loads F Q) J.engine ⊕ Small J.engine) ⊕ X → Bool := onBelow Early.messages
theorem told_kept {A : Links.Joins.Player J loads F Q RX} {m} (b : ∀ y, (A y).Calls told m) (y) : (Links.Joins.kept (passed A) y).Calls told m :=
  (Links.Joins.Join.fewer_kept (o := Early.messages) (o' := Early.messages) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ => id) (fun _ _ => id) _ y m).1
    ((Links.Joins.Own.fewer_passed (o := Early.messages) (fun _ _ _ _ _ => id) A y m).1 (b y))
attribute [local irreducible] apartChance Links.Joins.Own.opened Links.Joins.Own.ownOpened EngineWire.Probed.openedP Cut.opened Links.Joins.Own.stored Links.Joins.kept passed Prog.Calls in
theorem passes_all (H : Cuts J RX υ) (U) {A : Links.Joins.Player J loads F Q RX} {m} (s : Sized T N C) (b : ∀ y, (A y).Calls told m) :
    apartChance H U (Links.Joins.Own.opened L n A) ≤
      apartChance H U (Cut.opened J.wider (rules T N C R n) L (Links.Joins.Own.Later J loads F Q) (Links.Joins.kept (passed A))) + 512 * m / 2 ^ 256 := by
  obtain ⟨e, -, c⟩ := Links.Joins.Own.opens T N C R J loads α F Q L n X υ RX H A
  obtain ⟨-, e', c'⟩ := Links.Joins.Own.opens T N C R J loads α F Q L n X υ RX H (Links.Joins.kept (passed A))
  have sum {x x' p p' y : ℝ} (h₁ : |x - p| ≤ (256 * m : ℕ) / y) (h₂ : |x' - p'| ≤ (256 * m : ℕ) / y) (h₃ : p ≤ p') : x ≤ x' + 512 * m / y := by
    have a := (abs_le.1 h₁).2; have b := (abs_le.1 h₂).1
    rw [show (512 * m / y : ℝ) = (256 * m : ℕ) / y + (256 * m : ℕ) / y by push_cast; ring]; linarith
  rw [e, e']
  exact sum (Links.Joins.Own.stores T N C R J loads α F Q L n X υ RX H U _ _ (c m s.2.2.1 fun y => (b y).of_le
      (by rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id)).1)
    (Links.Joins.Own.stores T N C R J loads α F Q L n X υ RX H U _ _ (c' m s.2.2.1 fun y => (told_kept b y).of_le
      (by rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id)).2)
    ((Links.Joins.Own.follows EngineWire.Probed.sounding Links.Joins.Own.quiets Links.Joins.Own.laters
      T N C R J loads α F Q L n X υ RX H U A s).pr _)
attribute [local irreducible] Prog.Same in
theorem apart_same (H : Cuts J RX υ) (U) {p p' : EngineWire.Named.Open (Links.Joins.Own.Later J loads F Q) J.engine RX Prop} (e : p.Same p') :
    apartChance H U p = apartChance H U p' :=
  ((((((((e.serve _ U).map _).via _).serve Crossed.marking _).map _).serve _ _).map _).pr _)
attribute [local irreducible] Prog.Same EngineWire.constants Links.Joins.Own.host EngineWire.Named.host in
theorem passes (H : Cuts J RX υ) (U) {A : Links.Joins.Player J loads F Q RX} {m} (s : Sized T N C) (b : ∀ y, Law.Calls told (A y) m) :
    apartChance H U (Links.Joins.Own.opened L n A) ≤
      apartChance H U (Cut.opened J.wider (rules T N C R n) L (Links.Joins.Own.Later J loads F Q) (Links.Joins.kept (passed A))) + 512 * m / 2 ^ 256 := by
  choose A' few same using fun y => prune (b y)
  have a : (Links.Joins.Own.opened L n A).Same (Links.Joins.Own.opened L n A') := .right _ fun s => ((same _).serve _ _).left _
  have c : (Cut.opened J.wider (rules T N C R n) L (Links.Joins.Own.Later J loads F Q) (Links.Joins.kept (passed A))).Same
      (Cut.opened J.wider (rules T N C R n) L (Links.Joins.Own.Later J loads F Q) (Links.Joins.kept (passed A'))) :=
    .right _ fun s => .right _ fun y => ((((((same _).serve _ _).map _).serve _ _).map _).serve _ _).left _
  rw [apart_same H U a, apart_same H U c]
  exact passes_all L n H U s few

variable {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) 
  {A : Links.Joins.Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key)}
attribute [local irreducible] Links.Joins.Own.opened Cut.opened Env.Pr apartChance Links.Joins.sided Links.Joins.alone in
omit [Fintype K₀] [Inhabited K₀] in
theorem judged_le {m} (s : Sized T N C) (b : ∀ y, Law.Calls told (A y) m) : (Env.random Links.Outer.dist).Pr (aside (fun _ => unif Broad)
    (Crossed.apart (Crossed.judged party (OnKem.half party G) (Links.Joins.Own.reading L n A)))) ≤ (Env.random Links.Outer.dist).Pr
      (aside (fun _ => unif Broad) (Crossed.apart (Links.Joins.sided L n (Links.Joins.alone party G (passed A))))) + 512 * m / 2 ^ 256 := by
  have e : (Env.random Links.Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (Crossed.judged party (OnKem.half party G)
      (Links.Joins.reading L n (passed A))))) = (Env.random Links.Outer.dist).Pr
      (aside (fun _ => unif Broad) (Crossed.apart (Links.Joins.sided L n (Links.Joins.alone party G (passed A))))) :=
    (((((Links.Joins.Join.judged_same L n party G (passed A)).serve Crossed.marking _).map _).serve _ _).map _).pr _
  rw [← e, Links.Joins.Own.reading_own, Links.Joins.Own.reading_joined, Links.Joins.Own.judged_eq, Links.Joins.Own.judged_eq]
  refine Links.Own.pr_draw_under _ drawAll (fun p => aside _ (Crossed.apart p)) (fun _ => rfl) (by positivity) fun w => ?_
  have := passes L n (dealer (π := J.plan) party (OnKem.half party G) w) (fun _ => none, fun _ => none) s b
  rwa [Links.Joins.Own.apartChance_eq, Links.Joins.Own.apartChance_eq] at this
end

variable {F : Later O RO J.late.Hist α} {ρ : Routing O RO} {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) {A : Adversary J loads F ρ Q κ σ}
attribute [local irreducible] Crossed.toClash Crossed.apart Crossed.judged reading in
omit [Fintype K₀] [Inhabited K₀] in
theorem clash_le : Common.collision (.random (Outer.law J ρ)) (fun x => pure (J.flat x)) (Crossed.toClash (π := J.plan) J.flat
    (Crossed.apart (Crossed.judged party (OnKem.half party G) (reading L n A))) (.inr (0, 0, .stored J.late.neN.default))) ≤
    Common.collision (.random (Outer.law J ρ)) (fun y => pure (J.hash y)) (finder L n party G A) := by
  rw [finder, Links.Join.collision_eq, Links.Join.collision_eq, Functor.map_map]
  refine Env.pr_mono_map _ _ fun x _ h => ?_
  have ex := Links.Join.clash h.1 h.2
  rw [dif_pos ex]
  exact ex.choose_spec.2.2
attribute [local irreducible] Env.Pr Common.collision rootTerms Crossed.terms Crossed.faults Crossed.judged Links.Joins.sided reading Links.Joins.alone
  Law.Calls aside derived in
theorem keys_le (hA : ApartEq) (Φ : Rooted J.late) {M} (s : Sized T N C) (inj : Injective party) (b : ∀ y, Law.Calls told (A y) M)
    (b' : ∀ y, Law.Calls (Links.Joins.Join.wide Links.Joins.Own.moveMark) (A y) M) : forgery L n party G Φ A ≤ keyTerms L n party G Φ A M + 512 * M / 2 ^ 256 +
      (Env.random Links.Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (Links.Joins.sided L n (left party G A)))) := by
  have sum {f r r' c P P₀ P' k k' a b e : ℝ} (h₁ : f ≤ r + c) (h : r = r') (h₂ : r' ≤ P + k + a + b) (h₀ : P = P₀) (h₃ : P₀ ≤ P' + e)
    (h₄ : k ≤ k') : f ≤ c + a + b + k' + e + P' := by linarith
  exact sum (Links.Main.derives _ _ _ Φ (real L n party G A) (.random (Oracles.law J ρ)) M (coins_real L n party G b')).1
    (Links.Join.random_aside (Oracles.law J ρ) (fun _ => unif Coins) (Outer.law J ρ) (fun _ => rfl) (fun _ => rfl) _)
    (crossed_keys _ _ _ _ _ _ _ J.plan κ σ party (OnKem.half party G) J.prf J.flat (reading L n A) (.random (Outer.law J ρ)) inj _)
    (hA T N C R J loads O α RO F ρ Q L n K₀ κ σ party G Φ A) (judged_le L n party G s b) (clash_le L n party G)
end Graupel.Keygen.Quantum.Joins
