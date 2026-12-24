import Graupel.Keygen.Quantum.Proof.Claim.Coins
import Graupel.Keygen.Links.Proof.Own.All
import Graupel.Keygen.Links.Proof.Both
/-! # The steps on keys and on the last echo, with counts on the paths that can occur -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Claim
open Classical Function Common Common.Threshold Common.Channels Whole Links MoulinUnaided
open MoulinUnaided.EngineWire (Limits Small Asking Move)
open Program (rules Sized)
open Links.Own (Later apartChance passed Cuts)
open Links.Join (dealer)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) (n : ℕ) {X υ : Type} {RX : X → Type}

/-- The messages to honest parties in rounds 0 to 22. -/
abbrev told : (Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ X → Bool := onBelow Early.messages
theorem told_kept {A : Player J loads F Q RX} {m} (b : ∀ y, (A y).Calls told m) (y) : (kept (passed A) y).Calls told m :=
  (Join.fewer_kept (o := Early.messages) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ => id) (fun _ _ => id) _ y m).1
    ((Own.fewer_passed (o := Early.messages) (fun _ _ _ _ _ => id) A y m).1 (b y))
attribute [local irreducible] apartChance Own.opened Own.ownOpened EngineWire.Probed.openedP Cut.opened Own.stored kept passed Prog.Calls in
theorem passes_all (H : Cuts J RX υ) (U) {A : Player J loads F Q RX} {m} (s : Sized T N C) (b : ∀ y, (A y).Calls told m) :
    apartChance H U (Own.opened L n A) ≤
      apartChance H U (Cut.opened J.wider (rules T N C R n) L (Later J loads F Q) (kept (passed A))) + 512 * m / 2 ^ 256 := by
  obtain ⟨e, -, c⟩ := Own.opens T N C R J loads E F Q L n X υ RX H A
  obtain ⟨-, e', c'⟩ := Own.opens T N C R J loads E F Q L n X υ RX H (kept (passed A))
  have sum {x x' p p' y : ℝ} (h₁ : |x - p| ≤ (256 * m : ℕ) / y) (h₂ : |x' - p'| ≤ (256 * m : ℕ) / y) (h₃ : p ≤ p') : x ≤ x' + 512 * m / y := by
    have a := (abs_le.1 h₁).2; have b := (abs_le.1 h₂).1
    rw [show (512 * m / y : ℝ) = (256 * m : ℕ) / y + (256 * m : ℕ) / y by push_cast; ring]; linarith
  have mark {A : Player J loads F Q RX} (b : ∀ y, (A y).Calls told m) (y) :
      (A y).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) m :=
    (b y).of_le (by rintro (((_ | _ | _ | _ | _ | _ | _) | _) | _) <;> exact id)
  rw [e, e']
  exact sum (Own.stores T N C R J loads E F Q L n X υ RX H U _ _ (c m s.2.2.1 (mark b)).1)
    (Own.stores T N C R J loads E F Q L n X υ RX H U _ _ (c' m s.2.2.1 (mark (told_kept b))).2)
    ((Own.follows EngineWire.Probed.sounding Own.quiets Own.laters T N C R J loads E F Q L n X υ RX H U A s).pr _)
attribute [local irreducible] Prog.Same in
theorem apart_same (H : Cuts J RX υ) (U) {p p' : EngineWire.Named.Open (Later J loads F Q) J.engine RX Prop} (e : p.Same p') :
    apartChance H U p = apartChance H U p' :=
  ((((((((e.serve _ U).map _).via _).serve Crossed.marking _).map _).serve _ _).map _).pr _)
attribute [local irreducible] Prog.Same EngineWire.constants Own.host EngineWire.Named.host in
theorem passes (H : Cuts J RX υ) (U) {A : Player J loads F Q RX} {m} (s : Sized T N C) (b : ∀ y, Law.Calls told (A y) m) :
    apartChance H U (Own.opened L n A) ≤
      apartChance H U (Cut.opened J.wider (rules T N C R n) L (Later J loads F Q) (kept (passed A))) + 512 * m / 2 ^ 256 := by
  choose A' few same using fun y => prune (b y)
  have a : (Own.opened L n A).Same (Own.opened L n A') := .right _ fun s => ((same _).serve _ _).left _
  have c : (Cut.opened J.wider (rules T N C R n) L (Later J loads F Q) (kept (passed A))).Same
      (Cut.opened J.wider (rules T N C R n) L (Later J loads F Q) (kept (passed A'))) :=
    .right _ fun s => .right _ fun y => ((((((same _).serve _ _).map _).serve _ _).map _).serve _ _).left _
  rw [apart_same H U a, apart_same H U c]
  exact passes_all L n H U s few

variable {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) {A : Game.Adversary J loads F Q κ σ}
attribute [local irreducible] Own.opened Cut.opened Env.Pr apartChance sided OnKem.alone in
omit [Fintype K₀] [Inhabited K₀] in
theorem judged_le {m} (s : Sized T N C) (b : ∀ y, Law.Calls told (A y) m) : (Env.random Outer.dist).Pr (aside (fun _ => unif Broad)
    (Crossed.apart (Crossed.judged party (OnKem.half party G) (Own.reading L n A)))) ≤ (Env.random Outer.dist).Pr
      (aside (fun _ => unif Broad) (Crossed.apart (sided L n (OnKem.alone party G (passed A))))) + 512 * m / 2 ^ 256 := by
  have e : (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (Crossed.judged party (OnKem.half party G)
      (Links.reading L n (passed A))))) = (Env.random Outer.dist).Pr
      (aside (fun _ => unif Broad) (Crossed.apart (sided L n (OnKem.alone party G (passed A))))) :=
    (((((Join.judged_same L n party G (passed A)).serve Crossed.marking _).map _).serve _ _).map _).pr _
  rw [← e, Own.reading_own, Own.reading_joined, Own.judged_eq, Own.judged_eq]
  refine Own.pr_draw_under _ drawAll (fun p => aside _ (Crossed.apart p)) (fun _ => rfl) (by positivity) fun w => ?_
  have := passes L n (dealer (π := J.plan) party (OnKem.half party G) w) (fun _ => none, fun _ => none) s b
  rwa [Own.apartChance_eq, Own.apartChance_eq] at this
attribute [local irreducible] Crossed.toClash Crossed.apart in
omit [Fintype K₀] [Inhabited K₀] in
theorem clash_le : Common.collision (.random (Game.Outer.law J)) (fun x => pure (J.flat x)) (Crossed.toClash (π := J.plan) J.flat
    (Crossed.apart (Crossed.judged party (OnKem.half party G) (Game.reading L n A))) (.inr (0, 0, .stored J.late.neN.default))) ≤
    Common.collision (.random (Game.Outer.law J)) (fun y => pure (J.hash y)) (Game.finder L n party G A) := by
  rw [Game.finder, Join.collision_eq, Join.collision_eq, Functor.map_map]
  refine Env.pr_mono_map _ _ fun x _ h => ?_
  have ex := Join.clash h.1 h.2
  rw [dif_pos ex]
  exact ex.choose_spec.2.2
/-- The game on a random function of side and input has one chance, whether G is an oracle or a table of the state. -/
def ApartEq : Prop := Always fun _ _ _ _ J loads _ F Q L n _ κ σ _ _ _ party G _ => ∀ A : Game.Adversary J loads F Q κ σ,
  (Env.random (Game.Outer.law J)).Pr (aside (fun _ => unif Broad)
    (Crossed.apart (Crossed.judged party (OnKem.half party G) (Game.reading L n A)))) =
  (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (Crossed.judged party (OnKem.half party G) (Own.reading L n A))))
attribute [local irreducible] Env.Pr Common.collision rootTerms Crossed.terms Crossed.faults Crossed.judged sided Game.reading OnKem.alone
  Law.Calls aside derived in
theorem keys_le (hA : ApartEq) (Φ : Rooted J.late) {M} (s : Sized T N C) (inj : Injective party) (b : ∀ y, Law.Calls told (A y) M)
    (b' : ∀ y, Law.Calls (Join.wide Own.moveMark) (A y) M) : Game.forgery L n party G Φ A ≤ Game.keyTerms L n party G Φ A M + 512 * M / 2 ^ 256 +
      (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (sided L n (left party G A)))) := by
  have sum {f r r' c P P₀ P' k k' a b e : ℝ} (h₁ : f ≤ r + c) (h : r = r') (h₂ : r' ≤ P + k + a + b) (h₀ : P = P₀) (h₃ : P₀ ≤ P' + e)
    (h₄ : k ≤ k') : f ≤ c + a + b + k' + e + P' := by linarith
  exact sum (Main.derives _ _ _ Φ (Game.real L n party G A) (.random (Game.Oracles.law J)) M (coins_real L n party G b')).1
    (Join.random_aside (Game.Oracles.law J) (fun _ => unif Coins) (Game.Outer.law J) (fun _ => rfl) (fun _ => rfl) _)
    (crossed_keys _ _ _ _ _ _ _ J.plan κ σ party (OnKem.half party G) J.prf J.flat (Game.reading L n A) (.random (Game.Outer.law J)) inj _)
    (hA T N C R J loads E F Q L n K₀ κ σ party G Φ A) (judged_le L n party G s b) (clash_le L n party G)
end Graupel.Keygen.Quantum.Claim
