import AdaptiveBinary.GuessRed
import AdaptiveBinary.WrapLe
import Adaptive.GuessTop
/-! The four theorems on machine code, from those on the program. -/
namespace Threshold.Moulin.Guess
open Skel hiding upd
open Skel.Dist Skel.Q Classical Lang Orc Processor On
open E2E (Y)

section
variable {C X τ : Type} {an : C × X → Ans → Option Ans} {bad : C × X → Nat} {st : St XQ Store (C × X) τ} {st' : St XQ Store C τ}
theorem steps_vouch {O : Oracle} (h : Steps O bad an st st') (cmd : C → Option (Cmd XQ)) :
    Steps O bad an (vouch (fun c => cmd c.1) st) (vouch cmd st') where
  nil := h.nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    simp only [vouch]
    split
    · exact h.le W s c _ _ hW hc hw h1 h2 h3
    · rw [under_ret, under_ret]; exact h2 _ _ _ _ hw (h.nil c)
theorem play_le (h : ∀ O, Steps O bad an st st') (cmd : C → Option (Cmd XQ)) (t : τ) (fin) {W : Num → Com} (hW : ∀ d, (W d).Fit) (P)
    {A : Adv (C × X)} (hA : A.Budget (·.cost bad 0) 0) : play (fun c => cmd c.1) st t fin W P A ≤ play cmd st' t fin W P (wrapL an A) := by
  unfold play
  letI : DecidableEq XQ := fun a b => propDecidable (a = b)
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ =>
    late_le (steps_vouch (h O) cmd) cmd (ends fin P) (fun s f => by rw [ends, if_pos f]) A _ hA hW short_start
variable {G : Reg XQ Y} {cmd : C → Option (Cmd XQ)} {W L γ q n k r g}
theorem out_bare (D) (c : Adaptive (C × X)) : outside D (bare c) = outside D c := by cases c <;> rfl
theorem out_wrap {D} {A : Adv (C × X)} (h : A.Budget (outside D) n) : (wrapL an A).Budget (outside D) n := by
  induction A generalizing n with
  | ret o => trivial
  | ask q k ih =>
    rw [wrapL]
    refine ⟨out_bare D q ▸ h.1, fun b => ?_⟩
    beta_goal
    cases answerL an q b with
    | none => trivial
    | some b => exact out_bare D q ▸ ih b (h.2 b)
  | coin d k ih => rw [wrapL]; exact fun b hb => ih b (h b hb)
theorem out_wrapQ {D} {A : QAdv G (C × X)} (h : A.Budget (outside D) 0 n) : (wrapLQ an A).Budget (outside D) 0 n := by
  induction A generalizing n with
  | ret o => trivial
  | ask q k ih =>
    rw [wrapLQ]
    refine ⟨out_bare D q ▸ h.1, fun b => ?_⟩
    beta_goal
    cases answerL an q b with
    | none => trivial
    | some b => exact out_bare D q ▸ ih b (h.2 b)
  | coin d k ih => rw [wrapLQ]; exact fun b hb => ih b (h b hb)
  | meas I k ih => rw [wrapLQ]; exact fun o => ih o (h o)
  | qry u k ih => rw [wrapLQ]; exact ⟨h.1, ih h.2⟩
theorem given_wrap {A : Adv (C × X)} (h : Given (fun c => cmd c.1) (fun f _ => A.Budget f) W L γ q n k r g) :
    Given cmd (fun f _ => (wrapL an A).Budget f) W L γ q n k r g :=
  let ⟨a, b, c, d, e, h0, h1, h2, h3, h4, h5⟩ := h
  ⟨a, b, c, d, e, out_wrap h0, budget_wrapL h1, budget_wrapL h2, budget_wrapL h3, budget_wrapL h4, budget_wrapL h5⟩
theorem given_wrapQ {A : QAdv G (C × X)} (h : Given (fun c => cmd c.1) (A.Budget · · ·) W L γ q n k r g) :
    Given cmd ((wrapLQ an A).Budget · · ·) W L γ q n k r g :=
  let ⟨a, b, c, d, e, h0, h1, h2, h3, h4, h5⟩ := h
  ⟨a, b, c, d, e, out_wrapQ h0, budget_wrapLQ h1, budget_wrapLQ h2, budget_wrapLQ h3, budget_wrapLQ h4, budget_wrapLQ h5⟩
theorem Summed.below {x y : Rat} {L P} (h : Summed y L P) (e : x ≤ y) : Summed x L P := let ⟨z, a, b⟩ := h; ⟨z, Rat.le_trans e a, b⟩
theorem born_zero {D A : Type} {c : D → Nat} {T : QP G D A Forgery} (t : XQ → Y) (h : T.Budget c 0 0) : ∀ v, (T.born t v).Budget c 0 := by
  induction T with
  | ret o => exact fun _ => trivial
  | ask q k ih => exact fun v => ⟨h.1, fun a => by have := h.2 a; rw [Nat.zero_sub] at this ⊢; exact ih a this v⟩
  | coin d k ih => exact fun v b hb => ih b (h b hb) v
  | meas I k ih => exact fun v o _ => ih o (h o) _
  | qry u k ih => exact fun v => ih h.2 _
variable (up : Cmd XQ → C) (x : X)
theorem lift_zero (hb : ∀ p, bad (up (.xof p), x) = 0) {α : Type} (U : Orc α) :
    (asLate (σ := Store) (up ·, x) U).Budget (·.cost bad 0) 0 := by
  induction U with
  | ret a => trivial
  | ask p k ih =>
    rw [asLate]
    refine ⟨Nat.le_of_eq (hb p), fun a => ?_⟩
    rw [Nat.zero_sub]
    rcases a with (y | l) | z
    · exact ih y
    · exact fun b _ => b.elim
    · exact fun b _ => b.elim
  | coin d k ih => exact fun b _ => ih b
theorem wrap_late (ha : ∀ p a, an (up (.xof p), x) a = some a) {α : Type} (U : Orc α) (f : α → Adv (C × X)) :
    wrapL an ((asLate (up ·, x) U).bind f) = (asLate up U).bind fun u => wrapL an (f u) := by
  induction U with
  | ret a => rfl
  | ask p k ih =>
    simp only [asLate, Prog.bind, wrapL, bare]
    congr 1; funext a
    rcases a with (y | l) | z <;> simp only [answerL, ha, Option.map_some, Option.elim]
    · exact ih y
    · exact congrArg (Prog.coin (Dist.zero : Dist Empty)) (funext fun b => b.elim)
    · exact congrArg (Prog.coin (Dist.zero : Dist Empty)) (funext fun b => b.elim)
  | coin d k ih => simp only [asLate, Prog.bind, wrapL, ih]
theorem play_leQ (h : ∀ O, Steps O bad an st st') (hb : ∀ p, bad (up (.xof p), x) = 0) (ha : ∀ p a, an (up (.xof p), x) a = some a)
    (cmd : C → Option (Cmd XQ)) (t : τ) (fin) {W : Num → Com} (hW : ∀ d, (W d).Fit) (P) {A : QAdv G (C × X)} (hA : A.Budget (·.cost bad 0) 0 0) :
    play (fun c => cmd c.1) st t fin W P (A.den (asLate (up ·, x))) ≤ play cmd st' t fin W P ((wrapLQ an A).den (asLate up)) := by
  have e : wrapL an (A.den (asLate (up ·, x))) = (wrapLQ an A).den (asLate up) := by
    unfold QP.den
    rw [wrap_late up x ha]
    simp only [wrapL_born]
  exact e ▸ play_le h cmd t fin hW P ((budget_bind (lift_zero up x hb _) fun t => born_zero t hA _).mono (Nat.le_refl _))
end

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {room : E2E.Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Store → Prop}
  (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hR : Refines code room Rep) (hT : Tidy code)
theorem on_eq : playOn B code = play (fun c : CmdOn ι => some c.1) (fun W s c => step0 (machine B code c.2) W s c.1) ()
    (won0 fun e => opened (code e)) := rfl
theorem onT_eq (K : Clock) : playOnT B code K = play (fun c : TimedOn ι => c.1.cmd) (fun W s c => stepT (machine B code c.2) W K s c.1) {}
    (wonT (prog code) · K Fips.verify) := rfl
attribute [local irreducible] play QP.den
include hB hR hT
theorem secure_on : SecureOn B code (reduceOn tr code room) := fun W L A γ q n k r g h0 h =>
  (Guess.secure_of (refines_opened hR) W L _ γ q n k r g (given_wrap h)).below (on_eq ▸ play_le (steps0 hB hT) some () _ h.1 _ h0)
theorem secure_onT : SecureOnT B code (reduceOnT tr code room) := fun W K L A γ q n k r g hK h0 h =>
  (Guess.secureT_of (refines_opened hR) W K L _ γ q n k r g hK (given_wrap h)).below
    (onT_eq K ▸ play_le (stepsT hB hT · K) Timed.cmd {} _ h.1 _ h0)
theorem secure_onQ : SecureOnQ B code (reduceOnQ tr code room) := fun G W L A x γ q n k r g hp h0 h =>
  (Guess.secureQ_of (refines_opened hR) G W L _ γ q n k r g (plain_wrapL hp) (given_wrapQ h)).below
    (on_eq ▸ play_leQ id x (steps0 hB hT) (fun _ => rfl) (fun _ _ => rfl) some () _ h.1 _ h0)
theorem secure_onTQ : SecureOnTQ B code (reduceOnTQ tr code room) := fun G W K L A x γ q n k r g hK hp h0 h =>
  (Guess.secureTQ_of (refines_opened hR) G W K L _ γ q n k r g hK (plain_wrapL hp) (given_wrapQ h)).below
    (onT_eq K ▸ play_leQ Timed.base x (stepsT hB hT · K) (fun _ => rfl) (fun _ _ => rfl) Timed.cmd {} _ h.1 _ h0)
end Threshold.Moulin.Guess
