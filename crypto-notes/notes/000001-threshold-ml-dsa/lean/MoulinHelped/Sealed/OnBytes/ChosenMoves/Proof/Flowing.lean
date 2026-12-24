import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.FlowingLate
import MoulinHelped.Sealed.OnBytes.Proof.World
/-! # Run keys of key runs and seeds of wide integers are hidden, and tables are named anew -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600

/-- Calls of the box, and reads of other cells for the adversary (true) or for honest code. -/
abbrev Step (G : Setup) := Many.Ask Dig (Name G) (Rest G) ⊕ Bool × At G
abbrev Step.Ans (G : Setup) : Step G → Type := Two (Many.Ask.Ans (Rest.Ans G)) fun z => Below G z.2
def Step.marked : Step G → Bool | .inl (.ask ..) => true | .inl (.eval ..) => false | .inr z => z.1
def Step.eval : Step G → Bool | .inl (.eval ..) => true | _ => false
def toStep (mk : Bool) : (a : Read G) → Prog (Step G) (Step.Ans G) a.Ans
  | .cell (.inl (.inl (.base (.streams rk n)))) => .ask (.inl (.ask rk (.inl n))) .ret
  | .cell (.inl (.inr (.base (.source y)))) => .ask (.inl (.ask y (.inr ()))) .ret
  | .cell z => .ask (.inr (mk, z)) .ret
  | .run h rid p _ => .ask (.inr (false, .inl (.inr (.run h rid p (rising h ∅ p))))) .ret
  | .seeds i u th => .ask (.inr (false, .inl (.inl (.seeds i u th)))) .ret
  | .pad h v p _ => .ask (.inr (false, .inl (.inr (.pad h v p (marks h ∅ p.1 p.2))))) .ret
  | .flow h rid a b R _ => .ask (.inl (.eval (.inl (h, rid, pairOf a b, rising h R (pairOf a b))) (.inl (nums h R a b)))) fun f : PairStreams =>
      .ask (.inr (false, .inl (.inr (.pad h rid (a, b) (marks h R a b))))) fun p : Lane => .ret (update f .online p)
  | .wide i u th => .ask (.inl (.eval (.inr (i, u, th)) (.inr ()))) fun y : Dig => .ask (.inr (false, .inl (.inr (.base (.wide y))))) .ret
def toBox : (q : Step G) → Prog _ (Many.Up Dig (Name G) (Rest.Ans G) (Below G)) (Step.Ans G q)
  | .inl c => .ask (.inl c) .ret | .inr z => .ask (.inr z.2) .ret
theorem step_cases (z : At G) : ∃ q : Bool → Step G, ∃ f : ∀ mk, Step.Ans G (q mk) → Below G z, (∀ mk, toStep mk (.cell z) = .ask (q mk) fun y => .ret (f mk y)) ∧
    (q true).marked ∧ (q false).marked = boxed z ∧ (∀ mk, (q mk).eval = false) ∧
    ∀ mk late, ((toStep mk (.cell z)).via toBox).via (Many.low late) = mixed late (.cell z) := by
  have side (z : At G) (e : ∀ mk, toStep mk (.cell z) = .ask (.inr (mk, z)) .ret) (u : boxed z = false) (w : ∀ late, mixed late (.cell z) = .ask (.inr z) .ret) :
      ∃ q : Bool → Step G, ∃ f : ∀ mk, Step.Ans G (q mk) → Below G z, (∀ mk, toStep mk (.cell z) = .ask (q mk) fun y => .ret (f mk y)) ∧
      (q true).marked ∧ (q false).marked = boxed z ∧ (∀ mk, (q mk).eval = false) ∧
      ∀ mk late, ((toStep mk (.cell z)).via toBox).via (Many.low late) = mixed late (.cell z) :=
    ⟨fun mk => .inr (mk, z), fun _ y => y, e, rfl, u.symm, fun _ => rfl, fun mk late => by rw [e, w]; rfl⟩
  rcases z with (c | c) | z
  · cases c with
    | base x => cases x with
      | streams rk n => exact ⟨fun _ => .inl (.ask rk (.inl n)), fun _ y => y, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
      | _ => exact side _ (fun _ => rfl) rfl fun _ => rfl
    | _ => exact side _ (fun _ => rfl) rfl fun _ => rfl
  · cases c with
    | base x => cases x with
      | source y => exact ⟨fun _ => .inl (.ask y (.inr ())), fun _ y => y, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
      | _ => exact side _ (fun _ => rfl) rfl fun _ => rfl
    | _ => exact side _ (fun _ => rfl) rfl fun _ => rfl
  · exact side _ (fun _ => rfl) rfl fun _ => rfl
theorem step_mixed (mk late : Bool) (a : Read G) : ((toStep mk a).via toBox).via (Many.low late) = mixed late a := by
  cases a with
  | cell z => obtain ⟨_, _, -, -, -, -, e⟩ := step_cases z; exact e mk late
  | flow | wide => cases late <;> rfl
  | _ => rfl
def stepping' (x : Svc G) (s : Mid G) : Prog (Step G) (Step.Ans G) (x.Ans × Mid G) := (skeleton x s).via (toStep x.marked)
theorem boxed_le (z : At G) : (boxed z).toNat ≤ (under' z).toNat := by
  unfold boxed; split
  exacts [le_rfl, le_rfl, Nat.zero_le _]
theorem upto_step (c : Step G → Bool) (side : ∀ z, c (.inr (false, z)) = false) (mk : Bool) (n) (cell : ∀ z, Upto c (toStep mk (.cell z)) (under' z).toNat) {b} {p : Reads G (α × Mid G)}
    (h : Shape b n p) : Upto c (p.via (toStep mk)) n := by
  cases h with
  | plain p b' _ u _ => rw [plainly, via_twice]; exact u.via fun z => by rw [via_get]; exact cell z
  | pads p b' u _ =>
    refine Upto.mono ?_ (Nat.zero_le _)
    generalize (fun y : α × Mid G => book y.2 = b') = P at u
    induction p with
    | ret a => exact .ret _
    | draw q k ih => exact ⟨fun y _ => (ih y (u y)).1⟩
    | ask z k ih =>
      refine Upto.then (p := toStep mk z) ?_ fun y => ih y (u.2 y)
      obtain ⟨z, rfl, e⟩ | ⟨h, v, p, rfl, -⟩ := u.1
      exacts [(cell z).mono (by rw [e.2]; rfl), .ask _ id (by rw [side]; rfl)]
  | fire a f b' u _ l =>
    rw [Hop.via_map, via_get]
    refine .map _ (Upto.mono ?_ l)
    cases u <;> first | exact .ask _ id (Bool.toNat_le _) | exact ⟨Bool.toNat_le _, fun _ => ⟨by rw [side]; exact Nat.zero_le _, fun _ => trivial⟩⟩
theorem evals (q : Step G) : Upto Many.isEval (toBox q) q.eval.toNat := by
  rcases q with (⟨a, x⟩ | ⟨a, x⟩) | z
  exacts [⟨Nat.le_refl 0, fun _ => trivial⟩, ⟨Nat.le_refl 1, fun _ => trivial⟩, ⟨Nat.le_refl 0, fun _ => trivial⟩]

/-! ## The second search, for the key of the wide integers -/
abbrev Maker (G : Setup) := Party G × Source × Dig
abbrev Wides : Unit → Type := fun _ => Fin 4 → Stream
abbrev WideAt (G : Setup) := Hop.Keyed.Cell Dig (Maker G) Unit ⊕ At G
abbrev Wided (G : Setup) : WideAt G → Type := Many.Low Dig (Maker G) Wides (Below G)
abbrev Step' (G : Setup) := Many.Ask Dig (Maker G) Unit ⊕ Bool × At G
abbrev Step'.Ans (G : Setup) : Step' G → Type := Two (Many.Ask.Ans Wides) fun z => Below G z.2
def Step'.marked : Step' G → Bool | .inl (.ask ..) => true | .inl (.eval ..) => false | .inr z => z.1
def Step'.eval : Step' G → Bool | .inl (.eval ..) => true | _ => false
def toStep' (mk : Bool) : (a : Read G) → Prog (Step' G) (Step'.Ans G) a.Ans
  | .cell (.inl (.inr (.base (.wide y)))) => .ask (.inl (.ask y ())) .ret
  | .cell z => .ask (.inr (mk, z)) .ret
  | .wide i u th => .ask (.inl (.eval (i, u, th) ())) .ret
  | a => (after' false a).via fun z => .ask (.inr (false, z)) .ret
def toBox' : (q : Step' G) → Prog _ (Many.Up Dig (Maker G) Wides (Below G)) (Step'.Ans G q)
  | .inl c => .ask (.inl c) .ret | .inr z => .ask (.inr z.2) .ret
def mixed' (late : Bool) (a : Read G) : Prog (WideAt G) (Wided G) a.Ans := ((toStep' false a).via toBox').via (Many.low late)
def widened : At G → Bool | .inl (.inr (.base (.wide _))) => true | _ => false
theorem cell_cases' (z : At G) : (∃ y, z = .inl (.inr (.base (.wide y)))) ∨ widened z = false ∧ ∀ mk, toStep' mk (.cell z) = .ask (.inr (mk, z)) .ret := by
  rcases z with (c | c) | z
  · exact .inr ⟨rfl, fun _ => rfl⟩
  · cases c with
    | base x => cases x with
      | wide y => exact .inl ⟨y, rfl⟩
      | _ => exact .inr ⟨rfl, fun _ => rfl⟩
    | _ => exact .inr ⟨rfl, fun _ => rfl⟩
  · exact .inr ⟨rfl, fun _ => rfl⟩
theorem step_mixed' (mk late : Bool) (a : Read G) : ((toStep' mk a).via toBox').via (Many.low late) = mixed' late a := by
  cases a with
  | cell z => obtain ⟨y, rfl⟩ | ⟨-, e⟩ := cell_cases' z; exacts [rfl, by rw [mixed', e, e]; rfl]
  | _ => rfl
theorem step_cases' (z : At G) : ∃ q : Bool → Step' G, ∃ f : ∀ mk, Step'.Ans G (q mk) → Below G z, (∀ mk, toStep' mk (.cell z) = .ask (q mk) fun y => .ret (f mk y)) ∧
    (q true).marked ∧ (q false).marked.toNat ≤ (under' z).toNat ∧ ∀ mk, (q mk).eval = false := by
  obtain ⟨y, rfl⟩ | ⟨-, e⟩ := cell_cases' z
  exacts [⟨fun _ => .inl (.ask y ()), fun _ y => y, fun _ => rfl, rfl, le_rfl, fun _ => rfl⟩, ⟨fun mk => .inr (mk, z), fun _ y => y, e, rfl, Nat.zero_le _, fun _ => rfl⟩]
def stepping'' (x : Svc G) (s : Mid G) : Prog (Step' G) (Step'.Ans G) (x.Ans × Mid G) := (skeleton x s).via (toStep' x.marked)
theorem upto_step' (c : Step' G → Bool) (side : ∀ z, c (.inr (false, z)) = false) (mk : Bool) (n) (cell : ∀ z, Upto c (toStep' mk (.cell z)) (under' z).toNat) {b} {p : Reads G (α × Mid G)}
    (h : Shape b n p) : Upto c (p.via (toStep' mk)) n := by
  cases h with
  | plain p b' _ u _ => rw [plainly, via_twice]; exact u.via fun z => by rw [via_get]; exact cell z
  | pads p b' u _ =>
    refine Upto.mono ?_ (Nat.zero_le _)
    generalize (fun y : α × Mid G => book y.2 = b') = P at u
    induction p with
    | ret a => exact .ret _
    | draw q k ih => exact ⟨fun y _ => (ih y (u y)).1⟩
    | ask z k ih =>
      refine Upto.then (p := toStep' mk z) ?_ fun y => ih y (u.2 y)
      obtain ⟨z, rfl, e⟩ | ⟨h, v, p, rfl, -⟩ := u.1
      · exact (cell z).mono (by rw [e.2]; rfl)
      · simp only [toStep', after', Bool.false_eq_true, if_false]; split_ifs <;> exact .ask _ id (by rw [side]; rfl)
  | fire a f b' u _ l =>
    rw [Hop.via_map, via_get]
    refine .map _ (Upto.mono ?_ l)
    cases u with
    | run => simp only [toStep', after']; split_ifs <;> exact .ask _ id (Bool.toNat_le _)
    | _ => exact .ask _ id (Bool.toNat_le _)
theorem evals' (q : Step' G) : Upto Many.isEval (toBox' q) q.eval.toNat := by
  rcases q with (⟨a, x⟩ | ⟨a, x⟩) | z
  exacts [⟨Nat.le_refl 0, fun _ => trivial⟩, ⟨Nat.le_refl 1, fun _ => trivial⟩, ⟨Nat.le_refl 0, fun _ => trivial⟩]
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Flow
