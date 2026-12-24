import MoulinHelped.Sealed.Keys.Proof.FlowingLate
import MoulinHelped.Sealed.Proof.World
/-! # Run keys of key runs and seeds of wide integers are hidden, and tables are named anew -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Flow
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
  | .cell (.inl (.inl (.base (.streams rk a b)))) => .ask (.inl (.ask rk (.inl (a, b)))) .ret
  | .cell (.inl (.inr (.base (.wide y)))) => .ask (.inl (.ask y (.inr ()))) .ret
  | .cell z => .ask (.inr (mk, z)) .ret
  | .run h rid p _ => .ask (.inr (false, .inl (.inr (.run h rid p)))) .ret
  | .seeds i u th => .ask (.inr (false, .inl (.inl (.seeds i u th)))) .ret
  | .pad h v p _ => .ask (.inr (false, .inl (.inr (.pad h v p)))) .ret
  | .flow h rid a b _ => .ask (.inl (.eval (.inl (h, rid, pairOf a b)) (.inl (a, b)))) .ret
  | .wide i u th => .ask (.inl (.eval (.inr (i, u, th)) (.inr ()))) .ret
def toBox : (q : Step G) → Prog _ (Many.Up Dig (Name G) (Rest.Ans G) (Below G)) (Step.Ans G q)
  | .inl c => .ask (.inl c) .ret | .inr z => .ask (.inr z.2) .ret
theorem step_cases (z : At G) : ∃ q : Bool → Step G, ∃ f : ∀ mk, Step.Ans G (q mk) → Below G z, (∀ mk, toStep mk (.cell z) = .ask (q mk) fun y => .ret (f mk y)) ∧
    (q true).marked ∧ (q false).marked = under' z ∧ (∀ mk, (q mk).eval = false) ∧
    ∀ mk late, ((toStep mk (.cell z)).via toBox).via (Many.low late) = mixed late (.cell z) := by
  have side (z : At G) (e : ∀ mk, toStep mk (.cell z) = .ask (.inr (mk, z)) .ret) (u : under' z = false) (w : ∀ late, mixed late (.cell z) = .ask (.inr z) .ret) :
      ∃ q : Bool → Step G, ∃ f : ∀ mk, Step.Ans G (q mk) → Below G z, (∀ mk, toStep mk (.cell z) = .ask (q mk) fun y => .ret (f mk y)) ∧
      (q true).marked ∧ (q false).marked = under' z ∧ (∀ mk, (q mk).eval = false) ∧
      ∀ mk late, ((toStep mk (.cell z)).via toBox).via (Many.low late) = mixed late (.cell z) :=
    ⟨fun mk => .inr (mk, z), fun _ y => y, e, rfl, u.symm, fun _ => rfl, fun mk late => by rw [e, w]; rfl⟩
  rcases z with (c | c) | z
  · cases c with
    | base x => cases x with
      | streams rk a b => exact ⟨fun _ => .inl (.ask rk (.inl (a, b))), fun _ y => y, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
      | _ => exact side _ (fun _ => rfl) rfl fun _ => rfl
    | _ => exact side _ (fun _ => rfl) rfl fun _ => rfl
  · cases c with
    | base x => cases x with
      | wide y => exact ⟨fun _ => .inl (.ask y (.inr ())), fun _ y => y, fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
      | _ => exact side _ (fun _ => rfl) rfl fun _ => rfl
    | _ => exact side _ (fun _ => rfl) rfl fun _ => rfl
  · exact side _ (fun _ => rfl) rfl fun _ => rfl
theorem step_mixed (mk late : Bool) (a : Read G) : ((toStep mk a).via toBox).via (Many.low late) = mixed late a := by
  cases a with
  | cell z => obtain ⟨_, _, -, -, -, -, e⟩ := step_cases z; exact e mk late
  | flow | wide => cases late <;> rfl
  | _ => rfl
def stepping' (x : Svc G) (s : Mid G) : Prog (Step G) (Step.Ans G) (x.Ans × Mid G) := (skeleton x s).via (toStep x.marked)
def opened (G : Setup) : Prog (Step G) (Step.Ans G) (Unit × Mid G) := .draw (unif (Keys G)) fun K => .ret ((), { keys := K })
/-- The skeleton as a layer over the box. -/
def thinned (G : Setup) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Step.Ans G) Bool where
  σ := Mid G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone (opened G)
  host x s := alone (stepping' x s)
  last b s := alone (pure (b && decide s.Apart))
theorem thinned_run (B) : (thinned G).run B () = Hop.play (opened G) stepping' (fun b s => pure (b && decide s.Apart)) B := by
  rw [← aside_alone (thinned G).ν (Hop.play ..), alone, via_play]; rfl
theorem skeletal_eq (late : Bool) (B) : (skeletal (boxedLaw G) (mixed late)).chance B =
    (lazy (boxedLaw G) ((((thinned G).run B ()).via toBox).via (Many.low late)) (fun _ => none) true).toReal := by
  rw [skeletal, chance_on, thinned_run, via_play, via_play]
  refine congrArg (fun h => (lazy (boxedLaw G) (Hop.play _ h _ B) (fun _ => none) true).toReal) (funext fun x => funext fun s => ?_)
  rw [stepping', via_twice, via_twice]
  exact congrArg (skeleton x s).via (funext fun a => ((via_twice ..).symm.trans (step_mixed _ late a)).symm)
theorem upto_step (c : Step G → Bool) (mk : Bool) (n) (cell : ∀ z, Upto c (toStep mk (.cell z)) (under' z).toNat)
    (side : ∀ z, c (.inr (false, z)) = false) {b} {p : Reads G (α × Mid G)}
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
    cases u <;> exact .ask _ id (Bool.toNat_le _)
theorem thinned_profile (o : Step G → Bool) (h : ∀ q : Step G, q.marked → o q) : (thinned G).Profile Svc.marked o id := fun x s u => by
  have one (z : At G) (f : Below G z → x.Ans) (e : skeleton x s = plainly (.ask z fun y => .ret (f y, s))) :
      ∃ g : Prog _ (Two (Step.Ans G) Nothing) x.Ans, (thinned G).host x s = (·, s) <$> g ∧ ∀ k, Weigh o k g (id k) := by
    obtain ⟨q, f', e', m, -⟩ := step_cases z
    refine ⟨.ask (.inl (q true)) fun y => .ret (f (f' true y)), ?_, fun k => And.intro (h _ m) ⟨le_rfl, fun _ => trivial⟩⟩
    show alone ((skeleton x s).via (toStep x.marked)) = _
    rw [e, u]
    show alone (toStep true (.cell z) >>= _) = _
    rw [e']; rfl
  cases x with
  | ora z => exact one (.inr z) id rfl
  | ask x => exact one (.inl (.inl (.base x))) id (congrArg (fun p => plainly ((·, s) <$> p)) (ask_base s x))
  | more x => obtain ⟨c, f, e, -⟩ := more_one s x; exact one (.inl (.inr c)) f (congrArg (fun p => plainly ((·, s) <$> p)) e)
  | _ => cases u
variable {B : Caller (Svc.Ans (G := G))} {v : Gains} {M : ℕ}
theorem thinned_own (c : Step G → Bool) (cell : ∀ z, Upto c (toStep false (.cell z)) (under' z).toNat)
    (side : ∀ z, c (.inr (false, z)) = false) (t : Tame B M) :
    (thinned G).Own Svc.marked (onBelow c) B ((6 * G.n + 2 ^ 10) * M + 0 * 0 + 0 * 0) :=
  own_of_cost (thinned G) Svc.marked _ (fun x => if x.marked then 0 else cost x) (fun _ => false) (fun _ => ⟨fun _ _ => trivial⟩)
    (fun x s o _ => upto_alone (by
      rw [if_neg o]; show Upto c ((skeleton x s).via (toStep x.marked)) _
      rw [eq_false_of_ne_true o]; exact upto_step c false _ cell side (shape s x))) (fun _ _ => .ret _) B _
    (fun _ => weighs_of (bad := fun _ => false) (c₂ := fun _ => false) (c₃ := fun _ => false) (fun x _ => by
      rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _⟩
      any_goals cases x
      all_goals first | exact Nat.zero_le _ | exact le_rfl) _ _ _ _ t.wishes (Sessions.calls_none _) (Sessions.calls_none _) (Sessions.calls_none _))
    fun _ => Sessions.calls_none _
theorem guarded_le (B) : (guarded G).chance B = (skeletal (belowLaw G) before).chance B := by
  have (p : Served G Bool) (s : Mid G) : p.serve (mid true false false false) (forget s) = Prod.map id forget <$> p.serve (fun x s => (skeleton x s).via before) s := by
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
    | ask x k ih =>
      show mid true false false false x (forget s) >>= _ = _ <$> ((skeleton x s).via before >>= _)
      rw [← guarded_eq, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun y => ih y.1 y.2)
  rw [guarded, staged, skeletal, chance_on, chance_on]
  refine congrArg (fun p => (lazy (belowLaw G) p (fun _ => none) true).toReal) (congrArg (Prog.draw _) (funext fun K => ?_))
  show (B ()).serve (mid true false false false) (forget { keys := K }) >>= _ = (B ()).serve (fun x s => (skeleton x s).via before) { keys := K } >>= _
  rw [this, bind_map_left]
  exact congrArg _ (funext fun r => by simp only [true_implies]; rfl)
theorem flowing_ge (B) : (skeletal (belowLaw G) (after' true)).chance B = (flowing G).chance B := by
  rw [flowing, staged, skeletal, funext fun x => funext (flowing_eq x)]
  simp only [true_implies]; rfl
theorem evals (q : Step G) : Upto Many.isEval (toBox q) q.eval.toNat := by
  rcases q with (⟨a, x⟩ | ⟨a, x⟩) | z
  exacts [⟨Nat.le_refl 0, fun _ => trivial⟩, ⟨Nat.le_refl 1, fun _ => trivial⟩, ⟨Nat.le_refl 0, fun _ => trivial⟩]
theorem toFlowing : ToFlowing := fun G B v M mono hv t _ => by
  let n := (6 * G.n + 2 ^ 10) * M + 0 * 0 + 0 * 0; let s := secrets G M
  have hn : n ≤ own G M := by simp only [n, own]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le G.n]
  have hs : n ≤ s := by simp only [n, s, secrets]; nlinarith [Nat.zero_le (G.n * M), Nat.zero_le (G.n ^ 2 * M), Nat.zero_le G.n, Nat.zero_le (G.n ^ 2)]
  have gains := (tools.passes _ _ _ _ _ _ _ _ (thinned G) _ _ id (thinned_profile _ fun _ u => u)).1 ⟨{ keys := (0, 0) }⟩ B v _
    (thinned_own Step.marked (fun z => by obtain ⟨q, f, e, -, m, -⟩ := step_cases z; rw [e]; exact .ask _ _ (by rw [m])) (fun _ => rfl) t) hv
  have e : (fun q : Step G => !!q.eval) = Step.eval := funext fun _ => Bool.not_not _
  have few := (tools.passes _ _ _ _ _ _ _ _ (thinned G) _ (!Step.eval ·) id (thinned_profile _ fun q u => by
    rcases q with (_ | _) | _; exacts [rfl, absurd u Bool.false_ne_true, rfl])).2.1 B n
    (by rw [e]; exact thinned_own Step.eval (fun z => by obtain ⟨q, f, e, -, -, m, -⟩ := step_cases z; rw [e]; exact .ask _ _ (by rw [m]; exact Nat.zero_le _)) (fun _ => rfl) t) ()
  rw [e] at few
  have : ∀ x : Rest G, Countable (Rest.Ans G x) := fun x => by cases x <;> infer_instance
  have k := Many.hidden s (restLaw G) (belowLaw G) toBox Step.marked
    (fun q u => by
      rcases q with (⟨a, x⟩ | _) | z
      exacts [⟨.inl (.ask a x), id, rfl, Bool.false_ne_true⟩, absurd u Bool.false_ne_true, ⟨.inr z.2, id, rfl, Bool.false_ne_true⟩])
    (fun q u => by
      rcases q with (_ | _) | z
      exacts [absurd rfl u, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]) ((thinned G).run B) _ gains
    (Upto.via (c := Step.eval) ⟨Law.calls_mono few hs⟩ evals).1
  have card : ((Fintype.card Dig : ℕ) : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  rw [card, show (2 : ℝ) * 2 ^ 512 = 2 ^ 513 by norm_num, ← skeletal_eq, ← skeletal_eq] at k
  simp only [Gains.under, id, one_mul, zero_add] at k
  obtain ⟨m₁, m₂, p₁, p₂⟩ := mono.hide n (own G M) (s / 2 ^ 512) (s / 2 ^ 512) hn (div_nonneg (Nat.cast_nonneg _) (by positivity)) le_rfl
  simp only [n, s] at m₁ m₂ p₁ p₂ k
  refine near_widen k ((guarded_le B).trans_le (before_le B)) ?_ (by linarith)
  have := (mixed_le B).trans ((summed_le B).trans_eq (flowing_ge B))
  have q : (0 : ℝ) ≤ (secrets G M : ℝ) ^ 2 / 2 ^ 513 := div_nonneg (sq_nonneg _) (pow_nonneg zero_le_two _)
  rw [mul_div_assoc 2]
  linarith
end MoulinHelped.Sealed.Keys.Flow
