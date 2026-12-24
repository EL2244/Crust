import Graupel.Keygen.Joins.Proof.Engine.Top
import Graupel.Keygen.Joins.Proof.Many.Costs
import Graupel.Keygen.Joins.Proof.Many.Second
import Graupel.Keygen.Joins.Proof.Wire.Top
import Graupel.Keygen.Joins.Proof.OneKey.Absorb
import Graupel.Keygen.Joins.Proof.OneKey.Moved
import Graupel.Keygen.Joins.Proof.OneKey.Real
/-! # A later game that uses the KEM keys again: the claim from its parts -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey
open Classical Function Common Common.Channels Whole MoulinUnaided _root_.Graupel.Keygen.Joins
open MoulinUnaided.EngineWire
open Moulin.Engine (Crs)
open Program (rules Sized everyChance)
open Links.Join (beneath dealer)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α K₀ P : Type} {κ : Capsule K₀}
  {σ : Slots} {F : Opener κ σ P J.late.Hist α} {Q : ℕ} (L : Limits) (n : ℕ) [AddCommGroup Key]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) {H : K₀ → P × Fin σ.U × κ.CT → Key} (A : Adversary loads F Q H)

omit [AddCommGroup Key] in
def fresh (s : Crs (Program.setup T N C R)) : Rest J := ⟨Program.Fixed.start L s, J.late.neN.default, none, [], [], fun _ => none⟩
omit [AddCommGroup Key] in
variable (H) in
def ending (r : α × Own.State J loads (real F H) Q) : Named.Open (Own.Later J loads (real F H) Q) J.engine (Both J κ σ P) Prop :=
  (fun b => r.2.1.2.1.1.2.1.isSome ∧ b ∨ Twice N C r.2.1.2.1.2) <$> (F.last r.1 r.2.1.2.1.1.2.2.1).via (outgoing loads Q H)
attribute [local irreducible] constants Own.host in
omit [AddCommGroup Key] in
theorem reading_opening : reading L n A = named (constants >>= fun s => (A ((), s)).serve (opening L n H s)
    ((fresh L s).beside loads (real F H) Q (F.init, drawAll.support_nonempty.some)) >>= ending H) := by
  have o : ∀ f, (∀ z, f (.inl z) = outgoing loads Q H (.inl z)) → (∀ z, f (.inr z) = outgoing loads Q H (.inr z)) → f = outgoing (F := F) loads Q H :=
    fun f a b => funext fun | .inl z => a z | .inr z => b z
  refine congrArg named (bind_congr fun s => congrArg₂ (· >>= ·) (congrArg (Prog.serve · _ _) (funext₂ ?_)) (funext fun r => ?_))
  · rintro (((((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _) | _ | _) ⟨⟨_, ⟨⟨_, _, _, _⟩, _⟩, _⟩, _⟩ <;> rfl
  · exact congrArg (_ <$> Prog.via · _) (o _ (fun _ => rfl) fun _ => rfl)
theorem absorbed_absorbing (y) : absorbed party G A y = Prod.fst <$> (A y).serve (absorbing party G H) fun _ => none := by
  refine congrArg (_ <$> Prog.serve · _ _) (funext₂ ?_)
  rintro (((((_ | _ | ⟨_, _ | _ | _ | _⟩ | _) | _) | _ | _ | _ | _ | _ | _) | _) | _ | ⟨_, _, _, _⟩) _ <;> rfl
variable (H) in
def lastLeft (r : α × Left loads F Q H) : Cut J Prop :=
  Prod.fst <$> ((ending H (r.1, r.2.1.1)).serve (dealt party G H r.2.2) r.2.1.2).via Own.inward
omit [AddCommGroup Key] in
theorem last_cut {F : After J.late.Hist α} (a) (k : (Own.Later J loads F Q).σ) :
    (((· = true) <$> ((Own.Later J loads F Q).last a k).via fun y => .ask (.inl y) .ret :
      Named.Open (Own.Later J loads F Q) J.engine (fun _ : Crossed.Side J.plan => Unit) Prop).via Own.inward) =
      (fun b => k.1.1.2.1.isSome ∧ b ∨ Twice N C k.1.2) <$> (F.last a k.1.1.2.2).via ora := by
  show Prog.via _ (_ <$> Prog.via _ (_ <$> _ <$> (F.last a k.1.1.2.2).via _)) = _
  generalize F.last a k.1.1.2.2 = q
  induction q with
  | ret b => exact congrArg Prog.ret (propext (@decide_eq_true_iff _ (_)))
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
theorem last_late (a) (u : Right loads F Q party G H) :
    (((· = true) <$> ((Own.Later J loads (ideal F party G H) Q).last a u.2.1.2).via fun y => .ask (.inl y) .ret :
      Named.Open (Own.Later J loads (ideal F party G H) Q) J.engine (fun _ : Crossed.Side J.plan => Unit) Prop).via Own.inward) =
      sample (now party G H u) >>= fun g => lastLeft party G H (a, put party G H u g) := by
  rw [last_cut]
  refine congrArg (Prog.draw _) (funext fun g => ?_)
  show _ <$> ((eager F party G H).last a g).via ora = Prod.fst <$> Prog.via _ (Prog.serve (dealt party G H g.2.1)
    (_ <$> (F.last a g.1).via (outgoing loads Q H)) (u.1, g.2.2))
  erw [eager_last, serve_map, via_map, via_map, (same_exchange party G H (F.last a g.1) g.2.1 u.1 g.2.2).1]
  generalize Prog.via ora _ = q
  induction q with
  | ret b => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
attribute [local irreducible] constants Own.host in
/-- The game with cut sides is the game of Own for ideal and the adversary absorbed. -/
theorem moved : (Crossed.judged party (joint party G H) (reading L n A)).Same ((Own.opened L n (absorbed party G A)).via Own.inward) := by
  let start (s) : Right loads F Q party G H := (fun _ => none, (fresh L s).beside loads _ Q (.inl []))
  have l : Crossed.judged party (joint party G H) (reading L n A) = sample drawAll >>= fun w => constants >>= fun s =>
      (A ((), s)).serve (left L n party G H s) (put party G H (start s) (F.init, w, fun _ => none)) >>= lastLeft party G H := by
    rw [reading_opening, judged_eq]
    refine bind_congr fun w => ?_
    rw [serve_seq, Join.constants_serve, bind_map_left, _root_.map_bind, via_bind, Active.constants_via]
    refine bind_congr fun s => ?_
    rw [serve_seq, serve_serve_pair, bind_map_left, _root_.map_bind, via_bind, via_serve]
    refine Eq.symm ((congrArg (· >>= lastLeft party G H) (serve_abs (fun u => ((u, w) : Left loads F Q H)) (h' := left L n party G H s)
      (h := fun x u => ((fun r => (r.1.1, r.1.2, r.2)) <$> (opening (loads := loads) (F := F) (Q := Q) L n H s x u.1).serve (dealt party G H w) u.2).via
        Own.inward) (fun x u => by rw [left, via_map, Functor.map_map]) (A ((), s)) (_, _)).symm).trans ((bind_map_left ..).trans ?_))
    exact bind_congr fun r => (via_map ..).symm
  have r : (Own.opened L n (absorbed party G A)).via Own.inward = constants >>= fun s => (A ((), s)).serve (right L n party G H s) (start s) >>=
      fun r => sample (now party G H r.2) >>= fun g => lastLeft party G H (r.1, put party G H r.2 g) := by
    rw [Own.opened, via_bind, Active.constants_via]
    refine bind_congr fun s => ?_
    rw [via_bind, absorbed_absorbing, serve_map, serve_serve_pair, Functor.map_map, via_map, bind_map_left, via_serve]
    refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · _ _) (funext₂ fun x u => via_map ..)) (funext fun r => last_late party G r.1 r.2)
  rw [l, r]
  refine (Prog.Same.sample_comm _ _ _).trans (.right _ fun s => .symm ((Late.serve (steps L n party G H s) _ (start s) _).trans ?_))
  exact (Prog.Same.sample_map _ _ _).trans (.sample_map _ _ _)
/-- Each cut is passed on. -/
def cutting : Links.Own.Cuts J (fun _ : Crossed.Side J.plan => Unit) Unit := fun s u => (·, u) <$> call s
omit [AddCommGroup Key] in
theorem apart_cutting {F : After J.late.Hist α} (p : Named.Open (Own.Later J loads F Q) J.engine (fun _ : Crossed.Side J.plan => Unit) Prop) :
    Own.apartChance cutting () p = (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (p.via Own.inward))) := by
  have e : Prod.fst <$> p.serve (beneath (Own.Later J loads F Q) cutting) () = p := by
    induction p with
    | ret a => rfl
    | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
    | ask y k ih => rcases y with y | y | y <;> exact congrArg (Prog.ask _) (funext ih)
  rw [Own.apartChance_eq, e]
attribute [local irreducible] Cut.opened in
omit [AddCommGroup Key] in
theorem sided_inward {F : After J.late.Hist α} (B : Cutting J loads F Q) :
    sided L n B = (Cut.opened J.wider (rules T N C R n) L (Own.Later J loads F Q) B).via Own.inward := by
  unfold sided
  congr 1
variable [Fintype K₀] [Inhabited K₀] {A} {qH q₂ M m q₁ d : ℕ}
attribute [local irreducible] Env.Pr collisions rootTerms Crossed.terms Crossed.faults Crossed.judged sided reading total lowered
  Law.Calls aside derived Own.opened Cut.opened Own.apartChance absorbed played Crossed.real Crossed.apart in
/-- From real messages to many sessions over the ideal engine, before the game ideal. -/
theorem toEngine (Φ) (s : Sized T N C) (inj : Injective party) (b : Bounded A qH q₂ M m q₁) (c : ∀ y, (A y).Calls Sum.isRight d) :
    let B := kept (Own.passed (absorbed party G A))
    forgery L n party G A Φ ≤ total L n B m q₁ (everyChance (many J.late T N C loads (ideal F party G H) Q) N C (lowered L n B)) +
      keyTerms L n party G A Φ M + 512 * m / 2 ^ 256 := by
  have sum {f r r' r'' c P P' P'' t k k' a b e : ℝ} (h₁ : f ≤ r + c) (h : r = r') (h' : r' = r'') (h₂ : r'' ≤ P + k + a + b) (h₀ : P = P')
    (h₃ : P' ≤ P'' + e) (h₄ : k ≤ k') (h₅ : P'' ≤ t) : f ≤ t + (c + a + b + k') + e := by linarith
  obtain ⟨same, coins⟩ := reals T N C R J loads α K₀ P κ σ F Q L n party G H A
  have b' := absorbs T N C R J loads α K₀ P κ σ F Q L n party G H A _ _ _ _ _ d b c
  have pass := Own.passes T N C R J loads α _ Q L n _ _ _ cutting () (absorbed party G A) _ _ _ _ _ s b'
  rw [apart_cutting, apart_cutting, ← sided_inward] at pass
  have low : Join.Lower (Own.passed (absorbed party G A)) (kept (Own.passed (absorbed party G A))) := fun _ _ _ => ⟨id, id⟩
  refine sum (Main.derives _ _ _ Φ (played L n party G A) (.random Public.dist) M (coins _ _ _ _ _ b)).1
    (Join.random_aside Public.dist (fun _ => unif Coins) Outer.dist (fun _ => rfl) (fun _ => rfl) _) (same.pr _)
    (crossed_keys _ _ _ _ _ _ _ J.plan κ σ party (joint party G H) J.prf J.flat (reading L n A) (.random Outer.dist) inj _)
    ?_ pass (Join.clash_le _) (Join.sided_le L n splits Cut.compiles s low (Own.bounded_passed b'))
  unfold aside Crossed.apart
  exact (((((moved L n party G A).serve Crossed.marking _).map _).serve _ _).map _).pr _
attribute [local irreducible] total forgery keyTerms lowered Own.summed Own.passed guessed absorbed back Ideal.chance
omit [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] in
theorem carries_from (hQ : Guess) (hG : GuessCosts) (hR : OnRandom) (hC : Joins.Costs) (hI : Whole.Joins.ToIdeal) (hW : Whole.Joins.Costs)
    (h : Back) : Carries := fun T N C R J loads α K₀ P κ σ F _ _ _ party G H _ hU Q L n _ _ _ _ _ d A Φ s inj a c =>
  (toEngine L n party G Φ s inj a c).trans (add_le_add_left (add_le_add_left (Join.total_mono L n
    (Join.Lower.summed L n (A := Own.passed (absorbed party G A)) (fun _ _ _ => ⟨id, id⟩) hQ hR Cut.sameMoves hG hC hI hW
      (fun B qH M k => (h T N C R J α K₀ P κ σ F party G H B).1.trans
        (add_le_add_right (hU _ qH M ((h T N C R J α K₀ P κ σ F party G H B).2 qH M k)) _)) s
      (Own.bounded_passed (absorbs T N C R J loads α K₀ P κ σ F Q L n party G H A _ _ _ _ _ d a c)))) _) _)
omit [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] in
theorem carries_of (h : Back) : Carries :=
  carries_from Joins.guess Joins.guessCosts Joins.onRandom Joins.costs Whole.Joins.Top.toIdeal Whole.Joins.Top.costs h
end Graupel.Keygen.Links.Joins.OneKey
