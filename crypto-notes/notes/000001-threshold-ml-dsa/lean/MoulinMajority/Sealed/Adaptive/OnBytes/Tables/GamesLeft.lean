import MoulinMajority.Sealed.Adaptive.OnBytes.Tables.GamesLog
import Common.Tools.Law
/-! # The game on bytes as one program over both kinds of calls -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac via_call')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type}

section General
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO}
/-- The state after a step. -/
def stepped (g : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (y : S.Out × List (Note τ)) (s : S.State) (z : S.Shared) : Config S :=
  ⟨g.log.add (.step i run x y.1 y.2), update g.state i s, z⟩
/-- The input of the adversary and the first state, where the machines of C are corrupt. -/
def begun (S : Scheme τ O RO) (C : S.Shared → List τ.Id) (r : τ.Pub × (τ.Id → S.State) × S.Shared) : (τ.Pub × (τ.Id → Option S.State)) × Config S :=
  ((r.1, fun i => if i ∈ C r.2.2 then some (r.2.1 i) else none), ⟨⟨r.1, (C r.2.2).map .corrupt⟩, r.2.1, r.2.2⟩)
theorem serve_link (bad i z) (p : Prog O RO α) : (onOracles p).serve (S.link bad i) z = (·, z) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem lazy_decide {Z : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (p : Prog Z W Prop) (T) :
    lazy ν ((fun b => decide b) <$> p) T true = lazy ν p T True := by
  rw [lazy_map, PMF.map_apply, tsum_eq_single True]
  · simp
  · intro b hb; exact if_neg fun u => hb (eq_true (of_decide_eq_true u.symm))
end General

variable (N : Setting G V)
abbrev Mixeds (G : Setup) := Prog (Mixed G) (Mixed.Ans G)
def toLeft (p : Octets G α) : Mixeds G α := p.via fun z => .ask (.inl z) .ret
def toRight (p : Prog (Oracle G) (Oracle.Ans G) α) : Mixeds G α := p.via fun z => .ask (.inr z) .ret
section Via
variable {Z : Type} {W : Z → Type} (r : (z : Mixed G) → Prog Z W (Mixed.Ans G z))
theorem left_via (p : Octets G α) : (toLeft p).via r = p.via fun z => r (.inl z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.bind (r (.inl x))) (funext ih)
theorem right_via (p : Prog (Oracle G) (Oracle.Ans G) α) : (toRight p).via r = p.via fun z => r (.inr z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.bind (r (.inr x))) (funext ih)
end Via
/-- The order that a move gives to the process. -/
def ordered (pub : List KeyInfo) (x : Command (types G V) ⊕ Bid) : Octets G (Command (types G V) ⊕ Order G V) :=
  x.elim (pure ∘ .inl) fun b => .inr <$> N.order pub b
/-- The step of machine i on the order o. -/
def acting (i : Party G) (s : Store G × Desk G V) (o : Command (types G V) ⊕ Order G V) : Prog (Oracle G) (Oracle.Ans G) (Said G × Desk G V) :=
  (s.2.step i N.form s.1.1 o).via (Want.real i s.1.2.1 s.1.2.2)
def answering : (x : Threshold.Move (onBytes N)) → Config (onBytes N) → Mixeds G (x.Reply × Config (onBytes N))
  | .oracle z, g => .ask (.inl z) fun y => .ret (y, g)
  | .step i run x, g => if ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) then .draw (.pure ()) fun _ => do
      let o ← toLeft (ordered N ((g.state i).1.1.map (·.2.1)) x)
      (fun y => (some (y.1, []), stepped g i run x (y.1, []) ((g.state i).1, y.2) g.shared)) <$> toRight (acting N i (g.state i) o)
    else pure (none, g)
  | .corrupt i, g => pure (if ¬ g.log.Corrupt i then (some (g.state i), { g with log := g.log.add (.corrupt i) }) else (none, g))
  | .ideal _ x, _ => x.elim
variable (P : Log (layered N.form) → Prop)
def ending' (win : Goal (layered N.form) α) (a : α) (g : Config (onBytes N)) : Mixeds G Prop := do
  pure ((← toRight (win a (asRead g))) ∧ P (asRead g).log)
/-- The whole game. -/
def mixed (win : Goal (layered N.form) α) (A : Threshold.Adversary (onBytes N) α) : Mixeds G Prop :=
  play (begun (onBytes N) id <$> toRight (layered N.form).setup) (answering N) (ending' N P win) A
theorem via_ask {Z : Type} {W : Z → Type} (p : Prog Z W α) : (p.via fun z => .ask z .ret) = p := via_call' p
theorem answer_left (x g) : (modelOnBytes N).answer x g = (answering N x g).via (onLeft N) := by
  cases x with
  | oracle z => rfl
  | corrupt i => exact congrArg Prog.ret (if_congr (and_iff_right trivial) rfl rfl)
  | ideal _ x => exact x.elim
  | step i run x =>
    rw [Model.answer, answering]
    by_cases u : ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)
    swap; · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.2⟩]; rfl
    rw [if_pos u, if_pos ⟨u.1, trivial, u.2⟩]
    refine congrArg (Prog.draw (.pure ())) (funext fun _ => ?_)
    show (Prog.serve _ (onOracles _) _ >>= _) = Prog.via _ (_ >>= _)
    rw [serve_link, Hop.via_bind, left_via, bind_map_left, LawfulMonad.bind_assoc]
    refine congrArg₂ _ (via_ask _).symm (funext fun o => ?_)
    rw [Hop.via_map, right_via, bind_map_left]
    rfl
theorem reach_play (win : Goal (layered N.form) α) (A) : reachIf N P win A = (lazy (Octet.law G) (play (begun (onBytes N) id <$> (onBytes N).setup) (modelOnBytes N).answer
    (fun a g => do pure ((← (win a (asRead g)).via N.oracle) ∧ P (asRead g).log)) A) (fun _ => none) True).toReal := by
  rw [reachIf, Env.Pr, Env.law_random]
  simp only [Hop.play, begun, bind_map_left, id]
theorem reach_left (win : Goal (layered N.form) α) (A) :
    reachIf N P win A = (lazy (Octet.law G) ((mixed N P win A).via (onLeft N)) (fun _ => none) True).toReal := by
  rw [reach_play, mixed, via_play]
  refine congrArg (fun p => (lazy (Octet.law G) p (fun _ => none) True).toReal) ?_
  congr 1
  · rw [Hop.via_map, right_via]; rfl
  · funext x g; exact answer_left N x g
  · funext a g; rw [ending', Hop.via_bind, right_via]; rfl
end MoulinMajority.Adaptive.Sealed.OnBytes
