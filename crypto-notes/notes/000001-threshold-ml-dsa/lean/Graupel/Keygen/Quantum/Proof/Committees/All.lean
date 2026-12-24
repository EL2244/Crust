import Graupel.Keygen.Quantum.Statement.Committees
import Graupel.Keygen.Quantum.Proof.Reduces
import Graupel.Keygen.Links.Proof.CommitteesSeated
import Graupel.Keygen.Links.Proof.Top
/-! # One system counts -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Function Common Links

section
variable {Q Z O β γ σ κ : Type} {R : Q → Type} {V : Z → Type} {RO : O → Type} (ν : (z : Z) → PMF (V z))
/-- A host that passes the calls of further oracles on. -/
def wider (h : (x : Q) → σ → Prog O RO (R x × σ)) : (x : Q ⊕ Z) → σ → Prog (O ⊕ Z) (Two RO V) (Two R V x × σ)
  | .inl y, s => up (h y s) | .inr z, s => .ask (.inr z) fun v => .ret (v, s)
theorem serve_keeps (h : (x : Q) → σ → Prog O RO (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) β) (s T) :
    (Prod.fst <$> p.serve (keeps ν) T).serve h s = Prod.fst <$> (p.serve (wider h) s).serve (keeps ν) T := by
  induction p generalizing s T with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s T)
  | ask x k ih =>
    rcases x with y | z
    · show (h y s).bind _ = Prod.fst <$> (up (h y s) >>= _).serve _ T
      rw [serve_seq, keeps_up, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih r.1 r.2 T)
    · show (Prod.fst <$> (keeps ν (.inr z) T).bind _).serve h s = Prod.fst <$> (keeps ν (.inr z) T).bind _
      simp only [keeps]; split
      · exact ih _ s T
      · exact congrArg (Prog.draw _) (funext fun v => ih v s _)
theorem aside_first (p : Prog Q R β) (f : β → Prog (Q ⊕ Z) (Two R V) γ) : aside ν (up p >>= f) = p >>= fun b => aside ν (f b) := by
  rw [aside, serve_seq, keeps_up, bind_map_left, _root_.map_bind]; rfl
theorem aside_last (p : Prog (Q ⊕ Z) (Two R V) β) (f : β → Prog Q R γ) : aside ν (p >>= fun b => up (f b)) = aside ν p >>= f := by
  simp only [aside, serve_seq, keeps_up, bind_map_left, _root_.map_bind, Functor.map_map, id_map']
theorem serve_param (h : κ → (x : Q) → σ → Prog O RO (R x × σ)) (k : κ) (p : Prog Q R β) (s) :
    p.serve (fun x (u : κ × σ) => (fun r => (r.1, u.1, r.2)) <$> h u.1 x u.2) (k, s) = (fun r => (r.1, k, r.2)) <$> p.serve (h k) s :=
  (serve_abs (k, ·) (fun _ _ => rfl) p s).symm
/-- Oracles may be renamed by a one-to-one map. -/
theorem pr_renamed {Z' : Type} {V' : Z' → Type} {ν} (ν' : (z : Z') → PMF (V' z)) (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (inj : Injective e)
    (law : ∀ z, (ν' (e z)).map (m z) = ν z) {g} (eq : ∀ z, g z = m z <$> call (e z)) (p : Prog Z V Prop) :
    (Env.random ν').Pr (p.via g) = (Env.random ν).Pr p := by
  rw [Env.Pr, Env.Pr, Env.law_random, Env.law_random, funext eq, Hop.tables.1 _ _ _ _ _ ν ν' e m p inj law]
end
theorem draw_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) : (Strings.draw : Prog Q R _).via g = Strings.draw := by
  rw [Strings.draw, via_bind, MoulinUnaided.Active.constants_via]; rfl

attribute [local irreducible] Strings.draw
namespace System
variable {α β : Type} (S S' : System α)
def host (x : Strings) : (y : Links.Public ⊕ S.Q) → S.S → Prog (Links.Public ⊕ S.Z) (Two Links.Public.Ans S.V) (Two Links.Public.Ans S.R y × S.S)
  | .inl z, s => .ask (.inl z) fun r => .ret (r, s) | .inr y, s => S.answer x y s
def run (A : S.Adversary) : Prog (Links.Public ⊕ S.Z) (Two Links.Public.Ans S.V) (α × S.S) :=
  Strings.draw >>= fun x => sample (S.init x) >>= fun s => (A x).serve (S.host x) s
theorem code_run (A : S.Adversary) : S.code.run A () = S.run A >>= fun r => S.last r.1 r.2 := by
  have e : S.code.host = fun y (u : Strings × S.S) => (fun r => (r.1, u.1, r.2)) <$> S.host u.1 y u.2 := funext₂ fun y _ => by cases y <;> rfl
  rw [_root_.Quantum.Code.run, e]
  simp only [code, run, LawfulMonad.bind_assoc, bind_map_left, serve_param]
/-- A system under a reduction that runs code of its own from a drawn state: all oracles side by side. -/
theorem chance_run {Y Z τ : Type} {RY : Y → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (init : Strings → PMF τ)
    (g : Strings → (y : Y) → τ → Prog ((Links.Public ⊕ S.Q) ⊕ Z) (Two (Two Links.Public.Ans S.R) V) (RY y × τ)) (A : Strings → Prog Y RY α)
    {B : S.Adversary} (e : ∀ x, B x = aside ν (sample (init x) >>= fun t => Prod.fst <$> (A x).serve (g x) t)) :
    S.chance B = (Env.random (laws (laws Links.Public.dist S.ν) ν)).Pr (Strings.draw >>= fun x => sample (S.init x) >>= fun s =>
      sample (init x) >>= fun t => ((A x).serve (g x) t).serve (wider (S.host x)) s >>= fun r => up (S.last r.1.1 r.2)) := by
  rw [chance, code_run, ← Counts.pr_aside _ ν _ (fun _ => rfl) fun _ => rfl, run]
  congr 1
  rw [← draw_via (Q := Links.Public ⊕ S.Z) (R := Two Links.Public.Ans S.V) (Q' := (Links.Public ⊕ S.Z) ⊕ Z) fun y => .ask (.inl y) .ret]
  erw [aside_first, LawfulMonad.bind_assoc]
  refine bind_congr fun x => ?_
  erw [LawfulMonad.bind_assoc, aside_first ν (sample (S.init x))]
  refine bind_congr fun s => ?_
  rw [e, aside, serve_keeps, ← aside, ← aside_last]
  simp only [serve_seq, serve_sample, serve_map, bind_map_left, LawfulMonad.bind_assoc]
theorem host_left (x) (p : Prog (Links.Public ⊕ S'.Z) (Two Links.Public.Ans S'.V) β) (s) {g} (a : ∀ z, g (.inl (.inl z)) = .ask (.inl z) .ret)
    (b : ∀ z, g (.inr z) = .ask (.inr (.inr z)) .ret) : ((S'.inside p).serve (wider (S.host x)) s).via g = (·, s) <$> inRight S S' p := by
  rw [inside, serve_via, via_serve, inRight, ← serve_still]
  refine congrArg (p.serve · s) (funext₂ fun z s => ?_)
  rcases z with z | z
  · exact congrArg (Prog.bind · _) (a z)
  · exact congrArg (Prog.bind · _) (b z)
theorem host_right (x) (p : Prog (Links.Public ⊕ S.Z) (Two Links.Public.Ans S.V) β) (s) {g} (a : ∀ z, g (.inl (.inl z)) = .ask (.inl z) .ret)
    (b : ∀ z, g (.inr z) = .ask (.inr (.inl z)) .ret) : ((S.inside p).serve (wider (S'.host x)) s).via g = (·, s) <$> inLeft S S' p := by
  rw [inside, serve_via, via_serve, inLeft, ← serve_still]
  refine congrArg (p.serve · s) (funext₂ fun z s => ?_)
  rcases z with z | z
  · exact congrArg (Prog.bind · _) (a z)
  · exact congrArg (Prog.bind · _) (b z)
variable {S S'} (A : (S.both S').Adversary)
theorem run_both : ((S.both S').run A).Same (Strings.draw >>= fun x => sample (S.init x) >>= fun s => sample (S'.init x) >>= fun t =>
    (A x).serve ((S.both S').host x) (s, t)) :=
  .right _ fun _ => (Prog.Same.sample_bind _ _ _).trans (.right _ fun s => Prog.Same.sample_map _ (s, ·) _)
theorem chance_left : S.chance ((S.left S').run A) = (Env.random (laws Links.Public.dist (S.both S').ν)).Pr
    ((S.both S').run A >>= fun r => inLeft S S' (S.last r.1 r.2.1)) := by
  let g (x : Strings) : (y : Links.Public ⊕ S.Q ⊕ S'.Q) → S'.S → Prog ((Links.Public ⊕ S.Q) ⊕ S'.Z) (Two (Two Links.Public.Ans S.R) S'.V)
      (Two Links.Public.Ans (Two S.R S'.R) y × S'.S) := fun
    | .inl z, s => .ask (.inl (.inl z)) fun r => .ret (r, s) | .inr (.inl y), s => .ask (.inl (.inr y)) fun r => .ret (r, s)
    | .inr (.inr y), s => S'.inside (S'.answer x y s)
  have eq : (S.left S').host = fun y (u : Strings × S'.S) => (fun r => (r.1, u.1, r.2)) <$> g u.1 y u.2 :=
    funext₂ fun y _ => by rcases y with _ | _ | _ <;> rfl
  let j : (z : (Links.Public ⊕ S.Z) ⊕ S'.Z) → Prog (Links.Public ⊕ S.Z ⊕ S'.Z) (Two Links.Public.Ans (Two S.V S'.V))
      (Two (Two Links.Public.Ans S.V) S'.V z) := fun
    | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr z) => .ask (.inr (.inl z)) .ret | .inr z => .ask (.inr (.inr z)) .ret
  have inl {β : Type} (p : Prog (Links.Public ⊕ S.Z) (Two Links.Public.Ans S.V) β) : (up p).via j = inLeft S S' p :=
    (via_via ..).trans (congrArg p.via (funext fun | .inl _ => rfl | .inr _ => rfl))
  rw [S.chance_run S'.ν S'.init g A (B := (S.left S').run A) fun x => congrArg (aside _) (by
      rw [eq]; exact congrArg (Prog.draw _) (funext fun t => (congrArg (· >>= _) (serve_param g x (A x) t)).trans (bind_map_left ..))),
    ← pr_renamed (g := j) (laws Links.Public.dist (S.both S').ν) (Equiv.sumAssoc ..) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id)
      (Equiv.injective _) (by rintro ((_ | _) | _) <;> exact PMF.map_id _) (by rintro ((_ | _) | _) <;> rfl), (((run_both A).left _).pr _)]
  simp only [via_bind, draw_via, via_sample, LawfulMonad.bind_assoc, inl]
  refine congrArg _ (bind_congr fun x => bind_congr fun s => bind_congr fun t => ?_)
  rw [← serve_twice (fun t s => (s, t)) (g := g x) (h := fun y s => (wider (S.host x) y s).via j), bind_map_left, via_serve]
  rintro (z | y | y) t s
  · rfl
  · exact (_root_.map_bind _ ((up (S.answer x y s)).via j) _).trans (inl _ ▸ rfl)
  · rw [← via_serve]; exact (congrArg _ (host_left S S' x _ s (fun _ => rfl) fun _ => rfl)).trans (Functor.map_map ..)
theorem chance_right : S'.chance ((S.right S').run A) = (Env.random (laws Links.Public.dist (S.both S').ν)).Pr
    ((S.both S').run A >>= fun r => inRight S S' (S'.last r.1 r.2.2)) := by
  let g (x : Strings) : (y : Links.Public ⊕ S.Q ⊕ S'.Q) → S.S → Prog ((Links.Public ⊕ S'.Q) ⊕ S.Z) (Two (Two Links.Public.Ans S'.R) S.V)
      (Two Links.Public.Ans (Two S.R S'.R) y × S.S) := fun
    | .inl z, s => .ask (.inl (.inl z)) fun r => .ret (r, s) | .inr (.inr y), s => .ask (.inl (.inr y)) fun r => .ret (r, s)
    | .inr (.inl y), s => S.inside (S.answer x y s)
  have eq : (S.right S').host = fun y (u : Strings × S.S) => (fun r => (r.1, u.1, r.2)) <$> g u.1 y u.2 :=
    funext₂ fun y _ => by rcases y with _ | _ | _ <;> rfl
  let j : (z : (Links.Public ⊕ S'.Z) ⊕ S.Z) → Prog (Links.Public ⊕ S.Z ⊕ S'.Z) (Two Links.Public.Ans (Two S.V S'.V))
      (Two (Two Links.Public.Ans S'.V) S.V z) := fun
    | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr z) => .ask (.inr (.inr z)) .ret | .inr z => .ask (.inr (.inl z)) .ret
  have inl {β : Type} (p : Prog (Links.Public ⊕ S'.Z) (Two Links.Public.Ans S'.V) β) : (up p).via j = inRight S S' p :=
    (via_via ..).trans (congrArg p.via (funext fun | .inl _ => rfl | .inr _ => rfl))
  rw [S'.chance_run S.ν S.init g A (B := (S.right S').run A) fun x => congrArg (aside _) (by
      rw [eq]; exact congrArg (Prog.draw _) (funext fun t => (congrArg (· >>= _) (serve_param g x (A x) t)).trans (bind_map_left ..))),
    ← pr_renamed (g := j) (laws Links.Public.dist (S.both S').ν)
      (fun | .inl (.inl z) => .inl z | .inl (.inr z) => .inr (.inr z) | .inr z => .inr (.inl z))
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id)
      (by rintro ((_ | _) | _) ((_ | _) | _) e <;> cases e <;> rfl) (by rintro ((_ | _) | _) <;> exact PMF.map_id _)
      (by rintro ((_ | _) | _) <;> rfl), (((run_both A).left _).pr _)]
  simp only [via_bind, draw_via, via_sample, LawfulMonad.bind_assoc, inl]
  refine (Prog.Same.right _ fun x => (Prog.Same.sample_comm _ _ _).trans (.of_eq (bind_congr fun s => bind_congr fun t => ?_))).pr _
  rw [← serve_twice (fun s t => (s, t)) (g := g x) (h := fun y s => (wider (S'.host x) y s).via j), bind_map_left, via_serve]
  rintro (z | y | y) s t
  · rfl
  · rw [← via_serve]; exact (congrArg _ (host_right S S' x _ t (fun _ => rfl) fun _ => rfl)).trans (Functor.map_map ..)
  · exact (_root_.map_bind _ ((up (S'.answer x y t)).via j) _).trans (inl _ ▸ rfl)
theorem both_le : (S.both S').chance A ≤ S.chance ((S.left S').run A) + S'.chance ((S.right S').run A) := by
  let P := (S.both S').run A >>= fun r => inLeft S S' (S.last r.1 r.2.1) >>= fun p => inRight S S' (S'.last r.1 r.2.2) >>= fun p' => pure (p, p')
  have e : (S.both S').chance A = (Env.random (laws Links.Public.dist (S.both S').ν)).Pr ((fun t => t.1 ∨ t.2) <$> P) := by
    rw [chance, code_run]; simp only [P, _root_.map_bind, map_pure]
  refine e.trans_le ((Env.pr_le_add_of_imp _ P (B := Prod.fst) (C := Prod.snd) fun _ _ => id).trans_eq ?_)
  rw [chance_left, chance_right]; simp only [P, _root_.map_bind, map_pure]
  exact congrArg₂ _ (pr_lazy (lazy_right _ fun _ => lazy_after _ _)) (pr_lazy (lazy_right _ fun _ T => (lazy_before _ _ T)))
theorem all_le (l : List (System α)) : ∀ A, (all l).chance A ≤ total l A := by
  induction l with
  | nil =>
    refine fun A => le_of_eq ?_
    rw [chance, code_run]
    refine (pr_lazy (p' := pure False) fun T => (lazy_map (fun _ => False) _ T).trans (PMF.map_const ..)).trans ?_
    simp [Env.Pr, Env.law_pure, total]
  | cons S l ih => exact fun A => (both_le A).trans (add_le_add le_rfl (ih _))
end System
end Graupel.Keygen.Quantum
