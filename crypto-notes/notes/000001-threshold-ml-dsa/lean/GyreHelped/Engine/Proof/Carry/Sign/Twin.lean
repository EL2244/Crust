import GyreHelped.Engine.Proof.Carry.Sign.Sends
import GyreHelped.Engine.Proof.Hide.Runs
import GyreHelped.Engine.Proof.Correct
import GyreHelped.Engine.Proof.Circuit.Natural
import GyreHelped.Engine.Proof.Circuit.Counts
import GyreHelped.Engine.Proof.Carry.Link
/-! # A helper's step in a signing batch, on two tables

A step of a plan reads its node only through the node's kind, what it sends and what it deals (`stepPlan_congr`). A helper's plan of a
signing batch is the batch of the signing program (`signProg`), and stands at the same kind of node on any two tables. So a move of
its process is the same on two tables on which it sends and deals the same (`answer_congr`). -/
noncomputable section
namespace GyreHelped.Engine.SignLift
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {Q : Type} {R : Q → Type}

theorem list_eq_of_maps {α β : Type} {v v' : List (α × β)} (h1 : v.map (·.1) = v'.map (·.1)) (h2 : v.map (·.2) = v'.map (·.2)) :
    v = v' := by rw [← zip_unzip_map v, ← zip_unzip_map v', h1, h2]

/-- **A step reads its node through its kind, what it sends and what it deals.** -/
theorem stepPlan_congr {α β : Type} {c₀ : Plan κ Fq α} {c₀' : Plan κ Fq β} (mk : Marks p κ) (j : Fin p.M) {cv cv' : ℕ → ℕ → Fq}
    {sent sent' : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)} (mv : Move p L) (x : Proc p κ) (said : Log p)
    (hS : Hide.Same (c₀.run x.view) (c₀'.run x.view)) (hs : Hide.sends c₀ cv x.view = Hide.sends c₀' cv' x.view)
    (hd : ∀ nm r k c', c₀.run x.view = .deal r k c' → sent x.dealNamed.length nm ⟨r, k⟩ = sent' x.dealNamed.length nm ⟨r, k⟩) :
    stepPlan (Q := Q) (R := R) mk j cv sent (c₀.run x.view) mv x said = stepPlan mk j cv' sent' (c₀'.run x.view) mv x said := by
  unfold Hide.sends at hs
  generalize c₀.run x.view = c at hS hs hd
  generalize c₀'.run x.view = c' at hS hs
  unfold stepPlan
  dsimp only
  refine if_congr Iff.rfl rfl ?_
  cases c <;> cases c' <;> simp only [Hide.Same] at hS
  case deal.deal =>
    obtain ⟨rfl, rfl⟩ := hS
    cases mv <;> first | rfl | simp only [hd _ _ _ _ rfl]
  case show.show =>
    dsimp only at hs
    cases mv <;> first | rfl | simp only [hs, hS]
  case list.list =>
    obtain rfl := list_eq_of_maps hs hS
    cases mv <;> rfl
  case sealed.sealed =>
    obtain rfl := list_eq_of_maps hs hS
    cases mv <;> rfl
  case coin.coin =>
    subst hS
    cases mv <;> rfl
  all_goals cases mv <;> rfl

/-! ## The signing program -/

/-- The program of a signing batch of `B` groups under the matrix `A`. -/
def signProg (κ B : ℕ) (A : Mat) : Hide.Program κ :=
  ⟨fun S => Fin B → Circuit.Out κ S, fun f o b => (o b).map f, fun pub τ => Circuit.groups pub B A τ, B * Circuit.size κ,
    B * Circuit.shows κ⟩
theorem signProg_natural (κ B : ℕ) (A : Mat) : (signProg κ B A).Natural :=
  ⟨fun f pub τ => Circuit.natural κ B pub f A τ, fun pub τ τ₁ h => Circuit.reads κ B pub A τ τ₁ h⟩
theorem signProg_counted (κ B : ℕ) (A : Mat) : (signProg κ B A).Counted := fun pub τ => Circuit.counts κ B pub A τ

/-- A helper's plan of a natural program, read with no values, is the program's skeleton. -/
theorem at_map {g : Geometry} {P : Hide.Program g.κ} (hP : P.Natural) (j : Fin g.M) (τ τ' : ℕ → Fq) :
    (P.at g j τ τ').map (0 : Fq →ₗ[Fq] PUnit) (P.mapOut (0 : Fq →ₗ[Fq] PUnit)) = P.skeleton g := by
  unfold Hide.Program.at Hide.Program.skeleton
  rw [Check.natural g, hP.1]
  congr 1
theorem dealings_map {S S' α β : Type} (f : S → S') (h : α → β) (c : Plan κ S α) (V : List (Input κ)) :
    Hide.dealings (c.map f h) V = Hide.dealings c V := by
  have e : ∀ c : Plan κ S α, Hide.dealAt (c.map f h) = Hide.dealAt c := fun c => by cases c <;> rfl
  induction V generalizing c with
  | nil => exact e c
  | cons i V ih =>
    rw [dealings_cons, dealings_cons, e, ← ih]
    congr 2
    exact (Plan.run_map f h c [i])
theorem at_dealings {g : Geometry} {P : Hide.Program g.κ} (hP : P.Natural) (j : Fin g.M) (τ τ' : ℕ → Fq) (V : List (Input g.κ)) :
    Hide.dealings (P.at g j τ τ') V = Hide.dealings (P.skeleton g) V := by rw [← at_map hP j τ τ', dealings_map]
theorem at_skeleton {g : Geometry} {P : Hide.Program g.κ} (hP : P.Natural) (j : Fin g.M) (τ τ' : ℕ → Fq) (V : List (Input g.κ)) :
    (P.skeleton g).run V = ((P.at g j τ τ').run V).map (0 : Fq →ₗ[Fq] PUnit) (P.mapOut (0 : Fq →ₗ[Fq] PUnit)) := by
  rw [← at_map hP j τ τ', Plan.run_map]
theorem at_same {g : Geometry} {P : Hide.Program g.κ} (hP : P.Natural) (j j' : Fin g.M) (τ τ' τ₁ τ'₁ : ℕ → Fq) (V : List (Input g.κ)) :
    Hide.Same ((P.at g j τ τ').run V) ((P.at g j' τ₁ τ'₁).run V) :=
  Hide.same_of_map _ _ _ _ ((at_skeleton hP j τ τ' V).symm.trans (at_skeleton hP j' τ₁ τ'₁ V))

section Game
variable (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L)
/-- A helper's signing plan is the signing program's. -/
theorem signPlan_at (ω : Table p L) {y : Proc p p.κ} {j : Fin p.M} {ns : Fin p.M → Nonce p} (hj : y.party = .inl j)
    (hn : y.nonces = some ns) (V : List (Input p.κ)) : y.signPlan E ω V = (signProg p.κ y.task.val (E y.pk.1)).at p.toGeometry j
      (y.held ω (.inl (y.task, ns)) V 0).1 (y.held ω (.inl (y.task, ns)) V 1).1 :=
  Proc.signPlan_eq hj hn V

/-- A helper's signing plan stands at the same kind of node on any two tables. -/
theorem signAt_same (ω ω' : Table p L) {y : Proc p p.κ} {j : Fin p.M} {ns : Fin p.M → Nonce p} (hj : y.party = .inl j)
    (hn : y.nonces = some ns) (V : List (Input p.κ)) : Hide.Same (y.signAt E ω V) (y.signAt E ω' V) := by
  unfold Proc.signAt
  rw [signPlan_at E ω hj hn, signPlan_at E ω' hj hn]
  exact at_same (signProg_natural _ _ _) _ _ _ _ _ _ _

/-- **A move of a helper's process of a signing batch is the same on two tables on which it sends and deals the same.** -/
theorem answer_congr (plant : Plant p L) (ω ω' : Table p L) {s : State p L} {mv : Move p L} {n : ℕ} {y : Proc p p.κ} {j : Fin p.M}
    {ns : Fin p.M → Nonce p} (hmv : mv.proc = some (.inl n)) (hy : s.batches[n]? = some y) (hj : y.party = .inl j)
    (hn : y.nonces = some ns)
    (hs : Hide.sends (y.signPlan E ω y.view) (fun k => (y.held ω (.inl (y.task, ns)) y.view k).2) y.view =
      Hide.sends (y.signPlan E ω' y.view) (fun k => (y.held ω' (.inl (y.task, ns)) y.view k).2) y.view)
    (hd : ∀ nm r k c' i, y.signAt E ω y.view = .deal r k c' →
      Deal.sent p.toGeometry ⟨r, k⟩ (Proc.streams ω { y with dealNamed := y.dealNamed ++ [nm] } (.inl (y.task, ns))
        y.dealNamed.length) j i =
      Deal.sent p.toGeometry ⟨r, k⟩ (Proc.streams ω' { y with dealNamed := y.dealNamed ++ [nm] } (.inl (y.task, ns))
        y.dealNamed.length) j i) :
    answerWith (Q := Q) (R := R) H E sl plant ω mv s = answerWith H E sl plant ω' mv s := by
  have key : ∀ mv : Move p L, procStep (Q := Q) (R := R) E sl plant ω mv (.inl n) s = procStep E sl plant ω' mv (.inl n) s := by
    intro mv
    unfold procStep
    dsimp only
    rw [hy]
    dsimp only
    split
    · rename_i j' ns' hj' hn'
      obtain rfl : j' = j := Sum.inl.inj (hj'.symm.trans hj)
      obtain rfl : ns' = ns := Option.some.inj (hn'.symm.trans hn)
      refine congrArg _ ?_
      exact stepPlan_congr (c₀ := y.signPlan E ω y.view) (c₀' := y.signPlan E ω' y.view) _ j' mv y s.said
        (signAt_same E ω ω' hj hn y.view) hs fun nm r k c' h => List.map_congr_left fun i _ => hd nm r k c' i h
    · rfl
  cases mv <;> simp only [Move.proc, Option.some.injEq, reduceCtorEq] at hmv <;> subst hmv <;> exact key _
end Game
end GyreHelped.Engine.SignLift
