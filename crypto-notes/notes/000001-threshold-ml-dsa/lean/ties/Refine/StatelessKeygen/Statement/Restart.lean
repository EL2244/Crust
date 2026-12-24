import Refine.StatelessKeygen.Statement.RoundTrip
/-!
# A restart takes back the party's own disk

The claim is on the specification alone. Some collision of G' always exists, so each exception below names a short list of
inputs that the disk, the state and the request hold, among which two have one value. A step that ends again on other replies
with the same kd can leave final signatures on two keys, and a later state need not show it. So the claim on restore is for
calm runs, and the first step that is not calm shows a collision.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical

/-- The version, names and signatures have the lengths that Laws gives, and the party's own signatures verify, which Laws does
not give. -/
structure Calls.Sound (C : Calls) (j : ℕ) (u : Purpose) (sk : Bytes) : Prop where
  rules : C.rules < 2 ^ 32
  names : ∀ k, k.length = 1952 → (C.nameOf k).length = 64
  signs : ∀ x, ∀ s ∈ C.sign sk u.ids[j]! x, s.length = 3309 ∧ C.verify u.ids[j]! x s
/-- One call on any bytes. -/
def Setting.Next (E : Setting) (p p' : Party) : Prop :=
  ∃ x, p' = (E.answer p x).2 ∨ p' = (E.finish p x).2 ∨ p' = (E.nameCoordinator p x).2
/-- The final state keeps ρ and t. -/
def Calm (p p' : Party) : Prop := ∀ f ∈ p.final, ∀ f' ∈ p'.final, f'.ρ = f.ρ ∧ f'.t = f.t
/-- The states of party j, through steps in the relation R. -/
inductive Reached (C : Calls) (j : ℕ) (u : Purpose) (sk : Bytes) (R : Party → Party → Prop) : Party → Prop
  | new {fresh p} : C.drawn j u sk 0 fresh = .ok p → Reached C j u sk R p
  | redraw {d fresh p} : C.redraw j u sk d fresh = .ok p → Reached C j u sk R p
  | afterLoss {x p} : C.afterLoss j u sk x = .ok p → Reached C j u sk R p
  | restore {x p} : C.restore j u sk x = .ok p → Reached C j u sk R p
  | next {p p'} : Reached C j u sk R p → (C.env u).Next p p' → R p p' → Reached C j u sk R p'

/-- The replies that the request x and the state p' after it hold: those of the view, with t of the final state, and those of
each Repair in x. -/
def offered (x : Bytes) (p' : Party) : List (List (List Fq)) :=
  (p'.view.bind fun v => p'.final.map fun f => [v.o₁.getD [], v.o₂, v.o₃, f.t]).toList ++
    ((Request.read x).elim [] (·.stepList)).filterMap fun | .repair _ _ _ r _ _ => some r | _ => none

namespace Setting
variable (E : Setting)
/-- The replies r on the list Λ give kd, ρ and t of f. -/
def EndsOn (Λ : Bytes) (r : List (List Fq)) (f : Final) : Prop :=
  RepliesFit r ∧ f.kd = E.kd Λ r ∧ f.ρ = rhoOf (r[2]!.drop 5635) ∧ f.t = r[3]!
/-- The purpose and the input of link k of the chain from the replies to kd: four views, then kd. -/
def input (Λ : Bytes) (r : List (List Fq)) (k : ℕ) : String × Bytes :=
  let U := (r.take k).foldl E.nextView (E.firstView (E.kd0 Λ))
  if k < 4 then ("key-view", U ++ code r[k]!) else ("kd", E.kd0 Λ ++ U)
/-- At one link, the chains of r and r' give G' two inputs with one value. -/
def ChainsCollide (Λ : Bytes) (r r' : List (List Fq)) : Prop := ∃ k ≤ 4, (E.input Λ r k).2 ≠ (E.input Λ r' k).2 ∧
  E.G (E.input Λ r k).1 (E.input Λ r k).2 = E.G (E.input Λ r' k).1 (E.input Λ r' k).2
/-- The disk holds two sets about one party that differ and have one hash. -/
def SetsCollide (p : Party) : Prop := ∃ f ∈ p.final, ∃ l ∈ p.disk.last, ∃ W g g', ∃ x ∈ l.sets W g, ∃ y ∈ l.sets W g',
  x.1 ≠ y.1 ∧ E.setHash f.kd p.disk.me W x.1 = E.setHash f.kd p.disk.me W y.1
end Setting

/-- **Restarts.** -/
structure Restarts : Prop where
  /-- After a calm run, restore on the party's disk gives the same disk, and a final state with the same kd, ρ and t. -/
  back : ∀ (C : Calls) j u sk p, C.Sound j u sk → Reached C j u sk Calm p → (C.env u).SetsCollide p ∨
    ∃ p', C.restore j u sk (C.diskBytes p.disk) = .ok p' ∧ p'.disk = p.disk ∧
      p'.final.map (fun f => (f.kd, f.ρ, f.t)) = p.final.map fun f => (f.kd, f.ρ, f.t)
  /-- After a calm run, the published key is the one of the final state, from which the stored keys are written. -/
  one : ∀ (C : Calls) j u sk p, C.Sound j u sk → Reached C j u sk Calm p →
    p.published.map (fun x => (x.kd, x.ρ, x.t)) = p.final.map fun f => (f.kd, f.ρ, f.t)
  /-- After a calm run, finish and name_coordinator are calm. An answer to x is calm, or it ends on replies that x and the new
  state hold, whose chain to kd collides with the chain of the replies on the disk. -/
  shown : ∀ (C : Calls) j u sk p x, C.Sound j u sk → Reached C j u sk Calm p → let E := C.env u
    Calm p (E.finish p x).2 ∧ Calm p (E.nameCoordinator p x).2 ∧ (Calm p (E.answer p x).2 ∨
      ∃ m ∈ p.disk.commits, ∃ l ∈ p.disk.last, ∃ f ∈ (E.answer p x).2.final, ∃ r ∈ offered x (E.answer p x).2,
        E.EndsOn (E.lambda m.1) r f ∧ E.ChainsCollide (E.lambda m.1) l.replies r)

end Refine.StatelessKeygen
