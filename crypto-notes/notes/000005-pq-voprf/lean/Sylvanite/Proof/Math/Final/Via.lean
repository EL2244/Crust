import Sylvanite.Spec.Lemmas.Math.Final.Via
import Sylvanite.Proof.Math.Final.Core
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Protocol.Bytes.Strings
/-! Runs in the random-oracle model on strings and typed queries. -/
namespace Sylvanite.Final
open Bridge _root_.Sylvanite.Comp

/-- A program with no effect of its own, as a program over the hash oracle. -/
def plain {Q : Type} {R : Q → Type} : ∀ q : Empty ⊕ Q, Comp Q R (SumR Empty.elim R q)
  | .inl e => e.elim
  | .inr q => ask q

variable {S : Suite} {Z : Seeding S} (β : Bridge Bytes Block Z.Q Z.R) {α : Type}

/-- A game in `romT` as a program over strings and typed queries. -/
def flat (c : (romT β).Prog α) : Comp (Bytes ⊕ Z.Q) (SumR (RB Bytes Block) Z.R) α :=
  Comp.subst (Q := Empty ⊕ (Bytes ⊕ Z.Q)) (R := SumR Empty.elim (SumR (RB Bytes Block) Z.R)) plain c

@[simp] theorem flat_pure (a : α) : flat β (.pure a) = .pure a := rfl
@[simp] theorem flat_coin (p : PMF α) : flat β (coin p) = coin p := rfl
@[simp] theorem flat_bind {γ} (c : (romT β).Prog α) (f : α → (romT β).Prog γ) :
    flat β (c >>= f) = flat β c >>= fun a => flat β (f a) := subst_bind ..
@[simp] theorem flat_map {γ} (f : α → γ) (c : (romT β).Prog α) :
    flat β (f <$> c) = f <$> flat β c := subst_map ..
@[simp] theorem flat_hon (c : Comp (Bytes ⊕ Z.Q) (SumR (RB Bytes Block) Z.R) α) :
    flat β (Model.hon c) = c := (subst_subst ..).trans (subst_ask_id c)

theorem romT_run (c : (romT β).Prog α) : (romT β).run c =
    (((flat β c).subst β.lower).run (ro (unif (RB Bytes Block))) []).map Prod.fst := by
  refine (PMF.pure_bind ..).trans (congrArg _ (Eq.symm ?_))
  refine (congrArg (Comp.run _ · _) (subst_subst ..)).trans ((run_subst ..).trans ?_)
  congr 1
  funext q s
  rcases q with e | q
  · exact e.elim
  · exact congrArg (Comp.run _ · _) (subst_ask ..)

/-- The same run over typed oracles, with the strings simulated. -/
theorem romT_typed (c : (romT β).Prog α) : (romT β).run c =
    ((Prod.fst <$> (flat β c).sim β.raise ([], [])).run Z.rom Z.noLogs).map Prod.fst := by
  rw [romT_run, β.law, ← Seeding.run_rom, run_map, PMF.map_comp]; rfl

theorem flat_qbound {c : (romT β).Prog α} {n}
    (h : c.Cost (Sum.elim (romT β).cost fun _ => 1) n) : (flat β c).QBound n := by
  refine Cost.subst ?_ h
  rintro (e | q)
  · exact e.elim
  · exact Cost.ask _

end Sylvanite.Final
