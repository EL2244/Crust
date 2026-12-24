import Common.Tools.Law
import Graupel.Proof.IdealKeygen.Opened.Plan
import Graupel.Proof.Tamper.Through
open Common.Hop Graupel.Proof
/-! # Graupel after the ideal key generation, first online round: the calls of the reduction to the PRF, and the order of the counts -/
noncomputable section
namespace Graupel.IdealKeygen.Opened
open Classical Finset Function Common Common.Threshold
open Common (Sends)
open Graupel.Proof.Whole (Pays)
open Graupel.Tamper (Short mm mb)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
attribute [local irreducible] Short

theorem pays_toPrf {d e : ℕ} : Pays (toPrf F T N C) (fun _ => e) d
    (Sum.elim (Sum.elim (fun x => if x.isOracle then d else 8960 * d + 14504 * e) fun _ => 0) fun _ => 0) (d * 3) (d * 4) := by
  have p := Tamper.pays_toPrf F T N C (d := d) (e := e) .opened
  unfold toPrf
  refine pays_drawn p (fun i => Whole.costs_map (p.first i)) ?_
  exact fun _ _ _ _ _ => trivial
theorem profile_toPrf : (toPrf F T N C).Profile (isOracle F T N) (fun _ => false) fun _ => 1 :=
  profile_drawn (Tamper.profile_toPrf F T N C .opened)
theorem asks_prf (M : ℕ) (sends : Sends (isOracle F T N) A M) : Asks ((toPrf F T N C).run A ()) (2 ^ 14 * (M + 2)) :=
  Hop.Pass.sends_layer (profile_toPrf F T N C) ((pays_toPrf F T N C (d := 0) (e := 1)).own (k := 2 ^ 14) sends
    (by rintro ((x | _) | _) hx; exacts [(if_neg hx).trans_le (by norm_num), Nat.zero_le _, Nat.zero_le _])
    (by rintro (_ | _) <;> simp) (by omega)) ()
theorem earlier : Earlier := fun E F T N C A => by
  let p := opening F T N C >>= fun y => (A y.1).serve (answer F T N C fun _ _ _ _ _ => True) (false, (false, y.2), []) >>= fun r =>
    (·, r) <$> (model F T N).valid r.2.2.1.2.2.log 4 r.1
  have a : forge F T N C A = (Env.random Oracle.dist).Pr
      ((fun x => x.2.2.2.1.1 ∧ Short x.2.2.2.1.2.1 ∧ x.1 ∧ Unsigned F T N .opened x.2.2.2.1.2.2.log x.2.1) <$> p) := by
    unfold forge
    refine congrArg (Env.random Oracle.dist).Pr (Eq.symm ((mb ..).trans (bind_congr fun y => (mb ..).trans
      (bind_congr fun r => (mm ..).trans (Eq.symm ?_)))))
    exact mm ..
  have b : IdealKeygen.forge F T N C (fun _ _ _ _ _ => True) A = (Env.random Oracle.dist).Pr
      ((fun x => x.2.2.2.1.1 ∧ Short x.2.2.2.1.2.1 ∧ x.1 ∧ ∀ y z, (model F T N).New x.2.2.2.1.2.2.log
        (Graupel.Release.Released F T N x.2.2.2.2 x.2.2.2.1.2.2.log y z) true 4 x.2.1) <$> p) := by
    unfold IdealKeygen.forge
    refine congrArg (Env.random Oracle.dist).Pr (Eq.symm ((mb ..).trans (bind_congr fun y => (mb ..).trans
      (bind_congr fun r => (mm ..).trans (Eq.symm ?_)))))
    exact mm ..
  rw [a, b]
  refine Env.pr_mono_map _ _ fun _ _ => .imp_right (.imp_right (.imp_right ?_))
  have up {l} {w : Log (scheme F T N)} {y z c r} (u : Graupel.Release.Released F T N l w y z c r) : w.Released y.1 c r :=
    let ⟨⟨_, run, _, _, a, b, _⟩, _⟩ := u; ⟨c, rfl, run, a, b⟩
  exact fun h y z k l ⟨r, a, enough, all, exact⟩ => h y.1 k l ⟨r, a, enough.trans (card_le_card fun c m =>
    mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left up))), fun c m z => up (all c m z), exact⟩
end Graupel.IdealKeygen.Opened
