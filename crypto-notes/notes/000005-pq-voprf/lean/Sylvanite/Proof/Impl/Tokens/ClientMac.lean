import Sylvanite.Proof.Impl.Tokens.ClientRel
import Sylvanite.Proof.Impl.Tokens.Mac
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Spec.Tokens.Stored
import Sylvanite.Proof.Math.Tokens.MacRom
import Sylvanite.Proof.Math.Tokens.Once
import Sylvanite.Proof.Math.Tokens.Base64
import Meta.Num
/-!
Lemmas for the stored-records game for the code: the model object `mobj` after a list of moves, its relation
`after_rel` to the code's run, and the length of `pd`.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client Final.Model
set_option linter.unusedSectionVars false

noncomputable def mobj (c : accept.Config) : List Runs.Move → MObj
  | [] => {}
  | x :: l => (mobj c l).move (cfgV c) (moveOf (mobj c l).act x)

theorem after_rel {c} (hc : accept.config_ok c = .ok true) (l) : ∃ o, Runs.after c l = some o ∧ Rel c o (mobj c l) := by
  induction l with
  | nil => exact ⟨_, rfl, rel_init hc rfl⟩
  | cons x l ih =>
    obtain ⟨o, e, r⟩ := ih
    obtain ⟨n, e', r'⟩ := r.move x
    exact ⟨n, by simp [Runs.after, e, e'], r'⟩

theorem length_pd (k) : (pd k).length = num(digestBytes) := by
  obtain ⟨a, -, h⟩ := WP.spec_imp_exists (c_parameters (U16.ofNatCore (k % 65536) (Nat.mod_lt _ (by decide))))
  have e : pd (U16.ofNatCore (k % 65536) (Nat.mod_lt _ (by decide))).val = pd k := by
    unfold pd; congr 3; exact UScalar.eq_of_val_eq (Nat.mod_mod _ _)
  rw [← e, ← h, List.length_flatMap]
  simp [length_be']

end Sylvanite.Impl.Tok.Cl
