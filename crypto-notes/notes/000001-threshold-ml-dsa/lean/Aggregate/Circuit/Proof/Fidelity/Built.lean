import Aggregate.Circuit.Proof.Fidelity.InnerWords
import Aggregate.Circuit.Proof.Fidelity.ShownRead
import Aggregate.Circuit.Statement.Fidelity.Calls
import Aggregate.Circuit.Statement.Fidelity.Pinned
open Aggregate.Iop.Events Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim

open Classical Finset

namespace Aggregate.Iop.Fidelity.Built

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.Pinned Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Placement
open Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries
open Aggregate.Iop.Fields (K E4)

attribute [local irreducible] System.whole

theorem root7_length {R α β : Type} [Add R] [Mul R] (O : Ops R) (D : Dims) (S : Stack) (v f s) :
    (outerRows (α := α) (β := β) O D S v f s).1.1.length = D.k := by
  obtain ⟨t, e⟩ : ∃ t, (outerRows (α := α) (β := β) O D S v f s).1.1 =
    (seq (fun i => do flush O; innerRows O D v i) (List.range D.k) t).1 := ⟨_, rfl⟩
  have h : ∀ {ι γ : Type} (g : ι → M R γ) (l : List ι) (t), (seq g l t).1.length = l.length := by
    intro ι γ g l
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => exact fun t => congrArg (· + 1) (ih _)
  rw [e, h, List.length_range]

theorem whole_length {β : Type} (y : Shown.System β) : y.whole.1.1.length = y.pinned.k := by
  unfold System.whole; exact root7_length ..

theorem table_eq {Nw : ℕ} (F G : Fixed Nw) : (KeyLists.each F).table = (KeyLists.each G).table := by
  unfold KeyLists.each; rfl

theorem names_built {Nw : ℕ} (X : Model K Q) (F : Fixed Nw) : names (built X F) = names F := by
  unfold names built; rfl

theorem built_fields {Nw : ℕ} (X : Model K Q) (G : Fixed Nw) :
    (built X G).absent = G.absent ∧ (built X G).eA = G.eA :=
  have a : ∀ (G : Fixed Nw) c d, let F : Fixed Nw := { G with root := c, dig := d }
      F.absent = G.absent ∧ F.eA = G.eA := fun _ _ _ => ⟨rfl, rfl⟩
  a G _ _

theorem digest_of {β : Type} {ys : List (Shown.System β)} {A : List (Oracle.Cell Shown.sorts)} {s : Shown.sorts.Salt}
    {w : List Word} (hs : List.ofFn s = inK w) {ρ : MsgList} (h1 : ∀ m ∈ ρ, m.length ≤ 207)
    (h2 : ρ.length ≤ 4096) {Nw : ℕ} (F : Fixed Nw)
    (hA : Cell.hash s (base doms).msgLab ((base doms).code (texts ρ)) ∈ A) :
    digOf (Shown.game ys doms) (asked limbs A) s (base doms).msgLab ((base doms).code (texts ρ)) =
      some fun i => Fields.word ((built limbs F).dig w (code ρ) i).val := by
  have e : (fun j : Fin 7 => Fields.word (w.getD j 0).val) = s := funext fun j => by
    have := congrArg (fun l => l.getD j 0) hs
    rw [inK, getD_word] at this
    rw [← this, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have len := code_length ρ h1
  have c : ((base doms).code (texts ρ)).1 = (code ρ).map fun w => Fields.word w.toNat := by
    show (input _).1 = _
    rw [End.texts_val ρ h1, input_val (by rw [List.length_map]; omega)]
  rw [digOf, asked, if_pos hA, Option.map_some]
  refine congrArg some (funext fun i => ?_)
  show (if i.val < 7 then hashT limbs (Shown.wide s) doms.msgList (Fields.word 1) ((base doms).code (texts ρ)).1 i
    else 0) = Fields.word (Ran.num _ % 2 ^ 64)
  rw [if_pos i.2, Nat.mod_eq_of_lt (num_lt _), word_num, c, e, hashed,
    List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]

theorem witness_of {Nw : ℕ} (G : Fixed Nw) (sol : Solver) :
    let F := KeyLists.pinned G (KeyLists.each G) sol
    ∀ com (z : KeyLists.Bundle (KeyLists.each F)), Passes F (KeyLists.each F) com z →
      (sysOf F z.cls (stmtFor F (KeyLists.each F) com z.cls z.nm z.acc)).Witness z.W := by
  intro F com z hp
  obtain ⟨-, -, hs, ⟨a, b, c', d'⟩, -⟩ := hp
  exact ⟨a, ⟨b, c', fun i hi => (hs i hi).trans (getD_word _ i).symm⟩, d'⟩

end Aggregate.Iop.Fidelity.Built
