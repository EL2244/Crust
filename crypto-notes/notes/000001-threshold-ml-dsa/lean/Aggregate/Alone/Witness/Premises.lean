import Aggregate.Alone.Statement
import Aggregate.Circuit.Proof.Fidelity.ModShownInner
import Aggregate.Circuit.Proof.Fidelity.TreeFollows
import Aggregate.Proof.Lazy
import Aggregate.Proof.Moduli
import Aggregate.Statement.QuantumKeys
import Common.Hops.Proof.Eval
import Common.Ladder.Proof.Law
import Common.Regularity.Proof.Ring
import Common.Threshold.Proof.Fixed
import Common.Tools.GaussMeasure
import Common.Tools.Same
import Fips204.Proof.Number
import Fips204.Proof.Ring
import Quantum.Extract.Proof.CellsBase
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Shown Aggregate.Iop.MessageClaim

/-! # The inner proof alone: the premises can be met -/

noncomputable section
namespace Aggregate.Alone
open Classical Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Mod Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End
open Aggregate.Iop.Fidelity.Shown (System sorts)
open Aggregate.Iop.Fields (K)

/-- The hash has finitely many inputs and outputs. Some list names exactly the three classes, and the list of the built
outer systems names no other class. -/
def Premises : Prop :=
  Finite (Cell sorts) ∧ Finite sorts.Val ∧
    (∃ ys : List (Shown.System Unit), Reads ys) ∧
    ∀ name file, ∀ y ∈ systems name file, ∃ c ∈ classes, y.kind = kind c

theorem finite_msg : Finite sorts.Msg := by
  have : Finite {b : List K // b.length = 16} := (List.finite_length_eq K 16).to_subtype
  have : Finite {r : List {b : List K // b.length = 16} // r.length < 2 ^ 16} := (List.finite_length_lt _ _).to_subtype
  refine Finite.of_surjective (fun r : {r : List {b : List K // b.length = 16} // r.length < 2 ^ 16} =>
    (⟨r.1.map (·.1), by simpa using r.2, fun b hb => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hb; exact a.2⟩ : sorts.Msg)) fun m => ?_
  exact ⟨⟨m.1.attach.map fun b => ⟨b.1, m.2.2 _ b.2⟩, by simpa using m.2.1⟩, Subtype.ext (by simp)⟩

theorem premises : Premises := by
  have := finite_msg
  have : Finite sorts.Ws := (List.finite_length_lt K _).to_subtype
  refine ⟨?_, inferInstance, ⟨classes.map fun c => ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, [], ∅⟩, kind c, 0,
    fun _ _ _ => pure ⟨[], [], [], [], ()⟩, fun _ _ _ => ⟨0, [], [], fun _ => [], Ran.started limbs 0 0 [] [], [],
      ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩⟩, fun y hy => ?_, fun c hc => ⟨_, List.mem_map_of_mem hc, rfl⟩⟩, fun name file y hy => ?_⟩
  · exact Finite.of_surjective
      (fun x : (sorts.Salt × sorts.Lab × sorts.Ws) ⊕ (sorts.Salt × sorts.Tag × sorts.Msg) ⊕ (sorts.CV × sorts.Msg) =>
        match x with
        | .inl w => (.hash w.1 w.2.1 w.2.2 : Cell sorts)
        | .inr (.inl s) => .start ⟨s.1, s.2.1, s.2.2⟩
        | .inr (.inr p) => .step p.1 p.2) fun c => match c with
      | .hash s l w => ⟨.inl (s, l, w), rfl⟩
      | .start ⟨a, b, c⟩ => ⟨.inr (.inl (a, b, c)), rfl⟩
      | .step k m => ⟨.inr (.inr (k, m)), rfl⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    exact ⟨c, hc, rfl⟩
  · obtain ⟨b, -, e⟩ := List.mem_filterMap.1 hy
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨c, hc, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨c, List.mem_of_find?_eq_some hc, rfl⟩

/-- The check is the one that the outer circuit forces. Take a run of an inner verifier that the circuit's rows give
(`InnerShown`), on the statement's class, salt, commitment, signers, messages and digest, with its claims true. Then the
check passes on it. -/
theorem passes_of_circuit {β : Type} {ys : List (Shown.System β)} {y : Shown.System β} {D : Compressed.DB (Cell sorts) sorts.Val} {x : Claim}
    {π : Proof} {com bm dg : List K} {t : Ran.Run} (hk : y.kind = kind x.tree.x)
    (s : Fidelity.InnerShown ys doms y D x.tree.salt (Fields.word x.keys.length :: com) bm dg t π.chain (π.rows.lookup ·))
    (hb : y.kind.cls.indices bm = x.signers) (hw : ∀ i, (head y.kind.cls bm t.s t.clear).words i.val = x.words i)
    (hn : (Fidelity.game ys doms).Named D π.chain.start [Shown.texts x.messages]) {u} (hu : D π.chain.last = some u)
    (hm : MM y.kind.cls.pins.n (Scheme.word ((Shown.texts x.messages).map Subtype.val)) t.left.zo t.left.zc =
      t.left.Mv)
    (hc : ∀ i < 5, ClaimFold.Holds (entrySum y.pinned.MU y.pinned.M y.pinned.key)
      (claim y.pinned.MU y.pinned.M y.pinned.Cz y.kind.cls.pins.n 0 t.left i)) : Passes ys x π com D := by
  refine ⟨s.salt, hk ▸ s.kind, hk ▸ s.com, ?_, fun i => ?_, hk ▸ s.cuts, s.linked, s.runs, hn, s.hashed, u, hu,
    s.accepts u hu _ hm hc _ _ fun _ _ h => h⟩
  · rw [← hk, s.head]; exact hb
  · rw [← hk, s.head]; exact hw i

end Aggregate.Alone
