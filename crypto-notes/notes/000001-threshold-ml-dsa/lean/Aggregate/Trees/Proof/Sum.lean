import Aggregate.Built.Witness.Playable
import Aggregate.Trees.Proof.Bounds
import Aggregate.Trees.Proof.Top
import Aggregate.Trees.Statement.Sum
/-! # The sum at the tree game, and a control on registration: proofs -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Form Digest.Family Fips204
open Aggregate.Iop.KeyLists (Addr addr)

theorem Proof.atTreeGame : AtTreeGame := by
  intro F J f b U n B lose hf hn aim solver
  have h := Proof.onDemand F J f b U n B hn
  have law : pointwise.Lawful := lawful_of (Streams.pointwise source Addr) (Streams.carries source Addr).2.2.2.1 _ _ _
  refine ⟨h.1.trans (add_le_add_right (sum_le_sum fun u _ => add_le_add_right (Proof.enters F J f b hf lose _) _) _),
    fun u => ⟨fun t L hB => ⟨h.2 t L u hB, ((Lazy.same Addr U pointwise named B law (form_local _ _ _ _) (aim u) (· = u)
      (Relation (fixed F f) J) u).2 t L hB).2⟩, fun m hm => (Lazy.Proof.counts (P := pointwise) B (aim u) (· = u) m).1 hm u,
      fun c hc => ((Lazy.Proof.counts (P := pointwise) B (aim u) (· = u) c).2 hc).2⟩⟩

theorem some_pair : ∃ x : source.X, (source.read x).isSome := by
  have gen (n : ℕ) : ((List.ofFn fun _ : Fin n => (0 : Fin (2 ^ 48)).val % 2 ^ 46).filter (· < Digest.P)).length = n := by
    rw [List.ofFn_const, List.filter_replicate_of_pos (by decide), List.length_replicate]
  have some (n m : ℕ) (h : m ≤ n) : (valuesOf m fun _ : Fin n => 0).isSome := by
    rw [valuesOf, if_neg (by rw [keptIn, gen]; omega), Option.isSome_some]
  have read (x : Draws 8600) : (source.read x).isSome = (valuesOf 8192 x).isSome := by
    simp only [source, Streams.pairs, Option.isSome_map]
  exact ⟨_, (read _).trans (some 8600 8192 (by norm_num))⟩

theorem Proof.admits : Admits := by
  intro F₀ J f b F
  have gen (c : Witness.VerifyCase) (h : c.Gives ml65 c.msg true) : ∃ M, verifyInternal ml65 real .least c.pk M c.sig = some true := by
    rw [Witness.VerifyCase.Gives, verify] at h
    split_ifs at h
    · cases h
    obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    exact ⟨_, h1⟩
  obtain ⟨M, hv⟩ := gen Witness.verify65 (Witness.verifies_spec (.inr (.inl rfl)) Witness.verify65_check)
  generalize Witness.verify65.pk = pk, Witness.verify65.sig = sig at hv ⊢
  have parts : pk.length = 1952 ∧ ∃ A, expandA ml65 real .least (pkDecode ml65 pk).1 = some A := by
    simp only [verifyInternal, verifyMu, bind, pure] at hv
    split_ifs at hv with hl
    · cases hv
    refine ⟨(not_not.1 (not_or.1 hl).1).trans (by decide +kernel), ?_⟩
    split at hv
    · exact (Option.bind_eq_some_iff.1 hv).imp fun A a => a.1
    · cases hv
  obtain ⟨len, A, hA⟩ := parts
  obtain ⟨x, hx⟩ := some_pair
  refine ⟨⟨fun _ => x, ⟨[(pk, 1)], 0, build F (fun _ => x) [] 0, [], []⟩, rfl,
    ⟨.inl List.mem_cons_self, by simp, by simp [keys], fun k hk => ?_⟩⟩, fun _ _ h => ?_⟩
  · obtain rfl : k = pk := by simpa [keys] using hk
    exact ⟨len, hx, .least, by rw [hA]; rfl⟩
  · exact h.1.elim List.not_mem_nil List.not_mem_nil

end Aggregate.Tree
