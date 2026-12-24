import Refine.Seed.Witness.Bodies
import Refine.Seed.Proof.Bridge.Code
/-! # Laws on the digests of heads and tables, for the crate's own hashes -/
noncomputable section
namespace Refine.Seed.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Witness Proof

theorem digests (base : varve_keys.Ext) : ∃ D, @DigestsAre (Hash.withBodies base).toExt D := by
  obtain ⟨-, -, -, ⟨-, -, -, t4, t5, t6, t7⟩, -⟩ := Hash.claim
  let _ := Hash.withBodies base
  refine ⟨⟨calls.node, calls.leaf, calls.root, calls.capsules⟩, fun l r => ?_, fun r u b => ?_, fun b t => ?_, fun b => ?_⟩ <;>
    simp only [calls, da_eq, sl_eq, num_eq]
  exacts [reads (t6 ..) _ _, reads (t5 ..) _ _, reads (t7 ..) _ _, reads (t4 _) _ _]

/-- With the crate's own hashes, `head_id` returns on each well-formed head, and so on each head read from bytes. `Table::root`
returns on each table that `Table::new` builds on a well-formed head and rows, and on each table read from bytes. -/
theorem returns (base : varve_keys.Ext) (st : setup.Setup) (hs : SetupOk st) : letI := (Hash.withBodies base).toExt
    (∀ hd, HeadOk st hd → Ends (table.head_id hd)) ∧
    (∀ b, table.Head.from_bytes st b ⦃ r => ∀ hd ∈ r, Ends (table.head_id hd) ⦄) ∧
    (∀ hd c (rows : alloc.vec.Vec table.Row), HeadOk st hd → rows.length ≤ 2 ^ 30 → (∀ rw ∈ rows.val, RowOk st hd rw) →
      table.Table.new hd c rows ⦃ t => Ends (table.Table.root t) ⦄) ∧
    ∀ root (b : Slice U8), 2 * b.length ≤ Usize.max →
      table.Table.from_bytes st root b ⦃ r => ∀ t ∈ r, Ends (table.head_id t.head) ∧ Ends (table.Table.root t) ⦄ := by
  obtain ⟨D, hD⟩ := digests base
  let _ := (Hash.withBodies base).toExt
  have id (hd) (h : HeadOk st hd) : Ends (table.head_id hd) :=
    let ⟨_, e, _⟩ := Parse.head_id_of hD hs h; e ▸ (spec_ok _).2 trivial
  have root (t : table.Table) (l) (h : HeadOk st t.head) (e : t.tree.val.map dig = nodesOf D.node l) : Ends (table.Table.root t) := by
    obtain ⟨-, d, -, -, p, -, -, c, r⟩ := h
    obtain ⟨v, hv, -⟩ := spec_imp_exists (Parse.head_to_bytes t.head (fun j m => ⟨(d j m).1, (d j m).2.trans hs.2.1⟩)
      (fun j m => ⟨(p j m).1, (p j m).2.trans hs.2.1⟩) (fun x m => (r x m).trans (by norm_num)) (by omega))
    have n := congrArg List.length e
    rw [List.length_map, nodesOf, List.length_map, List.length_range, widthOf] at n
    have := Nat.one_le_two_pow (n := Nat.clog 2 l.length)
    exact ends (Trees.root_spec hD t v (by show 2 ≤ t.tree.val.length; omega) hv)
  have pack {hd rw} (h : HeadOk st hd) (r : RowOk st hd rw) : Packable rw := ⟨r.2.2.1, by
    have := Trees.leafLen_le (rows_mean.2 st hd hs h) rw.u.val
    rw [show rw.values.length = leafLen st hd rw.u.val by simp [r.2.2.2, leafLen, ownLen], packedLen]; scalar_tac⟩
  refine ⟨id, fun b => spec_mono (Parse.head_from_bytes st b hs) fun r h hd m => id hd (h.2 hd m).2,
    fun hd c rows h n p => spec_mono (Trees.table_new_spec hD hd c rows n fun rw m => pack h (p rw m)) fun t e => root t _ (e.1 ▸ h) e.2.2.2, fun rt b n => ?_⟩
  obtain ⟨r, e, a⟩ := spec_imp_exists (Bridge.Proof.accepted_bytes D hD st rt b hs n)
  have p := Parse.table_from_bytes D hD st rt b hs n
  rw [e] at p ⊢
  exact (spec_ok _).2 fun t m => ⟨id _ (a t m).1, root t _ (a t m).1 (((spec_ok _).1 p).2 t m).2.2⟩
end Refine.Seed.Laws
