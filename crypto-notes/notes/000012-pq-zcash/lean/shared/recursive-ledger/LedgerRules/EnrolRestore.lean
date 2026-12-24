import LedgerRules.BranchRecord
import LedgerRules.DefaultMemoPages
/-! Every single account that the table's Enrol gives is one that the table's restore tries. -/
namespace LedgerRules.ChainCircuits.Table
variable {W : Type} [DecidableEq W] {o : Ops W} {Hs : Hist} {T0 T' : Table W} {P : Par}
theorem restore {KL sd br LZ lz i c en ch ms a n} (s : T0.rows ⊆ T'.rows) (le : T0.cap ≤ T'.cap)
    (e : T0.enrol o KL sd br LZ lz (.inl i) = some (c, en)) : ∃ b ∈ T0.at? br,
    n ∈ T'.credit o Hs P ch ms a (c.avk o b.d sd) (c.view o sd) → (i, n) ∈ T'.wallet o Hs KL sd P ch ms a := by
  obtain ⟨b, u, e⟩ := Option.bind_eq_some_iff.1 e
  have m := List.mem_of_find?_eq_some (Option.filter_eq_some_iff.1 u).1
  exact ⟨b, u, DefaultFormat.wallet_has (A := T'.tab) b.on e le (List.mem_map_of_mem (f := fun b => (KL b.alg, b.d)) (s m))⟩
/-- a release takes no credit away -/
theorem credit_mono {ch ms a au vr} (f : T'.Follows T0) : T0.credit o Hs P ch ms a au vr ⊆ T'.credit o Hs P ch ms a au vr := fun n h => by
  obtain ⟨⟨l, e⟩, m, _⟩ := f
  simp only [credit, DefaultFormat.credit, DefaultFormat.found, foundD, DefaultFormat.all, tab, ← e, m, List.mem_eraseDups, List.mem_map, List.mem_filter, List.map_append, List.flatMap_append, List.mem_append,
    List.flatMap_nil, List.append_nil, List.mem_flatMap] at h ⊢
  obtain ⟨g, ⟨u, v⟩, w⟩ := h
  exact ⟨g, ⟨u.imp_left fun ⟨b, p, y, q, z⟩ => ⟨b, p, y, q, .inl z⟩, v⟩, w⟩
/-- so what a card was credited under its own table, every later wallet holds -/
theorem restore_later {KL sd br LZ lz i c en ch ms a n} (f : T'.Follows T0) (e : T0.enrol o KL sd br LZ lz (.inl i) = some (c, en)) : ∃ b ∈ T0.at? br,
    n ∈ T0.credit o Hs P ch ms a (c.avk o b.d sd) (c.view o sd) → (i, n) ∈ T'.wallet o Hs KL sd P ch ms a :=
  (restore f.1.subset f.2.2.1 e).imp fun _ u => ⟨u.1, fun h => u.2 (credit_mono f h)⟩
/-- a roster that enrolled once enrols again, to the same card and tag: copies need no tags -/
theorem rejoin {KL sd br LZ lz Ro y} (f : T'.Follows T0) (e : T0.enrol o KL sd br LZ lz (.inr Ro) = some y) : T'.enrol o KL sd br LZ lz (.inr Ro) = some y := by
  obtain ⟨⟨l, p⟩, -, -, k, -⟩ := f
  have d : T'.dev = T0.dev ++ l.map (·.row) := by rw [dev, dev, ← p, List.map_append]
  have n := no_strand e (d ▸ (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k).1).2)
  obtain ⟨b, u, e⟩ := Option.bind_eq_some_iff.1 e
  refine Option.bind_eq_some_iff.2 ⟨b, Option.filter_eq_some_iff.2 ⟨by rw [← p, List.find?_append, (Option.filter_eq_some_iff.1 u).1]; rfl, k⟩, ?_⟩
  simp only [enrolK, enrolN, ChainCircuits.enrol, Roster.cks, b.on, List.all_cons, Bool.false_or, Bool.and_eq_true, Option.ite_none_right_eq_some, decide_eq_true_eq] at e ⊢
  obtain ⟨a, c, ⟨⟨⟨⟨⟨g, -⟩, i⟩, j⟩, m⟩, q⟩, ⟨⟩⟩ := e
  refine ⟨a, c, ⟨⟨⟨⟨⟨g, ?_⟩, i⟩, j⟩, m⟩, q⟩, rfl⟩
  rw [← d] at n; generalize T'.dev = v at n
  induction v with
  | nil => exact Nat.le_trans i j
  | cons x _ ih => exact Nat.le_min.2 ⟨n x (.head _), ih fun B w => n B (.tail _ w)⟩
end LedgerRules.ChainCircuits.Table
#print axioms LedgerRules.ChainCircuits.Table.restore_later
#print axioms LedgerRules.ChainCircuits.Table.rejoin
