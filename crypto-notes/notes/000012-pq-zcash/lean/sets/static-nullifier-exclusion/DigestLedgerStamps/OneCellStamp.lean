import DigestLedgerStamps.StampValidator
/-! Stamp is satisfiable for plain cells: a one-cell stamp passes, and its only exceptional case on the map is a preimage of zero (the simulation trapdoor). Zl != Z on "main" and "test". -/
namespace Link
open TowerField Leaf
variable {C : CEnv} {c : Nat}
theorem Zl_main (k g d i a) : ClearedLeafRows.Zl ⟨"main", k, g, d, i, a⟩ ≠ Z ∧ ClearedLeafRows.Zl ⟨"test", k, g, d, i, a⟩ ≠ Z := by
  have e : ∀ n, ClearedLeafRows.Zl ⟨n, k, g, d, i, a⟩ = ClearedLeafRows.Zl ⟨n, 0, 0, 0, 0, fun _ => 0⟩ := fun n => by unfold ClearedLeafRows.Zl ClearedLeafRows.hL Cell.H Cell.kd; rfl
  rw [e, e]; exact ⟨by decide +kernel, Zl_test⟩
theorem one_cell {q t k x rt0 rt1 F0 F1 u0 u1} (e : x.x' = t.stmt C k 0 x) (a : QCells C c q t k (fun _ => ⟨none, rt0, rt1, F0, F1, .raw u0, .raw u1⟩) 0 [x]) :
    Stamp C (.leaf x.x'.l) (.cell x) ∧ PCells C c (.leaf x.x'.l) (.cell x) q t k (fun _ => ⟨none, rt0, rt1, F0, F1, .raw u0, .raw u1⟩) 0 [x] ∧
    (MapEsc C (.leaf x.x'.l) (.cell x) → ev C.G (tdQ x.u) = Z) := by
  obtain ⟨⟨a0, a1, a2⟩, b, p, r, -⟩ := a
  refine ⟨⟨⟨a0, a1⟩, by rw [← e] at a2; exact a2.symm, List.forall_mem_singleton.2 (show 40 ≠ 8 by omega)⟩, ⟨⟨by rw [← e]; exact .head _, fun y h => ?_⟩, b, p, r, trivial⟩, ?_⟩
  · cases List.mem_singleton.1 (List.mem_of_find?_eq_some h); rfl
  · rintro (⟨m, h, n, g, z⟩ | ⟨m, -, z⟩ | ⟨s, h, z⟩ | z)
    · exact absurd ((List.mem_singleton.1 h).trans (List.mem_singleton.1 g).symm) z.1
    · cases z
    · cases List.mem_singleton.1 h; exact z
    · cases z
end Link
#print axioms Link.Zl_main
#print axioms Link.one_cell
