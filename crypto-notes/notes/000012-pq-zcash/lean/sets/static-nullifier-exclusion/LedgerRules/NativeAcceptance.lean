import LedgerRules.PrunedValidatorRefines
/-! Every chain that is valid with the unpruned set is accepted by the pruned validator with no items, so QReach's rules are satisfiable wherever CReach's are. -/
set_option linter.deprecated false
namespace Link
open TowerField Leaf
variable {C : CEnv} {c : Nat}
structure NoItems (C : CEnv) (t : Nat) (x : Shd) (L : List Dg) : Prop where
  z : x.F = 0 ∧ x.root = ClearedLeafRows.Zl C.G ∧ x.base = 0
  win : x.win.map (·.1) = L
  kept : ∀ h, h % 8 = 0 → h < t → t ≤ h + 64 → (ClearedLeafRows.Zl C.G, 0, h) ∈ x.kept
def ceZ (C : CEnv) : CE := ⟨none, ClearedLeafRows.Zl C.G, ClearedLeafRows.Zl C.G, 0, 0, .isZ, .isZ⟩
theorem cells_q {q : CQ} {t : CTx} {k} (h : ∀ a, (ClearedLeafRows.Zl C.G, 0, t.h) ∈ (q a).kept) : ∀ i l, t.Cells C k i l → QCells C c q t k (fun _ => ceZ C) i l
  | _, [], _ => trivial
  | i, _ :: l, ⟨⟨a1, a2, a3⟩, b, r⟩ => ⟨⟨a1, a2, a3.trans (congrFun (Hstmt_par C _ _) _)⟩, b, ⟨h _, rfl⟩, ⟨h _, rfl⟩, cells_q h _ l r⟩
theorem NoItems.close {t x L} (I : NoItems C t x L) : NoItems C (t + 1) (x.close t) L := by
  obtain ⟨⟨z1, z2, z3⟩, w, kp⟩ := I
  have e : leastF x.F (x.close t).kept = 0 := by have := (least_le x.F (x.close t).kept).1; omega
  refine ⟨⟨z1, z2, e⟩, ?_, fun h h1 h2 h3 => ?_⟩
  · show (x.win.drop (leastF x.F (x.close t).kept - _)).map _ = _
    rw [e, Nat.zero_sub]; exact w
  · refine List.mem_filter.2 ⟨?_, by simpa using h3⟩
    by_cases y : h = t
    · rw [if_pos (y ▸ h1), z1, z2, y]; exact List.mem_cons_self
    · have := kp h h1 (by omega) (by omega)
      split
      · exact List.mem_cons_of_mem _ this
      · exact this
theorem native_accepted {s l} (r : CReach C s l) : ∃ q B, QReach C c s q l B ∧ ∀ a, NoItems C s.ctx.length (q a) (logOf c a s.filed) := by
  induction r with
  | init => exact ⟨_, _, .init, fun _ => ⟨⟨rfl, rfl, rfl⟩, rfl, fun _ _ h => by cases h⟩⟩
  | @step s _ e _ k f ih =>
    obtain ⟨q, B, R, I⟩ := ih
    cases e with
    | openOnly a b => exact ⟨_, _, .openOnly a b R k, I⟩
    | tx t =>
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
      refine ⟨_, _, .tx t (fun _ => ceZ C) R ⟨k1, k2, k3, k4, k5, cells_q (fun a => (I a).kept _ k2 (by omega) k3) _ _ k6⟩
        ⟨f.1, fun x m => ⟨(f.2 x m).1, fun z => (f.2 x m).2 (List.mem_filter.1 ((I _).win ▸ z)).1⟩⟩, fun a => ⟨(I a).z, ?_, (I a).kept⟩⟩
      simp [(I a).win, logOf, capply, Function.comp_def]
    | close m x lay b cl =>
      refine ⟨_, _, .close m x lay b cl R k, fun a => ?_⟩
      simp only [capply, List.length_append, List.length_singleton]; exact (I a).close
end Link
#print axioms Link.native_accepted
