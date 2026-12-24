import LedgerRules.RegistryClosedTest
import LedgerRules.RegistryRowsKey
/-! The test with the wide blocks: from rows under the key to Tree; no entry of a file lies below the zone. -/
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open LedgerRules.ChainCircuits LedgerRules.BackendDecider CompiledCircuits.FrameRows List Leaf
open CompiledCircuits.Cfg (Asg Lg)
variable (c : CompiledCircuits.Cfg) (z : Fs) (ct : ℕ → CarryBlocks.Ct)
/-- the reading keeps the frame's port columns -/
def kept (i : ℕ) : Bool := (pc (z.d.f i)).all fun x => x % 256 ≠ 167 ∧ (x % 256 < 188 ∨ 193 ≤ x % 256) ∧ (z.d.xb i (x / 256) = true → (x % 256 < 180 ∨ 184 ≤ x % 256) ∧ x % 256 < 240)
def recWide (key : W4) : Bool := recOk c z key && (blkW z.k z.b z.d.xb ct && [16, 17, 18].all (kept z))
def rdL (l : List (ℕ × Asg)) : List (ℕ × Asg) := l.map fun x => (x.1, rdR z.d.xb ct x.1 x.2)
/-- Tree on the committed tables themselves -/
def TreeR (l : List (ℕ × Asg)) (G : Lg) (y : Dg) : Prop := (∀ x ∈ l, (x.1 ∈ ids ∧ Real z.k z.b x.1 x.2) ∧ (x.1 = 1 ∨ x.1 = 5 → Logs G x.2)) ∧ Links (l.map (ob c z.b z.d.f true)) ∧ ∃ w, (65, w) ∈ l ∧ y = d4 w 169
variable {c z ct}
theorem links_rd (h : [16, 17, 18].all (kept z) = true) : ∀ {l}, Links (map (ob c z.b z.d.f true) l) → Links ((rdL z ct l).map (ob c z.b z.d.f true))
  | [], _ => trivial
  | ⟨i, w⟩ :: l, k => ⟨fun _ s m => by
    have e : (pc (z.d.f i)).map (rdR z.d.xb ct i w) = (pc (z.d.f i)).map w := map_congr_left fun x u => by
      unfold rdR; split; swap; rfl
      next n => exact CarryBlocks.rdW_same (of_decide_eq_true (all_eq_true.1 (all_eq_true.1 h i (by simp only [wide, decide_eq_true_eq] at n; simp only [mem_cons, not_mem_nil]; omega)) x u))
    obtain ⟨_, u, rfl⟩ := k.1 rfl s ((congrArg (fun u => s ∈ FrameRows.ten (drop 4 u)) e).mp m); obtain ⟨y, v, rfl⟩ := mem_map.1 u
    exact ⟨_, mem_map_of_mem (mem_map_of_mem v), by simp (disch := omega) only [ob, d4, rdR_pub]⟩, links_rd h k.2⟩
theorem TreeR.tree {key l G y} (t : recWide c z ct key = true) (r : TreeR c z l G y) : recOk c z key = true ∧ Tree c z (rdL z ct l) G y :=
  have ⟨a, e⟩ := Bool.and_eq_true_iff.1 t; have ⟨o, e⟩ := Bool.and_eq_true_iff.1 e
  ⟨a, forall_mem_map.2 fun ⟨_, _⟩ m => have u := r.1 _ m; ⟨⟨u.1.1, u.1.2.rows (parts a).2.1 o⟩, fun q => by rcases q with rfl | rfl; exacts [u.2 (.inl rfl), u.2 (.inr rfl)]⟩, links_rd e r.2.1,
    r.2.2.imp fun _ u => ⟨mem_map.2 ⟨_, u.1, rfl⟩, u.2⟩⟩
theorem ptr_le {f : ℕ → ℕ} {n r} (h : ∀ r < n, r = 0 ∨ f r ≤ f (r + 1)) (l : r < n) : f (r + 1) ≤ f n := by
  induction l with | refl => exact .refl | step l ih => exact (ih fun j u => h j (by omega)).trans ((h _ (Nat.lt_succ_self _)).resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt l)))
attribute [local irreducible] offs wd in
/-- every entry that rowC reads lies in a block from the zone's end (word 1) up to word 2, at a word from 166 on -/
theorem zone {s : Sp} (h : s.okShape = true) : ∀ q < 64, let o := (offs s.b)[q]!; ∀ r < wd s.b o, ∀ i < wd s.b (o + 2 + r), let x := wd s.b (o + 2 + wd s.b o + 4 * i); wd s.b 1 ≤ x / 256 ∧ x / 256 < wd s.b 2 ∧ 166 ≤ x % 256 := by
  intro q l o r a i e x
  have p := fun (u : ∀ r < wd s.b o, r = 0 ∨ wd s.b (o + 1 + r) ≤ wd s.b (o + 2 + r)) (v : wd s.b (o + 1) = if wd s.b o = 0 then 0 else wd s.b (o + 1 + wd s.b o)) => show i < wd s.b (o + 1) by
    rw [v, ite_eq_right (by omega)]; exact e.trans_le (by have y : ∀ r, o + 2 + r = o + 1 + (r + 1) := fun _ => by omega
                                                          rw [y]; exact ptr_le (f := fun r => wd s.b (o + 1 + r)) (fun r l => y r ▸ u r l) a)
  unfold Sp.okShape at h; split at h <;> simp only [Sp.ok, Bool.and_eq_true, all_eq_true, mem_range, decide_eq_true_eq, cons.injEq] at h
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, b1, b2, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, g⟩, -⟩ := h; have g := g q l; have := g.2 i (p g.1.1 g.1.2); simp only [x, o]; omega
  · obtain ⟨⟨⟨⟨⟨⟨⟨-, b1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, g⟩ := h; have g := g q l; have := g.2 i (p g.1.1 g.1.2); simp only [x, o]; omega
#print axioms TreeR.tree
#print axioms zone
end CompiledCircuits.DerivationTables
