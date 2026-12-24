import RecursiveNode.LeafGlue
import RecursiveNode.WideJoined
/-! rows => the glue ties (tieP) on the words at the port columns. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf
theorem ck1_v {ρ : Env} {m t} : ∀ n a s k, V4 ρ (ck1 fT m t n a s k) = ck1 (fV ρ.c) (fun i => V4 ρ (m i)) t n a s (V4 ρ k)
  | 0, _, _, _ => fT_v ..
  | n + 1, _, _, _ => by simp only [ck1, ck1_v n, fT_v]
theorem tie_rows {Lg : Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {x : Ob} {T fd} (s : SatT Lg T x) {cd ct row p L} (k : CompiledCircuits.check T x.1.cap (tieS cd ct row) fd p L = true) :
    ∃ m, (p.port.map (·.2)).map x.2 = tieP (fV realC) (LedgerRules.ChainCircuits.encW LedgerRules.ChainCircuits.ByteBridge.IV) cd ct m n64 row := by
  obtain ⟨-, -, q⟩ := check_sat hL (fun _ _ => []) s.1 s.2.1 k s.2.2
  generalize hρ : L.env x.2 realC _ = ρ at q
  have r : realC = ρ.c := by rw [← hρ]; rfl
  have l : ∀ y : D Tm, y.l.map (Tm.v ρ) = (V4 ρ y).l := fun _ => rfl
  refine ⟨fun i => V4 ρ (v4 (4 * i)), q ▸ ?_⟩
  cases row <;> simp only [r, tieS, tieP, kwG, kdG, List.map_append, List.map_flatMap, List.flatMap_cons, List.flatMap_map, List.map_cons, l, fT_v, ck1_v, v4_cs, v_cs, ite_true, ite_false, Bool.false_eq_true, List.flatMap_nil, List.map_nil]
section
variable {f : Nat → Nat → Nat → Dg → Dg → Dg → Dg} {iv cd ct : Dg} {m m' : Nat → Dg}
abbrev Cl := Nat × Nat × Dg × Dg × Dg
/-- the compressions (counter, flags, chaining value, block) behind a chunk, kd, kw -/
def ckC (f : Nat → Nat → Nat → Dg → Dg → Dg → Dg) (m : Nat → Dg) (t : Nat) : Nat → Nat → Nat → Dg → List Cl
  | 0, a, s, k => [(t, s + 2, k, m a, m (a + 1))]
  | n + 1, a, s, k => (t, s, k, m a, m (a + 1)) :: ckC f m t n (a + 2) 0 (f t 64 s k (m a) (m (a + 1)))
variable (f iv cd ct m) in
def kwC : List Cl := (0, 10, ct, kdG f iv cd m 0, kdG f iv cd m 80) :: [0, 80].flatMap fun a => let x := ck1 f m 0 14 a 0 cd; let y := ck1 f m 1 15 (a + 30) 1 iv
  (0, 12, iv, f 0 64 4 iv x y, ck1 f m 2 8 (a + 62) 1 iv) :: (0, 4, iv, x, y) :: (ckC f m 0 14 a 0 cd ++ (ckC f m 1 15 (a + 30) 1 iv ++ ckC f m 2 8 (a + 62) 1 iv))
variable {C C' : List Cl} (inj : ∀ a ∈ C, ∀ b ∈ C', f a.1 64 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 = f b.1 64 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 → a = b)
include inj
theorem ck_inj {t} : ∀ n a s k k', ckC f m t n a s k ⊆ C → ckC f m' t n a s k' ⊆ C' → ck1 f m t n a s k = ck1 f m' t n a s k' → k = k' ∧ ∀ i, a ≤ i → i < a + 2 * n + 2 → m i = m' i
  | 0, a, _, _, _, p, q, e => by
    have := inj _ (p (.head _)) _ (q (.head _)) e; simp only [Prod.mk.injEq, true_and] at this
    exact ⟨this.1, fun i _ _ => by obtain rfl | rfl : i = a ∨ i = a + 1 := (by omega); exacts [this.2.1, this.2.2]⟩
  | n + 1, a, _, _, _, p, q, e => by
    have r := ck_inj n _ _ _ _ (List.cons_subset.1 p).2 (List.cons_subset.1 q).2 e
    have := inj _ (p (.head _)) _ (q (.head _)) r.1; simp only [Prod.mk.injEq, true_and] at this
    exact ⟨this.1, fun i _ _ => by obtain rfl | rfl | h : i = a ∨ i = a + 1 ∨ a + 2 ≤ i := (by omega); exacts [this.2.1, this.2.2, r.2 i h (by omega)]⟩
/-- one kw in lk and in ra (or at the checker): the same t1 words, off a collision of the compression among the listed calls -/
theorem kw_inj (p : kwC f iv cd ct m ⊆ C) (q : kwC f iv cd ct m' ⊆ C') (e : kwG f iv cd ct m = kwG f iv cd ct m') : ∀ i < 160, m i = m' i := by
  have h := inj _ (p (.head _)) _ (q (.head _)) e; simp only [Prod.mk.injEq, true_and] at h
  have kd : ∀ a ∈ [0, 80], kdG f iv cd m a = kdG f iv cd m' a → ∀ i, a ≤ i → i < a + 80 → m i = m' i := fun a u e i l r => by
    have p := List.cons_subset.1 fun _ z => p (.tail _ (List.mem_flatMap.2 ⟨a, u, z⟩)); have q := List.cons_subset.1 fun _ z => q (.tail _ (List.mem_flatMap.2 ⟨a, u, z⟩))
    simp only [List.cons_subset, List.append_subset] at p q
    have x := inj _ p.1 _ q.1 e; simp only [Prod.mk.injEq, true_and] at x
    have y := inj _ p.2.1 _ q.2.1 x.1; simp only [Prod.mk.injEq, true_and] at y
    obtain z | z | z : i < a + 30 ∨ a + 62 ≤ i ∨ a + 30 ≤ i ∧ i < a + 62 := by omega
    exacts [(ck_inj inj _ _ _ _ _ p.2.2.1 q.2.2.1 y.1).2 i l z, (ck_inj inj _ _ _ _ _ p.2.2.2.2 q.2.2.2.2 x.2).2 i z r, (ck_inj inj _ _ _ _ _ p.2.2.2.1 q.2.2.2.1 y.2).2 i z.1 z.2]
  exact fun i l => (Nat.lt_or_ge i 80).elim (kd 0 (.head _) h.1 i (Nat.zero_le _)) fun z => kd 80 (.tail _ (.head _)) h.2 i z l
end
#print axioms kw_inj
#print axioms tie_rows
end CompiledCircuits.FrameRows
