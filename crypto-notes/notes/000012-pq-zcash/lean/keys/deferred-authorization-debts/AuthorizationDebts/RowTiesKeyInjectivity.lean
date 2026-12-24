import AuthorizationDebts.GateAlgebraRelations
import RecursiveNode.GlueTies
/-! rows of lk and ra => ak, kd, f are tied to the regions' input words; one kd names one t1, one ak one (kap, h). -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf
theorem tieW_rows {Lg : Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {x : Ob} {T fd} (s : SatT Lg T x) {ca cd row p L} (k : CompiledCircuits.check T x.1.cap (tieZ ca cd row) fd p L = true) :
    ∃ m, (p.port.map (·.2)).map x.2 = tieW (fV realC) (LedgerRules.ChainCircuits.encW LedgerRules.ChainCircuits.ByteBridge.IV) ca cd m n64 row := by
  obtain ⟨-, -, q⟩ := check_sat hL (fun _ _ => []) s.1 s.2.1 k s.2.2
  generalize hρ : L.env x.2 realC _ = ρ at q
  have r : realC = ρ.c := by rw [← hρ]; rfl
  have l : ∀ y : D Tm, y.l.map (Tm.v ρ) = (V4 ρ y).l := fun _ => rfl
  refine ⟨fun i => V4 ρ (v4 (4 * i)), q ▸ ?_⟩
  cases row <;> simp only [r, tieZ, tieW, akG, kdG, List.map_append, List.map_flatMap, List.flatMap_append, List.cons_append, List.flatMap_cons, List.flatMap_map, List.map_cons, l, fT_v, ck1_v, v4_cs, v_cs, ite_true, ite_false, Bool.false_eq_true, List.flatMap_nil, List.map_nil]
variable {f : Nat → Nat → Nat → Dg → Dg → Dg → Dg} {iv c : Dg} {m m' : Nat → Dg}
variable (f iv c m) in
def kdC : List Cl := let x := ck1 f m 0 14 0 0 c; let y := ck1 f m 1 15 30 1 iv
  (0, 12, iv, f 0 64 4 iv x y, ck1 f m 2 8 62 1 iv) :: (0, 4, iv, x, y) :: (ckC f m 0 14 0 0 c ++ (ckC f m 1 15 30 1 iv ++ ckC f m 2 8 62 1 iv))
variable (f iv c m) in
def akC : List Cl := let x := ck1 f m 0 14 80 0 c; let y := ck1 f m 1 15 110 1 iv; let z := ck1 f m 2 15 142 1 iv; let u := ck1 f m 3 1 174 1 iv
  (0, 12, iv, f 0 64 4 iv x y, f 0 64 4 iv z u) :: (0, 4, iv, x, y) :: (0, 4, iv, z, u) :: (ckC f m 0 14 80 0 c ++ (ckC f m 1 15 110 1 iv ++ (ckC f m 2 15 142 1 iv ++ ckC f m 3 1 174 1 iv)))
variable {C C' : List Cl} (inj : ∀ a ∈ C, ∀ b ∈ C', f a.1 64 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 = f b.1 64 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 → a = b)
include inj
theorem kd_inj (p : kdC f iv c m ⊆ C) (q : kdC f iv c m' ⊆ C') (e : kdG f iv c m 0 = kdG f iv c m' 0) : ∀ i < 80, m i = m' i := fun i r => by
  simp only [kdC, List.cons_subset, List.append_subset] at p q
  have x := inj _ p.1 _ q.1 e; simp only [Prod.mk.injEq, true_and] at x
  have y := inj _ p.2.1 _ q.2.1 x.1; simp only [Prod.mk.injEq, true_and] at y
  obtain z | z | z : i < 30 ∨ 62 ≤ i ∨ 30 ≤ i ∧ i < 62 := by omega
  exacts [(ck_inj inj _ _ _ _ _ p.2.2.1 q.2.2.1 y.1).2 i (Nat.zero_le _) z, (ck_inj inj _ _ _ _ _ p.2.2.2.2 q.2.2.2.2 x.2).2 i z r, (ck_inj inj _ _ _ _ _ p.2.2.2.1 q.2.2.2.1 y.2).2 i z.1 z.2]
theorem ak_inj (p : akC f iv c m ⊆ C) (q : akC f iv c m' ⊆ C') (e : akG f iv c m = akG f iv c m') : ∀ i, 80 ≤ i → i < 178 → m i = m' i := fun i l r => by
  simp only [akC, List.cons_subset, List.append_subset] at p q
  have x := inj _ p.1 _ q.1 e; simp only [Prod.mk.injEq, true_and] at x
  have y := inj _ p.2.1 _ q.2.1 x.1; have u := inj _ p.2.2.1 _ q.2.2.1 x.2; simp only [Prod.mk.injEq, true_and] at y u
  obtain z | z | z | z : i < 110 ∨ 174 ≤ i ∨ 110 ≤ i ∧ i < 142 ∨ 142 ≤ i ∧ i < 174 := by omega
  exacts [(ck_inj inj _ _ _ _ _ p.2.2.2.1 q.2.2.2.1 y.1).2 i l z, (ck_inj inj _ _ _ _ _ p.2.2.2.2.2.2 q.2.2.2.2.2.2 u.2).2 i z r,
    (ck_inj inj _ _ _ _ _ p.2.2.2.2.1 q.2.2.2.2.1 y.2).2 i z.1 z.2, (ck_inj inj _ _ _ _ _ p.2.2.2.2.2.1 q.2.2.2.2.2.1 u.1).2 i z.1 z.2]
#print axioms tieW_rows
#print axioms kd_inj
#print axioms ak_inj
end CompiledCircuits.FrameRows
