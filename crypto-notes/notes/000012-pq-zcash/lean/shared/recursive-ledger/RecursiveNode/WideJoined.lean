import RecursiveNode.WideParts
import RecursiveNode.JoinedDerivation
/-! Wide ids joined. SatT: the block premise is asked of an assignment that meets the KEPT rows (for wide blocks: the real one with columns 188-192 cleared); the wide block matrices are not read. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness
variable {Lg : Calls} {I : Inst} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {x : Ob} {T : Array RowChecker.Row} {fd : RowChecker.Row → Nat}
variable (Lg T) in
def SatT (x : Ob) : Prop := x.2 168 = 1#64 ∧ (∀ i < x.1.cap, BK Lg (blk x.2 i)) ∧ ∀ r ∈ T, r.Holds x.2
theorem tableF_holds {b f g w} (s : (glueC b).Sat w) : ∀ r ∈ tableF b f g, r.Holds w := fun r m => tableC_holds s r (by
  simp only [tableF, tableC, List.mem_toArray, List.mem_cons, List.mem_flatMap, List.mem_filter] at m ⊢; exact m.imp_right fun ⟨⟨a, p, q⟩, _⟩ => ⟨a, p.1, q⟩)
theorem grpFlat (w : Nat → K) : ∀ l : List (D Nat), grp ((l.flatMap D.l).map w) = l.map (mapD w)
  | [] => rfl
  | _ :: l => congrArg (_ :: ·) (grpFlat w l)
theorem slotFlatMap {f g : Nat → Dg} {a b : Nat → K} : ∀ (l : List Nat) i (h : i < l.length), ((l.flatMap fun o => (f o).l ++ (g o).l ++ [a o, b o]).drop (10 * i)).take 4 = (f l[i]).l
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => slotFlatMap l i (Nat.lt_of_succ_lt_succ h)
variable (s : SatT Lg T x)
include hL s
theorem relT {R : Rel Ck} (hN : R.Natural) {pc a} (k : R.checkT I.cv T fd x.1.cap pc a = true) : R.Holds I.o (wit a.2 decW x.2) (decW (d4 x.2 169)) ((grp (pc.map x.2)).map decW) := by
  simp only [Rel.checkT, Bool.and_eq_true, beq_iff_eq] at k
  have z := k.1 ▸ check_sat hL (extH I.o decW encW) s.1 s.2.1 k.2 s.2.2
  exact wit_eq a.2 x.2 realC _ ▸ (stm_iff (ρ := a.2.env x.2 realC _) hN I.real rfl (by simpa using (congrArg List.length z.2.2).symm)).1 z
theorem frmW {n} (k : CompiledCircuits.check T x.1.cap (stmW x.1.g n) fd x.1.p x.1.L = true) (l : 16 < x.1.g.n) : Frm x n ∧ ∀ o ∈ x.1.g.ks, x.σ o 0 ∈ x.1.g.ids.getD (o / 1000 - 1) [] := by
  obtain ⟨z, u, q⟩ := check_sat hL (fun _ _ => []) s.1 s.2.1 k s.2.2
  rw [Frm, kx, ite_eq_right (by omega), Kd.F, show x.σ = fun o i => (x.1.L.env x.2 realC fun _ _ => []).v (o + i) from rfl]
  generalize hρ : x.1.L.env x.2 realC _ = ρ at z u q
  have c : realC = ρ.c := by rw [← hρ]; rfl
  simp only [stmW, List.cons_append, List.forall_mem_cons, List.forall_mem_flatMap, zip, v4, D.l, List.nil_append, xr_v] at z
  obtain ⟨-, a0, a1, a2, a3, z⟩ := z
  refine ⟨⟨?_, .inl (D.ext a0 a1 a2 a3), q ▸ ?_⟩, fun o m => pick_v _ _ _ _ _ (List.Subset.refl _) (z o m).2.2.2.2 (.inl ⟨rfl, rfl⟩)⟩
  · rw [c, ← kh_v]; simp only [Nat.zero_add]; exact D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl)
  · simp only [c, stmW, stmK, List.map_append, List.map_flatMap, ← kx_v]; rfl
/-- wr, wc -/
theorem wide_app2 {P Hs sg lk rr d alg ns k m n e y u t p q a} (f : Frm x ns) (b : x.1.pub) (j : x.1.g.kids = k) (c : m = 0 ∨ m = k ∧ 0 < k ∧ 0 < n)
    (h : wideC P I.cv T fd x.1.cap k m n e x.1.F y u t p q a = true) : ∃ r, (∀ y w, .baseStep (.s y w) ∉ r) ∧ App2 I P Hs sg lk rr d alg x r := by
  simp only [wideC, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  let V := fun c => decW (mapD x.2 c)
  have h2 := relT hL s (tp_nat k) h2; have h4 := relT hL s (fn_nat m) h4
  rw [grpFlat, List.map_map, List.map_cons, List.map_map] at h2; rw [List.map_append, List.map_take, f.2.2] at h4
  obtain ⟨r, z, w⟩ := wide_ok (P := P) (vk := fun i => wit (a i).2 decW x.2) (Hs := Hs) (sg := sg) (lk := lk) (rr := rr) (d := d) (alg := alg) (r := fun i => decW (d4 (x.σ (1000 * i)) 6)) (t := V ∘ t) (p := V ∘ p) (q := V ∘ q) (x := V y) (u := V u) (z := decW (d4 (x.σ 0) 300)) c
    (fun i m => by
      have := relT hL s (kd_nat P) (h1 i m); have m := List.mem_range'_1.1 m; obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [List.map_append, List.map_append, List.map_take, List.map_drop, f.2.2, show 10 * (i + 1) - 6 = 10 * i + 4 by omega] at this
      have e := slotFlatMap (f := fun o => d4 (x.σ o) 6) (g := fun o => kx (fV realC) 0 (ln ns o) (x.σ o) x.1.g.ka) (a := (x.σ · 0)) (b := (x.σ · 1)) x.1.g.ks i (by simp [Cfg.ks]; omega)
      rw [show List.drop (10 * i + 4) _ = _ from rfl] at this; erw [e] at this; simp only [Cfg.ks, List.getElem_map, List.getElem_range] at this; rw [Nat.mul_succ]; exact this)
    h2 (fun i m => relT hL s (sl_nat n e) (h3 i (List.mem_range.2 m))) (by
      refine ⟨h4.1, h4.2.1, h4.2.2.trans (congrArg (_ :: ·) ?_)⟩
      refine (congrArg _ (grpFlat _ _)).trans ?_
      split <;> simp only [List.map_cons, List.map_nil, List.map_flatMap] <;> rfl)
  exact ⟨r, z, fun us v h => w us v fun i m => have m := List.mem_range'_1.1 m; h b (1000 * i) (List.mem_map.2 ⟨i - 1, List.mem_range.2 (by omega), by omega⟩)⟩
#print axioms frmW
#print axioms wide_app2
#print axioms tableF_holds
end CompiledCircuits.FrameRows
