import AuthorizationDebts.NaturalRelationsYieldSteps
import RecursiveNode.PlainLeafRows
/-! Checked dumps and a finite list of satisfying assignments give a derivation of the steps St, children typed by id. Premises left: bk, the links, and what the regions and the row file say (X). -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.RecursiveRows.WideDebts
variable (Lg : Calls) (I : Inst) (P : LedgerRules.ChainCircuits.Par) (Hs : Hist) (d : Nat) (alg : U) (X : WideDebts.Box W4) (κ : K → Nat)
/-- r = the steps read off x; its root is at header word j; κ = kind of an id -/
def AppDebt (x : Ob) (j : Nat) (r : List (WideDebts.St W4)) : Prop := ∀ us, WideDebts.valid I.o P Hs d alg X us → (x.1.pub → ∀ o ∈ x.1.g.ks, decW (d4 (x.σ o) 6) ∈ roots I.o P us (κ (x.σ o 0))) →
  WideDebts.valid I.o P Hs d alg X (r ++ us) ∧ decW (d4 (x.σ 0) j) ∈ roots I.o P (r ++ us) (κ x.1.g.id)
/-- k is a preimage of (t0, t1), the target of the simulation trapdoor (Feige, Lapidot and Shamir): F(k) = (t0, t1). The target is a public constant, and nobody generates a preimage. -/
def tfB (kt t0 t1 : Dg) (k : W4) : Prop := realC 0 (n64 (33 + 2 ^ 32 * 27)) (encW k) kt ⟨255, 0, 0, 0⟩ = (t0, t1)
variable {Lg I P Hs d alg X κ} {x : Ob}
local notation "AP" => AppDebt I P Hs d alg X κ x
theorem oneDebt {j} {s : WideDebts.St W4} (i : κ x.1.g.id = s.kind) (e : decW (d4 (x.σ 0) j) = s.root I.o P) (h : ∀ kn : Nat → List W4, (x.1.pub → ∀ o ∈ x.1.g.ks, decW (d4 (x.σ o) 6) ∈ kn (κ (x.σ o 0))) → s.ok I.o P Hs d alg X kn) : AP j [s] :=
  fun _ v k => ⟨Bool.and_eq_true_iff.2 ⟨h _ k, v⟩, e ▸ List.mem_map_of_mem (List.mem_filter.2 ⟨.head _, beq_iff_eq.2 i.symm⟩)⟩
/-- V leaves (v_app2, val_app2) carry over -/
theorem v_appDebt {sg lk rr y w} (i : κ x.1.g.id = 0) (n : x.1.pub → x.1.g.ks = []) (a : App2 I P Hs sg lk rr d alg x [.baseStep (.v y w)]) : AP 300 [.baseStep (.v y w)] :=
  have a := a [] rfl fun b _ m => nomatch n b ▸ m; oneDebt i (List.mem_singleton.1 a.2) fun _ _ => (Bool.and_eq_true_iff.1 a.1).1
theorem nodeZero {g y rs} (i : κ x.1.g.id = 0) (t : ∀ o ∈ x.1.g.ks, κ (x.σ o 0) = 0) (b : x.1.pub) (o : y.ok I.o P g rs)
    (e : decW (d4 (x.σ 0) 300) :: x.1.g.ks.map (fun o => decW (d4 (x.σ o) 6)) = (Step.n g rs y).root I.o :: rs) : AP 300 [.baseStep (.n g rs y)] :=
  oneDebt i (List.cons.inj e).1 fun _ h => Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 ((List.cons.inj e).2 ▸ List.forall_mem_map.2 fun o m => List.contains_iff_mem.2 (t o m ▸ h b o m)), o⟩
variable (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi))
include hL
/-- the frame names the id and lists the ids of each child -/
theorem idsDebt {n} (s : x.Sat Lg) (k : checkK x.1.g n x.1.b x.1.cap x.1.p x.1.L = true) : x.2 173 = x.1.g.id ∧ ∀ o ∈ x.1.g.ks, x.σ o 0 ∈ x.1.g.ids.getD (o / 1000 - 1) [] :=
  have h := frame_rowsK hL s.1 s.2.1 s.2.2 k; ⟨h.2.1, fun o m => (h.2.2.2.2.2.2.1 o m).2.2⟩
theorem frmM {n fd} (s : x.Sat Lg) (k : CompiledCircuits.check (tableC x.1.b) x.1.cap (stmM x.1.g n) fd x.1.p x.1.L = true) (l : 16 < x.1.g.n) :
    Frm x n ∧ x.2 173 = x.1.g.id ∧ ∀ o ∈ x.1.g.ks, x.σ o 0 ∈ x.1.g.ids.getD (o / 1000 - 1) [] ∧ d4 (x.σ o) 2 = d4 (x.σ 0) 2 := by
  obtain ⟨z, u, q⟩ := check_sat hL (fun _ _ => []) s.1 s.2.1 k (tableC_holds s.2.2)
  rw [Frm, kx, ite_eq_right (by omega), Ob.Hit, Kd.F, show x.σ = fun o i => (x.1.L.env x.2 realC fun _ _ => []).v (o + i) from rfl]
  generalize hρ : x.1.L.env x.2 realC _ = ρ at z u q
  rw [show realC = ρ.c by rw [← hρ]; rfl]
  simp only [stmM, stm, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap, zip, v4, D.l, List.nil_append, List.zipIdx_cons, List.map_cons, xr_v] at z
  obtain ⟨z0, -, -, ⟨y, -⟩, z⟩ := z
  have h := kh_v (ρ := ρ) x.1.g.n 0 x.1.g.ka; simp only [Nat.zero_add] at h ⊢
  refine ⟨⟨h ▸ D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl), ?_, q ▸ ?_⟩, (u 4 _ rfl).trans z0, fun j m => ?_⟩
  · split at y <;> simp only [List.forall_mem_cons, xr_v] at y
    case isFalse => exact .inl (D.ext y.1 y.2.1 y.2.2.1 y.2.2.2.1)
    obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, b4, b5, b6, b7, -⟩ := y
    by_cases e : ρ.v 304 = 1
    · have e : (ap (.bit 304) []).v ρ = 1 := by simp [v_ap, sem, e]
      have f := fun {x y} h => (xr_v x y).1 (gate_v _ _ h e)
      exact .inr (Prod.ext (D.ext (f b0) (f b1) (f b2) (f b3)) (D.ext (f b4) (f b5) (f b6) (f b7)))
    · have e : (ap .not [ap (.bit 304) []]).v ρ = 1 := by simpa [v_ap, sem] using e
      have f := fun {x y} h => (xr_v x y).1 (gate_v _ _ h e)
      exact .inl (D.ext (f a0) (f a1) (f a2) (f a3))
  · simp only [stmM, stmK, List.map_append, List.map_flatMap, ← kx_v]; rfl
  · obtain ⟨-, y0, y1, y2, y3, y⟩ := z j m; exact ⟨pick_v _ _ _ _ _ (List.Subset.refl _) y (.inl ⟨rfl, rfl⟩), D.ext y0 y1 y2 y3⟩
theorem tf_rows (s : x.Sat Lg) {kt t0 t1 fd p L k} (c : CompiledCircuits.check (tableC x.1.b) x.1.cap (tfS kt t0 t1) fd p L = true) (e : (grp ((p.port.map (·.2)).map x.2)).map decW = [k, zero I.o, zero I.o]) : tfB kt t0 t1 k := by
  obtain ⟨-, -, q⟩ := check_sat hL (fun _ _ => []) s.1 s.2.1 c (tableC_holds s.2.2)
  rw [← q] at e
  generalize hρ : L.env x.2 realC _ = ρ at e
  have r : realC = ρ.c := by rw [← hρ]; rfl
  have z : zero I.o = decW Z := I.real.num Z
  have i : ∀ {a b}, decW a = decW b → a = b := fun e => (I.real.ed _).symm.trans ((congrArg encW e).trans (I.real.ed _))
  simp only [tfS, D.l, List.cons_append, List.nil_append, List.zipIdx_cons, List.map_cons, grp, List.cons.injEq, z] at e
  obtain ⟨rfl, a, b, -⟩ := e; have a := i a; have b := i b
  simp only [Z, D.mk.injEq] at a b
  have f := fun {x y} h => (xr_v (ρ := ρ) x y).1 h
  rw [tfB, I.real.ed, r]
  exact Prod.ext (D.ext (f a.1) (f a.2.1) (f a.2.2.1) (f a.2.2.2)) (D.ext (f b.1) (f b.2.1) (f b.2.2.1) (f b.2.2.2))
section
variable (on : ∀ c, P.off c = false) (s : x.Sat Lg) {ns : List Nat} (k : Frm x ns) (b : x.1.pub) (i : κ x.1.g.id = 0) (t : κ (x.σ 1000 0) = 0) {p : Prog} {L : Lay}
include s k b i t
theorem mg_appDebt (n : x.1.g.kids = 2) (u : κ (x.σ 2000 0) = 0) (c : (mgR P).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ (x.1.F.drop 14).take 4) p L = true) : ∃ rs, AP 300 [.baseStep (.n mg rs (mgW P (wit L decW x.2)))] := by
  obtain ⟨rs, e, o⟩ := mg_ok (relC_sound hL I.real s.1 s.2.1 s.2.2 (mg_nat P) c)
  rw [List.map_append, List.map_take, List.map_take, List.map_drop, k.2.2, Cfg.ks, n] at e
  exact ⟨rs, nodeZero i (by rw [Cfg.ks, n]; exact List.forall_mem_cons.2 ⟨t, List.forall_mem_singleton.2 u⟩) b o (by rw [Cfg.ks, n]; exact e)⟩
theorem mv_appDebt {m} (n : x.1.g.kids = 1) (c : (mvR P (m + 1)).checkC I.cv x.1.b x.1.cap (x.1.F.take 8) p L = true) : ∃ rs, AP 300 [.baseStep (.n (mv (m + 1) true) rs (mvW P (wit L decW x.2) (m + 1)))] := by
  obtain ⟨rs, e, o⟩ := mv_ok (relC_sound hL I.real s.1 s.2.1 s.2.2 (mv_nat P _) c)
  rw [List.map_take, k.2.2, Cfg.ks, n] at e
  exact ⟨rs, nodeZero i (by rw [Cfg.ks, n]; exact List.forall_mem_singleton.2 t) b o (by rw [Cfg.ks, n]; exact e)⟩
omit hL s in
/-- seal, imp, dn -/
theorem seal_appDebt (n : x.1.g.kids = 1) (c : x.1.F.take 4 = (x.1.F.drop 4).take 4) : AP 300 [] := fun _ v h => by
  have e := congrArg (fun l => grp (l.map x.2)) c
  simp only [List.map_take, List.map_drop, k.2.2, Cfg.ks, n] at e
  exact ⟨v, (show d4 (x.σ 0) 300 = d4 (x.σ 1000) 6 from (List.cons.inj e).1) ▸ i ▸ t ▸ h b 1000 (by rw [Cfg.ks, n]; exact .head _)⟩
include on
theorem lj_appDebt {m} (n : x.1.g.kids = 2) (u : κ (x.σ 2000 0) = 1) (c : (ljR d alg m).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ (x.1.F.drop 14).take 4) p L = true) : ∃ y z r, AP 300 [.j y z (ljW (wit L decW x.2) d m) r] := by
  obtain ⟨o, e⟩ := lj_ok on (relC_sound hL I.real s.1 s.2.1 s.2.2 (lj_nat d alg m) c)
  rw [List.map_append, List.map_take, List.map_take, List.map_drop, k.2.2, Cfg.ks, n] at e
  have ⟨e1, e⟩ := List.cons.inj e; have ⟨e2, e⟩ := List.cons.inj e
  exact ⟨_, _, _, oneDebt i e1 fun _ h => Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨List.contains_iff_mem.2 (e2 ▸ t ▸ h b 1000 (by rw [Cfg.ks, n]; exact .head _)),
    Bool.or_eq_true_iff.2 (.inr (List.contains_iff_mem.2 ((List.cons.inj e).1 ▸ u ▸ h b 2000 (by rw [Cfg.ks, n]; exact .tail _ (.head _)))))⟩, o⟩⟩
theorem rj_appDebt {m a} (n : x.1.g.kids = 2) (u : κ (x.σ 2000 0) = 2) (c : (rjR false m a).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ (x.1.F.drop 14).take 4) p L = true) : ∃ y z, AP 300 [.p y (some z) (pwW (wit L decW x.2) false m a)] := by
  obtain ⟨o, e⟩ := rj_ok on (relC_sound hL I.real s.1 s.2.1 s.2.2 (rj_nat false m a) c)
  rw [List.map_append, List.map_take, List.map_take, List.map_drop, k.2.2, Cfg.ks, n] at e
  have ⟨e1, e⟩ := List.cons.inj e; have ⟨e2, e⟩ := List.cons.inj e
  exact ⟨_, _, oneDebt i e1 fun _ h => Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨List.contains_iff_mem.2 (e2 ▸ t ▸ h b 1000 (by rw [Cfg.ks, n]; exact .head _)),
    ck_of (Bool.or_eq_true_iff.2 (.inr (List.contains_iff_mem.2 ((List.cons.inj e).1 ▸ u ▸ h b 2000 (by rw [Cfg.ks, n]; exact .tail _ (.head _))))))⟩, o.1⟩, ck_of o.2.2⟩⟩
theorem jn_appDebt {m a} (n : x.1.g.kids = 1) (c : (rjR true m a).checkC I.cv x.1.b x.1.cap (x.1.F.take 8) p L = true) : ∃ y, AP 300 [.p y none (pwW (wit L decW x.2) true m a)] := by
  obtain ⟨o, e⟩ := rj_ok on (relC_sound hL I.real s.1 s.2.1 s.2.2 (rj_nat true m a) c)
  rw [List.map_take, k.2.2, Cfg.ks, n] at e
  have ⟨e1, e⟩ := List.cons.inj e
  exact ⟨_, oneDebt i e1 fun _ h => Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨List.contains_iff_mem.2 ((List.cons.inj e).1 ▸ t ▸ h b 1000 (by rw [Cfg.ks, n]; exact .head _)), o.2.1 rfl⟩, o.1⟩, ck_of o.2.2⟩⟩
/-- sgx; q = columns of the row file's public word (sg on it: row_met) -/
theorem sg_appDebt {q} (n : x.1.g.kids = 1) (c : (sgR d alg).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ q) p L = true) : let v := wit L decW x.2
    (grp (q.map x.2)).map decW = [I.o.H 1033 [v.w 8, v.w 10]] ∧ (X.sg (v.w 8) (v.w 10) → ∃ z y, AP 300 [.g (RecursiveSoundness.gw v d true (v.w 2) [8]) z y]) := by
  have r := relC_sound hL I.real s.1 s.2.1 s.2.2 (sg_nat d alg) c
  have e := (sg_ok (Hs := Hs) (X := X) on r (kn := fun _ => [_]) (.head _)).2
  rw [List.map_append, List.map_take, k.2.2, Cfg.ks, n] at e
  have ⟨e1, e⟩ := List.cons.inj e; have ⟨e2, e⟩ := List.cons.inj e
  exact ⟨e, fun g => ⟨_, _, oneDebt i e1 fun _ h => (sg_ok on r (e2 ▸ t ▸ h b 1000 (by rw [Cfg.ks, n]; exact .head _))).1 g⟩⟩
/-- rl without the trapdoor call: no root at b = 1 -/
theorem rl_app_bare {m q} (n : x.1.g.kids = 1) (c : (WideDebts.rlR P d alg false m).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ q) p L = true) : let v := wit L decW x.2; let a := v.w (P.lgE + 51); let u := v.w (P.lgE + 53)
    (grp (q.map x.2)).map decW = [I.o.H 1033 [a, u]] ∧ (X.sg a u → ∃ z y, AP 300 [.r z (WideDebts.rlW P v d false m) y] ∧ stps I.o P [.r z (WideDebts.rlW P v d false m) y] = []) := by
  obtain ⟨o, e⟩ := WideDebts.rl_ok (X := X) (Hs := Hs) on (relC_sound hL I.real s.1 s.2.1 s.2.2 (WideDebts.rl_nat P d alg false m) c)
  rw [List.map_append, List.map_take, k.2.2, Cfg.ks, n] at e
  have ⟨e1, e⟩ := List.cons.inj e; have ⟨e2, e⟩ := List.cons.inj e
  exact ⟨e, fun g => ⟨_, _, oneDebt i e1 fun _ h => Bool.and_eq_true_iff.2 ⟨List.contains_iff_mem.2 (e2 ▸ t ▸ h b 1000 (by rw [Cfg.ks, n]; exact .head _)), o g nofun⟩, rfl⟩⟩
/-- rl with the trapdoor call -/
theorem rl_appDebt {m kt t0 t1 fd p' L'} {q : D Nat} (n : x.1.g.kids = 1) (f : ∀ a, tfB kt t0 t1 a → X.tf a) (c : (WideDebts.rlR P d alg true m).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ (q.l ++ p'.port.map (·.2))) p L = true)
    (c' : CompiledCircuits.check (tableC x.1.b) x.1.cap (tfS kt t0 t1) fd p' L' = true) : let v := wit L decW x.2; let a := v.w (P.lgE + 51); let u := v.w (P.lgE + 53)
    decW (mapD x.2 q) = I.o.H 1033 [a, u] ∧ (X.sg a u → ∃ z y, AP 300 [.r z (WideDebts.rlW P v d true m) y]) := by
  obtain ⟨o, e⟩ := WideDebts.rl_ok (X := X) (Hs := Hs) on (relC_sound hL I.real s.1 s.2.1 s.2.2 (WideDebts.rl_nat P d alg true m) c)
  rw [List.map_append, List.map_take, k.2.2, Cfg.ks, n] at e
  have ⟨e1, e⟩ := List.cons.inj e; have ⟨e2, e⟩ := List.cons.inj e; have ⟨e3, e⟩ := List.cons.inj e
  exact ⟨e3, fun g => ⟨_, _, oneDebt i e1 fun _ h => Bool.and_eq_true_iff.2 ⟨List.contains_iff_mem.2 (e2 ▸ t ▸ h b 1000 (by rw [Cfg.ks, n]; exact .head _)),
    o g fun _ y z => f _ (tf_rows (I := I) hL s c' (e.trans (by rw [y, z]; rfl)))⟩⟩⟩
omit b t in
theorem nul_appDebt {os ds q} (n : x.1.g.kids = 0) (c : (RecursiveSoundness.gR d alg false os).checkD I.cv x.1.b x.1.cap ds p L = true) (f : p.port.map (·.2) = x.1.F.take 8 ++ q) : let v := wit L decW x.2
    (grp (q.map x.2)).map decW = os.map (fun i => I.o.H 1033 [v.w i, v.w (i + 2)]) ∧ ((∀ i ∈ os, X.sg (v.w i) (v.w (i + 2))) → ∃ z y, AP 300 [.g (RecursiveSoundness.gw v d false (zero I.o) os) z y]) := by
  have r := relD hL (RecursiveSoundness.g_nat _ _ _ _) s c
  have e := (nul_ok (Hs := Hs) (X := X) on r (kn := fun _ => [])).2
  rw [f, List.map_append, List.map_take, k.2.2, Cfg.ks, n] at e
  have ⟨e1, e⟩ := List.cons.inj e; exact ⟨e, fun g => ⟨_, _, oneDebt i e1 fun _ _ => (nul_ok on r).1 g⟩⟩
end
/-- lk (one link): header, id, root = H_lf(ak, kd) of the words at its ports; the link relation on them is the region's -/
theorem lk_appDebt {T fd ka} (s : SatT Lg T x) (t : std I.cv 1054) (i : κ x.1.g.id = 1) (k : CompiledCircuits.check T x.1.cap (lkS x.1.g.id ka (I.cv 1054)) fd x.1.p x.1.L = true) :
    d4 x.2 169 = kx (fV realC) 0 10 (x.σ 0) ka ∧ x.2 173 = x.1.g.id ∧ ∃ a b, (grp (x.1.F.map x.2)).map decW = [a, b] ∧ (X.lrel a b → AP 6 [.l [(a, b)]]) := by
  obtain ⟨z, u, q⟩ := check_sat hL (fun _ _ => []) s.1 s.2.1 k s.2.2
  have g : x.σ 0 = fun i => (x.1.L.env x.2 realC fun _ _ => []).v (0 + i) := rfl
  rw [Kd.F, ← q]
  generalize hρ : x.1.L.env x.2 realC _ = ρ at z u g
  have r : realC = ρ.c := by rw [← hρ]; rfl
  simp only [lkS, List.forall_mem_cons, zip, D.l, xr_v] at z
  have w : V4 ρ (v4 6) = _ := (D.ext z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1).trans (fT_v ..)
  rw [v4_cs, ← r] at w
  exact ⟨by rw [g, r, ← kx_v]; exact D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl), (u 4 _ rfl).trans z.1, _, _, rfl, fun l => oneDebt i
    (g ▸ (congrArg decW w).trans (I.real.H 1054 [V4 ρ (v4 20), V4 ρ (v4 24)] (by simp [short]) t).symm) fun _ _ => Bool.and_eq_true_iff.2 ⟨ck_of l, rfl⟩⟩
/-- ra: header, id, root = the list of H_ra(f, kd) of the words at the columns q; R on them is the region's -/
theorem ra_appDebt {T fd ka n q a} (s : SatT Lg T x) (i : κ x.1.g.id = 2) (k : CompiledCircuits.check T x.1.cap (plS x.1.g.id ka) fd x.1.p x.1.L = true) (c : (raR n).checkT I.cv T fd x.1.cap (x.1.F ++ q) a = true) :
    d4 x.2 169 = kx (fV realC) 0 10 (x.σ 0) ka ∧ x.2 173 = x.1.g.id ∧ ∃ l : List ((W4 × W4) × Bool), (grp (q.map x.2)).map decW = l.flatMap (fun y => [y.1.1, y.1.2]) ∧ ((∀ y ∈ l, X.rr y.1.1 y.1.2) → AP 6 [.a l]) :=
  let ⟨a, l, e, f⟩ := ra_rows hL s k c; let ⟨z, u, _⟩ := check_sat hL (fun _ _ => []) s.1 s.2.1 k s.2.2
  ⟨a, (u 4 _ rfl).trans ((xr_v ..).1 (z _ (.head _))), l, f, fun h => oneDebt i e fun _ _ => List.all_eq_true.2 fun y m => ck_of (h y m)⟩
omit hL
abbrev ODebt := Ob × List Nat × List (WideDebts.St W4)
def ODebt.two (y : ODebt) : O2 := (y.1, y.2.1, [])
variable {ka : Dg}
variable (I P Hs d alg X κ ka) in
/-- a node (frm, idsDebt, an AppDebt) or a plain leaf (lk_appDebt, ra_appDebt) -/
def GoodRank (y : ODebt) : Prop := y.1.2 173 = y.1.1.g.id ∧ y.1.1.g.ka = ka ∧ (Frm y.1 y.2.1 ∧ AppDebt I P Hs d alg X κ y.1 300 y.2.2 ∨
  d4 y.1.2 169 = kx (fV realC) 0 y.1.1.g.n (y.1.σ 0) ka ∧ y.1.1.g.ks = [] ∧ AppDebt I P Hs d alg X κ y.1 6 y.2.2)
theorem downStamp {hs : List (Nat × (Nat → K))} (inj : ∀ a ∈ hs, ∀ b ∈ hs, kx (fV realC) 0 a.1 a.2 ka = kx (fV realC) 0 b.1 b.2 ka → d4 a.2 6 = d4 b.2 6) :
    ∀ l : List ODebt, (∀ y ∈ l, GoodRank I P Hs d alg X κ ka y ∧ ¬ y.1.Hit) → Links (l.map (·.1)) → heads2 (l.map ODebt.two) ⊆ hs → WideDebts.valid I.o P Hs d alg X (l.flatMap (·.2.2)) ∧
    ∀ a ∈ hs, ∀ y ∈ l.map (·.1), kx (fV realC) 0 a.1 a.2 ka = d4 y.2 169 → decW (d4 a.2 6) ∈ roots I.o P (l.flatMap (·.2.2)) (κ (y.2 173))
  | [], _, _, _ => ⟨rfl, fun _ _ _ => nofun⟩
  | x :: l, g, k, h => by
    have h := List.append_subset.1 h; have ih := downStamp inj l (List.forall_mem_cons.1 g).2 k.2 h.2
    obtain ⟨⟨i, rfl, f⟩, t⟩ := g x (.head _)
    have a : d4 x.1.2 169 = kx (fV realC) 0 x.1.1.g.n (x.1.σ 0) x.1.1.g.ka ∧ WideDebts.valid I.o P Hs d alg X (x.2.2 ++ l.flatMap (·.2.2)) ∧ decW (d4 (x.1.σ 0) 6) ∈ roots I.o P (x.2.2 ++ l.flatMap (·.2.2)) (κ x.1.1.g.id) := by
      obtain ⟨f, a⟩ | ⟨f, n, a⟩ := f
      · refine ⟨f.1, f.2.1.resolve_right t ▸ a _ ih.1 fun b o m => ?_⟩
        have j := k.1 b; rw [Link, f.2.2] at j
        obtain ⟨y, u, e⟩ := j _ (ten_mem _ m)
        simp only [D.l, List.cons_append, List.nil_append, List.cons.injEq] at e
        exact e.2.2.2.2.1 ▸ ih.2 _ (h.1 (.tail _ (List.mem_map_of_mem m))) y u (D.ext e.1 e.2.1 e.2.2.1 e.2.2.2.1)
      · exact ⟨f, a _ ih.1 fun _ _ m => nomatch n ▸ m⟩
    refine ⟨a.2.1, fun b m => List.forall_mem_cons.2 ⟨fun e => ?_, fun y u e => List.map_subset _ (List.filter_subset _ (List.subset_append_right ..)) (ih.2 b m y u e)⟩⟩
    rw [inj b m _ (h.1 (.head _)) (e.trans a.1), i]; exact a.2.2
/-- m = the header that the checker hashes: LostHeader (headers collide, or a frame's trapdoor word is opened), or the steps read off l are valid and derive m's root, as a root of y's kind (parts 1 and 3 of Ev.Ok) -/
theorem derivedDebt {l : List ODebt} {m : Nat × (Nat → K)} {y} (g : ∀ x ∈ l, GoodRank I P Hs d alg X κ ka x) (k : Links (l.map (·.1))) (u : y ∈ l.map (·.1)) (e : kx (fV realC) 0 m.1 m.2 ka = d4 y.2 169) :
    LostHeader ka m (l.map ODebt.two) ∨ WideDebts.valid I.o P Hs d alg X (l.flatMap (·.2.2)) ∧ decW (d4 m.2 6) ∈ roots I.o P (l.flatMap (·.2.2)) (κ (y.2 173)) := Classical.or_iff_not_imp_left.2 fun i =>
  have z := downStamp (fun a p b q z => Classical.byContradiction fun w => i (.inl ⟨a, p, b, q, z, w⟩)) l (fun x m => ⟨g x m, fun h => i (.inr ⟨_, List.mem_map_of_mem m, h⟩)⟩) k (List.subset_cons_self ..)
  ⟨z.1, z.2 m (.head _) y u e⟩
#print axioms derivedDebt
#print axioms frmM
#print axioms rl_appDebt
#print axioms rl_app_bare
#print axioms lj_appDebt
#print axioms rj_appDebt
#print axioms jn_appDebt
#print axioms sg_appDebt
#print axioms nul_appDebt
#print axioms lk_appDebt
#print axioms ra_appDebt
end CompiledCircuits.FrameRows
