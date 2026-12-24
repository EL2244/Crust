import RecursiveNode.LaidOutNatural
import RecursiveNode.ChildHeaderFrame
import LedgerRules.GlueRowsToSteps
/-! The recursive design, JOINED: checked circuit files and a finite list of satisfying assignments give a derivation of the node's steps (the premise of Ev.Ok). Left as premises: bk and the links. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf
theorem kx_v {ρ : Env} (n o k) : V4 ρ (kx fT (cs 0) n (fun i => v (o + i)) (mapD cs k)) = kx (fV ρ.c) 0 n (fun i => ρ.v (o + i)) k := by
  unfold kx; split
  · simp only [fT_v, q4_v, v4_cs]
  · exact kh_v ..
section
variable {Lg : Calls} {c : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) {b : ByteArray} {cap : Nat} {p : Prog} {L : Lay}
  {w : Nat → TowerField.K} (one : w 168 = 1#64) (bk : ∀ i < cap, BK Lg (blk w i)) (sat : (glueC b).Sat w)
include hL one bk sat
/-- frame_rows, the children's digests over n words -/
theorem frame_rowsK {g n} (k : checkK g n b cap p L = true) : let σ := fun i => ev w (L.var i); d4 w 169 = kh (fV c) 0 g.n σ g.ka ∧ w 173 = g.id ∧ w 174 = σ 1 ∧ σ 0 = g.id ∧ (g.lo.toNat ≤ (σ 1).toNat ∧ (σ 1).toNat ≤ g.hi.toNat) ∧
    (d4 σ 6 = d4 σ 300 ∨ c 0 (n64 (33 + 2 ^ 32 * 27)) (d4 σ 308) g.kt ⟨255, 0, 0, 0⟩ = (g.t0, g.t1)) ∧ (∀ o ∈ g.ks, (σ (o + 1)).toNat ≤ (σ 1).toNat ∧ d4 σ (o + 2) = d4 σ 2 ∧ σ o ∈ g.ids.getD (o / 1000 - 1) []) ∧
    (p.port.map (·.2)).map w = (d4 σ 300).l ++ g.ks.flatMap fun o => (d4 σ (o + 6)).l ++ (kx (fV c) 0 (ln n o) (fun i => σ (o + i)) g.ka).l ++ [σ o, σ (o + 1)] := by
  obtain ⟨z, u, q⟩ := check_sat hL (fun _ _ => []) one bk k (tableC_holds sat)
  generalize hρ : L.env w c _ = ρ at z u q
  obtain rfl : ρ.c = c := by rw [← hρ]; rfl
  rw [show (fun i => ev w (L.var i)) = ρ.v by rw [← hρ]; rfl]
  simp only [stmK, stm, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap, zip, v4, D.l, List.nil_append, List.zipIdx_cons, List.map_cons, xr_v] at z
  obtain ⟨z0, z1, z2, y, z⟩ := z
  have h := kh_v (ρ := ρ) g.n 0 g.ka; simp only [Nat.zero_add] at h
  refine ⟨h ▸ D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl), (u 4 _ rfl).trans z0, u 5 _ rfl, z0, ⟨ge_v _ _ z1, ge_v _ _ z2⟩, ?_, fun j m => ?_, q ▸ ?_⟩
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
  · obtain ⟨x, y0, y1, y2, y3, y⟩ := z j m; exact ⟨by split at x; exacts [lt_v _ _ x, ge_v _ _ x], D.ext y0 y1 y2 y3, pick_v _ _ _ _ _ (List.Subset.refl _) y (.inl ⟨rfl, rfl⟩)⟩
  · simp only [stmK, List.map_append, List.map_flatMap, ← kx_v]; rfl
end
open LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness
variable (Lg : Calls) (I : Inst) (P : LedgerRules.ChainCircuits.Par) (Hs : Hist) (sg lk rr : W4 → W4 → Bool) (d : Nat) (alg : U)
/-- r = the steps read off x -/
def App2 (x : Ob) (r : List (StStep W4)) : Prop := ∀ us, RecursiveSoundness.valid I.o P Hs sg d alg lk rr us → (x.1.pub → ∀ o ∈ x.1.g.ks, decW (d4 (x.σ o) 6) ∈ us.map (·.root I.o)) →
  RecursiveSoundness.valid I.o P Hs sg d alg lk rr (r ++ us) ∧ decW (d4 (x.σ 0) 300) ∈ (r ++ us).map (·.root I.o)
/-- what a frame gives; k = header words of the children -/
def Frm (x : Ob) (k : List Nat) : Prop := d4 x.2 169 = kx (fV realC) 0 x.1.g.n (x.σ 0) x.1.g.ka ∧ (d4 (x.σ 0) 6 = d4 (x.σ 0) 300 ∨ x.Hit) ∧
  x.1.F.map x.2 = (d4 (x.σ 0) 300).l ++ x.1.g.ks.flatMap fun o => (d4 (x.σ o) 6).l ++ (kx (fV realC) 0 (ln k o) (x.σ o) x.1.g.ka).l ++ [x.σ o 0, x.σ o 1]
variable {Lg I P Hs sg lk rr d alg} {x : Ob}
theorem one {s : StStep W4} (e : decW (d4 (x.σ 0) 300) = s.root I.o) (h : ∀ kn, (x.1.pub → ∀ o ∈ x.1.g.ks, decW (d4 (x.σ o) 6) ∈ kn) → s.ok I.o P Hs sg d alg lk rr kn) : App2 I P Hs sg lk rr d alg x [s] :=
  fun _ v k => ⟨Bool.and_eq_true_iff.2 ⟨h _ k, v⟩, e ▸ .head _⟩
/-- V leaves, as in pay_app, val_app, v_app -/
theorem v_app2 {Au y w} (a : x.App I P Hs Au) (n : x.1.pub → x.1.g.ks = []) (r : x.1.read x.2 = [.v y w]) : App2 I P Hs sg lk rr d alg x [.baseStep (.v y w)] := by
  have a := a [] rfl fun b o m => nomatch n b ▸ m
  rw [r] at a; exact one (List.mem_singleton.1 a.2) fun _ _ => (Bool.and_eq_true_iff.1 a.1).1
theorem nodePub {g y rs} (b : x.1.pub) (o : y.ok I.o P g rs) (e : decW (d4 (x.σ 0) 300) :: x.1.g.ks.map (fun o => decW (d4 (x.σ o) 6)) = (Step.n g rs y).root I.o :: rs) : App2 I P Hs sg lk rr d alg x [.baseStep (.n g rs y)] :=
  one (List.cons.inj e).1 fun _ h => Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 ((List.cons.inj e).2 ▸ List.forall_mem_map.2 fun o m => List.contains_iff_mem.2 (h b o m)), o⟩
variable (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi))
include hL
theorem frm {n} (s : x.Sat Lg) (k : checkK x.1.g n x.1.b x.1.cap x.1.p x.1.L = true) (l : 16 < x.1.g.n) : Frm x n := by
  have ⟨a, _, _, _, _, b, _, c⟩ := frame_rowsK hL s.1 s.2.1 s.2.2 k
  rw [Frm, kx, ite_eq_right (by omega), Ob.Hit, show x.σ 0 = fun i => ev x.2 (x.1.L.var i) from funext fun i => by rw [Ob.σ, Nat.zero_add]]; exact ⟨a, b, c⟩
section
variable (s : x.Sat Lg) {ns : List Nat} (k : Frm x ns) (b : x.1.pub) {p : Prog} {L : Lay}
include s k b
theorem mg_app2 (n : x.1.g.kids = 2) (c : (mgR P).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ (x.1.F.drop 14).take 4) p L = true) : ∃ rs, App2 I P Hs sg lk rr d alg x [.baseStep (.n mg rs (mgW P (wit L decW x.2)))] := by
  obtain ⟨rs, e, o⟩ := mg_ok (relC_sound hL I.real s.1 s.2.1 s.2.2 (mg_nat P) c)
  rw [List.map_append, List.map_take, List.map_take, List.map_drop, k.2.2, Cfg.ks, n] at e
  exact ⟨rs, nodePub b o (by rw [Cfg.ks, n]; exact e)⟩
theorem mv_app2 {m} (n : x.1.g.kids = 1) (c : (mvR P (m + 1)).checkC I.cv x.1.b x.1.cap (x.1.F.take 8) p L = true) : ∃ rs, App2 I P Hs sg lk rr d alg x [.baseStep (.n (mv (m + 1) true) rs (mvW P (wit L decW x.2) (m + 1)))] := by
  obtain ⟨rs, e, o⟩ := mv_ok (relC_sound hL I.real s.1 s.2.1 s.2.2 (mv_nat P _) c)
  rw [List.map_take, k.2.2, Cfg.ks, n] at e
  exact ⟨rs, nodePub b o (by rw [Cfg.ks, n]; exact e)⟩
omit hL s in
/-- seal, imp, dn: the root is the child's -/
theorem seal_app2 (n : x.1.g.kids = 1) (c : x.1.F.take 4 = (x.1.F.drop 4).take 4) : App2 I P Hs sg lk rr d alg x [] := fun _ v h => by
  have e := congrArg (fun l => grp (l.map x.2)) c
  simp only [List.map_take, List.map_drop, k.2.2, Cfg.ks, n] at e
  exact ⟨v, (show d4 (x.σ 0) 300 = d4 (x.σ 1000) 6 from (List.cons.inj e).1) ▸ h b 1000 (by rw [Cfg.ks, n]; exact .head _)⟩
/-- rl; q = columns of the row file's public word, which is H(key, message) of the pair read here (sg on it: row_met, row_sg) -/
theorem rl_app2 {m q} (n : x.1.g.kids = 1) (c : (rlR P d alg m).checkC I.cv x.1.b x.1.cap (x.1.F.take 8 ++ q) p L = true) : let v := wit L decW x.2; let a := v.w (P.lgE + 51); let u := v.w (P.lgE + 53)
    (grp (q.map x.2)).map decW = [I.o.H 1033 [a, u]] ∧ (sg a u → ∃ z y, App2 I P Hs sg lk rr d alg x [.r z (rlW P v d m) y]) := by
  obtain ⟨o, e⟩ := rl_ok (sg := sg) (Hs := Hs) (relC_sound hL I.real s.1 s.2.1 s.2.2 (rl_nat P d alg m) c)
  rw [List.map_append, List.map_take, k.2.2, Cfg.ks, n] at e
  have ⟨e1, e⟩ := List.cons.inj e; have ⟨e2, e⟩ := List.cons.inj e
  exact ⟨e, fun g => ⟨_, _, one e1 fun _ h => Bool.and_eq_true_iff.2 ⟨List.contains_iff_mem.2 (e2 ▸ h b 1000 (by rw [Cfg.ks, n]; exact .head _)), o g⟩⟩⟩
/-- null (j false), sgx -/
theorem g_app2 {j : Bool} {os ds q} (n : x.1.g.kids = j.toNat) (c : (gR d alg j os).checkD I.cv x.1.b x.1.cap ds p L = true) (f : p.port.map (·.2) = x.1.F.take 8 ++ q) : let v := wit L decW x.2
    (grp (q.map x.2)).map decW = os.map (fun i => I.o.H 1033 [v.w i, v.w (i + 2)]) ∧ ((∀ i ∈ os, sg (v.w i) (v.w (i + 2))) → ∃ z y, App2 I P Hs sg lk rr d alg x [.g (gw v d j z os) y]) := by
  have r := relD hL (g_nat _ _ _ _) s c
  have e := (g_ok (P := P) (Hs := Hs) (sg := sg) (lk := lk) (rr := rr) r (kn := [_]) fun _ => .head _).2
  rw [f, List.map_append, List.map_take, k.2.2, Cfg.ks, n] at e
  cases j
  · have ⟨e1, e⟩ := List.cons.inj e; exact ⟨e, fun g => ⟨_, _, one e1 fun _ _ => (g_ok r nofun).1 g⟩⟩
  · have ⟨e1, e⟩ := List.cons.inj e; have ⟨e2, e⟩ := List.cons.inj e
    exact ⟨e, fun g => ⟨_, _, one e1 fun _ h => (g_ok r fun _ => e2 ▸ h b 1000 (by rw [Cfg.ks, n]; exact .head _)).1 g⟩⟩
end
omit hL
/-- an object, its children's header lengths, the steps read off it -/
abbrev O2 := Ob × List Nat × List (StStep W4)
def heads2 (l : List O2) : List (Nat × (Nat → K)) := l.flatMap fun y => (y.1.1.g.n, y.1.σ 0) :: y.1.1.g.ks.map fun o => (ln y.2.1 o, y.1.σ o)
variable {ka : Dg}
variable (I P Hs sg lk rr d alg ka) in
def GoodFrame (y : O2) : Prop := Frm y.1 y.2.1 ∧ App2 I P Hs sg lk rr d alg y.1 y.2.2 ∧ y.1.1.g.ka = ka
theorem downInj {hs : List (Nat × (Nat → K))} (inj : ∀ a ∈ hs, ∀ b ∈ hs, kx (fV realC) 0 a.1 a.2 ka = kx (fV realC) 0 b.1 b.2 ka → d4 a.2 6 = d4 b.2 6) :
    ∀ l : List O2, (∀ y ∈ l, GoodFrame I P Hs sg lk rr d alg ka y ∧ ¬ y.1.Hit) → Links (l.map (·.1)) → heads2 l ⊆ hs → RecursiveSoundness.valid I.o P Hs sg d alg lk rr (l.flatMap (·.2.2)) ∧
    ∀ a ∈ hs, ∀ y ∈ l.map (·.1), kx (fV realC) 0 a.1 a.2 ka = d4 y.2 169 → decW (d4 a.2 6) ∈ (l.flatMap (·.2.2)).map (·.root I.o)
  | [], _, _, _ => ⟨rfl, fun _ _ _ => nofun⟩
  | x :: l, g, k, h => by
    have h := List.append_subset.1 h; have ih := downInj inj l (List.forall_mem_cons.1 g).2 k.2 h.2
    obtain ⟨⟨f, a, rfl⟩, t⟩ := g x (.head _)
    have a := a _ ih.1 fun b o m => by
      have j := k.1 b; rw [Link, f.2.2] at j
      obtain ⟨y, u, e⟩ := j _ (ten_mem _ m)
      simp only [D.l, List.cons_append, List.cons.injEq] at e
      exact ih.2 _ (h.1 (.tail _ (List.mem_map_of_mem m))) y u (D.ext e.1 e.2.1 e.2.2.1 e.2.2.2.1)
    refine ⟨a.1, fun b m => List.forall_mem_cons.2 ⟨fun e => ?_, fun y u e => List.map_subset _ (List.subset_append_right ..) (ih.2 b m y u e)⟩⟩
    rw [inj b m _ (h.1 (.head _)) (e.trans f.1), f.2.1.resolve_right t]; exact a.2
variable (ka) in
/-- two headers with other roots collide under keyed BLAKE3, or the trapdoor call is hit -/
def LostHeader (m : Nat × (Nat → K)) (l : List O2) : Prop := (∃ a ∈ m :: heads2 l, ∃ b ∈ m :: heads2 l, kx (fV realC) 0 a.1 a.2 ka = kx (fV realC) 0 b.1 b.2 ka ∧ d4 a.2 6 ≠ d4 b.2 6) ∨ ∃ x ∈ l, x.1.Hit
/-- m = the header that the checker hashes: LostHeader, or the steps read off l are valid and derive m's root (the first and fourth part of Ev.Ok) -/
theorem derivedHeader {l : List O2} {m : Nat × (Nat → K)} {y} (g : ∀ x ∈ l, GoodFrame I P Hs sg lk rr d alg ka x) (k : Links (l.map (·.1))) (u : y ∈ l.map (·.1)) (e : kx (fV realC) 0 m.1 m.2 ka = d4 y.2 169) :
    LostHeader ka m l ∨ RecursiveSoundness.valid I.o P Hs sg d alg lk rr (l.flatMap (·.2.2)) ∧ decW (d4 m.2 6) ∈ (l.flatMap (·.2.2)).map (·.root I.o) := Classical.or_iff_not_imp_left.2 fun i =>
  have z := downInj (fun a p b q z => Classical.byContradiction fun w => i (.inl ⟨a, p, b, q, z, w⟩)) l (fun x m => ⟨g x m, fun h => i (.inr ⟨_, m, h⟩)⟩) k (List.subset_cons_self ..)
  ⟨z.1, z.2 m (.head _) y u e⟩
#print axioms frm
#print axioms derivedHeader
#print axioms rl_app2
#print axioms g_app2
#print axioms mg_app2
#print axioms mv_app2
#print axioms seal_app2
#print axioms v_app2
end CompiledCircuits.FrameRows
