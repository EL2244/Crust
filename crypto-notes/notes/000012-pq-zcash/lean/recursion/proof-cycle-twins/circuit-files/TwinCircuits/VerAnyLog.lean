import GenericNodeText.NodeEnd
import RecursiveGate.NarrowVerifier
import RecursiveGate.WideChild
/-! Ver, ver_n and ver_w for any log Ms of whole messages. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RecursiveGate
open CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider
attribute [local irreducible] Wp
def VerM (ρ : Env) (R : Rg) (B : ℕ → Cu → Prop) (Ms : TowerProofs.Log Wi TowerProofs.ChildLayoutSteps.Cell) (S : Shp ⊕ Shw) (v : Leaf.D Tm → List Tm → M Vo) : Prop := ∀ ky xs, Wp ρ B (v ky xs) fun y => ∀ m d, let n := fun G => (⟨m, d, G, vk ρ y.v1.l, vk ρ y.v2.l⟩ : Nm)
  R.key.l = vk ρ ky.l → vk ρ xs = (n []).x → R.sh (n []).id = S → ∃ G, y.Ok ρ R Ms (n G)
variable {ρ : Env} {B : ℕ → Cu → Prop} {Ms : TowerProofs.Log Wi TowerProofs.ChildLayoutSteps.Cell} (R : Rg)
theorem ver_nM {S dm} {P : List Tm → Hp} (O : ∀ xs, (P xs).Ok ρ B Ms) (h : NodeText.Fit S) : VerM ρ R B Ms (.inl S) (verN P (NodeText.sp S dm)) := fun ky xs => by
  have id : ∀ {n : Nm}, vk ρ xs = n.x → ((gk xs 5).v ρ).toNat = n.id := fun e => by rw [v_gk, e]; rfl
  by_cases q : R.sh ((gk xs 5).v ρ).toNat = .inl S; swap
  · exact (wp_any _).mono fun _ _ m d _ e u => (q (id e ▸ u)).elim
  have ly : R.ly ((gk xs 5).v ρ).toNat = S.sh 0 := by rw [Rg.ly, q]; rfl
  rw [verN, show stp (NodeText.sp S dm).sg = steps (R.ly _).sg by rw [ly]; simp only [Shp.sh, Tag.segs, Nat.add_sub_cancel_left]; rfl, verL]
  wp (WideChildren.wp_ver (Ω := layerOk (O xs) R xs) h (by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> rw [ly]; rfl; swap; rfl; swap; rfl
      show _ + 3 * S.zk.toNat = _ + ite (S.zk = true) _ _; cases S.zk <;> rfl) (fun q r => mbL (kr R.k q r)) ky xs).and
    (wp_trace (Ω := layerOk (O xs) R xs) (Hist := fun t G => G = (O xs).hist t ∧ Tw.k0 t = ky ∧ D4 ρ (Tw.st t) = (G.map fun y => (y.2 0).lo).getLastD (D4 ρ ky))
      (fun t m f u G s a => ⟨_, s.2.1, by rw [a.1]; exact s.2.2.2.1.symm, s.2.2.1.trans a.2.1, by rw [map_append]; exact s.2.1.2.symm.trans getLastD_concat.symm⟩)
      ky (fun t i => ⟨(congrArg (map _) i.2.2.2).symm, i.1, congrArg _ i.2.1⟩) h.2.2.2.2.2.1 xs) with y, ⟨⟨f, lw, ⟨i, -⟩, t, e, i0, k⟩, G, ⟨g1, g2, g3⟩, -, g4, p1, p2, p3, p4, p5, p6, p7⟩
  wp wp_need _ with -, ns
  refine .pure fun m d a b c => ⟨G, ?_⟩
  have ky' : D4 ρ ky = R.key := D4_of (y := ky.l) (e := []) (a.symm.trans (append_nil _).symm)
  have st : D4 ρ (Tw.st y.2.2.2) = R.st ⟨m, d, G, vk ρ y.1.v1.l, vk ρ y.2.2.1.l⟩ := g3.trans (congrArg _ ky')
  have r := i.1 (by rw [g2]; exact ky'); rw [← g1, of_decide_eq_true ns, st] at r
  have ac := fun Mg v1 v2 => (Hp.Ok.Kp.acc _ i0 ky' (k Mg v1 v2)).1
  rw [← g1] at ac
  generalize ((gk xs 5).v ρ).toNat = j at q r ac id; cases id b
  have hs : fn ρ y.1.s = _ := (fn_of p7).2
  unfold Vo.Ok Rg.Tru Rg.V Rg.cf Rg.fr Rg.kl Rg.s
  simp only [show Nm.id ⟨m, d, G, vk ρ y.1.v1.l, vk ρ y.2.2.1.l⟩ = Nm.id ⟨m, d, [], vk ρ y.1.v1.l, vk ρ y.2.2.1.l⟩ from rfl, q, Sum.elim_inl, Sum.isRight_inl, Bool.false_eq_true, false_and, if_false, one_mul, _root_.id]
  rw [show pt G (.inl S) = ⟨ev ρ y.1.mu, ev ρ y.1.al, [ev ρ y.1.z], vs ρ y.1.xz, vs ρ y.1.rl, vs ρ y.2.1, _⟩ by rw [p1, p2, p3, p4, p5, p6]; rfl]
  refine ⟨⟨r, g4.trans b, st ▸ rfl⟩, ⟨⟨rfl, (fn_vs ..).trans (by rw [f.sel]; rfl)⟩, rfl, rfl, rfl, rfl⟩, ⟨p7, (vs_eq _).trans (by rw [f.cf.1]; exact R_cg f.cf.2), fun _ => f.s6⟩, fun u => ⟨e, ?_⟩⟩
  rw [← show vk ρ xs = Nm.x ⟨m, d, G, _, _⟩ from b]
  exact ac _ (u.1.trans (Finset.sum_congr rfl fun c l => by rw [hs, TowerProofs.trunc, if_pos (Finset.mem_range.1 l)]; rfl)) u.2
theorem ver_wN {dm} {w : Shw} {P : List Tm → Hp} (O : ∀ xs, (P xs).Ok ρ B Ms) (k : w.ok) : VerM ρ R B Ms (.inr w) (verWT (NodeText.sp w.s dm) (lq w.l0) (w.ls.map lq) P) := fun ky xs =>
  (LayerHistory.imp (h := fun n : Nm => R.key.l = vk ρ ky.l ∧ vk ρ xs = n.x ∧ R.sh n.id = .inr w) fun _ h => ver_wM R (O xs) k h.1 h.2.1 h.2.2).bind fun _ h => .pure fun m d a b c => ⟨_, h ⟨m, d, [], [], []⟩ ⟨a, b, c⟩⟩
end RecursiveGate
namespace GenericNodeText.AnyLog
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep RecursiveGate
open CompiledCircuits hiding ev ev_add Rg V4
open Leaf (D Dg d4)
open CompiledCircuits.FrameRows (xr v4)
open TowerProofs (Log)
open TowerProofs.ChildLayoutSteps (Cell)
attribute [local irreducible] Wp
variable (ρ : Env) (C : NodeText.Cu → Prop) (Ms : Log Wi Cell) (R : Rg) (i : ℕ) (N : Nd)
/-- all ids of the slot have its shape and accumulator, and its verifier is a text for that shape -/
def SOk (s : Slot) : Prop := s.dm.n ≤ 256 ∧ ∀ j ∈ s.ids, j < 2 ^ R.ib i ∧ s.dm = dim R j ∧ s.wide = (R.sh j).isRight ∧ s.nb = (R.s j).nb ∧ ∀ o rk, VerM ρ R (fun _ => C) Ms (R.sh j) (s.vf o rk)
def NOk : Prop := (N.dm = dim R i ∧ N.zk = (R.s i).zk ∧ N.dm.n ≤ 256 ∧ 6 ≤ R.nb i ∧ R.ib i ≤ 8) ∧ N.kids.map (·.ids) = R.kids i ∧ N.lo < 2 ^ 64 ∧ N.hi < 2 ^ 64 ∧ ∀ s ∈ N.kids, SOk ρ C Ms R i s
/-- m hashes to d under the header key -/
def Hk (m : List K) (d : TowerProofs.Rows.D) : Prop := ∃ e, Ms e ∧ dg e = d ∧ ms e.1 = m ∧ e.1.1 = RecursiveGate.cD N.ka
def KidOk (s : Slot) (x : Kd) : Prop := let n := x.nm ρ Ms R; let r := (n.m.getD 1 0).toNat
  (n.m.length = s.dm.n ∧ Hk Ms N n.m n.d ∧ n.id ∈ s.ids ∧ (r ≤ (ρ.v 1).toNat ∧ (s.lax = false → r < (ρ.v 1).toNat)) ∧ w4 n.m 2 = D4 ρ (v4 2)) ∧ (R.key = D4 ρ (v4 2) → x.y.Ok ρ R Ms n ∧ Fk ρ Ms R i x)
/-- id, band, header, root or trapdoor call, children, fold; h = own digest -/
def NodeOk (h : D Tm) (ks : List Kd) : Prop := let m := vk ρ (hdr N.dm 0)
  ρ.v 0 = .ofNat 64 N.id ∧ (N.lo ≤ (ρ.v 1).toNat ∧ (ρ.v 1).toNat ≤ N.hi) ∧ Hk Ms N m (D4 ρ h) ∧ (d4 ρ.v 6 = d4 ρ.v 300 ∨ Hit ρ C N) ∧
  Forall₂ (KidOk ρ Ms R i N) N.kids ks ∧ (R.key = D4 ρ (v4 2) → ks ≠ [] → R.Fold Ms i (ks.map (Kd.nm ρ Ms R)) m)
variable {ρ C Ms R i N} {kh : D Tm → List Tm → M (D Tm)} {H : Tm → WideChildren.Hl}
variable (hk : Kh ρ (fun _ => C) Ms kh)
include hk
theorem wp_hdr {d : Dm} (l : d.n ≤ 256) (o) : Wp ρ (fun _ => C) (kh (mapD cs N.ka) (hdr d o)) fun h => Hk Ms N (vk ρ (hdr d o)) (D4 ρ h) := hk _ (hdr d o) (by rw [show (hdr d o).length = d.n from len_R ..]; exact ⟨by unfold Dm.n; omega, l⟩)
theorem wp_kid (d : N.dm = dim R i) (ib : R.ib i ≤ 8) {s j} (h : SOk ρ C Ms R i s) : Wp ρ (fun _ => C) (kid kh N (s, j)) (KidOk ρ Ms R i N s) := by
  unfold kid; dsimp only; generalize 1000 * j + 1000 = o
  wp wp_any _ with -, -
  wp wp_zeros _ with -, z
  wp Wp.ite (Φ := fun _ => (ρ.v (o + 1)).toNat ≤ (ρ.v 1).toNat ∧ (s.lax = false → (ρ.v (o + 1)).toNat < (ρ.v 1).toNat)) (fun c => (wp_ge ..).mono fun _ e => ⟨e, fun n => absurd (c.symm.trans n) nofun⟩)
    fun _ => (wp_lt ..).mono fun _ e => ⟨e.le, fun _ => e⟩ with -, ls
  wp wp_hdr hk h.1 _ with g, hg
  wp wp_eqs rfl with -, ek'
  wp wp_all fun a m => (h.2 a m).2.2.2.2 j _ _ _ with y, hy
  wp wp_any _ with -, -
  obtain ⟨a, i1, i2, i3⟩ := (pick1 _ _ _ _ z).2 rfl rfl
  rw [length_map] at i1 i3
  have m : s.ids.getD a 0 ∈ s.ids := by rw [getD_eq_getElem _ _ i1]; exact getElem_mem _
  obtain ⟨b, e1, e2, e3, -⟩ := h.2 _ m; have b8 : 2 ^ R.ib i ≤ 2 ^ 8 := Nat.pow_le_pow_right two_pos ib
  have i2 : ρ.v o = .ofNat 64 (s.ids.getD a 0) := i2.trans (by simp [getD, i1])
  have h0 := hdr_v (ρ := ρ) (d := s.dm) (j := 0) o (by omega); have h1 := hdr_v (ρ := ρ) (d := s.dm) (j := 1) o (by omega)
  have i4 : ((vk ρ (hdr s.dm o)).getD 0 0).toNat = s.ids.getD a 0 := by rw [h0, Nat.add_zero, i2, BitVec.toNat_ofNat]; omega
  refine .pure ⟨⟨(length_map _).trans (len_R ..), hg, by rw [← i4] at m; exact m, by rw [← h1] at ls; exact ls, ?_⟩, fun ky => ?_⟩
  · show TowerProofs.Rows.D.mk (getD (vk ρ (hdr s.dm o)) ..) (getD (vk ρ (hdr s.dm o)) ..) (getD (vk ρ (hdr s.dm o)) ..) (getD (vk ρ (hdr s.dm o)) ..) = _
    rw [hdr_v o (by omega), hdr_v o (by omega), hdr_v o (by omega), hdr_v o (by omega)]; exact congrArg NodeText.cD (d4_eq ek')
  have o1 := Classical.epsilon_spec (hy _ m (vk ρ (hdr s.dm o)) (D4 ρ g) (ky ▸ rfl) (by rw [Nm.x, h0, h1]; rfl) (congrArg R.sh i4))
  generalize hn : Kd.nm _ _ _ _ = n
  have o1 : y.Ok ρ R Ms n := hn ▸ o1
  have nm : n.m = vk ρ (hdr s.dm o) := hn ▸ rfl
  have ni : s.ids.getD a 0 = n.id := by rw [Nm.id, nm, i4]
  have w0 := W_c0 (G := R) (i := i) nm; have w1 := W_c1 (i := i) o1
  rw [ni] at b e1 e2 e3; rw [← e1] at w0; rw [← e2, ← e3] at w1
  have w2 := W_c2 (i := i) (ids := NodeText.R N.dm.i fun b => k (mix s.ids o (· / 2 ^ b % 2))) o1 fun u => by
    rw [← eqT_bits _ _ _ b, vs, map_R, d]; congr 1; refine R_cg fun c _ => ?_
    rw [ev_k, mix, ek_lin, Finset.sum_eq_single a (fun t q w => by rw [FrameRows.v_var, i3 t (Finset.mem_range.1 q), if_neg w]; exact (congrArg _ TowerProofs.HiddenFolds.ek_0).trans (mul_zero _)) (fun q => absurd (Finset.mem_range.2 i1) q), FrameRows.v_var, i3 a i1, if_pos rfl, ni]
    obtain q | q := Nat.mod_two_eq_zero_or_one (n.id / 2 ^ c) <;> simp only [q] <;> simp [TowerProofs.HiddenFolds.ek_0, TowerProofs.HiddenFolds.ek_1]
  unfold Fk; rw [hn]
  refine ⟨o1, o1.1.2.2, ?_, by simp only [map_cons, map_nil, w0.1, w1.1, w2], forall_mem_cons.2 ⟨nofun, forall_mem_cons.2 ⟨w1.2.2, forall_mem_singleton.2 nofun⟩⟩⟩
  simp only [map_cons, map_nil, w0.2, w1.2.1]; rw [← hn]; rfl
theorem wp_node (hH : ∀ t, Fl ρ (fun _ => C) Ms R i (H t)) (h : NOk ρ C Ms R i N) : Wp ρ (fun _ => C) (node kh H N) fun x => NodeOk ρ C Ms R i N x.1 x.2 := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, -, h6, h7, h8⟩ := h
  unfold node
  wp wp_any _ with -, -
  wp wp_zeros _ with -, z
  wp wp_ge .. with -, g1
  wp wp_ge .. with -, g2
  simp only [FrameRows.v_var, v_c64, BitVec.toNat_ofNat] at g1 g2
  wp wp_mp (Q := fun s x => KidOk ρ Ms R i N s.1 x) _ (fun s m => wp_kid hk h1 h5 (h8 _ (fst_mem_of_mem_zipIdx m))) with ks, e
  replace e : Forall₂ (KidOk ρ Ms R i N) N.kids ks := by have := forall₂_map_left_iff.2 e; rwa [zipIdx_map_fst] at this
  wp Wp.ite (Φ := fun _ => ∀ u : Unit, R.key = D4 ρ (v4 2) ∧ ks ≠ [] → R.Fold Ms i (ks.map (Kd.nm ρ Ms R)) (vk ρ (hdr N.dm 0))) (fun c => (wp_any _).mono fun _ _ _ n => absurd (by rw [isEmpty_iff.1 c] at e; cases e; rfl) n.2)
    fun _ => wp_all fun _ n => wp_fold hk hH h1 h2 ⟨h3, h4⟩ n.2 n.1 fun x m => let ⟨j, q⟩ := getElem?_of_mem m; let ⟨_, _, b⟩ := f2get e.flip j x q; (b.2 n.1).2 with -, fd
  wp wp_hdr hk h3 0 with d, hd
  wp Wp.ite wp_tp fun _ => (wp_eqs (a := (v4 6).l) (b := (v4 300).l) rfl).mono fun _ q => Or.inl (d4_eq q) with -, t
  exact .pure ⟨(FrameRows.xr_v _ _).1 (z _ (.head _)), ⟨by omega, by omega⟩, hd, t, e, fun a b => fd () ⟨a, b⟩⟩
omit hk
theorem NodeOk.node {h ks F w} (k : N.kids.map (·.ids) = R.kids i) (o : NodeOk ρ C Ms R i N h ks) (d : d4 w 169 = V4 ρ h) (p : vk ρ (ports ks) = F.map w) :
    R.Node Ms i (ks.map (Kd.nm ρ Ms R)) F w (vk ρ (hdr N.dm 0)) := by
  obtain ⟨-, -, ⟨e, e1, e2, e3, -⟩, -, q, f⟩ := o
  refine ⟨by rw [d, ← e3, show RecursiveGate.cD _ = _ from e2.symm]; exact .nil e1, p ▸ ten_eq _ (fun _ => ⟨rfl, rfl⟩) _, fun y => ?_⟩
  have y : R.key = D4 ρ (v4 2) := by rw [← y, w4, TowerProofs.Rows.D.of, hdr_v 0 (by omega), hdr_v 0 (by omega), hdr_v 0 (by omega), hdr_v 0 (by omega)]; rfl
  refine ⟨k ▸ forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (q.imp fun _ _ ⟨⟨_, ⟨_, a, b, c, _⟩, u, _⟩, z⟩ => ⟨u, b ▸ c ▸ .nil a, (z y).1.1.1, (z y).1.1.2.1, rfl, rfl⟩)), forall_mem_map.2 fun x m => ?_, fun n => f y (mt (congrArg _) n)⟩
  obtain ⟨j, u⟩ := getElem?_of_mem m; obtain ⟨_, -, z⟩ := f2get q.flip j x u
  exact ⟨z.1.2.2.2.2.trans y.symm, (z.2 y).1.2.2.2⟩
theorem nd_ok {V : Tv} {X} (v : ∀ j ∈ R.ids, V.fit (R.sh j) → ∀ d o rk, VerM ρ R (fun _ => C) Ms (R.sh j) (V.vf (R.sh j) d o rk)) (h : szOk V R X i) : NOk ρ C Ms R i (nd V R X i) := by
  simp only [szOk, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at h
  obtain ⟨⟨a, b, c, d, e⟩, h⟩ := h
  refine ⟨⟨rfl, rfl, a, b, c⟩, map_map.trans (map_id' _), d, e, forall_mem_map.2 fun p m => ⟨(h p m).1.2, fun j n => ?_⟩⟩
  obtain ⟨l, x, y, z, u⟩ := (h p m).2 j n
  exact ⟨x, by simp only [dim, z, u], by rw [y], by simp only [Rg.s, y], by have := v j l (y ▸ (h p m).1.1); dsimp only; rw [← y]; exact this _⟩
#print axioms wp_node
#print axioms RecursiveGate.ver_nM
end GenericNodeText.AnyLog
