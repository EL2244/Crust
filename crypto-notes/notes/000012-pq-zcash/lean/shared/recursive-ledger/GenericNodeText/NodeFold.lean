import GenericNodeText.InterfaceWeights
import GenericNodeText.LoggedCalls
import RecursiveGate.VerifierCut
import RecursiveVerifier.HashLayerRounds
import RecursiveVerifier.RowsToNode
/-! The fold of a node's text is an accepted run of the fold's verifier. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace GenericNodeText
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep RecursiveGate
open CompiledCircuits hiding ev ev_add Rg
open Leaf (D Dg d4)
open CompiledCircuits.FrameRows (xr v4)
open TowerProofs (mle trunc IP IOP Log)
open TowerProofs.ChildLayoutSteps (Cell)
open TowerProofs.HiddenFolds (ek ptE)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → NodeText.Cu → Prop} {Ms : Log Wi Cell}
theorem wp_srp {Y : WideChildren.Hl} {Ω : Y.Ok ρ B} (pd : ℕ → FF) : ∀ (l : List E) j t c, Ω.Inv t → (∀ i < l.length, fn ρ l i = pd (j + i)) → Wp ρ B (WideChildren.sr Y false l t c) fun o => Ω.Inv o.2.2.2 ∧ o.1.length = l.length ∧
    WideChildren.Fw Ω t (srp dE ch pd l.length j (ev ρ c)) (vs ρ o.1, ev ρ o.2.1) o.2.2.2
  | [], _, _, _, i, _ => .pure ⟨i, rfl, .ret rfl⟩
  | p :: l, j, t, c, i, h => by
    unfold WideChildren.sr
    wp WideChildren.wp_rd i 6 false with m, hm
    wp wp_mad _ _ _ with u, hu
    wp wp_mad _ _ _ with c', hc
    wp wp_any _ with y, -
    wp wp_srp pd l (j + 1) _ c' (Ω.inv hm.2).1 (fun i u => (h (i + 1) (by simpa)).trans (by rw [Nat.add_right_comm]; rfl)) with o, ⟨o0, o1, o2⟩
    have e : ev ρ (Y.ch m.2) + pd j = ev ρ (p + Y.ch m.2) := by rw [ev_add, add_comm, show ev ρ p = pd j from h 0 (by simp)]
    refine .pure ⟨o0, congrArg (· + 1) o1, .msg hm (fun _ => WideChildren.co_ch) ?_⟩
    rw [e, nx_eq, ← ev_el, ← ev_el, ← ev_add c, ← hu, ← hc]; exact o2.bind (.ret rfl)
variable (ρ B Ms) (R : Rg) (i : ℕ)
/-- kh hashes into Ms -/
def Kh (kh : D Tm → List Tm → M (D Tm)) : Prop := ∀ k m, 0 < m.length ∧ m.length ≤ 256 → Wp ρ B (kh k m) fun y => ∃ e, Ms e ∧ dg e = D4 ρ y ∧ ms e.1 = vk ρ m ∧ e.1.1 = D4 ρ k
/-- the layer Y runs on the fold's layout -/
def Fl (Y : WideChildren.Hl) : Prop := ∃ Ω : Y.Ok ρ B, ∀ {α ky t u e m q} {k : Cell → WideChildren.Pg α} {a : α}, Ω.Ini ky t → R.key = D4 ρ ky → Ω.St t m false u → (∀ c, Ω.Co u c → k c = q) → Ω.Kp e u [] q a → ∃ o G, wds o = m ∧ (R.flay i).Ex Ms () (.coin 0 k) 0 R.key o m [] false G a
/-- the child's name, with a run if there is one -/
noncomputable def Kd.nm (x : Kd) : Nm := let n := fun G => (⟨vk ρ x.m, D4 ρ x.h, G, vk ρ x.y.v1.l, vk ρ x.y.v2.l⟩ : Nm); n (Classical.epsilon fun G => x.y.Ok ρ R Ms (n G))
/-- what the fold reads of a child -/
def Fk (x : Kd) : Prop := let n := x.nm ρ Ms R; (R.st n).l = vk ρ x.y.st.l ∧ x.cl.map (ev ρ ·.v) = [dE (n.m.drop 10) (R.np n.id), dE n.v1 0, dE n.v2 0] ∧ x.cl.map (·.W ρ (dim R i)) = [R.wt i n 0, R.wt i n 1, R.wt i n 2] ∧
  ∀ c ∈ x.cl, ∀ y ∈ c.sk, ev ρ y.2 = ∏ j ∈ Finset.range 64, (ev ρ y.1 + ptE j) ∧ ev ρ y.2 ≠ 0
variable {ρ B Ms R i} {kh : D Tm → List Tm → M (D Tm)} {H : Tm → WideChildren.Hl} {N : Nd} (hk : Kh ρ B Ms kh)
include hk
theorem Kh.pa (k) {m : List Tm} (l : 0 < m.length ∧ m.length ≤ 256) : Wp ρ B (kh k m) fun y => Pa Ms [] (vk ρ m) (D4 ρ y) := (hk k m l).mono fun _ ⟨_, a, b, c, _⟩ => b ▸ c ▸ .nil a
theorem wp_pads (z : N.zk = (R.s i).zk) (l : N.dm.n ≤ 256) : Wp ρ B (if N.zk then pads kh N else pure (ZS N.dm.pt, [])) fun p => p.1.length = N.dm.pt ∧ ∃ q, (∀ j < N.dm.pt, fn ρ p.1 j = dE q j) ∧ R.Pads Ms i q (vk ρ p.2) := by
  unfold Rg.Pads; rw [← z]
  cases N.zk
  · exact .pure ⟨length_replicate, [], fun i m => by simp [fn, g, ZS, m, dE, show iF ⟨0#64, 0#64, 0#64⟩ = 0 from iF_zero], rfl, rfl⟩
  unfold Dm.n at l; have : 0 < N.dm.pt := by unfold Dm.pt; omega
  simp only [if_true]; unfold pads
  wp wp_news _ with p, lp
  wp hk.pa _ (by omega) with a, ha
  wp wp_vars _ _ with t, lt
  wp wp_news _ with y, ly
  wp hk.pa _ (by omega) with d, hd
  wp wp_mr 4 fun q _ => wp_is _ _ with u, ⟨-, hu⟩
  have lt : (vk ρ t).length = 15 := by simpa [vk, hint] using lt
  have e : ∀ j < 15, (vk ρ (t ++ d.l)).getD j 0 = (gk t j).v ρ := fun j b => by rw [v_gk, vk, map_append, getD_append _ _ _ _ (by rwa [← lt] at b)]; rfl
  refine .pure ⟨len_R .., vk ρ p, fun i m => by rw [fn_els, trunc, if_pos m], by rw [vk, map_append, length_append]; exact congrArg (· + 4) lt, vk ρ y, ?_, ?_⟩
  · convert hd using 1
    have : ∀ j, (vk ρ (t ++ d.l)).getD (15 + j) 0 = (vk ρ d.l).getD j 0 := fun j => by rw [show vk ρ (t ++ d.l) = vk ρ t ++ vk ρ d.l from map_append, getD_append_right _ _ _ _ (lt.le.trans (by omega)), lt, Nat.add_sub_cancel_left]
    simp only [w4, TowerProofs.Rows.D.of]; rw [this 1, this 2, this 3, this 0]; rfl
  convert ha using 1
  have : ∀ q < 4, (range 8).foldl (fun u j => u ^^^ kmul ((vk ρ (t ++ d.l)).getD (q + j) 0) ((vk ρ y).getD (4 + j) 0)) ((vk ρ y).getD q 0 ^^^ (vk ρ (t ++ d.l)).getD (11 + q) 0) = (gk a.l q).v ρ := fun q c => by
    have z := hu () q c; simp only [dv_R, ev_k, v_xr, TowerProofs.HiddenFolds.ek_xor] at z
    refine TowerProofs.HiddenFolds.ek_inj ?_
    rw [ek_fold, ← NodeText.R, R_cg (h := fun i => ek ((gk t (q + i)).v ρ) * ek ((gk y (4 + i)).v ρ)) fun i b => by rw [e _ (by omega), ← v_gk], sum_R, z, TowerProofs.HiddenFolds.ek_xor, e _ (by omega), ← v_gk]
    linear_combination (ek ((gk y q).v ρ) + ek ((gk t (11 + q)).v ρ)) * f2
  simp only [TowerProofs.Rows.D.of]; rw [this _ (by omega), this _ (by omega), this _ (by omega), this _ (by omega)]; rfl
theorem wp_fold (hH : ∀ t, Fl ρ B Ms R i (H t)) (d : N.dm = dim R i) (z : N.zk = (R.s i).zk) (l : N.dm.n ≤ 256 ∧ 6 ≤ R.nb i) {ks : List Kd} (ne : ks ≠ []) (ky : R.key = D4 ρ (v4 2)) (h : ∀ x ∈ ks, Fk ρ Ms R i x) :
    Wp ρ B (fold kh H N ks) fun _ => R.Fold Ms i (ks.map (Kd.nm ρ Ms R)) (vk ρ (hdr N.dm 0)) := by
  have k0 := length_pos_iff.2 ne
  have np : N.dm.pt = R.np i := by rw [d]; rfl
  unfold fold
  obtain ⟨Ω, fin⟩ := hH (xr (c64 N.tw) (sc 4096 (xr (FrameRows.v 1) (sc 1048576 (FrameRows.v 0)))))
  wp Ω.start _ with t0, ⟨i0, i1⟩
  wp wp_pads hk z l.1 with p, ⟨p1, q, p2, p3⟩
  wp Ω.ab i0 _ _ with t, st
  wp wp_pows _ (by omega) with mu, ⟨m1, m2⟩
  wp wp_dot0 _ with c, hc
  wp wp_srp (dE q) p.1 0 t c (Ω.inv st).1 (fun j u => (p2 j (p1 ▸ u)).trans (by rw [Nat.zero_add])) with o, ⟨o0, o1, o2⟩
  wp wp_eqT _ (by omega) with e64, ⟨-, h64⟩
  wp wp_eqT _ (by omega) with e32, ⟨-, h32⟩
  wp wp_eqT _ (by omega) with b64, ⟨-, hb⟩
  rw [p1] at o1 o2
  wp wp_mp (Q := fun (y : Kd) (u : List E) => vs ρ u = (y.cl.map (·.W ρ (dim R i))).map (mle (vs ρ o.1))) ks (fun y m => (wp_any _).bind fun _ _ =>
    (wp_mp _ fun c n => wp_wt o1 (by rw [d]; exact Nat.add_le_add_right l.2 2) h64 h32 hb ((h y m).2.2.2 c n)).bind fun a b => (wp_any _).bind fun _ _ => .pure (by
      rw [← d, map_map]; exact forall₂_eq_eq_eq ▸ forall₂_map_left_iff.2 (forall₂_map_right_iff.2 b.flip))) with u, hu
  wp wp_dot0 _ with a, ha
  wp wp_any _ with y, -
  wp wp_is _ _ with -, hy
  refine (wp_eqs (by simp [hdr, Dm.n, length_flatMap, E.l, map_const', o1]; omega)).mono fun _ he => ?_
  have sm : ∀ (l : List (List E)) (F : ℕ → FF), (∀ y ∈ l, y.length = 3) → (∀ j < 3 * ks.length, fn ρ (l.getD (j / 3) []) (j % 3) = F j) → dv ρ (l.flatten.zip mu) = ∑ j ∈ Finset.range (3 * ks.length), ev ρ ((H _).ch t) ^ j * F j := fun l F a b => by
    rw [dv_zip _ _ (n := 3 * ks.length) (by omega)]; exact Finset.sum_congr rfl fun j n => by have := Finset.mem_range.1 n; rw [fn3 _ _ a, b j this, m2 j (by omega), mul_comm]
  have gk' : ∀ j < 3 * ks.length, ∃ v, ks[j / 3]? = some v := fun j l => ⟨_, getElem?_eq_getElem (by omega)⟩
  have ow : ∀ j < N.dm.pt + 1, dE ((vk ρ (hdr N.dm 0)).drop 10) j = fn ρ (o.1 ++ [y]) j := fun j l => by rw [vk, ← map_drop, ← vk, he, ← dE_flat [] _ j (by simp; omega), append_nil]
  obtain ⟨z, G, ez, ex⟩ := fin (k := fun c => (match ch c with | none => IP.rej | some μ => (srp dE ch (dE q) N.dm.pt 0 (∑ j ∈ Finset.range (3 * ks.length), μ ^ j * R.vv (ks.map (Kd.nm ρ Ms R)) j)).bind fun o => .ret (μ, o)).andThen .ret) i1 ky st
    (fun c g => by
      simp only [WideChildren.co_ch g]
      rw [bind_at, ← sm (ks.map (·.cl.map (·.v))) _ (forall_mem_map.2 fun x m => by simpa using congrArg length (h x m).2.1) fun j l => ?_, ← flatMap_def, ← hc]; rfl
      obtain ⟨v, e⟩ := gk' j l
      rw [getD_eq_getElem?_getD, getElem?_map, e, Rg.vv, getElem?_map, e, fn_vs]; exact congrArg (getD · (j % 3) 0) ((show vs ρ (v.cl.map (·.v)) = _ from map_map).trans (h v (mem_of_getElem? e)).2.1))
    (o2 _ _ _ (fun o => .ret (ev ρ ((H _).ch t), o)) _ (Ω.ret o0))
  refine ⟨q, _, z, G, _, p3, ez.trans ?_, by rw [length_map, ← np, ez]; exact .send ex, ?_, ?_⟩
  · rw [vk, map_append, map_append, Rg.bind, map_flatMap, map_flatMap, flatMap_map, flatMap_map]
    refine congrArg₂ _ (congrArg₂ _ (flatMap_congr fun x m => ?_) rfl) rfl
    rw [map_append, map_cons, v_xr, v_sc, v_gk, v_gk, (h x m).1]; rfl
  · rw [← np, ← o1]; exact (vs_eq _).trans (R_cg fun j l => by rw [ow j (by omega), fn_app, if_pos l])
  rw [← np, ow _ (by omega), fn_app, if_neg (by omega), o1, Nat.sub_self, length_map]
  dsimp only; rw [← hy, dv_cons, dv_nil, add_zero, ha, sm u _ (fun y n => let ⟨_, e⟩ := getElem?_of_mem n; let ⟨x, m, c⟩ := f2get hu.flip _ _ e; by simpa [(h x (mem_of_getElem? m)).2.2.1] using congrArg length c) fun j l => ?_]; rfl
  obtain ⟨v, e⟩ := gk' j l; obtain ⟨b, eb, c⟩ := f2get hu _ _ e
  rw [getD_eq_getElem?_getD, eb, Rg.ww, getElem?_map, e, fn_vs, Option.getD_some, c, (h v (mem_of_getElem? e)).2.2.1]
  obtain r | r | r : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  all_goals rw [r]; rfl
#print axioms wp_fold
end GenericNodeText
