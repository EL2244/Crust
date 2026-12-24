import RecursiveVerifier.NodeFoldRun
import LedgerRules.FrameFromRows
import LedgerRules.LeafAcceptedRelation
/-! ROWS => NODE: frame, children accepted up to their claims, the fold. -/
set_option linter.unusedSectionVars false
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField List RecursiveVerifier.Tag
open Leaf hiding Out
open CompiledCircuits.FrameRows (xr v4)
open TowerProofs (mle trunc)
open TowerProofs.HiddenFolds (ek)
attribute [local irreducible] Wp
variable (ρ : Env) (B : ℕ → Cu → Prop) (N : Nd) (S : Shp) (mb : ℕ → ℕ → ℕ → Bool)
/-- header words at o, 0 past the end -/
def Hw (o i : ℕ) : K := (vk ρ (hdr N o)).getD i 0
noncomputable def ac (h : ℕ → K) (i : ℕ) : FF := iF ⟨h (10 + 3 * i), h (10 + (3 * i + 1)), h (10 + (3 * i + 2))⟩
/-- the accumulator of the header h is true of M -/
def Dec (pt : ℕ) (M : ℕ → FF) (h : ℕ → K) : Prop := ac h pt = mle (R pt (ac h)) M
def Hr (o : ℕ) (d : D Tm) : Prop := (Tag.kh7 1 N.n (cD N.ka) (Hw ρ N o)).Runs (BB ρ B 99) (D4 ρ d)
def Nd.Ok (dm : ℕ) (f : Tag.Fo) : Prop := N.id < 256 ∧ N.lo < 256 ∧ N.hi < 256 ∧ N.n ≤ 256 ∧ (N.kids ≠ [] → (f.k = N.kids.length ∧ f.pt = N.pt ∧ f.zk = N.zk ∧ f.cw = (5 + 3 * (93 + 2 * S.nb) + 3) / 4 * 4) ∧ (∀ a ∈ f.cs, a.2.2 = false) ∧
  (12 ≤ N.nb ∧ S.nb ≤ N.nb) ∧ N.ib ≤ 8 ∧ ∀ k ∈ N.kids, k.2 = sp S dm ∧ ∀ i ∈ k.1, i < 2 ^ N.ib)
deriving instance DecidableEq for Sp
instance (dm f) : Decidable (N.Ok S dm f) := by unfold Nd.Ok; infer_instance
def Kd.el (x : Kd) : List E := x.f.v1 :: x.v2 :: x.f.mu :: x.f.z :: x.f.xz ++ x.f.al :: x.f.rl ++ x.f.s ++ x.rw
structure KdOk (o : ℕ) (x : Kd) : Prop where
  f : FoOk ρ S mb x.f
  rw : x.rw.length = S.nb + 8
  acc : x.acc = els ((hdr N o).drop 10) (N.pt + 1)
  ids : x.ids.length = N.ib ∧ (ρ.v o).toNat < 2 ^ N.ib ∧ ∀ y, TowerProofs.eqT (vs ρ x.ids) y = if y = (ρ.v o).toNat then 1 else 0
  h : Hr ρ B N o x.h
  bind : ∃ c z, x.bind = x.h.l ++ c :: (x.el.flatMap E.l ++ z) ∧ (c.v ρ).toNat % 256 = (ρ.v o).toNat
  len : x.bind.length = (5 + 3 * (93 + 2 * S.nb) + 3) / 4 * 4
variable (fo : ℕ → Tag.Fo) (ok : ∀ i, (fo i).ok) (key : DD)
/-- the fold is a run of the last game's verifier; if it is no FOLD event, truth passes down -/
def Fold (ks : List Kd) : Prop := ∃ (x : Fin 256 × Fin 256) (o d e a : _), x.2 = N.id ∧ (Tag.fl fo ok key).D2 (BB ρ B 99) x o d e ∧ (fL fo ok key).Ex (BB ρ B 99) x ((fo x.2).V d e) 0 key o (wds o) [] false a ∧
  ∀ Mt, (∀ q < 3, Mt q = (S.fr mb).Mb q) → (fo x.2).Tru (S.fr mb) (N.nb + 2) N.nb (Mx (N.nb + 2) N.nb Mt) d a → Dec N.pt (Mx (N.nb + 2) N.nb Mt) (Hw ρ N 0) →
    ∀ j y, ks[j]? = some y → Dec N.pt (Mx (N.nb + 2) N.nb Mt) (Hw ρ N (1000 * j + 1000)) ∧ V1 ρ S mb y.f ∧ V2 ρ S mb (fun q => Mt (q + 32 * (ρ.v (1000 * j + 1000)).toNat)) y.f y.rw y.v2
variable {ρ B N S mb fo ok key}
theorem dE_hdr (o i) : dE (vk ρ ((hdr N o).drop 10)) i = ac (Hw ρ N o) i := by simp only [dE, ac, Hw, vk, map_drop, getD_eq_getElem?_getD, getElem?_drop]
theorem wp_hdr (l : N.n ≤ 256) (o) : Wp ρ B (kh7 1 N.ka (hdr N o)) (Hr ρ B N o) := by
  have := wp_kh7 (ρ := ρ) (B := B) (cl := 1) N.ka (m := hdr N o) (by omega) (by rw [hdr, len_R]; exact ⟨by unfold Nd.n; omega, l⟩); rwa [show (hdr N o).length = N.n from len_R ..] at this
theorem ek_fold (f h : ℕ → K) : ∀ (l : List ℕ) s, ek (l.foldl (fun u i => u ^^^ kmul (f i) (h i)) s) = ek s + (l.map fun i => ek (f i) * ek (h i)).sum
  | [], _ => by simp
  | i :: l, s => by rw [foldl_cons, ek_fold f h l, TowerProofs.HiddenFolds.ek_xor, TowerProofs.HiddenFolds.ek_mul, map_cons, sum_cons, add_assoc]
theorem wp_padN (l : 128 < 3 * N.pt ∧ N.n ≤ 256) : Wp ρ B (if N.zk then padsN N else pure (ZS N.pt, [])) fun p => p.1.length = N.pt ∧ p.2.length = (if N.zk then 19 else 0) ∧ ∃ w q : ℕ → K,
    (∀ i < N.pt, fn ρ p.1 i = dE ((if 0 < 2 * N.zk.toNat then ckTop (3 * N.pt) q 0 else []) ++ if 1 < 2 * N.zk.toNat then ckTop (3 * N.pt) q 1 else []) i) ∧ (N.zk → ∀ (f : Tag.Fo) (m : List K), (∀ i, m.getD (f.cw * f.k + i) 0 = (gk p.2 i).v ρ) →
      (Tag.kh7 3 12 (cD N.kc) w).Runs (BB ρ B 99) (.of (m.getD · 0) (f.cw * f.k)) ∧ (Tag.kh7 2 (3 * N.pt) (cD N.kp) q).Runs (BB ρ B 99) (f.lt m (ckTop 12 w 0))) := by
  cases N.zk
  · exact .pure ⟨length_replicate, rfl, 0, 0, fun i m => by simp [fn, g, ZS, m, dE, show iF ⟨0#64, 0#64, 0#64⟩ = 0 from iF_zero], nofun⟩
  unfold Nd.n at l
  simp only [if_true]; unfold padsN
  wp wp_news _ with p, lp
  wp wp_kh7 _ (by omega) (by omega) with a, ha
  wp wp_vars _ _ with t, lt
  wp wp_news _ with y, ly
  wp wp_kh7 _ (by omega) (by omega) with d, hd
  wp wp_mr 4 fun q _ => wp_is _ _ with u, ⟨-, hu⟩
  rw [lp] at ha; rw [ly] at hd
  refine .pure ⟨len_R .., by simp [lt, hint, D.l], ((vk ρ y).getD · 0), ((vk ρ p).getD · 0), fun i m => ?_, fun _ f m e => ⟨?_, ?_⟩⟩; rotate_left
  · have e0 := e 0; rw [Nat.add_zero] at e0; rw [TowerProofs.Rows.D.of, e0, e, e, e]; exact hd
  · convert ha using 1
    have : ∀ q < 4, (range 8).foldl (fun u i => u ^^^ kmul (m.getD (f.cw * f.k + 4 + q + i) 0) ((ckTop 12 ((vk ρ y).getD · 0) 0).getD (4 + i) 0)) ((ckTop 12 ((vk ρ y).getD · 0) 0).getD q 0 ^^^ m.getD (f.cw * f.k + 15 + q) 0) = (gk a.l q).v ρ := fun q c => by
      have k : ∀ i < 16, (ckTop 12 ((vk ρ y).getD · 0) 0).getD i 0 = (gk y i).v ρ := fun i b => by rw [v_gk]; exact (get_R _ _).trans ((if_pos b).trans (by simp))
      have e' : ∀ i, m.getD (f.cw * f.k + (4 + i)) 0 = (gk t i).v ρ := fun i => by rw [e, Nat.add_comm]; rfl
      have z := hu () q c; simp only [dv_R, ev_k, v_xr, TowerProofs.HiddenFolds.ek_xor] at z
      refine TowerProofs.HiddenFolds.ek_inj ?_
      rw [ek_fold, ← R, R_cg (h := fun i => ek ((gk t (q + i)).v ρ) * ek ((gk y (4 + i)).v ρ)) fun i b => by rw [k _ (by omega), ← e', ← Nat.add_assoc, ← Nat.add_assoc], sum_R, z, TowerProofs.HiddenFolds.ek_xor, k q (by omega), ← e', show f.cw * f.k + (4 + (11 + q)) = f.cw * f.k + 15 + q by omega]
      linear_combination (ek ((gk y q).v ρ) + ek (m.getD (f.cw * f.k + 15 + q) 0)) * f2
    simp only [Tag.Fo.lt, TowerProofs.Rows.D.of]; rw [this _ (by omega), this _ (by omega), this _ (by omega), this _ (by omega)]; rfl
  · rw [fn_els, trunc, if_pos m, if_pos (by decide), if_pos (by decide), dE, dE, ck_get _ l.1 (by omega), ck_get _ l.1 (by omega), ck_get _ l.1 (by omega)]
theorem f2get {α β} {Q : α → β → Prop} {a b} (h : Forall₂ Q a b) : ∀ (j : ℕ) v, a[j]? = some v → ∃ y, b[j]? = some y ∧ Q v y := by
  induction h with | nil => nofun | cons q _ ih => intro j v e; cases j; exacts [⟨_, rfl, Option.some.inj e ▸ q⟩, ih _ v e]
set_option maxHeartbeats 800000 in
theorem wp_foldN {dm ks} (h : N.Ok S dm (fo N.id)) (ne : N.kids ≠ []) (r : (ρ.v 1).toNat < 256) (lk : ks.length = N.kids.length) (hk : ∀ j y, ks[j]? = some y → KdOk ρ B N S mb (1000 * j + 1000) y) :
    Wp ρ B (foldN N ks) fun _ => Fold ρ B N S mb fo ok (D4 ρ (v4 2)) ks := by
  obtain ⟨h1, -, -, h4, h5⟩ := h; obtain ⟨⟨f1, f2, f3, f4⟩, cm, nb, ib, -⟩ := h5 ne
  let x : Fin 256 × Fin 256 := (⟨_, r⟩, ⟨_, h1⟩)
  have T := tr_fl (ρ := ρ) (ok := ok) (key := D4 ρ (v4 2)) (x := x) (w := wF N) (by simp [x, wF, FrameRows.v_var]) rfl cm
  have o4 := (ok N.id).2.2.2.1; rw [f2] at o4
  have k0 : 0 < ks.length := lk ▸ length_pos_iff.2 ne
  have hm : ∀ y ∈ ks, ∃ o, KdOk ρ B N S mb o y := fun y m => let ⟨j, e⟩ := getElem?_of_mem m; ⟨_, hk j y e⟩
  have bl : ∀ y ∈ ks, y.bind.length = (fo N.id).cw := fun y m => let ⟨_, e⟩ := hm y m; f4 ▸ e.len
  have fl : (ks.flatMap (·.bind)).length = (fo N.id).cw * (fo N.id).k := by rw [length_flatMap, map_congr_left bl, map_const', sum_replicate_nat, f1, lk, Nat.mul_comm]
  unfold foldN
  wp wp_any _ with -, -
  wp wp_padN ⟨o4.1, h4⟩ with p, ⟨p1, p2, w, q, p3, p4⟩
  generalize hM : ks.flatMap (·.bind) ++ p.2 = m
  have lm : m.length = (fo N.id).n := by rw [← hM, length_append, fl, p2, Tag.Fo.n, f3]
  have ec : NodeText.calls 1 ((m.length, false) :: replicate N.pt (6, false)) = (fo N.id).cs.map unG := by rw [calls_eq, lm, Tag.Fo.cs, map_map, f2]; rfl
  simp only [ec]
  wp wp_ab T (t := start _ _) (suffix_refl _) m false with t, st
  wp wp_pows _ (by omega) with mu, ⟨m1, m2⟩
  wp wp_dot0 _ with c, hc
  wp wp_srp (α := List K × FF × List FF × FF) T _ p.1 0 t c st.1.1 (fun i u => (p3 i (p1 ▸ u)).trans (by rw [Nat.zero_add])) with o, ⟨o1, o2⟩
  wp wp_eqT _ (by omega) with e64, ⟨-, h64⟩
  wp wp_eqT _ (by omega) with e32, ⟨-, h32⟩
  wp wp_eqT _ (by omega) with b64, ⟨-, hb⟩
  rw [p1] at o1 o2
  wp wp_mp (Q := fun (y : Kd) (u : List E) => u.length = 3 ∧ fn ρ u 0 = mle (vs ρ o.1) (TowerProofs.eqT (vs ρ (y.acc.take N.pt))) ∧ fn ρ u 1 = mle (vs ρ o.1) ((S.fr mb).w1 (N.nb + 2) N.nb (ev ρ y.f.z) (ev ρ y.f.al) (vs ρ y.f.xz) (vs ρ y.f.rl) (fn ρ y.f.s)) ∧
      ∀ i, (∀ z, TowerProofs.eqT (vs ρ y.ids) z = if z = i then 1 else 0) → fn ρ u 2 = mle (vs ρ o.1) ((S.fr mb).w2 (N.nb + 2) N.nb i (ev ρ y.f.mu) (ev ρ y.f.al) (vs ρ y.f.xz) (vs ρ y.rw))) ks (fun y m => let ⟨_, e⟩ := hm y m
    (wp_any _).bind fun _ _ => (wp_u0 o1 (by rw [e.acc]; exact len_R ..)).bind fun _ a => (wp_u1 o1 nb e.f h32 h64 hb).bind fun _ b => (wp_u2 o1 nb e.f h32 e.ids.1 e.ids.2.2 e.rw).bind fun _ c => (wp_any _).bind fun _ _ =>
      .pure ⟨rfl, a, b, fun i z => by have := (z i).symm.trans (e.ids.2.2 i); rw [if_pos rfl] at this; rw [show i = _ from by_contra fun n => one_ne_zero (this.trans (if_neg n))]; exact c⟩) with u, hu
  wp wp_dot0 _ with a, ha
  wp wp_any _ with y, -
  wp wp_is _ _ with -, hy
  refine (wp_eqs (by simp [hdr, Nd.n, length_flatMap, E.l, map_const', o1]; omega)).mono fun _ he => ?_
  obtain ⟨-, z, ez, -, zc, st⟩ := st
  have at' : ∀ j v, ks[j]? = some v → TowerProofs.Rows.D.of ((vk ρ m).getD · 0) ((fo N.id).cw * j) = D4 ρ v.h ∧ ((vk ρ m).getD ((fo N.id).cw * j + 4) 0).toNat % 256 = (ρ.v (1000 * j + 1000)).toNat ∧
      ∀ i < v.el.length, (fo N.id).E (vk ρ m) j i = fn ρ v.el i := fun j v e => by
    obtain ⟨s, es⟩ := flat_drop p.2 ks j v bl e; obtain ⟨c, s', b1, b2⟩ := (hk j v e).bind
    rw [hM, b1] at es
    have g : ∀ i, (vk ρ m).getD ((fo N.id).cw * j + i) 0 = (vk ρ (m.drop ((fo N.id).cw * j))).getD i 0 := fun i => by simp only [vk, map_drop, getD_eq_getElem?_getD, getElem?_drop]
    have g0 := g 0; rw [Nat.add_zero] at g0
    refine ⟨by rw [TowerProofs.Rows.D.of, g0, g, g, g, es]; rfl, by rw [g, es]; exact b2, fun i l => ?_⟩
    rw [Tag.Fo.E, vk, ← map_drop, ← drop_drop, es, ← dE_flat (s' ++ s) _ i l, ← append_assoc]; rfl
  have gk' : ∀ j < (fo N.id).k, ∃ v, ks[j]? = some v := fun j l => ⟨_, getElem?_eq_getElem (by omega)⟩
  have D := fold_d3 (B := BB ρ B 99) (ok := ok) (key := D4 ρ (v4 2)) (x := x) (ka := cD N.ka) (H := fun j => Hw ρ N (1000 * j + 1000)) (o := z) (by rw [ez]; exact (length_map _).trans lm) (show 4 ≤ (fo N.id).cw by omega)
    (fun k v e => by obtain ⟨a, u, c⟩ := zc k v e; obtain ⟨b, u', rfl⟩ := Option.map_eq_some_iff.1 (getElem?_map.symm.trans u); exact ⟨b, u', c.trans (((ok _).1 b (mem_of_getElem? u')).2.1 ▸ ct_un)⟩)
    (fun j l => by obtain ⟨v, e⟩ := gk' j l; have := (hk j v e).h; rw [Hr, ← (at' j v e).1, ← ez, show N.n = 13 + 3 * (fo N.id).pt by rw [f2, Nd.n]; omega] at this; exact this)
    (fun k => by have := p4 (f3 ▸ k) (fo N.id) (vk ρ m) fun i => (by rw [← hM, vk, map_append, getD_append_right _ _ _ _ (by simp only [length_map, fl]; omega), length_map, fl, Nat.add_sub_cancel_left, v_gk]; rfl); rw [← ez, ← f2] at this; exact this)
  generalize hd : (fun j => if j < 2 * (fo x.2).k then _ else _ : ℕ → List K) = d at D
  have hA : ∀ j < (fo N.id).k, ∀ i ≤ N.pt, Tag.Fo.A d j i = ac (Hw ρ N (1000 * j + 1000)) i := fun j l i b => by
    have c := fun i => ck_get (n := 13 + 3 * (fo N.id).pt) (i := i) (Hw ρ N (1000 * j + 1000)) (by omega)
    simp only [getD_eq_getElem?_getD] at c
    simp only [← hd, x, Tag.Fo.A, dE, ac, getD_eq_getElem?_getD, getElem?_drop, if_pos (show 2 * j < 2 * (fo N.id).k by omega), if_pos (show 2 * j + 1 < 2 * (fo N.id).k by omega), show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, show 2 * j % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega]
    rw [c _ (by omega), c _ (by omega), c _ (by omega)]
  have kd : ∀ j v, ks[j]? = some v → let E := (fo N.id).E (vk ρ m) j; let L := (fo N.id).L (vk ρ m) j; let n := S.nb + 8
      (E 0 = ev ρ v.f.v1 ∧ E 1 = ev ρ v.v2 ∧ E 2 = ev ρ v.f.mu ∧ E 3 = ev ρ v.f.z ∧ E (4 + n) = ev ρ v.f.al) ∧ (L 4 n = vs ρ v.f.xz ∧ L (5 + n) 8 = vs ρ v.f.rl ∧ L (77 + n) n = vs ρ v.rw) ∧ (∀ c < 64, E (13 + n + c) = fn ρ v.f.s c) ∧
      (range N.pt).map (Tag.Fo.A d j) = R N.pt (ac (Hw ρ N (1000 * j + 1000))) ∧ ∀ i ≤ N.pt, fn ρ v.acc i = Tag.Fo.A d j i := fun j v e => by
    have k := hk j v e; have a := (at' j v e).2.2; have x1 := k.f.xz; have x2 := k.f.rl; have x3 := k.f.s; have x4 := k.rw
    have jl : j < (fo N.id).k := by have := (List.getElem?_eq_some_iff.1 e).1; omega
    rw [show v.el.length = 2 * S.nb + 93 by simp [Kd.el]; omega] at a
    simp only [Kd.el, fn_app, length_append, length_cons, x1, x2, x3] at a
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun c l => ?_, R_cg fun i l => hA j jl i l.le, fun i l => by rw [k.acc, fn_els, trunc, if_pos (by omega), dE_hdr, hA j jl i l]⟩
    iterate 4 rw [a _ (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]; rfl
    · rw [a _ (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), show 4 + (S.nb + 8) - _ = 0 by omega]; rfl
    · rw [vs_eq, x1]; exact R_cg fun i l => by rw [a _ (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), Nat.add_comm]; rfl
    · rw [vs_eq, x2]; exact R_cg fun i l => by rw [a _ (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), show 5 + (S.nb + 8) + i - _ = i + 1 by omega]; rfl
    · rw [vs_eq, x4]; exact R_cg fun i l => by rw [a _ (by omega), if_neg (by omega)]; congr 1; omega
    · rw [a _ (by omega), if_pos (by omega), if_neg (by omega)]; congr 1; omega
  have sm : ∀ (l : List (List E)) (F : ℕ → FF), (∀ y ∈ l, y.length = 3) → (∀ i < 3 * (fo N.id).k, fn ρ (l.getD (i / 3) []) (i % 3) = F i) → dv ρ (l.flatten.zip mu) = ∑ i ∈ Finset.range (3 * (fo N.id).k), ev ρ t.ch ^ i * F i := fun l F a b => by
    rw [dv_zip _ _ (n := 3 * (fo N.id).k) (by omega)]; exact Finset.sum_congr rfl fun i n => by have := Finset.mem_range.1 n; rw [fn3 _ _ a, b i this, m2 i (by omega), mul_comm]
  refine ⟨x, z, d, _, (vk ρ m, ev ρ t.ch, vs ρ o.1, ev ρ o.2.1), rfl, D, .send ?_, fun Mt h0 tr dc j v e => ?_⟩
  · rw [take_of_length_le (by rw [ez]; exact ((length_map _).trans lm).le), ez]
    rw [show ∀ L v, ix L (start L v) = 0 from fun _ _ => Nat.sub_self _] at st
    refine .send (st _ _ _ _ _ _ _ (fun c g => ?_) (o2 (fun o => .ret (vk ρ m, ev ρ t.ch, o)) [] _ ⟨[], .ret⟩))
    simp only [g.ch, x]
    rw [bind_at, ← sm (ks.map fun x => [NodeText.g x.acc N.pt, x.f.v1, x.v2]) _ (forall_mem_map.2 fun _ _ => rfl) fun i l => ?_, ← flatMap_def, ← hc, f2, f3]; rfl
    obtain ⟨v, e⟩ := gk' (i / 3) (by omega); have k := kd _ v e
    rw [getD_eq_getElem?_getD, getElem?_map, e, Tag.Fo.vv, f2]
    obtain q | q | q : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    all_goals rw [q]
    exacts [k.2.2.2.2 _ le_rfl, k.1.1.symm, k.1.2.1.symm]
  have jl : j < (fo N.id).k := by have := (List.getElem?_eq_some_iff.1 e).1; omega
  have ow : ∀ i < N.pt + 1, ac (Hw ρ N 0) i = fn ρ (o.1 ++ [y]) i := fun i l => by rw [← dE_hdr, he, ← dE_flat [] _ i (by simp; omega), append_nil]
  have tr := tr (by
    rw [Dec, ow _ (by omega), fn_app, if_neg (by omega), o1, Nat.sub_self, R_cg (h := fn ρ o.1) fun i l => by rw [ow i (by omega), fn_app, if_pos (by omega)], ← o1, ← vs_eq] at dc
    dsimp only; rw [← hy, ← dc, dv_cons, dv_nil, add_zero, ha, sm u _ (fun y n => let ⟨_, e⟩ := getElem?_of_mem n; let ⟨_, _, c⟩ := f2get hu.flip _ _ e; c.1) fun i l => ?_]; rfl
    obtain ⟨v, e⟩ := gk' (i / 3) (by omega); obtain ⟨⟨-, -, k3, k4, k5⟩, ⟨k6, k7, k8⟩, k9, -, k11⟩ := kd _ v e; obtain ⟨b, eb, -, c0, c1, c2⟩ := f2get hu _ _ e
    rw [getD_eq_getElem?_getD, eb, Tag.Fo.ww]; dsimp only [x]; rw [k3, k4, k5, k6, k7, k8, f2, (at' _ v e).2.1]
    obtain q | q | q : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    all_goals rw [q]
    · rw [if_pos rfl, ← R, ← R_cg fun i l => k11 i l.le, ← take_R _ (Nat.le_succ _), ← show v.acc.length = N.pt.succ by rw [(hk _ v e).acc]; exact len_R .., ← vs_eq, ← vsT]; exact c0
    · rw [if_neg (by omega), if_pos rfl, Fr.w1, show trunc 64 (fun c => (fo N.id).E (vk ρ m) (i / 3) (13 + (S.nb + 8) + c)) = trunc 64 (fn ρ v.f.s) from funext fun c => by unfold trunc; split; exacts [k9 c ‹_›, rfl]]; exact c1
    · exact c2 _ (hk _ v e).ids.2.2)
  have c := Tag.Fo.claims (fo N.id) (S.fr mb) (N.nb + 2) N.nb (vk ρ m) d (s := 5 + N.ib) (j := j) f2 ⟨by omega, Nat.add_le_add_right nb.2 2, by omega, nb.2, by omega⟩ h0 fun i l => tr _ (show 3 * j + i < 3 * (fo N.id).k by omega)
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, ⟨k6, k7, k8⟩, k9, k10, -⟩ := kd j v e
  dsimp only at c; rw [k1, k2, k3, k4, k5, k6, k7, k8, f2, k10, hA j jl _ le_rfl, (at' j v e).2.1, Nat.add_sub_cancel_left] at c
  exact ⟨c.1, c.2.1.trans (Finset.sum_congr rfl fun b n => by rw [k9 b (Finset.mem_range.1 n)]), c.2.2 (hk j v e).ids.2.1⟩
theorem wp_lt (a b) : Wp ρ B (ltT a b) fun l => l.v ρ = (FrameRows.lt a b).v ρ := (wp_any _).bind fun _ _ => .pure rfl
theorem wp_less (a b) : Wp ρ B (less a b) fun _ => (a.v ρ).toNat < (b.v ρ).toNat := (wp_lt a b).bind fun _ e => (wp_zeros _).mono fun _ h => by
  have n : ¬ (Tm.out 1 (sbc a b (cs 1))).v ρ = 1#64 := by simpa [FrameRows.lt, FrameRows.xr, sbc, CompiledCircuits.alu, v_ap, v_out, sem] using e.symm.trans (h _ (.head _))
  have p := mt (fun z => (v_carry (ρ := ρ) a b (cs 1)).2 (.inl z)) n; have q := mt (fun z => (v_carry (ρ := ρ) a b (cs 1)).2 (.inr ⟨z, rfl⟩)) n; omega
theorem wp_geq (a b) : Wp ρ B (geq a b) fun _ => (b.v ρ).toNat ≤ (a.v ρ).toNat := (wp_lt a b).bind fun _ e => (wp_zeros _).mono fun _ h =>
  FrameRows.ge_v _ _ (by have := h _ (.head _); simp only [FrameRows.ge, v_ap, map_cons, map_nil, e] at this ⊢; exact this)
/-- the picks are one-hot -/
theorem pick1 {y} : ∀ (l : List K) r s j, (∀ z ∈ FrameRows.pick y r s j l, z.v ρ = 0) → (r.v ρ ≠ 0 → r.v ρ = 1 ∧ y.v ρ = s.v ρ ∧ ∀ i < l.length, ρ.v (j + i) = 0) ∧
    (r.v ρ = 0 → s.v ρ = 0 → ∃ n < l.length, y.v ρ = l.getD n 0 ∧ ∀ i < l.length, ρ.v (j + i) = if i = n then 1 else 0)
  | [], r, s, _, h => by
    simp only [FrameRows.pick, forall_mem_cons, FrameRows.xr_v, v_cs] at h; exact ⟨fun _ => ⟨h.1, h.2.1, nofun⟩, fun e => absurd (h.1.symm.trans e) (by decide)⟩
  | c :: l, r, s, j, h => by
    have ⟨a, h⟩ := forall_mem_cons.1 h
    have a : kmul (r.v ρ) (ρ.v j) = 0#64 := by simpa [v_ap, sem, dotK, FrameRows.v_var] using a
    have ih := pick1 l _ _ _ h
    rw [v_xr, v_xr, show (ap (.sc c) [FrameRows.v j]).v ρ = kmul (ρ.v j) c from rfl, FrameRows.v_var] at ih
    have sh : ∀ i, j + (i + 1) = j + 1 + i := fun i => by omega
    refine ⟨fun p => ?_, fun p q => ?_⟩
    · have z := ((kmul_eq_zero _ _).1 a).resolve_left p; rw [z, zero_kmul, BitVec.xor_zero, BitVec.xor_zero] at ih
      exact ⟨(ih.1 p).1, (ih.1 p).2.1, fun i u => by cases i; exacts [z, sh _ ▸ (ih.1 p).2.2 _ (by simpa using u)]⟩
    rw [show r.v ρ = 0#64 from p, show s.v ρ = 0#64 from q, BitVec.zero_xor, BitVec.zero_xor] at ih
    by_cases z : ρ.v j = 0
    · obtain ⟨n, n1, n2, n3⟩ := ih.2 z (by rw [show ρ.v j = 0#64 from z]; exact zero_kmul _)
      exact ⟨n + 1, by simpa, n2, fun i u => by cases i; exacts [z, by rw [sh, n3 _ (by simpa using u)]; simp]⟩
    · obtain ⟨n1, n2, n3⟩ := ih.1 z
      exact ⟨0, by simp, by rw [n2, n1]; exact one_kmul c, fun i u => by cases i; exacts [n1, sh _ ▸ n3 _ (by simpa using u)]⟩
theorem low8 : ∀ i < 256, ∀ r < 256, (BitVec.ofNat 64 i ^^^ kmul (.ofNat 64 r) 256).toNat % 256 = i := fun i a r b => by
  rw [(by decide +kernel : ∀ r < 256, kmul (.ofNat 64 r) 256 = .ofNat 64 (256 * r)) r b, BitVec.toNat_xor, show 256 = 2 ^ 8 from rfl, Nat.xor_mod_two_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 2 ^ 8 * r % 2 ^ 64 % 2 ^ 8 = 0 by omega, Nat.xor_zero]; omega
variable {Y : Type} (sh : Y → Sh) (ok' : ∀ x, (sh x).ok) (dm' : ∀ x y, (sh x).dm = (sh y).dm → x = y) (y : Y)
variable (ρ B N S mb) in
/-- child j with ids pk -/
def KidOk (j : ℕ) (pk : List ℕ) (x : Kd) : Prop := let o := 1000 * j + 1000; let xs := vk ρ (cs 1 :: x.h.l ++ [FrameRows.v o, FrameRows.v (o + 1), cs 0])
  KdOk ρ B N S mb o x ∧ (ρ.v o).toNat ∈ pk ∧ (ρ.v (o + 1)).toNat < (ρ.v 1).toNat ∧ (∀ t ∈ N.top, ρ.v (o + 1) = .ofNat 64 t) ∧ d4 ρ.v (o + 2) = d4 ρ.v 2 ∧
  ∀ (hr : (ρ.v (o + 1)).toNat < 256) Mg, V1 ρ S mb x.f → V2 ρ S mb (Mg xs) x.f x.rw x.v2 → ∃ m, (builtIop sh ok' dm' hr (D4 ρ (v4 2))).Acc (BB ρ B j) y ((S.builtIop mb).V Mg) (xs, m)
variable (ρ B N S mb fo ok) in
/-- what a node's text gives; h = own digest -/
def NodeOk (h : D Tm) (ks : List Kd) : Prop := ρ.v 0 = .ofNat 64 N.id ∧ (N.lo ≤ (ρ.v 1).toNat ∧ (ρ.v 1).toNat ≤ N.hi) ∧ Hr ρ B N 0 h ∧
  (d4 ρ.v 6 = d4 ρ.v 300 ∨ N.tp ∧ BB ρ B 98 (⟨D4 ρ (v4 308), ctD 0 (lfK 33 27), cD N.kt, ⟨255, 0, 0, 0⟩⟩, ⟨cD N.t0, cD N.t1⟩)) ∧
  (∀ (j : ℕ) k, N.kids[j]? = some k → ∃ x, ks[j]? = some x ∧ KidOk ρ B N S mb sh ok' dm' y j k.1 x) ∧ (N.kids ≠ [] → Fold ρ B N S mb fo ok (D4 ρ (v4 2)) ks)
variable {sh ok' dm' y} {dm : ℕ} (fit : FitShape S) (e : sh y = S.sh dm)
theorem d4_eq {a b} (h : vk ρ (v4 a).l = vk ρ (v4 b).l) : d4 ρ.v a = d4 ρ.v b := by simp only [vk, v4, D.l, map_cons, cons.injEq] at h; exact D.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1
include fit e
theorem wp_kid {x : (List ℕ × Sp) × ℕ} {pk j o} (ho : 1000 * x.2 + 1000 = o) (h1 : x.1.1 = pk) (h2 : x.1.2 = sp S dm) (h3 : x.2 = j) (n : N.n ≤ 256) (ib : N.ib ≤ 8) (hp : ∀ i ∈ pk, i < 2 ^ N.ib) (r : (ρ.v 1).toNat < 256) : Wp ρ B (kid N x) (KidOk ρ B N S mb sh ok' dm' y x.2 pk) := by
  unfold kid KidOk; dsimp only; rw [ho, h1, h2, h3]
  wp wp_any _ with -, -
  wp wp_zeros _ with -, z
  wp wp_less _ _ with -, ls
  wp wp_hdr n _ with h, hh
  wp wp_eqs rfl with -, ek'
  simp only [FrameRows.v_var] at ls
  wp wp_ver (w := ⟨j, FrameRows.v (o + 1), dm⟩) (ok := ok') (dm := dm') (hr := ls.trans r) mb fit e (by simp [FrameRows.v_var]) _ _ with v, ⟨v1, v2, v3⟩
  wp wp_any _ with -, -
  obtain ⟨z1, z2⟩ := forall_mem_append.1 z
  obtain ⟨i, i1, i2, i3⟩ := (pick1 _ _ _ _ z1).2 rfl rfl
  rw [length_map] at i1 i3
  have m : pk.getD i 0 ∈ pk := by rw [getD_eq_getElem _ _ i1]; exact getElem_mem _
  have b := hp _ m; have b8 : 2 ^ N.ib ≤ 2 ^ 8 := Nat.pow_le_pow_right two_pos ib
  have i2 : ρ.v o = .ofNat 64 (pk.getD i 0) := i2.trans (by simp [getD, i1])
  have i4 : (ρ.v o).toNat = pk.getD i 0 := by rw [i2, BitVec.toNat_ofNat]; omega
  refine .pure ⟨⟨v1, v2, rfl, ⟨len_R .., i4 ▸ b, fun u => ?_⟩, hh, ⟨_, _, append_assoc .., ?_⟩, ?_⟩, i4 ▸ m, ls, fun t q => (FrameRows.xr_v _ _).1 (z2 _ (mem_map_of_mem (Option.mem_toList.2 q))), d4_eq ek', fun _ => v3⟩
  · rw [i4, ← eqT_bits _ _ _ b, vs, map_R]; congr 1; refine R_cg fun c _ => ?_
    rw [ev_k, mix, ek_lin, Finset.sum_eq_single i (fun t q w => by rw [FrameRows.v_var, i3 t (Finset.mem_range.1 q), if_neg w]; exact (congrArg _ TowerProofs.HiddenFolds.ek_0).trans (mul_zero _)) (fun q => absurd (Finset.mem_range.2 i1) q), FrameRows.v_var, i3 i i1, if_pos rfl]
    obtain q | q := Nat.mod_two_eq_zero_or_one (pk.getD i 0 / 2 ^ c) <;> simp only [q] <;> simp [TowerProofs.HiddenFolds.ek_0, TowerProofs.HiddenFolds.ek_1]
  · have := low8 _ (b.trans_le b8) _ (ls.trans r); rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← i2] at this; rw [i4, v_xr, v_sc, FrameRows.v_var, FrameRows.v_var]; exact this
  · have : ∀ l : List E, (l.flatMap E.l).length = 3 * l.length := fun l => by simp [length_flatMap, E.l, map_const', Nat.mul_comm]
    simp only [length_append, length_cons, this, length_replicate, v1.xz, v1.rl, v1.s, v2, D.l, length_nil]; omega
theorem wp_nodeN (h : N.Ok S dm (fo N.id)) : Wp ρ B (nodeN N) fun x => NodeOk ρ B N S mb fo ok sh ok' dm' y x.1 x.2 := by
  unfold nodeN
  wp wp_any _ with -, -
  wp wp_zeros _ with -, z
  wp wp_geq _ _ with -, g1
  wp wp_geq _ _ with -, g2
  have ⟨_, h2, h3, h4, h5⟩ := h
  simp only [FrameRows.v_var, v_c64, BitVec.toNat_ofNat] at g1 g2
  have r : (ρ.v 1).toNat < 256 := by omega
  wp wp_mp (Q := fun k x => KidOk ρ B N S mb sh ok' dm' y k.2 k.1.1 x) _ (fun k m => by
    have m := fst_mem_of_mem_zipIdx m; have u := (h5 (ne_nil_of_mem m)).2.2.2; exact wp_kid fit e rfl rfl (u.2 _ m).1 rfl h4 u.1 (u.2 _ m).2 r) with ks, hk
  refine Wp.bind (Ψ := fun _ => N.kids ≠ [] → Fold ρ B N S mb fo ok (D4 ρ (v4 2)) ks) (.ite (fun c => .pure fun n => absurd (isEmpty_iff.1 c) n) fun c => (wp_foldN h (mt isEmpty_iff.2 c) r (by simpa using hk.length_eq.symm) fun j v q => by
    obtain ⟨k, a, b⟩ := f2get hk.flip _ _ q; rw [getElem?_zipIdx] at a; obtain ⟨_, -, a⟩ := Option.map_eq_some_iff.1 a; rw [show j = k.2 from (Nat.zero_add j).symm.trans (congrArg Prod.snd a)]; exact b.1).mono fun _ f _ => f) fun _ fd => ?_
  wp wp_hdr h4 0 with d, hd
  refine Wp.bind (.ite (fun c => ?_) fun _ => (wp_eqs (a := (v4 6).l) (b := (v4 300).l) rfl).mono fun _ q => Or.inl (d4_eq q)) fun _ t => .pure ⟨(FrameRows.xr_v _ _).1 (z _ (.head _)), ⟨by omega, by omega⟩, hd, t, fun j k q => f2get hk j (k, j) (by simp [getElem?_zipIdx, q]), fd⟩
  unfold tpN
  wp wp_any _ with -, -
  wp wp_call .. with u, ⟨⟨lo, hi⟩, b, hu⟩
  refine (wp_zeros _).mono fun _ q => ?_
  obtain ⟨q1, q2⟩ := forall_mem_append.1 q
  by_cases t : ρ.v 304 = 1
  · have t : (ap (.bit 304) []).v ρ = 1 := by simp [v_ap, sem, t]
    have : ∀ (u : List Tm) (l : List K), (vk ρ u).length = l.length → (∀ x ∈ zipWith (fun p q => ap .gate [xr p (cs q), ap (.bit 304) []]) u l, x.v ρ = 0) → vk ρ u = l := fun u => by
      induction u with
      | nil => exact fun l a _ => (length_eq_zero_iff.1 a.symm).symm
      | cons p u ih => rintro (_ | ⟨c, l⟩) a w; cases a; exact congrArg₂ cons ((FrameRows.xr_v _ _).1 (FrameRows.gate_v _ _ (w _ (.head _)) t)) (ih l (Nat.succ.inj a) fun x m => w x (.tail _ m))
    have := hu.symm.trans (this u _ (by rw [hu]; rfl) q2)
    cases lo; cases hi; simp only [TowerProofs.Rows.D.l, D.l, if_true, cons_append, nil_append, cons.injEq] at this
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := this; exact .inr ⟨c, b⟩
  · have t : (ap .not [ap (.bit 304) []]).v ρ = 1 := by simpa [v_ap, sem] using t
    simp only [v4, D.l, zipWith_cons_cons, forall_mem_cons] at q1
    have f := fun {x y} h => (FrameRows.xr_v (ρ := ρ) x y).1 (FrameRows.gate_v _ _ h t)
    exact .inl (D.ext (f q1.1) (f q1.2.1) (f q1.2.2.1) (f q1.2.2.2.1))
omit fit e in
variable (ρ N) in
/-- the calls that the text lists for owner j -/
def Lists (j : ℕ) (u : Cu) : Prop := ∃ c ∈ (run N).2.c, c.1 = j ∧ c.2 ρ = u
/-- ROWS => NODE -/
theorem node_rows (h : N.Ok S dm (fo N.id)) {b cap p L w} (k : check N b cap p L = true) (one : w 168 = 1#64) (bk : ∀ i < cap, BK RealLg (RowChecker.blk w i)) (sat : (glueC b).Sat w) : let ρ := L.env w realC fun _ _ => []
    NodeOk ρ (Lists ρ N) N S mb fo ok sh ok' dm' y (run N).1.1 (run N).1.2 ∧ (d4 w 169 = V4 ρ (run N).1.1 ∧ w 173 = ρ.v 0 ∧ w 174 = ρ.v 1 ∧ w 175 = 0) ∧ vk ρ (ports N) = (p.port.map (·.2)).map w := by
  intro ρ
  obtain ⟨z, u, q⟩ := check_sat real_graph (fun _ _ => []) one bk k (tableC_holds sat)
  have := wp_nodeN (ρ := ρ) (B := Lists ρ N) (mb := mb) (ok := ok) (ok' := ok') (dm' := dm') fit e h
  unfold Wp at this
  exact ⟨this {} ⟨z, fun c m => ⟨c, m, rfl, rfl⟩⟩, ⟨D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl), u 4 _ rfl, u 5 _ rfl, u 6 _ rfl⟩, q⟩
/-- the seven ids, any keys -/
theorem okTop (a b c d e f : Dg) : let n := fun i l h t k z => (⟨i, l, h, t, k, 13, 3, z, z, a, b, c, d, e, f⟩ : Nd); let z := ([1, 2, 3, 4], spZ); let y := ([5, 6], spY)
    (∀ N ∈ [n 1 0 0 none [] true, n 2 0 0 none [] true, n 3 1 12 none [z, z] true, n 4 1 13 none [z] true, n 5 6 18 none (replicate 4 ([4], spZ)) true], N.Ok RecursiveVerifier.shZ 1 (foSeal N.id)) ∧
    ∀ N ∈ [n 6 7 19 none [y, y] true, n 8 20 20 (some 19) [([6], spY)] false], N.Ok RecursiveVerifier.shY 2 (foSeal N.id) := by
  simp only [forall_mem_cons, not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [Nd.Ok, Nd.n, Nd.pt] <;> decide +kernel
#print axioms okTop
#print axioms wp_foldN
#print axioms node_rows
end RecursiveVerifier.NodeText
