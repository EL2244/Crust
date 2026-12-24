import HiddenChildCommitment.FrontReplay
import ShortChild.ChildOracleProofPremises
import LedgerRules.ChildRelationWeights
import ShortChild.CircuitArithmeticValues
import ShortChild.CutFormSoundness
import ShortChild.CompiledSideTests
import ShortChild.ChildTextLayers
/-! Assembly: the pure text, read on the events, makes the oracle proof accept. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.ShortChildVerifier
open TowerField SignatureRow SignatureCalls TowerProofs Finset Classical OracleLayers Lay IndexMaps
open TowerProofs.KeccakLincheck (back)
open TowerProofs.HiddenFolds (ek cd chE s0Short s1Short s2Short ek_inj)
open CompiledCircuits.IndexedVerifierText (Rv dE Rs nxt cw tiV lyV laysV rV Ly)
noncomputable def co (w : List K) : FF := iF ⟨w.getD 0 0, w.getD 1 0, w.getD 2 0⟩
theorem ch_eq : chE = fun c : TowerProofs.CellExtract.Cell => some (co (c 0).hi.l) := funext fun c => if_pos (by simp)
noncomputable def val (σ : ℕ → K) (x : List ℕ × IndexedVerifierText.Sp) : Rv FF := (x.1.map σ, cw co σ x.2)
variable (ρ : Env)
def RV (n : ℕ) (r : Rn) (v : Rv FF) : Prop := r.1.map (ev ρ) = (List.range n).map (dE v.1) ∧ ev ρ r.2 = v.2
def LV (y : List Rn × List F) (v : Ly FF) : Prop := ∃ a b h m, y.1 = a ++ b ++ [h] ++ [m] ∧ List.Forall₂ (RV ρ 2) a v.1 ∧ List.Forall₂ (RV ρ 3) b v.2.1 ∧ RV ρ 6 h v.2.2.1 ∧ RV ρ 5 m v.2.2.2 ∧ v.1.length = 16 ∧ v.2.1.length = 7 ∧ y.2.length = 20
variable (chid : List ℕ) (pk : LedgerRules.ChainCircuits.W4)
noncomputable abbrev RH := LedgerRules.ChainCircuits.ChildWeights.hcChild (ek 2) yF 10 2 pk cd
def TiOk (t : Ti) (a : FF × List FF × FF × FF) : Prop := t.x.map (ev ρ) = a.2.1 ∧ ev ρ t.c1 = a.2.2.1 ∧ t.th.map (ev ρ) = [1, a.1 ^ 2 ^ 20, (a.1 ^ 2 ^ 20) ^ 2] ∧ ev ρ t.nx = mle (a.2.1.take 12) (rf 12 a.1 1) ∧ ev ρ t.iv = mle (a.2.1.take 12) (rf 12 a.1 2)
noncomputable def bk (f : Lf) := back (ev ρ f.c) (ev ρ f.ey[·]!) (ev ρ f.zl[·]!) (ev ρ f.zh[·]!)
/-- ties -/
def HT : Prop := ∀ (i : In) x ti ab, i.sw.map (ev ρ) = (List.range 55).map (fun j => ek (x.getD j 0)) → ev ρ (ml i.p i.ip 1) = 0 → ev ρ (ml (i.p + 1) i.iq 1) = 0 → List.Forall₂ (RV ρ 2) i.ti ti → ti.length = 26 → RV ρ 2 i.ab ab →
  let t := tiesT (pinned chid) i; let R := RH pk; let a := tiV dE R x (ev ρ i.p) ti ab; (ev ρ i.p ≠ 0 ∧ ev ρ i.p ≠ 1) ∧ TiOk ρ t a ∧ (∀ h z, R.U0 a h z = (t.wl.map (ev ρ)).getD h 0 * ek 2 ^ z) ∧
    t.rI.map (ev ρ) = IndexMaps.pick 0 (a.2.1.take R.o ++ (a.2.1.drop (R.o + 6)).take 4) R.σ ∧ ev ρ t.v = a.2.2.2 + a.2.2.1 ^ 2 * mle (a.2.1.drop (R.o + 6)) fun q => R.t3 a (R.P x · q)
/-- layers -/
def HL : Prop := ∀ (t : Ti) ly lv, t.rI.length = 16 → t.wl.length = 4 → lv.length = 12 → List.Forall₂ (LV ρ) ly lv → (∀ x ∈ (layersT t ly).z, ev ρ x = 0) →
  let b := laysV yF dE (fun k => KeccakPerm.RC.getD (24 - 12 + k) 0) lv (t.rI.map (ev ρ), KeccakLincheck.dt fun h z => (t.wl.map (ev ρ)).getD h 0 * ek 2 ^ z, ev ρ t.v); let s := layersT t ly
  s.r.map (ev ρ) = b.1 ∧ ev ρ s.v = b.2.2 ∧ b.2.1 = bk ρ s.f ∧ s.f.ey.length = 5 ∧ s.f.zl.length = 8 ∧ s.f.zh.length = 8
/-- the table of weights -/
def HO : Prop := ∀ (t : Ti) a rI (f : Lf) pt, TiOk ρ t a → a.2.1.length = 26 → rI.length = 16 → pt.length = 15 → f.ey.length = 5 ∧ f.zl.length = 8 ∧ f.zh.length = 8 →
  ev ρ (omT (pinned chid) t rI f pt).1 = mle (pt.map (ev ρ)) ((RH pk).om a ((IndexMaps.pick 0 (rI.map (ev ρ)) (RH pk).σ').drop 12) (bk ρ f))
variable (t : IndexedVerifierText.Text)
def Good (l : List IndexedVerifierText.Sp) : Prop := ∀ s ∈ l, s.b ≠ t.mb ∧ (s.hi = true ∨ s.cm = 0 ∧ s.ix = [])
/-- the opening -/
def HQ : Prop := ∀ l P μ Om (x : List K), let i := inOf (pinned chid) (rounds t.sp []); Good t l → rounds l [] = (rounds t.sp []).drop 344 → P.length = 27 → (∀ z ∈ opnT (pinned chid) i P, ev ρ z = 0) → μ &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 →
  let y := ((sl P 17 10).reverse ++ sl P 12 5 ++ sl P 5 7).map (ev ρ); eqT y 0 ≠ 0 ∧ IndexedVerifierText.Rn t ρ.v (· = x) l μ [] ((HiddenFolds.top HiddenFolds.ptE dE chE ([s1Short, s2Short].map fun u => HiddenFolds.lv u (HiddenFolds.dec3 u.nr) (IndexedVerifierText.rpM 6 μ u)) (HiddenFolds.lv s0Short (HiddenFolds.dec0 64) (IndexedVerifierText.rpM 6 μ s0Short)) 0 HiddenFolds.TF
    (fun z => Om * eqT y 0 * eqT ((P.take 5).map (ev ρ)) z) (fun i => eqT y i / eqT y 0) (Om * ev ρ i.w)).bind fun _ => .ret x)
variable {ρ t chid pk} {σ : ℕ → K}
theorem rv_rn {n x} (h : 3 * n ≤ x.1.length) : RV ρ n (rn n x) (val ρ.v x) := by
  refine ⟨?_, rfl⟩
  simp only [rn, trip, cut, R, List.map_map, List.length_map, List.length_take_of_le h, show (3 * n + 3 - 1) / 3 = n by omega]
  refine List.map_congr_left fun i m => congrArg iF ?_
  have := List.mem_range.1 m
  have g : ∀ j < 3, (((((x.1.take (3 * n)).map wF).drop (3 * i)).take 3).map (·.a)).getD j (cs 0) = vw x.1[3 * i + j]! ∧ (x.1.map ρ.v).getD (3 * i + j) 0 = ρ.v x.1[3 * i + j]! := fun j c => by
    simp [c, show 3 * i + j < 3 * n by omega, show 3 * i + j < x.1.length by omega, List.getElem?_take]; rfl
  exact T.ext ((congrArg (·.v ρ) (g 0 (by omega)).1).trans (g 0 (by omega)).2.symm) ((congrArg (·.v ρ) (g 1 (by omega)).1).trans (g 1 (by omega)).2.symm) ((congrArg (·.v ρ) (g 2 (by omega)).1).trans (g 2 (by omega)).2.symm)
theorem rv_all {n} {l : List (List ℕ × IndexedVerifierText.Sp)} (h : ∀ x ∈ l, 3 * n ≤ x.1.length) : List.Forall₂ (RV ρ n) (l.map (rn n)) (l.map (val ρ.v)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]; exact fun x m => rv_rn (h x m)
theorem nxt_rounds {x r} : ∀ l b, Good t l → rounds l b = x :: r → ∃ l', nxt t σ l (b.map σ) = some (x.1.map σ, x.2, l') ∧ rounds l' [] = r ∧ Good t l'
  | s :: l, b, g, e => by
    have a := g s (.head _); have g' : Good t l := fun _ m => g _ (.tail _ m)
    rw [nxt, if_neg a.1, IndexedVerifierText.mw, ← List.map_append]; rw [rounds] at e; split at e
    · cases e; exact ⟨l, if_pos ‹_›, rfl, g'⟩
    · rw [if_neg ‹_›, if_pos (a.2.resolve_left ‹_›)]; exact nxt_rounds l _ g' e
theorem rs_rounds {r} : ∀ a l, Good t l → rounds l [] = a ++ r → (∀ x ∈ a, pl x.2 = true) → ∃ l', Rs co t σ l (a.map (val σ)) l' ∧ rounds l' [] = r ∧ Good t l'
  | [], l, g, e, _ => ⟨l, .nil, e, g⟩
  | x :: a, l, g, e, p => by
    obtain ⟨u, n, e, g⟩ := nxt_rounds (σ := σ) l [] g e; have := p x (.head _); simp only [pl, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
    exact (rs_rounds a u g e fun _ m => p _ (.tail _ m)).imp fun _ y => ⟨.cons n this.1 this.2 y.1, y.2⟩
theorem sl_add {α} (l : List α) (a m n) : sl l a (m + n) = sl l a m ++ sl l (a + m) n := by simp [sl, List.take_add]
theorem sl_one {α} (l : List α) {a} (h : a < l.length) : sl l a 1 = [l[a]] := by rw [sl, List.drop_eq_getElem_cons h]; rfl
theorem sl_len {α} (l : List α) {a n} (h : a + n ≤ l.length) : (sl l a n).length = n := by simp [sl]; omega
theorem lin_ev {l v} (h : List.Forall₂ (RV ρ 2) l v) : ∀ c u, ev ρ (linT l c) = (rV (fun _ v m r => quad v (dE m 0) (dE m 1) r) v (u, ev ρ c)).2 ∧ (coins l).map (ev ρ) = v.map (·.2) := by
  induction h with
  | nil => exact fun _ _ => ⟨rfl, rfl⟩
  | @cons x w l v a _ ih =>
    intro c u; obtain ⟨h, y⟩ := x; have := ih (ml y (ml y h[1]! (c + h[1]!)) h[0]!) (u ++ [w.2])
    rw [show ev ρ (ml y _ _) = quad (ev ρ c) (dE w.1 0) (dE w.1 1) w.2 by
      simp only [ev_ml, ev_add, ev_get, show h.map _ = _ from a.1, show ev ρ y = _ from a.2, quad]; simp [List.range_succ]; linear_combination (w.2 * (dE w.1 0 + dE w.1 1)) * f2] at this
    exact ⟨by rw [linT, List.foldl_cons, rV, List.foldl_cons]; exact this.1, congrArg₂ List.cons a.2 this.2⟩
theorem lays_len (l : List (Ly FF)) (rc) : ∀ a, (∀ y ∈ l, y.1.length = 16) → a.1.length = 16 → (laysV yF dE rc l a).1.length = 16 := by
  induction l with | nil => exact fun _ _ => id | cons y l ih => exact fun _ c _ => ih _ (fun _ m => c _ (.tail _ m)) (by rw [IndexedVerifierText.layV, IndexedVerifierText.rndV, IndexedVerifierText.rV_fst]; simpa using c y (.head _))
theorem ey {P u : List F} (a : P.length = 15) (b : u.length = 16) : let Q := P.take 10 ++ sl u 14 2 ++ P.drop 10 ++ sl u 2 10
    ((sl Q 17 10).reverse ++ sl Q 12 5 ++ sl Q 5 7).map (ev ρ) = IndexMaps.pick 0 ((P.map (ev ρ)).drop 5 ++ (IndexMaps.pick 0 (u.map (ev ρ)) (RH pk).σ').take (RH pk).o) (RH pk).κ ∧ (Q.take 5).map (ev ρ) = (P.map (ev ρ)).take 5 := by
  rw [show (RH pk).σ' = [2, 3, 4, 5, 14, 15, 6, 7, 8, 9, 10, 11, 0, 1, 12, 13] from (by decide : LedgerRules.ChainCircuits.ChildWeights.sg' 10 2 = _), show (RH pk).κ = [21, 20, 19, 18, 17, 16, 13, 12, 11, 10, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 14, 15] from (by decide : LedgerRules.ChainCircuits.ChildWeights.kap 10 2 = _), show (RH pk).o = 12 from rfl]
  iterate 15 (obtain _ | ⟨_, P⟩ := P; · cases a)
  iterate 16 (obtain _ | ⟨_, u⟩ := u; · cases b)
  cases P; cases u; exact ⟨rfl, rfl⟩; cases b; cases a
theorem hL (ρ) : HL ρ := fun _ _ _ a b c y z => layers_ok' (hm_ev ρ) ⟨a, b, c⟩ y z
attribute [local irreducible] tiesT layersT omT opnT laysV tiV ev Rl.om Rl.U0 HiddenFolds.top
set_option maxHeartbeats 800000 in
theorem follows (n : (RH pk).Num) (k : okS t = true) (h : ∀ ρ, HT ρ chid pk ∧ HO ρ chid pk ∧ HQ ρ chid t) :
    ∀ σ, (∀ x ∈ zs (pinned chid) (inOf (pinned chid) (rounds t.sp [])), ev ⟨σ, realC, fun _ _ => []⟩ x = 0) → (∀ j < 55, σ (193 + j) = ((pc t).map σ).getD j 0) ∧
    (σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 → IndexedVerifierText.Rn t σ (· = (pc t).map σ) t.sp 0 [] (IndexedVerifierText.VH (RH pk) [s1Short, s2Short] s0Short 64 6 54)) := fun σ z => by
  obtain ⟨hT, hO, hQ⟩ := h ⟨σ, realC, fun _ _ => []⟩
  generalize hρ : (⟨σ, realC, fun _ _ => []⟩ : Env) = ρ at *; obtain rfl : σ = ρ.v := by rw [← hρ]
  simp only [okS, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, n1, n2, n3, n4⟩, k4⟩, k5⟩, w1⟩, w2⟩, w3⟩, w4⟩ := k
  have lj : lgc (pinned chid).J = 2 := show lgc 4 = 2 by decide +kernel
  have pe : ∀ {s}, pl s = true → s.cm = 0 ∧ s.ix = [] := fun x => by simpa [pl] using x
  have es : t.sp = t.sp.take 6 ++ t.sp[6] :: t.sp.drop 7 := by rw [← List.drop_eq_getElem_cons, List.take_append_drop]
  rw [sl_one _ n1, List.forall_mem_singleton] at k2
  have ep : pc t = (t.sp.take 6 ++ [t.sp[6]]).flatMap fun s => List.range' (256 * s.b + 168) 8 := by rw [pc, List.take_succ_eq_append_getElem]
  have er : rounds t.sp [] = (pc t, t.sp[6]) :: rounds (t.sp.drop 7) [] := by
    have : ∀ u b, (∀ s ∈ u, s.hi = false) → rounds (u ++ t.sp[6] :: t.sp.drop 7) b = (b ++ (u ++ [t.sp[6]]).flatMap fun s => List.range' (256 * s.b + 168) 8, t.sp[6]) :: rounds (t.sp.drop 7) [] := fun u => by
      induction u with | nil => simp [rounds, k2.1.1, -List.getElem_cons_drop] | cons s u ih => exact fun b a => by rw [List.cons_append, rounds, if_neg (by simp [a]), ih _ fun _ m => a _ (.tail _ m)]; simp
    rw [ep]; exact (congrArg (rounds · []) es).trans (this _ _ fun s m => (k1 s m).1)
  have lp : (pc t).length = 56 := by simp [pc, List.length_flatMap]; omega
  have hq := hQ; unfold HQ at hq; clear hQ
  generalize rounds t.sp [] = r at *
  rw [sl_one _ (by omega), List.forall_mem_singleton, List.isEmpty_iff] at k4
  obtain ⟨l, a1, a2, a3⟩ := nxt_rounds (σ := ρ.v) (x := r[1]) (r := r.drop 2) _ [] (fun s m => ⟨(k3 s m).1, (k3 s m).2.imp_right pe⟩) (by rw [← List.drop_eq_getElem_cons, er]; rfl)
  obtain ⟨l', b1, b2, b3⟩ := rs_rounds (σ := ρ.v) (r := r.drop 344) _ l a3 (a2.trans (by rw [sl, show 344 = 2 + 342 from rfl, ← List.drop_drop, List.take_append_drop])) k5
  let g := fun a n => (sl r a n).map (val ρ.v); let o := fun a => (g a 1).headD ([], 0)
  have go : ∀ a < 344, g a 1 = [o a] ∧ ∀ k, (∀ x ∈ sl r a 1, 3 * k ≤ x.1.length) → ∃ h, (sl r a 1).map (rn k) = [h] ∧ RV ρ k h (o a) := fun a c => by
    simp only [g, o, sl_one r (show a < _ by omega), List.forall_mem_singleton]; exact ⟨rfl, fun k x => ⟨_, rfl, rv_rn x⟩⟩
  let ly : List (Ly FF) := R 12 fun k => (g (29 + 25 * k) 16, g (29 + 25 * k + 16) 7, o (29 + 25 * k + 23), o (29 + 25 * k + 24))
  have dc : g 2 342 = g 2 26 ++ o 28 :: ((ly.flatMap fun y => y.1 ++ (y.2.1 ++ [y.2.2.1, y.2.2.2])) ++ g 329 15) := by
    have ga : ∀ a m n, g a (m + n) = g a m ++ g (a + m) n := fun a m n => by simp only [g, sl_add, List.map_append]
    have : ∀ k ≤ 12, g 29 (25 * k) = (List.range k).flatMap fun k => g (29 + 25 * k) 16 ++ (g (29 + 25 * k + 16) 7 ++ [o (29 + 25 * k + 23), o (29 + 25 * k + 24)]) := fun k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih => exact fun c => by rw [List.range_succ, List.flatMap_append, ← ih (by omega), List.flatMap_singleton, mul_add, ga, ga _ 16 9, ga _ 7 2, ga _ 1 1, (go _ (by omega)).1, (go _ (by omega)).1]; rfl
    rw [ga 2 26 316, ga _ 1 315, ga _ 300 15, (go _ (by omega)).1, this 12 le_rfl]; simp only [ly, R, List.flatMap_map]; rfl
  generalize hi : inOf (pinned chid) r = i at *
  obtain ⟨ab, c1, c2⟩ := (go 28 (by omega)).2 2 w2
  have ei : i.sw = (ws 0 193 55).map kF ∧ i.a = ((pc t).take 55).map wF ∧ ev ρ i.p = cw co ρ.v r[1].2 ∧ i.ti = (sl r 2 26).map (rn 2) ∧ i.ab = ab ∧ i.li = (sl r 329 15).map (rn 2) ∧ List.Forall₂ (LV ρ) i.ly ly := by
    subst hi; simp only [inOf, lj]
    refine ⟨rfl, by rw [er]; exact congrArg _ (List.append_nil _), show ev ρ ((sl r 1 1).map (rn 0))[0]!.2 = _ by rw [sl_one _ (by omega)]; exact (rv_rn (n := 0) (Nat.zero_le _)).2, rfl, show ((sl r 28 1).map (rn 2))[0]! = ab by rw [c1]; rfl, rfl, ?_⟩
    refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun k m => ?_))
    have m := List.mem_range.1 m; have w := w4 k m
    obtain ⟨h, h1, h2⟩ := (go _ (by omega)).2 6 w.1.2; obtain ⟨u, u1, u2⟩ := (go _ (by omega)).2 5 w.2
    exact ⟨_, _, h, u, by rw [← h1, ← u1]; rfl, rv_all w.1.1.1, rv_all w.1.1.2, h2, u2, by simp only [g, List.length_map]; exact sl_len _ (by omega), by simp only [g, List.length_map]; exact sl_len _ (by omega), by dsimp only; split <;> rfl⟩
  obtain ⟨e1, e2, e3, e4, rfl, e5, e6⟩ := ei
  simp only [zs, lj, show (pinned chid).LR = 10 from rfl, Nat.reduceAdd, List.forall_mem_append, List.forall_mem_cons] at z
  obtain ⟨⟨⟨⟨z1, z2, z3, -⟩, z4⟩, -⟩, z5, z6⟩ := z
  have sw : ∀ j < 55, ρ.v (193 + j) = ((pc t).map ρ.v).getD j 0 := fun j c => ek_inj (by
    have := z1 _ (List.getElem_mem (n := j) (by simp [e1, e2, ws, lp, c])); simp only [e1, e2, ws, R, List.getElem_zipWith, List.getElem_map, List.getElem_range, List.getElem_take, ev_add, wF, ev_kF] at this
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]; exact (CharTwo.add_eq_zero.1 this).symm)
  refine ⟨sw, fun rg => ?_⟩
  have lg : ∀ a n, a + n ≤ 344 → (g a n).length = n := fun a n c => by simp only [g, List.length_map]; exact sl_len _ (by omega)
  obtain ⟨p0, t1, t2, t3, t4⟩ := hT i ((pc t).map ρ.v) (g 2 26) (o 28) (by rw [e1, ws, R, List.map_map, List.map_map]; exact List.map_congr_left fun j m => (ev_kF _).trans (congrArg ek (sw j (List.mem_range.1 m)))) z2 z3 (e4 ▸ rv_all w1) (lg _ _ (by omega)) c2
  have lr : (tiesT (pinned chid) i).rI.length = 16 := (List.length_map _).symm.trans ((congrArg List.length t3).trans ((List.length_map _).trans n.2.2.2.1))
  obtain ⟨y1, y2, y3, y4⟩ := hL ρ _ i.ly ly lr (by unfold tiesT; rfl) (len_R _ _) e6 z4
  rw [t3, t4, ← show (RH pk).U0 _ = _ from funext₂ t2] at y1 y2 y3
  have y0 := y1; change _ = (lyV dE (RH pk) _ _ _ _ ly).1 at y1; change _ = (lyV dE (RH pk) _ _ _ _ ly).2.2 at y2; change (lyV dE (RH pk) _ _ _ _ ly).2.1 = _ at y3
  have li := lin_ev (e5 ▸ rv_all w3 : List.Forall₂ (RV ρ 2) i.li (g 329 15)) (layersT (tiesT (pinned chid) i) i.ly).v []
  have lc : (coins i.li).reverse.length = 15 := by simpa using (congrArg List.length li.2).trans ((List.length_map _).trans (lg _ _ le_rfl))
  have ls : ∀ y ∈ ly, y.1.length = 16 ∧ y.2.1.length = 7 := List.forall_mem_map.2 fun k m => have := List.mem_range.1 m; ⟨lg _ _ (by omega), lg _ _ (by omega)⟩
  have lb : (layersT (tiesT (pinned chid) i) i.ly).r.length = 16 := by
    rw [← List.length_map (ev ρ), y0]; exact lays_len _ _ _ (fun y m => (ls y m).1) (by rw [← t3, List.length_map, lr])
  have om := hO _ _ _ _ _ t1 (by unfold tiV; exact (List.length_map _).trans (lg 2 26 (by omega))) lb lc y4
  have μ : ρ.v (256 * t.mb + 168 + t.mi) = ((pc t).map ρ.v).getD 54 0 := by
    rw [ep, n4, ← k2.2, List.flatMap_append, List.map_append, List.getD_append_right _ _ _ _ (by simp [List.length_flatMap]; omega), show 54 - _ = 6 by simp [List.length_flatMap]; omega]; rfl
  have q := hq l' _ (((pc t).map ρ.v).getD 54 0) (ev ρ (omT (pinned chid) (tiesT (pinned chid) i) (layersT (tiesT (pinned chid) i) i.ly).r (layersT (tiesT (pinned chid) i) i.ly).f (coins i.li).reverse).1) ((pc t).map ρ.v) b3 b2 (by
    simp only [List.length_append, List.length_take, List.length_drop, lc, sl, lb]; rfl) z6 (by rw [← sw 54 (by omega)]; rwa [n3] at rg)
  rw [ev_ml, CharTwo.add_eq_zero] at z5
  rw [z5, li.1, y2, om, ← y3, y1] at q
  have := IndexedVerifierText.rn_V (tp := fun x => HiddenFolds.top HiddenFolds.ptE dE chE ([s1Short, s2Short].map fun u => HiddenFolds.lv u (HiddenFolds.dec3 u.nr) (IndexedVerifierText.rpM 6 (x.getD 54 0) u)) (IndexedVerifierText.L0 s0Short 64 6 54 x) 0 HiddenFolds.TF) (φ := (· = (pc t).map ρ.v)) (dE := dE) (x := (pc t).map ρ.v) n (fun s m => ⟨(k1 s m).1, pe (k1 s m).2⟩) ⟨k2.1.1, (pe k2.1.2).1, (pe k2.1.2).2, k2.2⟩
    (by rw [ep, List.map_flatMap]; rfl) ⟨a1, k4.1, k4.2, e3⟩ ((congrArg (Rs co t ρ.v l · l') dc).mp b1) ⟨lg 2 26 (by omega), len_R _ _, lg 329 15 le_rfl, ls⟩ p0
  rw [← es, ← ch_eq, μ, ← li.2, ← List.map_reverse] at this
  have ey := ey (ρ := ρ) (pk := pk) lc lb; dsimp only at ey q this; rw [y1] at ey; rw [ey.1, ey.2] at q
  exact this q.1 q.2
#print axioms follows
end CompiledCircuits.ShortChildVerifier
