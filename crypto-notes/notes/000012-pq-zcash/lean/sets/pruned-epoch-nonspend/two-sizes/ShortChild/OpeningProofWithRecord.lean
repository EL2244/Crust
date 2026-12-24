import ShortChild.ChildSoundnessStep
import TowerProofs.ChildKnowledge
/-! The text follows the returning oracle proof, with the record carried along. -/
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
namespace CompiledCircuits.IndexedVerifierText
section
open TowerField TowerProofs Classical Finset IP KeccakLincheck OracleLayers Lay IndexMaps
open TowerProofs.CellExtract
variable {E α β τ : Type} [Field E] [Fintype E] [CharP E 2] (co : List K → E) (t : Text) (σ : ℕ → K)
variable (Y : E) (dE : List K → ℕ → E)
variable (R : Rl E (List K)) (x : List K) (p : E) (ti : List (Rv E)) (ab : Rv E) (ly : List (Ly E)) (li : List (Rv E))
variable {co t σ Y dE R x p ti ab ly li} {l l' : List Sp}
set_option quotPrecheck false in
local notation "ch" => fun c : Cell => some (co (Rows.Out.hi (c 0)).l)
theorem rn_VK {tp : List K → (ℕ → E) → (ℕ → E) → E → IOP (List K) Cell (List K) β} {φ u s0 m s1 l1} (n : R.Num) (a : ∀ s ∈ u, s.hi = false ∧ s.cm = 0 ∧ s.ix = []) (b : s0.hi = true ∧ s0.cm = 0 ∧ s0.ix = [] ∧ s0.b = t.mb) (hx : x = (u ++ [s0]).flatMap (mw σ)) (c : nxt t σ l1 [] = some (m, s1, l) ∧ s1.cm ≠ 0 ∧ s1.ix = [] ∧ p = cw co σ s1)
    (h : Rs co t σ l (ti ++ ab :: ((ly.flatMap fun y => y.1 ++ (y.2.1 ++ [y.2.2.1, y.2.2.2])) ++ li)) l') (e : ti.length = R.o + 6 + 8 ∧ ly.length = R.nr ∧ li.length = 15 ∧ ∀ y ∈ ly, y.1.length = R.o + 4 ∧ y.2.1.length = 7) (p0 : p ≠ 0 ∧ p ≠ 1) :
    let b := lyV dE R x p ti ab ly; let q := pick 0 b.1 R.σ'; let z := (li.map (·.2)).reverse; let y := pick 0 (z.drop 5 ++ q.take R.o) R.κ
    eqT y 0 ≠ 0 → Rn t σ φ l' (σ (256 * t.mb + 168 + t.mi)) [] (tp x (fun i => mle z (R.om (tiV dE R x p ti ab) (q.drop R.o) b.2.1) * eqT y 0 * eqT (z.take 5) i) (fun i => eqT y i / eqT y 0)
      (rV (fun _ v m r => quad v (dE m 0) (dE m 1) r) li ([], b.2.2)).2) → Rn t σ φ (u ++ s0 :: l1) 0 [] (R.VK dE ch tp) := fun y0 k => by
  have : ∀ u μ w, (∀ s ∈ u, s.hi = false ∧ s.cm = 0 ∧ s.ix = []) → x = w ++ (u ++ [s0]).flatMap (mw σ) → Rn t σ φ (u ++ s0 :: l1) μ w (R.VK dE ch tp) := fun u => by
    induction u with
    | cons s u ih => exact fun μ w a e => by have := a s (.head _); rw [List.cons_append, Rn, if_neg (by simp [this])]; exact ⟨this.2.1, this.2.2, ih _ _ (fun _ m => a _ (.tail _ m)) (by simpa [mw] using e)⟩
    | nil =>
      intro μ w _ z; rw [List.nil_append, Rn, if_pos b.1, nx, if_pos b.2.2.2, b.2.1, show w ++ _ = x by simpa [mw] using z.symm, b.2.2.2]
      refine ⟨_, .snd .coin, fun _ _ => ?_⟩
      simp only [pos, b.2.2.1, List.zipIdx_nil, List.flatMap_nil, Rq, if_true]
      refine rn_nxt ⟨_, by rw [decide_eq_true c.2.1]; exact .com (.snd .coin), fun y s => ?_⟩ _ _ c.1
      simp only [pos, c.2.2.1, List.zipIdx_nil, List.flatMap_nil, Rq, s.2.1, show co _ = p from c.2.2.2.symm, IP.check, if_pos p0]
      obtain ⟨_, h1, h⟩ := h.app; obtain ⟨ma, ca⟩ := ab
      cases h with | cons e1 c1 x1 h =>
      obtain ⟨_, h2, h3⟩ := h.app
      have h2 := fun rc a => Rs.lays (Y := R.Y) (dE := dE) (rc := rc) (a := a) h2 e.2.2.2; rw [e.2.1] at h2
      refine Pl.rn (co := co) (a := (_, _, _)) (f := fun e : (ℕ → E) × (ℕ → E) × E => tp x e.1 e.2.1 e.2.2) ?_ k
      refine (.bind (.bind (h1.er (kr p R.o ++ R.rz ++ kr (p ^ 2 ^ R.o) 8) [] _ (by simp [kr_len, n.2.1, e.1, add_assoc])) (.rnd e1 c1 x1 .ret)) (.bind (h2 _ _ ((List.length_map _).trans n.2.2.2.1)) (.bind (h3.rounds e.2.2.1 ([], _)) ?_)))
      simp only [rV_fst, List.nil_append]; split; exacts [.ret, absurd y0 ‹_›]
  exact this u _ _ a hx
end
open TowerField TowerProofs Classical Finset IP HiddenFolds OracleLayers
open TowerProofs.CellExtract
variable (R : Rl FF (List K)) (l : List Sh) (s : Sh) (n jm mi : ℕ)
/-- port words, fold coins by level, last message -/
abbrev Ou := List K × List (List FF) × List K
noncomputable def lvK (x : List K) := l.map fun u => HiddenFolds.lv u (dec3 u.nr) (rpM jm (x.getD mi 0) u)
noncomputable def VHK : IOP (List K) Cell (List K) Ou := R.VK dE chE fun x => topK ptE dE chE x (l.map fun u => HiddenFolds.lv u (dec3 u.nr) (rpM jm (x.getD mi 0) u)) (L0 s n jm mi x) 0 TF
/-- f is the decode of the trees U under the record w -/
def DecU (U : List (Tab (List K))) (w : Ou) (f : ℕ → FF) : Prop := Dec ptE dE (lvK l jm mi w.1) (L0 s n jm mi w.1) U 0 w.2.1 w.2.2 f
variable {R l s} {β : ℕ} (h : R.Num) (k : R.cd = cd ∧ s.m + s.R = 10 + R.o ∧ R.o ≤ 20) (c : cert β l s ∧ s.ring β) (m : ∀ u ∈ s :: l, MCA ptE (u.t * 2 ^ u.d) u.k u.a u.B)
include c m
theorem DecU.one {U w f g} (a : DecU l s n jm mi U w f) (b : DecU l s n jm mi U w g) : f = g := Dec.one dE (chain_ok (rpM jm _) l s (dec0 n) c.1 m) a b
include h k
theorem VH_know : (VHK R l s n jm mi).Safe (1 / 2 ^ β) (fun U w => ∃ f, DecU l s n jm mi U w f ∧ R.Rows w.1 (R.W f)) [] := by
  have o : ∀ x u, ∃ P : Finset (ℕ → FF), #P ≤ s.L ∧ ∀ f, f ∈ P ↔ (L0 s n jm mi x).Cand ptE s.R ((L0 s n jm mi x).orc [u] 0) f := fun x u => by
    have := chain_ok (rpM jm (x.getD mi 0)) l s (dec0 n) c.1 m; cases l <;> exact HiddenFolds.Lv.list this.2.1 this.1 _ _
  choose P p1 p2 using o
  have j : s.j β := by cases l <;> exact c.1.1
  exact IOP.Safe.mono le_rfl (fun _ _ _ ⟨x, f, ⟨e, a⟩, r⟩ => ⟨f, a, e ▸ r⟩) (Rl.V_know dE h (L := s.L) (ch_le le_rfl)
    (by have := c.2.2.2; rw [k.2.1, show 10 + R.o - 2 = R.o + 8 by omega] at this; rw [card_FF, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast this) (by positivity) P p1
    (fun x U w f => w.1 = x ∧ DecU l s n jm mi U w f) fun x u ez wt v => IOP.Safe.mono le_rfl (fun U w p ⟨e, f, d, y⟩ => ⟨f, (p2 x u f).2 (orc_ext (L := L0 s n jm mi x) p (l := 0) one_pos ▸ d.cand), ⟨e, by subst e; exact d⟩, by rw [← k.2.1, k.1]; exact y⟩)
      (top_know dE (by positivity) (ch_ok (by rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two (by have := j.1; omega))) (chain_ok (rpM jm (x.getD mi 0)) l s _ c.1 m) rfl (chG_ok c.2.1 (by simp only [lv]; exact_mod_cast c.2.2.1)) φ (fun _ => φ_pt _) (dec0_fix n) TF_ind cd_ex.choose_spec.1 cd_ex.choose_spec.2))
end CompiledCircuits.IndexedVerifierText
namespace CompiledCircuits.ShortChildVerifier.ShortOpeningTests
open TowerField SignatureRow SignatureCalls TowerProofs Finset IndexedVerifierText CellExtract IP
open TowerProofs.HiddenFolds (ek ek_xor ek_mul ek_0 ek_1 ptE cbK chE fF fA val xw dec0 dec3 wdE σ TF)
open TowerProofs.CellExtract (Cell)
open HiddenVerifierText (On)
variable {S : Sh} {t : Text} {μ : K} {ρ : Env} {α : Type} {φ : α → Prop}
/-- the coins of the rounds r, read off the words s -/
noncomputable def cvs (s : ℕ → K) (r : List Ro) : List FF := r.map fun x => cw co s x.2
noncomputable def rcd (s : ℕ → K) (E : List (List FF)) : List ℕ → List Ro → List (List FF) × List K
  | f :: h, _ :: _ :: r => rcd s (E ++ [cvs s (r.take f)]) h (r.drop f)
  | _, r => (E, ((r.map (·.1)).headD []).map s)
/-- THE RECORD of a witness: 7, 4, 4 fold coins and the last message -/
noncomputable def recOf (s : ℕ → K) (r : List Ro) := rcd s [cvs s (sl (r.drop 344) 1 7)] [4, 4] ((r.drop 344).drop 8)
theorem cv_eq (r) : cvs ρ.v r = (coins (r.map (rn 2))).map (ev ρ) := by simp only [cvs, coins, List.map_map]; rfl
noncomputable def aftK (X : List K) : List (HiddenFolds.Lv FF Cell (List K) HiddenFolds.W) → HiddenFolds.Lv FF Cell (List K) HiddenFolds.W → ℕ → List (List FF) → List FF → (ℕ → FF) → FF → Tr Ou
  | [], L, l, E, a, A, c => .send 0 fun f => L.qry ptE l a A c 0 0 fun A c => (HiddenFolds.sr dE3 (HiddenFolds.chG 0) L.m c).andThen fun b => open Classical in if b.2 = fA 0 b.1 A 0 * fF b.1 (trunc L.k (dE3 f)) 0 then .ret (X, E, f) else .rej
  | L' :: r, L, l, E, a, A, c => .commit 0 <| (chal chE .ret).andThen fun z => .send 0 fun y => L.qry ptE l a A c (xw z) (dE3 y 0) (HiddenFolds.opnK ptE dE3 chE X r L' (l + 1) E)
theorem opn_eqK (X r L l E A c) : HiddenFolds.opnK ptE dE3 chE X r L l E A c = (HiddenFolds.sr dE3 L.fc L.R c).andThen fun a => aftK X r L l (E ++ [a.1]) a.1 (fA L.m a.1 A) a.2 := by cases r <;> rfl
attribute [local irreducible] dt ml evt ten srndT qT zT aT ev HiddenFolds.sr HiddenFolds.opnK HiddenFolds.val HiddenFolds.fA HiddenFolds.fF
set_option maxHeartbeats 800000 in
theorem aft_rrK (m : μ.toNat < 2 ^ t.jm) (r0 X) : ∀ h u l L E dec a A c cr (e : List F), okL S t h u l L → Vq S ρ l dec a r0 cr → let V := lvs S (h.map (·.R)) l L; let y := coins (V.flatMap (·.rs)); let r := y.reverse ++ e; let J := S.lv.length - 1
    V ≠ [] ∧ y.length = u.m ∧ ((∀ x ∈ (V.zipIdx l).flatMap fun (v, l) => v.s4.zipIdx.map fun (s, k) => s + stT S.lv[l]!.2.2.1 k, ev ρ x = 0) →
      ev ρ ((V.zipIdx l).foldl (lvT S r0) (c, cr)).1 = (HiddenFolds.val (y.map (ev ρ)) A + ((V.zipIdx l).dropLast.map fun x => ev ρ (zT (S := S) r x)).sum + ((V.zipIdx l).map fun x => ev ρ (aT (S := S) r x)).sum) *
        ev ρ (evt ((trip (V.map (·.w)).getLast!).take (S.k J)) ((cut 3 (r.take (S.m J))).map (ten ml ·))) →
      RR t ρ.v μ (· = (X, rcd ρ.v E (h.map (·.R)) L)) L (aftK X (h.map fun u => HiddenFolds.lv u (dec3 u.nr) (rpS t μ u)) (HiddenFolds.lv u dec (rpS t μ u)) l E a A (ev ρ c)))
  | [], u, l, b :: L, E, dec, a, A, c, cr, e, o, vq => by
    simp only [okL, Bool.and_eq_true, decide_eq_true_eq] at o; obtain ⟨⟨⟨a1, a2, a3, a4⟩, q⟩, o⟩ := o; obtain ⟨n1, n2, n3, n4⟩ := okQ_num q
    simp only [List.map_nil, lvs, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_cons, List.foldl_nil, List.map_cons, List.dropLast_singleton, List.sum_nil, List.sum_cons, add_zero, lvT_eq, a2, lt_irrefl, if_false, Nat.add_sub_cancel, n1]
    generalize hv : lvOf S 0 _ l b L = v
    have ly : (coins v.rs).length = u.m := by simp [← hv, lvOf, coins, a1]
    have lq : v.q.length = u.t := by simpa [← hv, lvOf] using n4
    refine ⟨nofun, ly, fun z f => rr_ask q m (hv ▸ z) fun w cs g => ?_⟩
    rw [hv] at g ⊢; have k := vq v.gam _ c _ cs (by simpa) fun j => (g j).2.2
    refine rr_sr' o L.append_nil a1 (k.trans (by rw [mul_zero, add_zero]; rfl)) ?_
    refine ⟨_, if_pos ?_, rfl⟩
    dsimp only
    rw [show L.map (rn 2) = v.rs from hv ▸ rfl, f, ev_aT (by omega) (by omega) lq (x := fun j => ptE (HiddenFolds.ps u w j)) fun j => by rw [n1]; exact ⟨(g j).1, (g j).2.1⟩, List.take_left' (by simp; omega), ev_evt _ _ (by simp [cut, R]) (by simp [cut_flat, ly]; omega), cut_flat (by omega), HiddenFolds.fF_eq]
    refine congrArg₂ _ (by rw [← HiddenFolds.val, HiddenFolds.val_qry, HiddenFolds.val_zero, mul_zero, add_zero]; rfl) (by
      rw [List.length_reverse, List.length_map, List.map_reverse]; refine sum_congr rfl fun i _ => congrArg _ ?_
      rw [zero_add, trunc, show (HiddenFolds.lv u dec _).k = S.k l from a3.symm]; split; swap; exact ev_big (by simp; omega)
      rw [← ev_msg (n := 3 * S.k l + 1) _ (by omega), ← hv]; simp [List.getElem?_take, lvOf, show i < S.k l from ‹_›])
  | v' :: h, u, l, x :: b :: L, E, dec, a, A, c, cr, e, o, vq => by
    simp only [okL, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at o; obtain ⟨⟨⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, a9⟩, q⟩, o⟩, o'⟩ := o; obtain ⟨n1, n2, n3, n4⟩ := okQ_num q
    simp only [List.map_cons, lvs, List.zipIdx_cons, List.flatMap_cons, List.foldl_cons, List.sum_cons, lvT_eq, a8, if_true, n1, List.forall_mem_append, a4]
    generalize hv : lvOf S _ 4 l b _ = v
    have ly : (coins v.rs).length = v'.R := by simp [← hv, lvOf, coins, a2]
    have lq : v.q.length = u.t := by simpa [← hv, lvOf] using n4
    have ih := fun A c => aft_rrK m r0 X h v' (l + 1) (L.drop v'.R) (E ++ [(coins v.rs).map (ev ρ)]) _ _ A c _ ((coins v.rs).reverse ++ e) o' (vq1 a5 a6 (ly ▸ a7))
    obtain ⟨i1, i2, -⟩ := ih 0 0
    have ca : ∀ a b, coins (a ++ b) = coins a ++ coins b := fun _ _ => List.map_append
    have lz : (coins (v.rs ++ (lvs S (h.map (·.R)) (l + 1) (L.drop v'.R)).flatMap (·.rs))).length = u.m := by rw [ca, List.length_append]; omega
    refine ⟨nofun, lz, fun z f => rr_com a1 a9 (rr_ask q m (hv ▸ z.1) fun w cs g => ?_)⟩
    rw [hv] at g ⊢; have k := vq v.gam _ (ml v.gam (trip v.w)[0]! c) _ cs (by simpa) fun j => (g j).2.2
    rw [ev_ml, add_comm _ (ev ρ c), show ev ρ (trip v.w)[0]! = dE3 (b.1.map ρ.v) 0 from hv ▸ ev_msg _ (by omega)] at k
    rw [opn_eqK]; refine rr_sr' o (L.take_append_drop _) (List.length_take_of_le a2) k ?_
    rw [rcd, cv_eq, show (L.take v'.R).map (rn 2) = v.rs from hv ▸ rfl]
    refine (ih _ _).2.2 z.2 (f.trans ?_)
    rw [List.dropLast_cons_of_ne_nil (by simpa), List.map_cons, List.sum_cons, ev_zT (by omega) (by omega), ev_aT (by omega) (by omega) lq (x := fun j => ptE (HiddenFolds.ps u w j)) fun j => by rw [n1]; exact ⟨(g j).1, (g j).2.1⟩, show (HiddenFolds.lv v' _ _).m = _ from i2.symm.trans (List.length_map (ev ρ)).symm, HiddenFolds.val_app, ← List.map_append, ← ca, HiddenFolds.val_qry,
      show v.zt = coin x.2 from hv ▸ rfl, ca, List.reverse_append, List.append_assoc]
    obtain ⟨_, _, j⟩ := List.exists_cons_of_ne_nil i1
    rw [show (v.w :: List.map _ _).getLast! = (List.map (·.w) (lvs S (h.map (·.R)) (l + 1) (L.drop v'.R))).getLast! by rw [j]; rfl]
    have : ∀ a b c d e : FF, a + (b + c) + (d + e) = a + b + d + c + e := by intros; ring
    exact congrArg (· * _) (this ..)
/-- TEXT = ORACLE PROOF for the opening. r = the rounds from the ring switch on. -/
theorem opn_rrK {h u} {r : List Ro} (o : okO S t h u r) (m : μ.toNat < 2 ^ t.jm) {i : In} {pt} (e1 : i.s = ((sl r 0 1).map (rn 32))[0]!) (e2 : i.r0 = (sl r 1 u.R).map (rn 2)) (e3 : i.lv = lvs S (S.lv.tail.map (·.1)) 0 (r.drop (u.R + 1)))
    (e4 : i.u.length = u.m + u.R) (e5 : pt.length = 5 + (u.m + u.R)) (z : ∀ x ∈ opnT S i pt, ev ρ x = 0) (a : List K) (Ω) : let y := ((sl pt (10 + u.R) S.LR).reverse ++ sl pt (5 + u.R) 5 ++ sl pt 5 u.R).map (ev ρ)
    eqT y 0 ≠ 0 ∧ RR t ρ.v μ (· = (a, rcd ρ.v [cvs ρ.v (sl r 1 u.R)] (h.map (·.R)) (r.drop (u.R + 1)))) r (HiddenFolds.topK ptE dE3 chE a (h.map fun u => HiddenFolds.lv u (dec3 u.nr) (rpS t μ u)) (HiddenFolds.lv u (dec0 (S.nr 0)) (rpS t μ u)) 0 TF (fun z => Ω * eqT y 0 * eqT ((pt.take 5).map (ev ρ)) z) (fun i => eqT y i / eqT y 0) (Ω * ev ρ i.w)) := by
  simp only [okO, Bool.and_eq_true, decide_eq_true_eq] at o; obtain ⟨⟨⟨a1, a2, a3, a4, a5, a6⟩, o, o2⟩, o'⟩ := o
  obtain _ | ⟨x, r⟩ := r; cases a3
  simp only [okR, List.take_succ_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at o
  replace e1 : i.s = rn 32 x := e1; replace e2 : i.r0 = (r.take u.R).map (rn 2) := e2; rw [a6, List.drop_succ_cons] at e3; rw [List.drop_succ_cons] at o'
  have lr : (r.take u.R).length = u.R := List.length_take_of_le (Nat.le_of_lt_succ a3)
  have fa : ∀ (g : Lv × ℕ → F) (l : List _) a, ev ρ (l.foldl (fun A x => A + g x) a) = ev ρ a + (l.map fun x => ev ρ (g x)).sum := fun g l => by induction l <;> simp [*, add_assoc]
  simp only [opnT, ← a1, List.forall_mem_append, List.forall_mem_singleton, ev_ml, CharTwo.add_eq_zero, ev_val _ _ (show 5 ≤ pt.length by omega)] at z
  have lx : ((sl pt (10 + u.R) S.LR).reverse ++ sl pt (5 + u.R) 5 ++ sl pt 5 u.R).length = u.m + u.R := by simp [sl]; omega
  generalize _ ++ sl pt 5 u.R = X at z lx ⊢
  obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := z
  have f2 : List.Forall₂ (fun u x => u * (x + 1) = x) (i.u.map (ev ρ)) (X.map (ev ρ)) := List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_iff_zip.2 ⟨by omega, fun g => by
    have := z1 _ (by rw [List.zipWith_comm, ← List.map_uncurry_zip_eq_zipWith]; exact List.mem_map_of_mem g)
    rwa [Function.uncurry_apply_pair, ev_ml, ev_add, ev_1, CharTwo.add_eq_zero] at this⟩))
  have em := HiddenFolds.eq_mon f2; have e0 := em 0 (Nat.two_pow_pos _)
  have cn : ((X.map (ev ρ)).map (· + 1)).prod ≠ 0 := by
    clear em e0; generalize i.u.map _ = a, X.map _ = b at f2
    induction f2 with | nil => simp | cons h _ ih => exact mul_ne_zero (fun (e : _ + 1 = 0) => by rw [e, mul_zero] at h; simp [← h] at e) ih
  rw [show ev ρ (X.foldl _ 1) = ((X.map (ev ρ)).map (· + 1)).prod by rw [List.prod_eq_foldl, List.foldl_map, List.foldl_map, ← ev_1 (ρ := ρ)]; exact (List.foldl_hom _ fun _ _ => by simp).symm] at z2
  simp only [HiddenFolds.ten_mon, Nat.zero_testBit, Bool.false_eq_true, if_false, prod_const_one, mul_one, List.length_map, lx, e4] at em e0
  have ms : ∀ j ∈ range 32, dE3 (x.1.map ρ.v) j = ev ρ i.s.1[j]! := fun j g => e1 ▸ (ev_msg _ (by have := mem_range.1 g; omega)).symm
  refine ⟨e0 ▸ cn, rr_one o.1.1.1 o.1.1.2 o.1.2 ?_⟩
  beta_reduce; rw [if_pos (by rw [← z2, ← e0, mul_comm _ (eqT _ 0), ← mul_assoc, mul_sum]; exact sum_congr rfl fun j g => by rw [ms j g, mul_assoc _ (eqT _ j)]), opn_eqK, sum_congr rfl fun _ _ => by rw [sum_congr rfl fun j g => by rw [ms j g]],
    show coin x.2 = i.s.2 from e1 ▸ rfl]
  refine rr_sr' (r := r.take u.R) o2 (r.take_append_drop _) lr (ev_ring _ _) ?_
  have l0 : (coins i.r0).length = u.R := by rw [coins, e2, List.length_map, List.length_map, lr]
  obtain ⟨b, c, g⟩ := (List.eq_nil_or_concat (coins i.r0)).resolve_left (List.ne_nil_of_length_pos (by omega))
  have lb : b.length + 1 = u.R := by simpa [g] using l0
  have ca : ∀ a b, coins (a ++ b) = coins a ++ coins b := fun _ _ => List.map_append
  have ih := fun A d => aft_rrK m (coins i.r0).reverse a h u 0 _ [(coins i.r0).map (ev ρ)] _ ((coins i.r0).map (ev ρ)) A d (ten ml (coins i.r0).reverse.tail (S.nr 0)) (coins i.r0).reverse o' (by simpa [g] using vq0 (x := c) (y := b) a4 (by rwa [← lb] at a5))
  simp only [← e3, ← List.reverse_append, ← ca] at ih
  rw [show sl (x :: r) 1 u.R = r.take u.R from rfl, cv_eq, ← e2]; refine (ih _ _).2.2 z3 (z4.symm.trans ((mul_comm _ _).trans (congrArg (· * _) ((fa _ _ _).trans (congrArg₂ _ ?_ (by unfold aT; rfl))))))
  have i2 := (ih 0 0).2.1; have l3 : (coins (i.r0 ++ i.lv.flatMap (·.rs))).length = u.m + b.length + 1 := by rw [ca, List.length_append, i2, g]; simp; omega
  rw [ev_add, ev_conj _ (n := u.m + b.length) (by omega) (by simpa), ev_sumF, List.map_map]; refine congrArg₂ _ ?_ (by unfold zT; rfl)
  rw [show (HiddenFolds.lv u _ _).m = ((coins (i.lv.flatMap (·.rs))).map (ev ρ)).length from i2.symm.trans (List.length_map _).symm, HiddenFolds.val_app, ← List.map_append, ← ca]
  simp only [mul_pow, HiddenFolds.val_sum]; refine sum_congr rfl fun j _ => congrArg _ ?_
  rw [HiddenFolds.val_prod (fun b => ev ρ i.u[b]! ^ 2 ^ j) _ _ 1 fun p v => by
    rw [List.length_map, l3, add_assoc, lb] at *; rw [em p v, e0, mul_div_cancel_left₀ _ cn, ← prod_pow, one_mul]; simp only [ite_pow, one_pow, ev_get], one_mul, List.length_map, l3]
  simp only [ev_get, List.map_reverse]
theorem hqK {chid} (o : okH chid t) (l P μ Om) (x : List K) : let i := inOf (pinned chid) (rounds t.sp []); (∀ s ∈ l, s.b ≠ t.mb ∧ (s.hi = true ∨ s.cm = 0 ∧ s.ix = [])) → rounds l [] = (rounds t.sp []).drop 344 → P.length = 27 →
    (∀ z ∈ opnT (pinned chid) i P, ev ρ z = 0) → μ &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 → let y := ((sl P 17 10).reverse ++ sl P 12 5 ++ sl P 5 7).map (ev ρ); eqT y 0 ≠ 0 ∧ IndexedVerifierText.Rn t ρ.v (· = (x, recOf ρ.v (rounds t.sp []))) l μ []
      (HiddenFolds.topK ptE dE chE x ([HiddenFolds.s1Short, HiddenFolds.s2Short].map fun u => HiddenFolds.lv u (dec3 u.nr) (rpM 6 μ u)) (HiddenFolds.lv HiddenFolds.s0Short (dec0 64) (rpM 6 μ HiddenFolds.s0Short)) 0 TF (fun z => Om * eqT y 0 * eqT ((P.take 5).map (ev ρ)) z) (fun i => eqT y i / eqT y 0) (Om * ev ρ i.w)) := by
  intro i g e p z m
  have lg : lgc (pinned chid).J = 2 := (by decide +kernel : lgc 4 = 2)
  simp only [okH, Bool.and_eq_true, decide_eq_true_eq] at o
  have := opn_rrK (μ := μ) (i := i) o.2 (Nat.lt_pow_two_of_testBit _ fun j v => by
    by_cases c : j < 64; swap; exact BitVec.getLsbD_of_ge _ _ (by omega)
    have := congrArg (·.getLsbD j) m; rw [o.1] at this v
    simp only [BitVec.getLsbD_and, (by decide +kernel : ∀ j < 64, 6 ≤ j → (BitVec.ofNat 64 (2 ^ 64 - 2 ^ 6)).getLsbD j = true) j c v, Bool.and_true, BitVec.getLsbD_zero] at this; exact this)
    (by simp only [i, inOf, lg]; rfl) (by simp only [i, inOf, lg, sl, List.drop_drop]; rfl) (by simp only [i, inOf, lg, List.drop_drop]; rfl) (by simp only [i, inOf, lg, len_R]; rfl) p z x Om
  rw [← o.1]; exact this.imp_right fun h => rr_rn l [] _ (fun s a => (g s a).imp_right fun b c => b.resolve_left (by simp [c])) (by rw [e]; exact h)
end CompiledCircuits.ShortChildVerifier.ShortOpeningTests
namespace CompiledCircuits.ShortChildVerifier
open TowerField SignatureRow SignatureCalls TowerProofs Finset Classical OracleLayers Lay IndexMaps
open TowerProofs.KeccakLincheck (back)
open TowerProofs.HiddenFolds (ek cd chE s0Short s1Short s2Short ek_inj)
open CompiledCircuits.IndexedVerifierText (Rv dE Rs nxt cw tiV lyV laysV rV Ly)
variable (ρ : Env) (chid : List ℕ) (pk : LedgerRules.ChainCircuits.W4) (t : IndexedVerifierText.Text)
def HQK : Prop := ∀ l P μ Om (x : List K), let i := inOf (pinned chid) (rounds t.sp []); Good t l → rounds l [] = (rounds t.sp []).drop 344 → P.length = 27 → (∀ z ∈ opnT (pinned chid) i P, ev ρ z = 0) → μ &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 →
  let y := ((sl P 17 10).reverse ++ sl P 12 5 ++ sl P 5 7).map (ev ρ); eqT y 0 ≠ 0 ∧ IndexedVerifierText.Rn t ρ.v (· = (x, ShortOpeningTests.recOf ρ.v (rounds t.sp []))) l μ [] (HiddenFolds.topK HiddenFolds.ptE dE chE x ([s1Short, s2Short].map fun u => HiddenFolds.lv u (HiddenFolds.dec3 u.nr) (IndexedVerifierText.rpM 6 μ u)) (HiddenFolds.lv s0Short (HiddenFolds.dec0 64) (IndexedVerifierText.rpM 6 μ s0Short)) 0 HiddenFolds.TF
    (fun z => Om * eqT y 0 * eqT ((P.take 5).map (ev ρ)) z) (fun i => eqT y i / eqT y 0) (Om * ev ρ i.w))
variable {ρ t chid pk} {σ : ℕ → K}
attribute [local irreducible] tiesT layersT omT opnT laysV tiV ev Rl.om Rl.U0 HiddenFolds.topK ShortOpeningTests.recOf
set_option maxHeartbeats 800000 in
theorem followsK (n : (RH pk).Num) (k : okS t = true) (h : ∀ ρ, HT ρ chid pk ∧ HO ρ chid pk ∧ HQK ρ chid t) :
    ∀ σ, (∀ x ∈ zs (pinned chid) (inOf (pinned chid) (rounds t.sp [])), ev ⟨σ, realC, fun _ _ => []⟩ x = 0) → (∀ j < 55, σ (193 + j) = ((pc t).map σ).getD j 0) ∧
    (σ t.mc &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 → IndexedVerifierText.Rn t σ (· = ((pc t).map σ, ShortOpeningTests.recOf σ (rounds t.sp []))) t.sp 0 [] (IndexedVerifierText.VHK (RH pk) [s1Short, s2Short] s0Short 64 6 54)) := fun σ z => by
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
  have hq := hQ; unfold HQK at hq; clear hQ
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
  have := IndexedVerifierText.rn_VK (tp := fun x => HiddenFolds.topK HiddenFolds.ptE dE chE x ([s1Short, s2Short].map fun u => HiddenFolds.lv u (HiddenFolds.dec3 u.nr) (IndexedVerifierText.rpM 6 (x.getD 54 0) u)) (IndexedVerifierText.L0 s0Short 64 6 54 x) 0 HiddenFolds.TF) (φ := (· = ((pc t).map ρ.v, ShortOpeningTests.recOf ρ.v r))) (dE := dE) (x := (pc t).map ρ.v) n (fun s m => ⟨(k1 s m).1, pe (k1 s m).2⟩) ⟨k2.1.1, (pe k2.1.2).1, (pe k2.1.2).2, k2.2⟩
    (by rw [ep, List.map_flatMap]; rfl) ⟨a1, k4.1, k4.2, e3⟩ ((congrArg (Rs co t ρ.v l · l') dc).mp b1) ⟨lg 2 26 (by omega), len_R _ _, lg 329 15 le_rfl, ls⟩ p0
  rw [← es, ← ch_eq, μ, ← li.2, ← List.map_reverse] at this
  have ey := ey (ρ := ρ) (pk := pk) lc lb; dsimp only at ey q this; rw [y1] at ey; rw [ey.1, ey.2] at q
  exact this q.1 q.2
#print axioms followsK
#print axioms ShortOpeningTests.hqK
#print axioms IndexedVerifierText.VH_know
end CompiledCircuits.ShortChildVerifier
