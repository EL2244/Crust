import ShortChild.QueryRoundCorrespondence
import ShortChild.ChildOracleProofPremises
/-! Text = oracle proof for the child's opening: the zeros of opnT make HiddenFolds.top accept. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.ShortChildVerifier.ShortOpeningTests
open TowerField SignatureRow SignatureCalls TowerProofs Finset IndexedVerifierText CellExtract IP
open TowerProofs.HiddenFolds (ek ek_xor ek_mul ek_0 ek_1 ptE cbK chE fF fA val xw dec0 dec3 wdE σ TF)
open TowerProofs.CellExtract (Cell)
open HiddenVerifierText (On)
variable {S : Sh} {t : Text} {μ : K} {ρ : Env} {α : Type} {φ : α → Prop}
noncomputable def aft : List (HiddenFolds.Lv FF Cell (List K) HiddenFolds.W) → HiddenFolds.Lv FF Cell (List K) HiddenFolds.W → ℕ → List FF → (ℕ → FF) → FF → Tr Unit
  | [], L, l, a, A, c => .send 0 fun f => L.qry ptE l a A c 0 0 fun A c => (HiddenFolds.sr dE3 (HiddenFolds.chG 0) L.m c).andThen fun b => open Classical in if b.2 = fA 0 b.1 A 0 * fF b.1 (trunc L.k (dE3 f)) 0 then .ret () else .rej
  | L' :: r, L, l, a, A, c => .commit 0 <| (chal chE .ret).andThen fun z => .send 0 fun y => L.qry ptE l a A c (xw z) (dE3 y 0) (HiddenFolds.opn ptE dE3 chE r L' (l + 1))
theorem opn_eq (r L l A c) : HiddenFolds.opn ptE dE3 chE r L l A c = (HiddenFolds.sr dE3 L.fc L.R c).andThen fun a => aft r L l a.1 (fA L.m a.1 A) a.2 := by cases r <;> rfl
theorem rr_sr' {l r L c d n g} {f : _ → Tr α} (o : okR g r) (a : r ++ l = L) (b : r.length = n) (e : ev ρ c = d) (h : RR t ρ.v μ φ l (f ((coins (r.map (rn 2))).map (ev ρ), ev ρ (srndT (r.map (rn 2)) c)))) :
    RR t ρ.v μ φ L ((HiddenFolds.sr dE3 (HiddenFolds.chG g) n d).andThen f) := a ▸ b ▸ e ▸ rr_sr r c f o h
attribute [local irreducible] dt ml evt ten srndT qT zT aT ev HiddenFolds.sr HiddenFolds.opn HiddenFolds.val HiddenFolds.fA HiddenFolds.fF
set_option maxHeartbeats 800000 in
theorem aft_rr (m : μ.toNat < 2 ^ t.jm) (r0) : ∀ h u l L dec a A c cr (e : List F), okL S t h u l L → Vq S ρ l dec a r0 cr → let V := lvs S (h.map (·.R)) l L; let y := coins (V.flatMap (·.rs)); let r := y.reverse ++ e; let J := S.lv.length - 1
    V ≠ [] ∧ y.length = u.m ∧ ((∀ x ∈ (V.zipIdx l).flatMap fun (v, l) => v.s4.zipIdx.map fun (s, k) => s + stT S.lv[l]!.2.2.1 k, ev ρ x = 0) →
      ev ρ ((V.zipIdx l).foldl (lvT S r0) (c, cr)).1 = (val (y.map (ev ρ)) A + ((V.zipIdx l).dropLast.map fun x => ev ρ (zT (S := S) r x)).sum + ((V.zipIdx l).map fun x => ev ρ (aT (S := S) r x)).sum) *
        ev ρ (evt ((trip (V.map (·.w)).getLast!).take (S.k J)) ((cut 3 (r.take (S.m J))).map (ten ml ·))) →
      RR t ρ.v μ (fun _ => True) L (aft (h.map fun u => HiddenFolds.lv u (dec3 u.nr) (rpS t μ u)) (HiddenFolds.lv u dec (rpS t μ u)) l a A (ev ρ c)))
  | [], u, l, b :: L, dec, a, A, c, cr, e, o, vq => by
    simp only [okL, Bool.and_eq_true, decide_eq_true_eq] at o; obtain ⟨⟨⟨a1, a2, a3, a4⟩, q⟩, o⟩ := o; obtain ⟨n1, n2, n3, n4⟩ := okQ_num q
    simp only [List.map_nil, lvs, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_cons, List.foldl_nil, List.map_cons, List.dropLast_singleton, List.sum_nil, List.sum_cons, add_zero, lvT_eq, a2, lt_irrefl, if_false, Nat.add_sub_cancel, n1]
    generalize hv : lvOf S 0 _ l b L = v
    have ly : (coins v.rs).length = u.m := by simp [← hv, lvOf, coins, a1]
    have lq : v.q.length = u.t := by simpa [← hv, lvOf] using n4
    refine ⟨nofun, ly, fun z f => rr_ask q m (hv ▸ z) fun w cs g => ?_⟩
    rw [hv] at g ⊢; have k := vq v.gam _ c _ cs (by simpa) fun j => (g j).2.2
    refine rr_sr' o L.append_nil a1 (k.trans (by rw [mul_zero, add_zero]; rfl)) ?_
    refine ⟨(), if_pos ?_, trivial⟩
    dsimp only
    rw [show L.map (rn 2) = v.rs from hv ▸ rfl, f, ev_aT (by omega) (by omega) lq (x := fun j => ptE (HiddenFolds.ps u w j)) fun j => by rw [n1]; exact ⟨(g j).1, (g j).2.1⟩, List.take_left' (by simp; omega), ev_evt _ _ (by simp [cut, R]) (by simp [cut_flat, ly]; omega), cut_flat (by omega), HiddenFolds.fF_eq]
    refine congrArg₂ _ (by rw [← HiddenFolds.val, HiddenFolds.val_qry, HiddenFolds.val_zero, mul_zero, add_zero]; rfl) (by
      rw [List.length_reverse, List.length_map, List.map_reverse]; refine sum_congr rfl fun i _ => congrArg _ ?_
      rw [zero_add, trunc, show (HiddenFolds.lv u dec _).k = S.k l from a3.symm]; split; swap; exact ev_big (by simp; omega)
      rw [← ev_msg (n := 3 * S.k l + 1) _ (by omega), ← hv]; simp [List.getElem?_take, lvOf, show i < S.k l from ‹_›])
  | v' :: h, u, l, x :: b :: L, dec, a, A, c, cr, e, o, vq => by
    simp only [okL, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at o; obtain ⟨⟨⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, a9⟩, q⟩, o⟩, o'⟩ := o; obtain ⟨n1, n2, n3, n4⟩ := okQ_num q
    simp only [List.map_cons, lvs, List.zipIdx_cons, List.flatMap_cons, List.foldl_cons, List.sum_cons, lvT_eq, a8, if_true, n1, List.forall_mem_append, a4]
    generalize hv : lvOf S _ 4 l b _ = v
    have ly : (coins v.rs).length = v'.R := by simp [← hv, lvOf, coins, a2]
    have lq : v.q.length = u.t := by simpa [← hv, lvOf] using n4
    have ih := fun A c => aft_rr m r0 h v' (l + 1) (L.drop v'.R) _ _ A c _ ((coins v.rs).reverse ++ e) o' (vq1 a5 a6 (ly ▸ a7))
    obtain ⟨i1, i2, -⟩ := ih 0 0
    have ca : ∀ a b, coins (a ++ b) = coins a ++ coins b := fun _ _ => List.map_append
    have lz : (coins (v.rs ++ (lvs S (h.map (·.R)) (l + 1) (L.drop v'.R)).flatMap (·.rs))).length = u.m := by rw [ca, List.length_append]; omega
    refine ⟨nofun, lz, fun z f => rr_com a1 a9 (rr_ask q m (hv ▸ z.1) fun w cs g => ?_)⟩
    rw [hv] at g ⊢; have k := vq v.gam _ (ml v.gam (trip v.w)[0]! c) _ cs (by simpa) fun j => (g j).2.2
    rw [ev_ml, add_comm _ (ev ρ c), show ev ρ (trip v.w)[0]! = dE3 (b.1.map ρ.v) 0 from hv ▸ ev_msg _ (by omega)] at k
    rw [opn_eq]; refine rr_sr' o (L.take_append_drop _) (List.length_take_of_le a2) k ?_
    rw [show (L.take v'.R).map (rn 2) = v.rs from hv ▸ rfl]
    refine (ih _ _).2.2 z.2 (f.trans ?_)
    rw [List.dropLast_cons_of_ne_nil (by simpa), List.map_cons, List.sum_cons, ev_zT (by omega) (by omega), ev_aT (by omega) (by omega) lq (x := fun j => ptE (HiddenFolds.ps u w j)) fun j => by rw [n1]; exact ⟨(g j).1, (g j).2.1⟩, show (HiddenFolds.lv v' _ _).m = _ from i2.symm.trans (List.length_map (ev ρ)).symm, HiddenFolds.val_app, ← List.map_append, ← ca, HiddenFolds.val_qry,
      show v.zt = coin x.2 from hv ▸ rfl, ca, List.reverse_append, List.append_assoc]
    obtain ⟨_, _, j⟩ := List.exists_cons_of_ne_nil i1
    rw [show (v.w :: List.map _ _).getLast! = (List.map (·.w) (lvs S (h.map (·.R)) (l + 1) (L.drop v'.R))).getLast! by rw [j]; rfl]
    have : ∀ a b c d e : FF, a + (b + c) + (d + e) = a + b + d + c + e := by intros; ring
    exact congrArg (· * _) (this ..)
/-- TEXT = ORACLE PROOF for the opening. r = the rounds from the ring switch on. -/
theorem opn_rr {h u} {r : List Ro} (o : okO S t h u r) (m : μ.toNat < 2 ^ t.jm) {i : In} {pt} (e1 : i.s = ((sl r 0 1).map (rn 32))[0]!) (e2 : i.r0 = (sl r 1 u.R).map (rn 2)) (e3 : i.lv = lvs S (S.lv.tail.map (·.1)) 0 (r.drop (u.R + 1)))
    (e4 : i.u.length = u.m + u.R) (e5 : pt.length = 5 + (u.m + u.R)) (z : ∀ x ∈ opnT S i pt, ev ρ x = 0) {a} (k : φ a) (Ω) : let y := ((sl pt (10 + u.R) S.LR).reverse ++ sl pt (5 + u.R) 5 ++ sl pt 5 u.R).map (ev ρ)
    eqT y 0 ≠ 0 ∧ RR t ρ.v μ φ r ((HiddenFolds.top ptE dE3 chE (h.map fun u => HiddenFolds.lv u (dec3 u.nr) (rpS t μ u)) (HiddenFolds.lv u (dec0 (S.nr 0)) (rpS t μ u)) 0 TF (fun z => Ω * eqT y 0 * eqT ((pt.take 5).map (ev ρ)) z) (fun i => eqT y i / eqT y 0) (Ω * ev ρ i.w)).bind fun _ => .ret a) := by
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
  refine ⟨e0 ▸ cn, rr_end (φ := fun _ => True) k _ _ (rr_one o.1.1.1 o.1.1.2 o.1.2 ?_)⟩
  beta_reduce; rw [if_pos (by rw [← z2, ← e0, mul_comm _ (eqT _ 0), ← mul_assoc, mul_sum]; exact sum_congr rfl fun j g => by rw [ms j g, mul_assoc _ (eqT _ j)]), opn_eq, sum_congr rfl fun _ _ => by rw [sum_congr rfl fun j g => by rw [ms j g]],
    show coin x.2 = i.s.2 from e1 ▸ rfl]
  refine rr_sr' (r := r.take u.R) o2 (r.take_append_drop _) lr (ev_ring _ _) ?_
  have l0 : (coins i.r0).length = u.R := by rw [coins, e2, List.length_map, List.length_map, lr]
  obtain ⟨b, c, g⟩ := (List.eq_nil_or_concat (coins i.r0)).resolve_left (List.ne_nil_of_length_pos (by omega))
  have lb : b.length + 1 = u.R := by simpa [g] using l0
  have ca : ∀ a b, coins (a ++ b) = coins a ++ coins b := fun _ _ => List.map_append
  have ih := fun A d => aft_rr m (coins i.r0).reverse h u 0 _ _ ((coins i.r0).map (ev ρ)) A d (ten ml (coins i.r0).reverse.tail (S.nr 0)) (coins i.r0).reverse o' (by simpa [g] using vq0 (x := c) (y := b) a4 (by rwa [← lb] at a5))
  simp only [← e3, ← List.reverse_append, ← ca] at ih
  rw [← e2]; refine (ih _ _).2.2 z3 (z4.symm.trans ((mul_comm _ _).trans (congrArg (· * _) ((fa _ _ _).trans (congrArg₂ _ ?_ (by unfold aT; rfl))))))
  have i2 := (ih 0 0).2.1; have l3 : (coins (i.r0 ++ i.lv.flatMap (·.rs))).length = u.m + b.length + 1 := by rw [ca, List.length_append, i2, g]; simp; omega
  rw [ev_add, ev_conj _ (n := u.m + b.length) (by omega) (by simpa), ev_sumF, List.map_map]; refine congrArg₂ _ ?_ (by unfold zT; rfl)
  rw [show (HiddenFolds.lv u _ _).m = ((coins (i.lv.flatMap (·.rs))).map (ev ρ)).length from i2.symm.trans (List.length_map _).symm, HiddenFolds.val_app, ← List.map_append, ← ca]
  simp only [mul_pow, HiddenFolds.val_sum]; refine sum_congr rfl fun j _ => congrArg _ ?_
  rw [HiddenFolds.val_prod (fun b => ev ρ i.u[b]! ^ 2 ^ j) _ _ 1 fun p v => by
    rw [List.length_map, l3, add_assoc, lb] at *; rw [em p v, e0, mul_div_cancel_left₀ _ cn, ← prod_pow, one_mul]; simp only [ite_pow, one_pow, ev_get], one_mul, List.length_map, l3]
  simp only [ev_get, List.map_reverse]
theorem hq {chid} (o : okH chid t) (l P μ Om) (x : List K) : let i := inOf (pinned chid) (rounds t.sp []); (∀ s ∈ l, s.b ≠ t.mb ∧ (s.hi = true ∨ s.cm = 0 ∧ s.ix = [])) → rounds l [] = (rounds t.sp []).drop 344 → P.length = 27 →
    (∀ z ∈ opnT (pinned chid) i P, ev ρ z = 0) → μ &&& .ofNat 64 (2 ^ 64 - 2 ^ t.jm) = 0#64 → let y := ((sl P 17 10).reverse ++ sl P 12 5 ++ sl P 5 7).map (ev ρ); eqT y 0 ≠ 0 ∧ IndexedVerifierText.Rn t ρ.v (· = x) l μ []
      ((HiddenFolds.top ptE dE chE ([HiddenFolds.s1Short, HiddenFolds.s2Short].map fun u => HiddenFolds.lv u (dec3 u.nr) (rpM 6 μ u)) (HiddenFolds.lv HiddenFolds.s0Short (dec0 64) (rpM 6 μ HiddenFolds.s0Short)) 0 TF (fun z => Om * eqT y 0 * eqT ((P.take 5).map (ev ρ)) z) (fun i => eqT y i / eqT y 0) (Om * ev ρ i.w)).bind fun _ => .ret x) := by
  intro i g e p z m
  have lg : lgc (pinned chid).J = 2 := (by decide +kernel : lgc 4 = 2)
  simp only [okH, Bool.and_eq_true, decide_eq_true_eq] at o
  have := opn_rr (φ := (· = x)) (μ := μ) (i := i) o.2 (Nat.lt_pow_two_of_testBit _ fun j v => by
    by_cases c : j < 64; swap; exact BitVec.getLsbD_of_ge _ _ (by omega)
    have := congrArg (·.getLsbD j) m; rw [o.1] at this v
    simp only [BitVec.getLsbD_and, (by decide +kernel : ∀ j < 64, 6 ≤ j → (BitVec.ofNat 64 (2 ^ 64 - 2 ^ 6)).getLsbD j = true) j c v, Bool.and_true, BitVec.getLsbD_zero] at this; exact this)
    (by simp only [i, inOf, lg]; rfl) (by simp only [i, inOf, lg, sl, List.drop_drop]; rfl) (by simp only [i, inOf, lg, List.drop_drop]; rfl) (by simp only [i, inOf, lg, len_R]; rfl) p z rfl Om
  rw [← o.1]; exact this.imp_right fun h => rr_rn l [] _ (fun s a => (g s a).imp_right fun b c => b.resolve_left (by simp [c])) (e ▸ h)
#print axioms hq
end CompiledCircuits.ShortChildVerifier.ShortOpeningTests
