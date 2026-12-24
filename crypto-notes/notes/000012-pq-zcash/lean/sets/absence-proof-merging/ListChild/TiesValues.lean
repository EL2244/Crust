import ListChild.TiesValueLemmas
/-! Values of tiesT. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.HiddenChildVerifier
open TowerField SignatureRow SignatureCalls TowerProofs Finset OracleLayers Lay IndexMaps LedgerRules.ChainCircuits.ChildRowRelation
open TowerProofs.AgreeCount (ek ek_xor ek_mul ek_0 ek_1)
open CompiledCircuits.IndexedVerifierText (Rv dE tiS erV)
variable {ρ : Env}
theorem ev_kv (e x) : ev ρ (kv e x) = yF ^ (e.1 % 3) * (ek (.ofNat 64 e.2) * ev ρ x) := by
  have : ∀ n, ev ρ (n.repeat F.y x) = yF ^ n * ev ρ x := fun n => by induction n with | zero => simp [Nat.repeat] | succ n ih => rw [Nat.repeat, ev_y, ih, pow_succ]; ring
  rw [kv, ev_sk, this]; ring
theorem sum_fm {α} (c d : α → Prop) [DecidablePred c] [DecidablePred d] (f : α → F) : ∀ l : List α, ((l.filterMap fun e => if c e ∧ d e then some (f e) else none).map (ev ρ)).sum = ((l.filter c).map fun e => if d e then ev ρ (f e) else 0).sum
  | [] => rfl
  | e :: l => by by_cases u : c e <;> by_cases v : d e <;> simp [List.filterMap_cons, List.filter_cons, u, v, ← sum_fm c d f l]
theorem io_sum (L : Tab) (c : ℕ × Pd → Bool) : ∀ l : List (ℕ × Pd), LedgerRules.ChainCircuits.ChildRowRelation.io (ek 2) (L.sum 0 ((l.filter c).map (·.2))) = (l.map fun e => if c e then LedgerRules.ChainCircuits.ChildRowRelation.io (ek 2) (L.term 0 e.2) else 0).sum
  | [] => io_0
  | e :: l => by have := io_sum L c l; cases u : c e <;> simp only [List.filter_cons, u, List.map_cons, List.sum_cons, ← this, Tab.sum, List.foldr_cons, LedgerRules.ChainCircuits.ChildRowRelation.io_xor, if_true, if_false, Bool.false_eq_true, zero_add]
theorem cn_ok (g : Gen (ek 2) yF) {pk : LedgerRules.ChainCircuits.W4} {sw : List F} {x : List K} (h : sw.map (ev ρ) = (List.range 55).map fun j => ek (x.getD j 0)) {k a} (hk : k < 8) (ha : a < 16) (j) :
    ev ρ (sumF ((fams (pinned [pk.a.toNat, pk.b.toNat, pk.c.toNat, pk.d.toNat])).flatten.filterMap fun e => if e.w < (0 : Int) ∧ (e.q, e.lam, e.ka / 3) = (k, a, j) then some (kv (e.ka, e.co) (1 :: sw)[Int.toNat (-1 - e.w)]!) else none)) =
      (RH pk).P x j (a + 16 * k) := by
  rw [ev_sumF, sum_fm, neg_eq, List.map_map]
  have r : (RH pk).P x j (a + 16 * k) = (terms.map fun e => ∑ c ∈ range 3, yF ^ c * if 3 * j + c < 8 ∧ e.1 = ((16 + a) * 8 + k) * 8 + (3 * j + c) then LedgerRules.ChainCircuits.ChildRowRelation.io (ek 2) (Tab.term ⟨0, fun _ _ => 0, port x, pk, LedgerRules.ChainCircuits.QuadByteHash.p12⟩ 0 e.2) else 0).sum := by
    have s : ∀ (f : ℕ → ℕ × Pd → FF) (l : List (ℕ × Pd)), ∑ c ∈ range 3, yF ^ c * (l.map (f c)).sum = (l.map fun e => ∑ c ∈ range 3, yF ^ c * f c e).sum := fun f l => by
      induction l with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih]
    rw [← s]; refine (if_pos (by omega)).trans (sum_congr rfl fun c _ => congrArg _ ?_)
    rw [pk8, show (a + 16 * k) % 16 = a by omega, show (a + 16 * k) / 16 = k by omega]; split
    · simp only [LedgerRules.ChainCircuits.ChildRowRelation.pl, io_sum, Nat.beq_eq, *, true_and, one_mul]
    · simp only [*, false_and, if_false, List.map_const', List.sum_replicate, smul_zero]; exact io_0
  rw [r]; have n := neg_ok; generalize terms = l at n
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, ← ih fun y m => n y (.tail _ m), List.filter_cons]; have n := n e (.head _); clear ih r
    obtain ⟨y, w, vw, jj, s, co⟩ := e; dsimp only at n ⊢
    by_cases u : 3 ≤ s
    · obtain ⟨n1, rfl, rfl, n2, n3, n4⟩ := n u
      rw [if_pos (decide_eq_true u), List.map_cons, List.sum_cons]; congr 1
      rw [sum_eq_single (y % 8 % 3) (fun c m z => by rw [if_neg (by rintro ⟨v, rfl⟩; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v] at z; have := mem_range.1 m; omega), mul_zero]) (fun z => absurd (mem_range.2 (by omega)) z)]
      simp only [Function.comp, bak, Prod.mk.injEq, ev_kv, mul_ite, mul_zero]; have : y / 8 / 8 = y / 64 := Nat.div_div_eq_div_mul ..; have : y / 64 / 16 = y / 1024 := Nat.div_div_eq_div_mul ..; refine if_congr ⟨by rintro ⟨rfl, rfl, rfl⟩; omega, fun ⟨v, z⟩ => by omega⟩ ?_ rfl
      rw [Tab.term, io_km g, if_pos rfl, show bm 255 = -1 by decide, UInt64.and_neg_one, io_ek, io_ek]; refine congrArg₂ (· * ·) rfl ?_
      interval_cases s
      · have : Int.toNat (-1 - (-2 - (w : Int))) = w + 1 := by omega
        simp only [if_true, this, List.getElem!_cons_succ, ev_get, h]; simp [show w < 55 by omega, Tab.word, port]; exact .inl rfl
      · simp [Tab.word, ek_1]; rfl
      · obtain ⟨rfl, _⟩ := n4 rfl; interval_cases w <;> simp [Tab.word, lim, ek_1]
    · rw [if_neg (by simpa using u), sum_eq_zero fun c _ => by rw [t_zero g (by interval_cases s <;> rfl), ite_self, mul_zero], zero_add]
theorem ht_ok (g : Gen (ek 2) yF) (pk : LedgerRules.ChainCircuits.W4) : HT ρ [pk.a.toNat, pk.b.toNat, pk.c.toNat, pk.d.toNat] pk := by
  intro i x ti ab sw z1 z2 ht l hab
  rw [ev_ml, ev_1, CharTwo.add_eq_zero] at z1 z2; rw [ev_add, ev_1] at z2
  have p0 := left_ne_zero_of_mul_eq_one z1; have p1 : ev ρ i.p ≠ 1 := fun e => left_ne_zero_of_mul_eq_one z2 (by rw [e, CharTwo.add_self_eq_zero])
  have hx : (coins i.ti).map (ev ρ) = ti.map (·.2) := by clear l; generalize i.ti = u at ht; induction ht with | nil => rfl | cons k _ ih => exact congrArg₂ _ k.2 ih
  have lx : (coins i.ti).length = 27 := by simpa [l] using congrArg List.length hx
  have hr := sqs_kr (ρ := ρ) 22 i.p; have sh := shift 12 (coins i.ti) _ _ 1 _ p0 p1 ((sqs_kr 11 i.ip).trans (by rw [eq_inv_of_mul_eq_one_right z1])) ((sqs_kr 11 i.iq).trans (by rw [eq_inv_of_mul_eq_one_right z2])) (by omega)
  have th : ((sqs 23 i.p).drop 21).map (ev ρ) = [ev ρ i.p ^ 2 ^ 21, (ev ρ i.p ^ 2 ^ 21) ^ 2] := by rw [List.map_drop, hr, kr_add 21 2, List.drop_left' (kr_len ..)]; rfl
  have r2 : ((sqs 23 i.p).drop 12).map (ev ρ) = kr (ev ρ i.p ^ 2 ^ 12) 11 := by rw [List.map_drop, hr, kr_add 12 11, List.drop_left' (kr_len ..)]
  obtain ⟨m0, m1, e, f0, f1⟩ := two_of hab; have rn := rnds_er ht; have cn := @cn_ok ρ g pk _ _ sw
  obtain ⟨t1, t2, et⟩ := List.length_eq_two.1 ((List.length_map _).symm.trans (congrArg List.length th)); rw [et] at th; obtain ⟨u1, u2⟩ := List.cons.inj th; replace u2 := (List.cons.inj u2).1
  simp only [tiesT, TiOk, tiS, show (pinned _).LR = 10 from rfl, show lgc (pinned _).J = 2 from (by decide +kernel : lgc 4 = 2), show (pinned _).MR = 8 from rfl, show (RH pk).o = 12 from rfl, ← hx, ← hab.2, e, et, Nat.reduceAdd, Nat.reduceSub] at sh ⊢
  generalize (fams _).flatten = TE at cn ⊢; generalize coins i.ti = X at *
  obtain ⟨A, Y, rfl, lA⟩ : ∃ A Y, X = A ++ Y ∧ A.length = 18 := ⟨X.take 18, X.drop 18, (List.take_append_drop ..).symm, by simp [lx]⟩
  rw [← List.map_drop, List.drop_left' lA]
  have lY : Y.length = 9 := by rw [List.length_append] at lx; omega
  match Y, lY with
  | [y0, y1, y2, y3, y4, y5, y6, h, h8], _ =>
  have sq' : ∀ (r : List F) b k j, j < 2 ^ (sl r b k).length → ev ρ (sq r b k)[j]! = eqT ((sl r b k).map (ev ρ)) j := fun r b k j u => by rw [sq, ev_get, ev_mats, ← ev_get, (ev_eqf _ _).2 j u]
  refine ⟨⟨p0, p1⟩, ⟨trivial, trivial, by simp [u1, u2], by rw [ev_dt, sh.1]; simp, by rw [sh.2]; simp⟩, fun a z => ?_, ?_, ?_⟩
  · have : (List.map (ev ρ) (A ++ [y0, y1, y2, y3, y4, y5, y6, h, h8])).drop 22 = [ev ρ y4, ev ρ y5, ev ρ y6, ev ρ h, ev ρ h8] := by rw [← List.map_drop, show 22 = A.length + 4 by omega, List.drop_length_add_append]; rfl
    simp only [RlS.U0, RlS.t3, RlS.ou, show (RH pk).o = 12 from rfl, this, Nat.reduceAdd, List.map, ev_mul, ev_y, ev_add, ev_1, sq' [y0, y1, y2, y3, y4, y5, y6, h, h8] 4 3 4 (by simp [sl]), show (RH pk).X = ek 2 from rfl, show (RH pk).Y = yF from rfl]
    have k : mle [ev ρ y4, ev ρ y5, ev ρ y6, ev ρ h, ev ρ h8] (fun q => if q ≤ 4 then 1 else 0) = (ev ρ h * ev ρ h8 + ev ρ h + ev ρ h8 + 1) * (ev ρ y6 + eqT [ev ρ y4, ev ρ y5, ev ρ y6] 4 + 1) := by
      simp [mle, folds, TowerProofs.fold, eqT, CharTwo.sub_eq_add, CharTwo.neg_eq, CharTwo.add_self_eq_zero]; grind
    rw [k]; generalize ek 2 ^ z = w; obtain _ | _ | _ | _ | a := a <;> simp [sum_range_succ, sl, u1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, show ∀ a, ¬ a + 1 + 1 + 1 + 1 < 4 by omega] <;> ring
  · rw [show (RH pk).σ = [12, 13, 0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 14, 15, 4, 5] from (by decide : sg 10 2 = _)]
    match A, lA with | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl
  · have be : ev ρ (prod (pw2 1 (R 8 (i.sw[11 + 6 * ·]!))) ((sqs 23 i.p).drop 12) (R 9 fun b => nb (!Nat.testBit 47 b))) = (RH pk).be x * eqT (kr (ev ρ i.p ^ 2 ^ 12) 9) 47 := by
      rw [ev_prod, ← List.length_map (ev ρ), r2, kr_len]; refine congrArg₂ (· * ·) ?_ ?_
      · have sv : ∀ j < 55, ev ρ i.sw[j]! = ek (x.getD j 0) := fun j c => by rw [ev_get, sw]; simp [c]
        show _ = ∑ j ∈ range 8, _; simp (disch := omega) only [pw2, ev_sumF, R, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.zipIdx_cons, List.zipIdx_nil, ev_sk, sv, ek_p2, io_ek, sum_range_succ, List.sum_cons, List.sum_nil, port, sum_range_zero]; ring
      · simp only [ev_get ((sqs 23 i.p).drop 12), r2]; generalize ev ρ i.p ^ 2 ^ 12 = q; simp [prod_range_succ, R, nb, kr, eqT, Nat.testBit, CharTwo.sub_eq_add]; ring
    have La : ∀ a < 16, ev ρ (tens (sq [y0, y1, y2, y3, y4, y5, y6, h, h8] 2 2) (sq [y0, y1, y2, y3, y4, y5, y6, h, h8] 0 2))[a]! = eqT [ev ρ y0, ev ρ y1, ev ρ y2, ev ρ y3] a := fun a u => by
      rw [← Nat.mod_add_div a 4, ev_tens _ _ (n := 4) rfl (Nat.mod_lt _ (by omega)), sq' _ _ _ _ (by simp [sl]; omega), sq' _ _ _ _ (by simp [sl]; omega), mul_comm]
      exact (eqT_add [_, _] [_, _] (n := 2) rfl (Nat.mod_lt _ (by omega)) _).symm
    rw [ev_dt, rn, be, List.map_append, List.map_append, rz_ok, List.map_take, hr, kr_add 12 11, List.take_left' (kr_len ..), sl, List.map_take, r2, kr_add 9 2, List.take_left' (kr_len ..)]
    obtain ⟨Fq, hF⟩ : ∃ Fq : ℕ → FF, ∀ q, ∑ j ∈ range 3, (ev ρ i.p ^ 2 ^ 21) ^ j * (RH pk).P x j q = Fq q := ⟨_, fun _ => rfl⟩
    simp only [RlS.t3, show (RH pk).o + 9 = 21 from rfl, hF]
    rw [show List.map (ev ρ) [y0, y1, y2, y3, y4, y5, y6, h, h8] = [ev ρ y0, ev ρ y1, ev ρ y2, ev ρ y3] ++ ([ev ρ y4, ev ρ y5, ev ρ y6] ++ [ev ρ h, ev ρ h8]) from rfl, mle_app, mle_app]
    have z : ∀ u v, Fq (u + 16 * (v + 8)) = 0 := fun u v => (hF _).symm.trans (sum_eq_zero fun j _ => by unfold RH hcChild; dsimp only; rw [if_neg (by omega), mul_zero])
    have z2 : ∀ u v, Fq (u + 16 * (v + 16)) = 0 := fun u v => z u (v + 8)
    have z3 : ∀ u v, Fq (u + 16 * (v + 24)) = 0 := fun u v => z u (v + 16)
    simp only [List.zip_cons_cons, List.zip_nil_right, List.map, List.sum_cons, List.sum_nil, ev_add, ev_ml, ev_mul, ev_1, List.getElem!_cons_zero, List.getElem!_cons_succ, f0, f1, List.tail_cons]
    rw [ev_dtn _ _ _ 8 (by simp), sum_congr rfl fun k m => by
      rw [sq' _ _ _ _ (mem_range.1 m), get_R _ (mem_range.1 m), show ev ρ _ = mle [ev ρ y0, ev ρ y1, ev ρ y2, ev ρ y3] fun u => Fq (u + 16 * k) from ?_]
      have c : ∀ j f, (∀ a < 16, ev ρ (f a) = (RH pk).P x j (a + 16 * k)) → ev ρ (dt (R 16 f) (tens (sq [y0, y1, y2, y3, y4, y5, y6, h, h8] 2 2) (sq [y0, y1, y2, y3, y4, y5, y6, h, h8] 0 2))) = ∑ a ∈ range 16, eqT [ev ρ y0, ev ρ y1, ev ρ y2, ev ρ y3] a * (RH pk).P x j (a + 16 * k) :=
        fun j f u => by rw [ev_dtn _ _ _ 16 (by simp), ev_0, zero_add]; exact sum_congr rfl fun a b => by rw [get_R _ (mem_range.1 b), u a (mem_range.1 b), La a (mem_range.1 b), mul_comm]
      rw [ev_dt]; simp only [List.zip_cons_cons, List.zip_nil_right, List.map, List.sum_cons, List.sum_nil, c _ _ fun a u => cn (mem_range.1 m) u _, u1, u2, mle_eq, ip, ← hF, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, mul_sum, ← sum_add_distrib, add_zero]
      exact sum_congr rfl fun _ _ => by ring]
    rw [mle, folds_cons, folds_cons, folds, List.foldl_nil]; simp only [TowerProofs.fold, Nat.reduceMul, z2, z3, List.length, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add, z, mle_eq [_, _, _], ip, RlS.mc, mul_zero, sum_const_zero, CharTwo.sub_eq_add, ev_0]
    show _ = erV dE (_ ++ rzl _ 6 ++ _) _ _ + _ + _ + _; simp only [sl, List.drop, List.take, List.map]; ring
#print axioms ht_ok
end CompiledCircuits.HiddenChildVerifier
