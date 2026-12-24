import ShortChild.OmIdentityOnValues
import ShortChild.CircuitArithmeticValues
/-! Gen for the built field, and HO under the test omOk. -/
namespace CompiledCircuits.ShortChildVerifier
open TowerField SignatureRow TowerProofs Finset Classical OracleLayers Lay IndexMaps
open TowerProofs.KeccakLincheck (back bK)
open TowerProofs.HiddenFolds (ek cd ek_xor ek_mul ek_0 ek_1)
open LedgerRules.ChainCircuits.ChildWeights (io eb tb sumB Gen hcChild)
theorem ek_eb : ∀ n < 64, ek (eb n).toBitVec = ek 2 ^ n
  | 0, _ => ek_1
  | n + 1, l => by rw [pow_succ, ← ek_eb n (by omega), ← ek_mul, (by decide +kernel : ∀ n < 63, kmul (eb n).toBitVec 2 = (eb (n + 1)).toBitVec) n (by omega)]
theorem io_ek (y : UInt64) : io (ek 2) y = ek y.toBitVec := by
  have : ∀ n ≤ 64, ek (sumB eb y n).toBitVec = ∑ z ∈ range n, ek 2 ^ z * bK (tb y z) := fun n l => by
    induction n with
    | zero => exact ek_0
    | succ n ih => rw [sumB, UInt64.toBitVec_xor, ek_xor, ih (by omega), sum_range_succ, add_comm]; cases tb y n <;> simp [bK, ek_eb n l, ek_0]
  rw [LedgerRules.ChainCircuits.ChildWeights.io, ← this 64 le_rfl, LedgerRules.ChainCircuits.ChildWeights.dec]
theorem gen : Gen (ek 2) yF := by
  refine ⟨?_, by linear_combination yF3 - (yF + 1) * f2, fun u h c l => ?_⟩
  · rw [pow_succ _ 63, ← ek_eb 63 (by omega), ← ek_mul, ← ek_eb 4 (by omega), ← ek_eb 3 (by omega), ← ek_1, ← ek_xor, ← ek_xor, ← ek_xor]; exact congrArg ek (by decide +kernel)
  · have := iF_inj (a₁ := ⟨(u 0).toBitVec, (u 1).toBitVec, (u 2).toBitVec⟩) (a₂ := ⟨0#64, 0#64, 0#64⟩) (by simp only [iF_ek, ek_0]; simp only [sum_range_succ, io_ek, range_zero, sum_empty] at h; linear_combination h)
    injection this with a b d; interval_cases c <;> exact UInt64.toBitVec_inj.mp ‹_›
variable {ρ : Env}
theorem ev_hom : @ShortOmTransport.Hom F FF _ (LedgerRules.ChainCircuits.ChildWeights.OmValueIdentity.opF (ek 2) yF) (ev ρ) := @ShortOmTransport.Hom.mk F FF _ (LedgerRules.ChainCircuits.ChildWeights.OmValueIdentity.opF (ek 2) yF) _ ev_add
  (fun a b c n => (ev_dt a b c n).trans ((add_comm _ _).trans (congrArg (· + _) (by rw [List.zipWith_map, List.zip_eq_zipWith, List.map_zipWith])))) ev_mat ev_y ev_mats (fun c a => (ev_sk c a).trans (congrArg (· * _) (io_ek ⟨c⟩).symm)) ev_0 ev_1 ev_dflt
theorem map_tab {l : List F} {n} {f : ℕ → FF} (e : l.length = n) (h : ∀ i < n, ev ρ l[i]! = f i) : l.map (ev ρ) = R n f :=
  List.ext_getElem (by simp [e]) fun i a b => by have := h i (by simpa using b); simp at a; simpa [R, a] using this
theorem m_eqf (r : List F) : (eqf r).map (ev ρ) = R (2 ^ r.length) (eqT (r.map (ev ρ))) := map_tab (ev_eqf (ρ := ρ) r 0).1 (ev_eqf r 0).2
theorem m_sq (l b k) : (sq l b k).map (ev ρ) = R (2 ^ (sl l b k).length) (eqT ((sl l b k).map (ev ρ))) := (ev_mats _).trans (m_eqf _)
theorem m_tens {a b : List F} {x y : List FF} (p : a.map (ev ρ) = R (2 ^ x.length) (eqT x)) (q : b.map (ev ρ) = R (2 ^ y.length) (eqT y)) : (tens a b).map (ev ρ) = R (2 ^ x.length * 2 ^ y.length) (eqT (y ++ x)) := by
  have la : a.length = 2 ^ x.length := by simpa using congrArg List.length p
  have lb : b.length = 2 ^ y.length := by simpa using congrArg List.length q
  refine map_tab (by simp [tens, List.length_flatMap, la, lb]) fun i l => ?_
  have u := Nat.mod_lt i (Nat.two_pow_pos y.length); have w := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ l)
  have := ev_tens (ρ := ρ) a b lb u (i / 2 ^ y.length)
  rw [Nat.mod_add_div, ev_get a, ev_get b, p, q] at this; rw [this, eqT_app, mul_comm]; simp [R, u, w]
attribute [local irreducible] ShortOmTransport.omG mle eqT R Rl.om ev back OracleLayers.rf in
/-- HO, given the test omOk -/
theorem ho {chid} (pk) (k : CompiledCircuits.ShortOmPolys.omOk (pinned chid) = true) (t : Ti) (a : FF × List FF × FF × FF) (rI) (f : Lf) (pt) (h : t.x.map (ev ρ) = a.2.1 ∧ ev ρ t.c1 = a.2.2.1 ∧ t.th.map (ev ρ) = [1, a.1 ^ 2 ^ 20, (a.1 ^ 2 ^ 20) ^ 2] ∧
    ev ρ t.nx = mle (a.2.1.take 12) (rf 12 a.1 1) ∧ ev ρ t.iv = mle (a.2.1.take 12) (rf 12 a.1 2)) (l1 : a.2.1.length = 26) (l2 : rI.length = 16) (l3 : pt.length = 15) (l4 : f.ey.length = 5 ∧ f.zl.length = 8 ∧ f.zh.length = 8) :
    ev ρ (omT (pinned chid) t rI f pt).1 = mle (pt.map (ev ρ)) ((hcChild (ek 2) yF 10 2 pk cd).om a ((IndexMaps.pick 0 (rI.map (ev ρ)) (hcChild (ek 2) yF 10 2 pk cd).σ').drop 12) (back (ev ρ f.c) (ev ρ f.ey[·]!) (ev ρ f.zl[·]!) (ev ρ f.zh[·]!))) := by
  obtain ⟨x, _, _, _, _, _, _, _⟩ := t; obtain ⟨p, _, c, v⟩ := a; obtain ⟨rfl, h2, h3, h4, h5⟩ := h
  rw [List.length_map] at l1
  rw [@omT_hom _ (LedgerRules.ChainCircuits.ChildWeights.OmValueIdentity.opF _ _) _ ev_hom, h2, h3, h4, h5, m_tens (List.length_map (ev ρ) ▸ m_eqf _) (List.length_map (ev ρ) ▸ m_eqf _), m_tens (List.length_map (ev ρ) ▸ m_sq ..) (List.length_map (ev ρ) ▸ m_sq ..),
    map_tab l4.1 fun _ _ => rfl, map_tab l4.2.1 fun _ _ => rfl, map_tab l4.2.2 fun _ _ => rfl, show (pinned chid).LR + lgc (pinned chid).J = 12 from (by decide +kernel : 10 + lgc 4 = 12), show (pinned chid).LR = 10 from rfl]
  simp only [m_sq, show (hcChild (ek 2) yF 10 2 pk cd).σ' = [2, 3, 4, 5, 14, 15, 6, 7, 8, 9, 10, 11, 0, 1, 12, 13] from (by decide : LedgerRules.ChainCircuits.ChildWeights.sg' 10 2 = _)]
  iterate 26 (obtain _ | ⟨_, x⟩ := x; · cases l1)
  iterate 16 (obtain _ | ⟨_, rI⟩ := rI; · cases l2)
  iterate 15 (obtain _ | ⟨_, pt⟩ := pt; · cases l3)
  cases List.length_eq_zero_iff.mp (by simpa using l1 : x.length = 0); cases List.length_eq_zero_iff.mp (by simpa using l2 : rI.length = 0); cases List.length_eq_zero_iff.mp (by simpa using l3 : pt.length = 0)
  simp only [sl, IndexMaps.pick, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.take_nil, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.getElem!_cons_succ, List.getElem!_cons_zero, List.getD_cons_succ, List.getD_cons_zero,
    Nat.reduceAdd, Nat.reducePow, Nat.reduceMul, List.cons_append, List.nil_append]
  refine LedgerRules.ChainCircuits.ChildWeights.OmValueIdentity.om_val k (ek 2) yF (a := (p, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], c, v)) (r := 10) (j := 2) (s := [_, _, _, _]) (a8 := [_, _, _]) (a4 := [_, _]) (et := [_, _]) (Q := [_, _, _]) (zl := [_, _, _]) (z2 := [_, _]) (lh := [_, _]) (T := [_, _, _, _, _]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
#print axioms gen
#print axioms ho
end CompiledCircuits.ShortChildVerifier
