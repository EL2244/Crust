import NistP.Models.Link.ReplaySound
import NistP.Models.P521Ifma256.Combs
import NistP.Spec.CombThm
/-! # P-521, IFMA on 256-bit registers: [k]G -/
namespace NistP.Models.P521Ifma256
open NistP.Sched NistP.Link NistP.Arith.Net

theorem find_append {C : Curve} (l r : List (Entry C)) (i : Nat) (h : l.all (fun e => e.id != i) = true) :
    find (l ++ r) i = find r i := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
    have : Nat.beq e.id i = false := by
      cases hb : Nat.beq e.id i
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h.1
    simp only [List.cons_append, find, this, cond, ih h.2]

theorem find_tabs {C : Curve} (e : Entry C) : ∀ (l : List (Table × Nat)) (s i : Nat) (t), l[i]? = some t →
    find ((l.zipIdx s).map fun x => E.tab (100 + x.2) x.1.1 e) (100 + (s + i)) = E.tab (100 + (s + i)) t.1 e
  | [], _, _, _, h => by simp at h
  | a :: l, s, 0, t, h => by
    obtain rfl : a = t := by simpa using h
    simp [find, E.tab]
  | a :: l, s, i + 1, t, h => by
    have := find_tabs e l (s + 1) i t (by simpa using h)
    rw [show s + 1 + i = s + (i + 1) by omega] at this
    have hb : Nat.beq (100 + s) (100 + (s + (i + 1))) = false := by
      cases hb : Nat.beq (100 + s) (100 + (s + (i + 1)))
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    simp only [List.zipIdx_cons, List.map_cons, find, ← this]
    rw [show (E.tab (100 + s) a.1 e).id = 100 + s from rfl, hb]; rfl

theorem has_tab (B : Comb) (k : Nat) (hl : B.tabs.length ≤ 900) {t : Table × Nat} {i : Nat} (h : B.tabs[i]? = some t) :
    Has (interp (baseExt B k)) (E.tab (100 + i) t.1 B.entry) := by
  have hi : i < 900 := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 h).1 hl
  have := find_tabs B.entry B.tabs 0 i t h
  rw [Nat.zero_add] at this
  show (find (([E.eq _, E.nz _, E.pnz _] ++ _) ++ _) (100 + i)).pred = _
  rw [find_append, this]
  simp only [List.cons_append, List.nil_append, List.all_cons, List.all_nil, E.eq, E.nz, E.pnz, E.num, E.pick, E.csign,
    E.pickAt, E.scalar, E.jac, E.jacN, E.jacUVF, E.tw, twId, Bool.and_eq_true, bne_iff_ne, and_true]
  omega

theorem Comb.entry_id (B : Comb) : B.rep = B.entry.id := by unfold Comb.rep Comb.entry; split <;> rfl

theorem Comb.entry_odd (B : Comb) : B.entry.Odd := by
  unfold Comb.entry; split
  · exact jacN_odd _
  · exact jac_odd _

theorem baseRules_sound {S : Stages} {B : Comb} {R} {k : Nat} (hS : S.Meet (· + B.c) R) (hl : B.tabs.length ≤ 900)
    (hB : B.lane.Sound (interp (baseExt B k)) (k + B.c) R) :
    (baseCfg S B).Sound (interp (baseExt B k)) (k + B.c) R := by
  have he : Has (interp (baseExt B k)) B.entry := by unfold Comb.entry; split <;> rfl
  have hw : Has (interp (baseExt B k)) (E.tw B.entry) := by unfold Comb.entry; split <;> rfl
  refine ⟨?_, hS.progs⟩
  simp only [baseCfg, baseRules, List.forall_mem_append, List.forall_mem_map, B.entry_id]
  refine ⟨⟨⟨⟨List.forall_iff_forall_mem.1 ⟨digitSpec_sound hS (k := k) (fun _ _ _ _ => rfl), rawSigns_sound, rawSign1_sound,
    resignBy_sound B.entry_odd (hw := hw), resignBy_sound B.entry_odd (hw := hw), ofTw_sound he hw, ofTw_sound he hw, hB,
    Specs.jacN_nz.sound _ _ _, Specs.jacN_jacUVF.sound _ _ _, Specs.dbl_uvf_frame.sound _ _ _,
    Specs.madd_uvf_frame.sound _ _ _, Specs.jacN_jac.sound _ _ _⟩,
    fun t ht => Spec.Sound.mono (pickStage_sound (by have := List.mem_range.1 ht; omega)) hS.pick⟩,
    fun t _ => rawPick_sound⟩, fun t _ => rawSigned_sound⟩, fun e h => ?_⟩
  exact lookBy_sound rfl (has_tab B k hl (List.mem_zipIdx_iff_getElem?.1 h)) hw

theorem stored_holds {B : Comb} {T : Table} {f : Nat} (hf : (f : P521.F) ≠ 0) {l : List (Nat × Nat)} {H : P521.Point}
    (hl : l.length = 2 ^ T.low.length) (h : ∀ i < l.length, P521.toExec (T.entry i • H) = l[i]?) (id : Nat)
    (env : List P521.F) : (E.tab id T B.entry).pred [] H ((B.stored f l).map (Expr.eval env)) := by
  intro i hi
  rw [← hl] at hi ⊢
  have hA := Curve.isAff_of_toExec ((h i hi).trans (List.getElem?_eq_getElem hi))
  have e0 : ((B.stored f l).map (Expr.eval env)).getD 0 0 = f := by simp [Comb.stored, Expr.eval]
  have e1 : ((B.stored f l).map (Expr.eval env)).getD (1 + i) 0 = l[i].1 * f ^ 2 := by
    simp [Comb.stored, Expr.eval, Nat.add_comm 1, List.getD_eq_getElem?_getD, List.getElem?_append, hi]
  have e2 : ((B.stored f l).map (Expr.eval env)).getD (1 + l.length + i) 0 =
      ((if B.twice then 2 else 1 : Nat) : P521.F) * l[i].2 * f ^ 3 := by
    rw [show 1 + l.length + i = (l.length + i) + 1 by omega]
    simp [Comb.stored, Expr.eval, List.getD_eq_getElem?_getD, hi]
  rw [e0, e1, e2]
  unfold Comb.entry
  split
  · exact ⟨_, _, hA, hf, rfl, by push_cast; ring⟩
  · exact ⟨_, _, hA, hf, rfl, by push_cast; ring⟩

/-- P-521, IFMA on 256 bits, fixed base: if the stages meet their relations, the rule of a lane is right
(`small_lane`, `large_lane`) and the sequence of steps, with the
entries of its tables, passes `baseCheck`, then for `1 ≤ k < n` the results are Jacobian coordinates of `k G`, `Z ≠ 0`. -/
theorem base_sound {S : Stages} {B : Comb} {A ls fs res R} (h : baseCheck S B A ls fs res = true)
    (hS : S.Meet (· + B.c) R) (hB : ∀ k, B.lane.Sound (interp (baseExt B k)) (k + B.c) R)
    {a b : List P521.F} (ha : a.length = 1) (hab : Rel R fs res a b) (h0 : 0 < (a.getD 0 0).val)
    (hk : (a.getD 0 0).val < P521.n) : Rep.jac ((a.getD 0 0).val • P521.G) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  obtain ⟨v, hv, hs, rfl⟩ := hab
  simp only [baseCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨H, T, -, hG, hT, -, ht⟩ := Curve.isTables_sound (C := P521) (S := ⟨B.tabs.map Prod.fst, [], 0⟩) (D := 2) (A := A) (ls := ls) h1
  have hH : H ≠ 0 := by rintro rfl; exact P521.G_ne_zero (by rw [← hG]; exact zsmul_zero 2)
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain rfl : u = v 0 := by simpa using hv
  set k := (v 0).val
  change 0 < k at h0
  change k < params521.n at hk
  have := Job.passes_sound (x := k + B.c) h5 (laws (baseExt B k) rfl rfl rfl) (baseRules_sound hS h4 (hB k)) hs
    (P521.addOrderOf_eq hH) hH (fun f hf => ?_) (by omega) (by omega) List.not_mem_nil
  · have e : (2 * ((k + B.c : ℕ) : ℤ) + (1 - 2 ^ B.bits)) • H = k • P521.G := by
      have hn : params521.n % 2 = 1 := by decide +kernel
      have h1 : 1 ≤ B.bits := by
        rcases Nat.eq_zero_or_pos B.bits with h | h
        · rw [h] at h3; omega
        · exact h
      have hp : 2 ^ B.bits % 2 = 0 := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' h1
        rw [hj, pow_succ]; omega
      have hc : 2 * B.c + 1 + params521.n = 2 ^ B.bits := by unfold Comb.c; omega
      have hc' : (2 : ℤ) ^ B.bits = 2 * B.c + 1 + params521.n := by exact_mod_cast hc.symm
      have hz : (params521.n : ℤ) • H = 0 := by rw [natCast_zsmul]; exact P521.n_smul H
      rw [← hG, hc']
      generalize params521.n = n at hz
      generalize B.c = c
      push_cast
      linear_combination (norm := module) (-1 : ℤ) • hz
    rw [e] at this
    exact jac_of_pred this
  · rcases List.mem_cons.1 hf with rfl | hf
    · exact rfl
    · obtain ⟨⟨t, i⟩, he, rfl⟩ := List.mem_map.1 hf
      have hi := List.mem_zipIdx_iff_getElem?.1 he
      have hi' : i < (B.tabs.map (·.1)).length := by simpa using (List.getElem?_eq_some_iff.1 hi).1
      have et : (B.tabs.map (·.1)).getD i default = t.1 := by
        simp only at hi
        simp [List.getD_eq_getElem?_getD, hi]
      obtain ⟨l1, l2⟩ := ht i hi'
      simp only [et] at l1
      refine (has_tab B k h4 hi).intro (Q' := H) (by simp [Sched.Lin.eval]) rfl (stored_holds ?_ l1 (fun j hj => ?_) _ _)
      · have := List.all_eq_true.1 h2 t (List.mem_of_getElem? hi)
        exact fun h => (bne_iff_ne.1 this) (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 h))
      · rw [← l2 j hj, hT i hi' j (by simp only [et]; omega), et]

/-- The rule of a lane of the small comb is right. -/
theorem small_lane (R) (k x : Nat) : small.lane.Sound (interp (baseExt small k)) x R :=
  Specs.p521_ifma256_comb_lane_22.sound _ _ _

/-- The rule of a lane of the large comb is right. -/
theorem large_lane (R) (k x : Nat) : large.lane.Sound (interp (baseExt large k)) x R :=
  Specs.p521_ifma256_comb_lane_18.sound _ _ _

end NistP.Models.P521Ifma256
