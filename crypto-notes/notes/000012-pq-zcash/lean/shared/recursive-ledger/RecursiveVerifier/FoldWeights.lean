import RecursiveVerifier.NodeText
import RecursiveVerifier.ChildVerifierRun
import RecursiveVerifier.ClosedPads
/-! The weights of the fold's text are those of Fo.ww. -/
set_option linter.unusedSectionVars false
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Finset
open TowerProofs (mle trunc)
open TowerProofs.HiddenFolds (ek ptE)
attribute [local irreducible] Wp
variable {ρ : Env} {B : ℕ → Cu → Prop} {N : Nd} {S : Shp} {mb : ℕ → ℕ → ℕ → Bool} {r e64 e32 b64 : List E} {x : Kd}
theorem mle_two (t : List FF) {n} (h : n ≤ t.length) (A E : ℕ → FF) : mle t (fun i => A (i % 2 ^ n) * E (i / 2 ^ n)) = mle (t.take n) A * mle (t.drop n) E := by
  rw [mle2 t h fun x y => A x * E y, ← mle_m]; congr 1; funext y; rw [mul_comm, ← mle_m]; simp only [mul_comm]
theorem vsT (l : List E) (n) : vs ρ (l.take n) = (vs ρ l).take n := List.map_take
theorem vsD (l : List E) (n) : vs ρ (l.drop n) = (vs ρ l).drop n := List.map_drop
theorem vsA (a b : List E) : vs ρ (a ++ b) = vs ρ a ++ vs ρ b := List.map_append
@[simp] theorem vsL (l : List E) : (vs ρ l).length = l.length := List.length_map _
/-- a table on the low k bits, one place on the others -/
theorem blk {t e a ids : List E} {k i} {G : ℕ → FF} (l : k ≤ t.length) (he : fn ρ e = trunc (2 ^ k) (TowerProofs.eqT ((vs ρ t).take k))) (la : a.length ≤ 2 ^ k) (li : ids.length ≤ t.length - k)
    (hi : ∀ y, TowerProofs.eqT (vs ρ ids) y = if y = i then 1 else 0) (hG : ∀ q, G q = if q / 2 ^ k = i then fn ρ a (q % 2 ^ k) else 0) : dv ρ (a.zip e) * (vs ρ (eqPad ids (t.drop k))).prod = mle (vs ρ t) G := by
  rw [eqPad_prod (by simpa using li), dv_zip a e ((min_le_left ..).trans la), he, vsD, show G = fun q => fn ρ a (q % 2 ^ k) * TowerProofs.eqT (vs ρ ids) (q / 2 ^ k) from funext fun q => by rw [hG, hi]; split <;> simp,
    mle_two _ (by simpa), TowerProofs.mle_eq (List.take _ _), TowerProofs.ip, show ((vs ρ t).take k).length = k by simp [l]]
  exact congrArg (· * _) (sum_congr rfl fun j m => by rw [trunc, if_pos (mem_range.1 m), mul_comm])
theorem lowG {a : List E} {k} (la : a.length ≤ 2 ^ k) (q) : fn ρ a q = if q / 2 ^ k = 0 then fn ρ a (q % 2 ^ k) else 0 := by
  by_cases h : q < 2 ^ k
  · rw [if_pos (Nat.div_eq_of_lt h), Nat.mod_eq_of_lt h]
  · rw [if_neg (by rw [Nat.div_eq_zero_iff]; have := Nat.two_pow_pos k; omega), fn_big (by omega)]
theorem blk0 {t e a : List E} {k} (l : k ≤ t.length) (he : fn ρ e = trunc (2 ^ k) (TowerProofs.eqT ((vs ρ t).take k))) (la : a.length ≤ 2 ^ k) : dv ρ (a.zip e) * (vs ρ (eqPad [] (t.drop k))).prod = mle (vs ρ t) (fn ρ a) :=
  blk l he la (Nat.zero_le _) (fun _ => rfl) (lowG la)
theorem eqT_bits : ∀ n i y, i < 2 ^ n → TowerProofs.eqT (R n fun b => if i / 2 ^ b % 2 = 1 then (1 : FF) else 0) y = if y = i then 1 else 0
  | 0, i, y, h => by rw [show i = 0 by omega]; rfl
  | n + 1, i, y, h => by
    rw [R_succ, TowerProofs.eqT, R_cg (h := fun b => if i / 2 / 2 ^ b % 2 = 1 then (1 : FF) else 0) fun b _ => by rw [Nat.div_div_eq_div_mul, ← pow_succ'], eqT_bits n _ _ (by omega), pow_zero, Nat.div_one]
    split_ifs <;> first | omega | simp
variable (lr : r.length = N.pt) (nb : 12 ≤ N.nb ∧ S.nb ≤ N.nb)
include lr
theorem parts : vs ρ (pr N r) = (vs ρ r).take (N.nb + 2) ∧ vs ρ (br N r) = ((vs ρ r).drop (N.nb + 2)).take N.nb ∧ vs ρ (wr N r) = ((vs ρ r).drop (N.nb + 2 + N.nb)).take 8 ∧ vs ρ (sl N r) = (vs ρ r).drop (N.nb + 2 + N.nb + 8) ∧
    (pr N r).length = N.nb + 2 ∧ (br N r).length = N.nb ∧ (wr N r).length = 8 ∧ (sl N r).length = 5 + N.ib := by
  unfold Nd.pt at lr
  refine ⟨vsT .., by rw [br, vsT, vsD], by rw [wr, vsT, vsD], by rw [sl, List.take_of_length_le (by simp; omega), vsD], ?_, ?_, ?_, ?_⟩ <;> simp [pr, br, wr, sl] <;> omega
theorem wp_u0 (la : x.acc.length = N.pt + 1) : Wp ρ B (u0 N r x) fun y => ev ρ y = mle (vs ρ r) (TowerProofs.eqT (vs ρ (x.acc.take N.pt))) := (wp_prod _).mono fun y e => by
  obtain ⟨-, -, -, -, a, b, c, d⟩ := parts (ρ := ρ) lr
  rw [e, ← eqPad_prod (by simp; omega)]
  simp only [vsA, List.prod_append, eqPad_eq, prod_R, a, b, c, d, lr, Nd.pt, prod_range_add _ (N.nb + 2 + N.nb + 8), prod_range_add _ (N.nb + 2 + N.nb), prod_range_add _ (N.nb + 2) N.nb]
  rw [mul_right_comm _ _ (∏ _ ∈ range N.nb, _), mul_right_comm _ _ (∏ _ ∈ range 8, _)]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_ <;> refine prod_congr rfl fun i m => ?_ <;> have := mem_range.1 m <;> simp only [pr, br, wr, sl, fn_take, trunc, fn_drop] <;> rw [if_pos this, if_pos this, if_pos (by omega)]
variable (f : FoOk ρ S mb x.f) (h32 : fn ρ e32 = trunc 32 (TowerProofs.eqT (vs ρ ((sl N r).take 5))))
include nb f h32
theorem wp_u1 (h64 : fn ρ e64 = trunc 64 (TowerProofs.eqT (vs ρ ((r.drop 8).take 6)))) (hb : fn ρ b64 = trunc 64 (TowerProofs.eqT (vs ρ ((br N r).take 6)))) : Wp ρ B (u1 N r e64 e32 b64 x) fun y =>
    ev ρ y = mle (vs ρ r) ((S.fr mb).w1 (N.nb + 2) N.nb (ev ρ x.f.z) (ev ρ x.f.al) (vs ρ x.f.xz) (vs ρ x.f.rl) (fn ρ x.f.s)) := by
  obtain ⟨p1, p2, p3, p4, a, b, c, d⟩ := parts (ρ := ρ) lr
  unfold u1
  wp wp_mr (Q := fun i q => ev ρ q = (S.fr mb).lag (ev ρ x.f.z) i) 64 (fun i m => (wp_div _ _).mono fun q e => lag_ptE S mb m (f.s6.1 ▸ f.s6.2) (by rwa [ev_add, ev_k, v_cs, om_eq (by omega), f.s6.1] at e)) with l, ⟨l1, l2⟩
  wp wp_dot0 _ with u, hu
  wp wp_dot0 _ with v, hv
  wp wp_dot0 _ with w, hw
  refine (wp_prod _).mono fun y e => ?_
  have sl3 : x.f.sel.length = 3 := by simpa using congrArg List.length f.sel
  have lp : N.nb + 2 + N.nb + 8 ≤ r.length := by rw [lr, Nd.pt]; omega
  have k1 := blk0 (t := (pr N r).drop 8) (k := 6) (by simp; omega) (h64.trans (by rw [vsD, p1, vsT, vsD, List.drop_take, List.take_take, min_eq_left (by omega)]; rfl)) l1.le
  have k2 := blk0 (t := sl N r) (k := 5) (a := x.f.sel) (by omega) (h32.trans (by rw [vsT]; rfl)) (by omega)
  have k3 := blk0 (t := br N r) (k := 6) (by omega) (hb.trans (by rw [vsT]; rfl)) f.s.le
  rw [Fr.w1, t4_mle (by simpa) (fun y => trunc 64 ((S.fr mb).lag (ev ρ x.f.z)) (y / 2 ^ 8) * TowerProofs.eqT ((vs ρ x.f.xz).take 8) (y % 2 ^ 8)), ← p1, ← p2, ← p3, ← p4, ← f.sel, ← funext (fn_vs (ρ := ρ) x.f.sel), ← k2,
    ← fn_take, List.take_of_length_le f.s.le, ← k3, ← eqPad_prod (by rw [c, f.rl]), funext fun y => mul_comm (trunc 64 _ (y / 2 ^ 8)) _, mle_two _ (by simp; omega), ← vsD,
    show trunc 64 _ = fn ρ l from funext fun i => by unfold trunc; split; exacts [(l2 Z i ‹_›).symm, (fn_big (by omega)).symm], ← k1, p1, List.take_take, min_eq_left (by omega), ← vsT, ← vsT, ← eqPad_prod (by simp; omega), e, List.drop_drop]
  simp only [vs, List.map_append, List.map_cons, List.prod_append, List.prod_cons, hu, hv, hw]; ring
theorem wp_u2 {id} (li : x.ids.length = N.ib) (hi : ∀ y, TowerProofs.eqT (vs ρ x.ids) y = if y = id then 1 else 0) (lw : x.rw.length = S.nb + 8) : Wp ρ B (u2 N r e32 x) fun y =>
    ev ρ y = mle (vs ρ r) ((S.fr mb).w2 (N.nb + 2) N.nb id (ev ρ x.f.mu) (ev ρ x.f.al) (vs ρ x.f.xz) (vs ρ x.rw)) := by
  obtain ⟨p1, p2, p3, p4, a, b, c, d⟩ := parts (ρ := ρ) lr
  unfold u2
  wp wp_dot0 _ with v, hv
  refine (wp_prod _).mono fun y e => ?_
  have lp : N.nb + 2 + N.nb + 8 ≤ r.length := by rw [lr, Nd.pt]; omega
  have k2 := blk (t := sl N r) (ids := x.ids) (k := 5) (a := x.f.cf) (G := fun q => if q / 32 = id then (S.fr mb).cf (ev ρ x.f.mu) (ev ρ x.f.al) (vs ρ x.f.xz) (q % 32) else 0) (by omega) (h32.trans (by rw [vsT]; rfl)) f.cf.1.le (by omega) hi
    fun q => by rw [f.cf.2 _ (by omega)]; rfl
  rw [Fr.w2, t4_mle (by simpa), ← p1, ← p2, ← p3, ← p4, ← k2, ← vsD, ← vsD, ← vsT, ← eqPad_prod (by simp [f.xz]; omega), ← eqPad_prod (by simp; omega), ← eqPad_prod (by simp; omega), e]
  simp only [vs, List.map_append, List.map_cons, List.prod_append, List.prod_cons, hv]; ring
end RecursiveVerifier.NodeText
