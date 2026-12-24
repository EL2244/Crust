import GenericNodeText.NodeText
import RecursiveVerifier.TextArithmetic
import RecursiveVerifier.Fold
/-! The weight that a node's text gives a claim. -/
namespace GenericNodeText
open CompiledCircuits TowerField Finset RecursiveVerifier RecursiveVerifier.NodeText
open TowerProofs (mle trunc eqT)
open TowerProofs.HiddenFolds (ek ptE)
attribute [local irreducible] Wp
variable (ρ : Env)
noncomputable def lagW (z : FF) (i : ℕ) : FF := ∏ j ∈ (range 64).erase i, (z + ptE j) * (ptE j + ptE i)⁻¹
noncomputable def pw (t : Option (List E)) (p : List E) (n q : ℕ) : FF := t.elim (eqT (vs ρ p) q) fun t => fn ρ t (q % 2 ^ n) * eqT (vs ρ p) (q / 2 ^ n)
/-- the weight of a claim on the cube d -/
noncomputable def Cl.W (d : Dm) (x : Cl) : ℕ → FF := t4 d.g d.b fun i j z q => x.sk.elim (eqT (vs ρ x.row) i) (fun y => trunc 64 (lagW (ev ρ y.1)) (i / 2 ^ 8) * eqT (vs ρ x.row) (i % 2 ^ 8)) *
  (if x.bt then trunc 64 (fn ρ x.blk) j else eqT (vs ρ x.blk) j) * eqT (vs ρ x.wd) z * pw ρ x.tb x.sel 5 q
variable {ρ} {B : ℕ → Cu → Prop} {d : Dm} {x : Cl}
theorem two (t : List FF) {n} (h : n ≤ t.length) (A C : ℕ → FF) : mle t (fun i => A (i % 2 ^ n) * C (i / 2 ^ n)) = mle (t.take n) A * mle (t.drop n) C := by
  rw [mle2 t h fun x y => A x * C y, ← mle_m]; congr 1; funext y; rw [mul_comm, ← mle_m]; simp only [mul_comm]
theorem pw_nil (t n) : pw ρ (some t) [] n = trunc (2 ^ n) (fn ρ t) := funext fun q => by
  unfold trunc; split
  · simp [pw, eqT, Nat.mod_eq_of_lt, *]
  · simp [pw, eqT, *]
theorem wp_part {t e p r n} (h : t ≠ none → fn ρ e = trunc (2 ^ n) (eqT (vs ρ (r.take n)))) : Wp ρ B (part t e p r n) fun a => (vs ρ a).prod = mle (vs ρ r) (pw ρ t p n) := by
  cases t with
  | none => exact (wp_need _).bind fun _ l => .pure (eqPad_prod (of_decide_eq_true l))
  | some t =>
    refine (wp_need _).bind fun _ l => (wp_dot0 _).bind fun a u => .pure (.trans ?_ (two _ ?_ _ _).symm) <;> replace l := of_decide_eq_true l; swap; simp; omega
    rw [vs_cons, List.prod_cons, eqPad_prod (by simp; omega), u, dv_zip _ _ ((min_le_left ..).trans l.1), h nofun, vs_drop, vs_take, TowerProofs.mle_eq (List.take ..), TowerProofs.ip, show ((vs ρ r).take n).length = n by simp; omega]
    exact congrArg (· * _) (sum_congr rfl fun j m => by rw [trunc, if_pos (mem_range.1 m), mul_comm])
theorem wp_wt {r e64 e32 b64 : List E} (l : r.length = d.pt) (g8 : 8 ≤ d.g) (h64 : fn ρ e64 = trunc 64 (eqT (vs ρ (((r.take d.g).drop 8).take 6)))) (h32 : fn ρ e32 = trunc 32 (eqT (vs ρ ((r.drop (d.g + d.b + 8)).take 5))))
    (hb : fn ρ b64 = trunc 64 (eqT (vs ρ (((r.drop d.g).take d.b).take 6)))) (s : ∀ y ∈ x.sk, ev ρ y.2 = ∏ j ∈ range 64, (ev ρ y.1 + ptE j) ∧ ev ρ y.2 ≠ 0) : Wp ρ B (wt d r e64 e32 b64 x) fun u => ev ρ u = mle (vs ρ r) (x.W ρ d) := by
  unfold Dm.pt at l
  refine Wp.bind (Ψ := fun a => (vs ρ a).prod = mle ((vs ρ r).take d.g) fun i => x.sk.elim (eqT (vs ρ x.row) i) fun y => trunc 64 (lagW (ev ρ y.1)) (i / 2 ^ 8) * eqT (vs ρ x.row) (i % 2 ^ 8)) ?_ fun a ha => ?_
  · cases e : x.sk with
    | none => exact vs_take r _ ▸ wp_part (absurd rfl)
    | some y =>
      have s := s y e
      wp wp_mr (Q := fun i q => ev ρ q = lagW (ev ρ y.1) i) 64 (fun i m => (wp_div ..).mono fun q e => lag_eq m (s.1 ▸ s.2) (by rwa [NodeText.ev_add, ev_k, v_cs, om_eq (by omega), s.1] at e)) with u, ⟨-, hu⟩
      wp wp_part (absurd rfl) with a, ha; wp wp_part fun _ => h64 with b, hb
      refine .pure (.trans ?_ ((two _ (n := 8) (by simp; omega) (eqT (vs ρ x.row)) (trunc 64 (lagW (ev ρ y.1)))).symm.trans (congrArg _ (funext fun _ => mul_comm ..))))
      rw [vs_app, List.prod_append, ha, hb, pw_nil, List.take_take, min_eq_left g8, vs_drop, vs_take, vs_take]
      exact congrArg (_ * mle _ ·) (funext fun i => ite_congr rfl (hu Z i) fun _ => rfl)
  wp wp_part fun _ => h32 with b, e1; wp wp_part fun _ => hb with c, e2; wp wp_part (absurd rfl) with e, e3
  refine (wp_prod _).mono fun u v => v.trans (.trans ?_ (t4_mle (by simp; omega) _ (fun j => if x.bt then trunc 64 (fn ρ x.blk) j else eqT (vs ρ x.blk) j) _ _).symm)
  simp only [vs_app, List.prod_append, ha, e1, e2, e3, vs_drop, vs_take]; rw [mul_right_comm _ _ (mle _ (pw _ (ite ..) _ _)), mul_right_comm _ _ (mle _ (pw _ none _ _))]
  cases x.bt; rfl; simp only [if_true, pw_nil]; rfl
/-! the four kinds of claims -/
variable {p q r u : List E} {v : E}
theorem W_pt : Cl.W ρ d ⟨p, none, none, u, false, q, r, v⟩ = t4 d.g d.b fun i j z s => eqT (vs ρ p) i * eqT (vs ρ q) j * eqT (vs ρ r) z * eqT (vs ρ u) s := rfl
theorem sel_eq (l : u.length ≤ 32) : pw ρ (some u) [] 5 = ((vs ρ u).getD · 0) := by rw [pw_nil, ← fn_take, List.take_of_length_le (i := 2 ^ 5) l]; exact funext (fn_vs _)
theorem W_wide (l : u.length ≤ 32) : Cl.W ρ d ⟨p, none, some u, [], true, q, r, v⟩ = t4 d.g d.b fun i j z s => eqT (vs ρ p) i * trunc 64 (fn ρ q) j * eqT (vs ρ r) z * (vs ρ u).getD s 0 := by simp only [Cl.W, sel_eq l]; rfl
theorem W_skip (l : u.length ≤ 32) (y) : Cl.W ρ d ⟨p, some y, some u, [], true, q, r, v⟩ = t4 d.g d.b fun i j z s => trunc 64 (lagW (ev ρ y.1)) (i / 2 ^ 8) * eqT (vs ρ p) (i % 2 ^ 8) * trunc 64 (fn ρ q) j * eqT (vs ρ r) z * (vs ρ u).getD s 0 := by
  simp only [Cl.W, sel_eq l]; rfl
theorem W_glue {c id} {cf : ℕ → FF} (i : ∀ y, eqT (vs ρ u) y = if y = id then 1 else 0) (h : ∀ s < 32, fn ρ c s = cf s) :
    Cl.W ρ d ⟨p, none, some c, u, false, q, r, v⟩ = t4 d.g d.b fun i j z s => eqT (vs ρ p) i * eqT (vs ρ q) j * eqT (vs ρ r) z * if s / 32 = id then cf (s % 32) else 0 := by
  simp only [Cl.W, pw, Option.elim, i, ← h _ (Nat.mod_lt _ (by decide)), mul_ite, mul_one, mul_zero]; rfl
#print axioms wp_wt
end GenericNodeText
