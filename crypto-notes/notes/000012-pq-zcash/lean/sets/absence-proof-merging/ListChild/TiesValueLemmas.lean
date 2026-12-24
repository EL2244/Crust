import ListChild.ChildProofAssembly
/-! Lemmas for the values of tiesT. -/
set_option linter.unusedSimpArgs false
namespace CompiledCircuits.HiddenChildVerifier
open TowerField SignatureRow SignatureCalls TowerProofs Finset OracleLayers Lay IndexMaps LedgerRules.ChainCircuits.ChildRowRelation
open TowerProofs.AgreeCount (ek ek_xor ek_mul ek_0 ek_1)
open CompiledCircuits.IndexedVerifierText (Rv dE tiS erV)
/-- both sides are the same term for the kernel -/
elab "krfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← Lean.instantiateMVars (← g.getType)).eq? | failure
  g.assign (← Lean.Meta.mkEqRefl a)
variable {ρ : Env}
theorem io_ek (y : UInt64) : LedgerRules.ChainCircuits.ChildRowRelation.io (ek 2) y = ek y.toBitVec := by
  have : iK 2 = AdjoinRoot.root fK := by simp [iK, TowerField.io, sum_range_succ]
  rw [ek, ek, this, iK, TowerField.io, map_sum]
  exact sum_congr rfl fun z _ => by rw [show tb y z = y.toBitVec.getLsbD z from rfl]; cases y.toBitVec.getLsbD z <;> simp [KeccakLincheck.bK]
theorem ek_p2 : ∀ n < 64, ek (p2 n) = ek 2 ^ n
  | 0, _ => ek_1.trans (pow_zero _).symm
  | n + 1, h => by rw [pow_succ, ← ek_p2 n (by omega), ← ek_mul, (by decide +kernel : ∀ n < 63, kmul (p2 n) 2 = p2 (n + 1)) n (by omega)]
theorem sqs_kr (n) (a : F) : (sqs (n + 1) a).map (ev ρ) = kr (ev ρ a) (n + 1) := by
  have : ∀ (l : List ℕ) (a : F), (l.scanl (fun a _ => a * a) a).map (ev ρ) = kr (ev ρ a) (l.length + 1) := fun l => by
    induction l with | nil => exact fun _ => rfl | cons _ _ ih => intro a; rw [List.scanl_cons, List.map_cons, ih, ev_mul, ← _root_.sq]; rfl
  simpa [sqs, it] using this (List.range n) a
theorem two_of {r : Rn} {v} (h : RV ρ 2 r v) : ∃ a b, r.1 = [a, b] ∧ ev ρ a = dE v.1 0 ∧ ev ρ b = dE v.1 1 := by
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 ((List.length_map _).symm.trans (congrArg List.length h.1)); have := h.1; rw [e] at this
  exact ⟨a, b, e, List.head_eq_of_cons_eq this, List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq this)⟩
theorem rnds_er {l u} (h : List.Forall₂ (RV ρ 2) l u) : ∀ r v, ev ρ (rndsT r l v) = erV dE (r.map (ev ρ)) u (ev ρ v) := by
  induction h with
  | nil => intro r v; simp [rndsT, erV]
  | @cons a b _ _ k _ ih =>
    rintro (_ | ⟨r, s⟩) v; rfl
    obtain ⟨m, x⟩ := a; obtain ⟨c, d, rfl, e, f⟩ := two_of k
    have := ih s (dt [x + r, x * x + r] [c, d] v)
    rw [show ev ρ (dt _ _ v) = ev ρ v + (b.2 + ev ρ r) * dE b.1 0 + (b.2 * b.2 + ev ρ r) * dE b.1 1 by simp [ev_dt, e, f, show ev ρ x = b.2 from k.2, add_assoc]] at this
    rw [rndsT, List.zip_cons_cons, List.foldl_cons, erV, List.map_cons, List.zip_cons_cons, List.foldl_cons]; exact this
theorem rz_ok : (R 6 fun b => let x := p2 (2 ^ b); kF (cs (kmul x (inv (x ^^^ 1))))).map (ev ρ) = rzl (ek 2) 6 := by
  have k : ∀ b < 6, ev ρ (kF (cs (kmul (p2 (2 ^ b)) (inv (p2 (2 ^ b) ^^^ 1))))) = ek 2 ^ 2 ^ b / (1 + ek 2 ^ 2 ^ b) := fun b l => by
    have := congrArg ek ((by decide +kernel : ∀ b < 6, kmul (inv (p2 (2 ^ b) ^^^ 1)) (1#64 ^^^ p2 (2 ^ b)) = 1#64) b l)
    rw [ek_mul, ek_xor, ek_1, ek_p2 _ (Nat.pow_lt_pow_right one_lt_two l)] at this
    rw [ev_kF, v_cs, ek_mul, ek_p2 _ (Nat.pow_lt_pow_right one_lt_two l), eq_inv_of_mul_eq_one_left this, div_eq_mul_inv]
  rw [map_R, R, List.map_congr_left fun b m => k b (List.mem_range.1 m)]; simp only [rzl, ← pow_mul]; simp [List.range_succ]
theorem shift : ∀ (n) (x I Q : List F) (P : F) (p : FF), p ≠ 0 → p ≠ 1 → I.map (ev ρ) = kr p⁻¹ n → Q.map (ev ρ) = kr (p + 1)⁻¹ n → n ≤ x.length →
    let u := x.zipWith (· * ·) I; let w := x.zipWith (fun (x q : F) => (x + 1) * q) Q
    ((((w.zip x).scanl (fun (P : F) (w, x) => P * (w + x + 1)) P).zip (u.zipWith (· + ·) x)).map fun y => ev ρ y.1 * ev ρ y.2).sum = ev ρ P * mle ((x.map (ev ρ)).take n) (OracleLayers.rf n p 1) ∧
      ev ρ (prod P u w) = ev ρ P * mle ((x.map (ev ρ)).take n) (OracleLayers.rf n p 2)
  | 0, x, I, Q, P, p, _, _, a, b, _ => by obtain rfl := List.map_eq_nil_iff.1 a; simp [prod, mle, folds, OracleLayers.rf, kr, eqT]
  | n + 1, x :: l, i :: I, q :: Q, P, p, a, b, c, d, e => by
    have f : p + 1 ≠ 0 := fun h => b (by rwa [← CharTwo.sub_eq_add, sub_eq_zero] at h)
    have b2 : p ^ 2 ≠ 1 := fun h => pow_ne_zero 2 f (by rw [CharTwo.add_sq, h, one_pow, CharTwo.add_self_eq_zero])
    obtain ⟨c1, c2⟩ := List.cons.inj c; obtain ⟨d1, d2⟩ := List.cons.inj d
    have ih := fun P => shift n l I Q P (p ^ 2) (pow_ne_zero _ a) b2 (by rw [c2, inv_pow]) (by rw [d2, inv_pow, CharTwo.add_sq, one_pow]) (Nat.le_of_succ_le_succ e)
    have ln : ((l.map (ev ρ)).take n).length = n := by simp; exact Nat.le_of_succ_le_succ e
    have s : ∀ k, mle (((x :: l).map (ev ρ)).take (n + 1)) (OracleLayers.rf (n + 1) p k) = mle ((l.map (ev ρ)).take n) (TowerProofs.fold (ev ρ x) (OracleLayers.rf (n + 1) p k)) := fun _ => rfl
    have t : ∀ j, eqT (kr p (n + 1)) (2 * j) = (p + 1) * eqT (kr (p ^ 2) n) j ∧ eqT (kr p (n + 1)) (2 * j + 1) = p * eqT (kr (p ^ 2) n) j := fun j => by
      simp [kr, eqT, CharTwo.sub_eq_add, add_comm p, Nat.add_mod, show (2 * j + 1) / 2 = j by omega]
    refine ⟨?_, (ih _).2.trans ?_⟩
    · simp only [List.zipWith_cons_cons, List.zip_cons_cons, List.scanl_cons, List.map_cons, List.sum_cons] at s ⊢
      rw [(ih _).1, s, mle_congr (f := TowerProofs.fold _ _) (g := fun j => (ev ρ x * p⁻¹ + ev ρ x) * 1 + ((ev ρ x + 1) * (p + 1)⁻¹ + ev ρ x + 1) * OracleLayers.rf n (p ^ 2) 1 j) fun j u => ?_, mle_lin, mle_one]
      · simp only [ev_add, ev_mul, ev_1, c1, d1]; ring
      have z := eq_ne n _ (pow_ne_zero 2 a) b2 j (ln ▸ u)
      obtain _ | j := j
      · simp only [TowerProofs.fold, OracleLayers.rf, (t 0).2, show 2 * 0 + 1 - 1 = 2 * 0 from rfl, (t 0).1]; simp; field_simp; ring
      · simp only [TowerProofs.fold, OracleLayers.rf, (t _).2, show 2 * (j + 1) + 1 - 1 = 2 * (j + 1) from rfl, show 2 * (j + 1) - 1 = 2 * j + 1 from rfl, (t _).1, CharTwo.sub_eq_add]; simp; field_simp
        first | grind | (ring_nf; simp [CharTwo.two_eq_zero])
    · rw [s, mle_congr (f := TowerProofs.fold _ _) (g := fun j => (ev ρ x * p⁻¹ + (ev ρ x + 1) * (p + 1)⁻¹) * OracleLayers.rf n (p ^ 2) 2 j) fun j u => ?_, mle_cmul]
      · simp only [ev_add, ev_mul, ev_1, c1, d1]; ring
      simp only [TowerProofs.fold, OracleLayers.rf, (t _).1, (t _).2, if_true, CharTwo.sub_eq_add, one_div, mul_inv]; ring
def bak (l : List ℕ) (e : ℕ × Pd) : Te := ⟨1, e.1 / 64 % 16, e.1 / 8 % 8, e.1 % 8, if e.2.src = 3 then -2 - e.2.w else -1, 0, 255, 0, if e.2.src = 5 then l.getD e.2.w 0 else e.2.co⟩
theorem neg_eq (a b c d) : (fams (pinned [a, b, c, d])).flatten.filter (·.w < 0) = (terms.filter (3 ≤ ·.2.src)).map (bak [a, b, c, d]) := by krfl
theorem neg_ok : ∀ e ∈ terms, 3 ≤ e.2.src → e.1 / 1024 = 1 ∧ e.2.vw = 0 ∧ e.2.j = 255 ∧ e.2.w < 54 ∧ e.2.src ≤ 5 ∧ (e.2.src = 5 → e.2.co = 1 ∧ e.2.w < 4) := by decide +kernel
end CompiledCircuits.HiddenChildVerifier
