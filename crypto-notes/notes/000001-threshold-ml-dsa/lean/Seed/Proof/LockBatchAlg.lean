import Seed.Proof.LockBatchForms
import Seed.Proof.BatchTop
/-! What a bump, a cleaning and the stand-in for the tail do to the points, the squares and the shown polynomials. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Bt
open Classical Finset Polynomial Seed.Keys Seed.Batch
variable {S U V P C R : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) {L : p.Layout R} {s : S}
  [Fintype R] {D : Finset (p.Party s)} (E E' : Shifts L s) (d : Place (L.plan s) → Zp[X]) (e : Fin 8224 → Zp)
  (w : BWorld p R s)

/-- The points at x of the changes d. -/
def ptsOf (d : Place (L.plan s) → Zp[X]) (x : Zp) : Vals :=
  (fun u => (d (L.place s (.inl u))).eval x, fun u => (d (L.place s (.inr u))).eval x)
/-- All masks have constant 0. -/
def Valid (w : BWorld p R s) : Prop := ∀ j r, (w.1 j r).2.eval 0 = 0

theorem alpha_bump' (t : Place (L.plan s)) : alpha E' (bump D E d e w) (.inl t) =
    alpha E' w (.inl t) + ∑ j, Polynomial.C ((L.plan s).x j ^ t.2.val) * spread D d j t.1 := by
  simp only [alpha, bump, mul_add, Finset.sum_add_distrib]; ring
theorem alpha_bump (hD : #D ≤ p.f s) (t : Place (L.plan s)) :
    alpha E' (bump D E d e w) (.inl t) = alpha E' w (.inl t) + d t := by
  rw [alpha_bump', sum_spread (p := L.plan s) hD]
theorem points_bump (hD : #D ≤ p.f s) (x : Zp) : points E' (bump D E d e w) x = points E' w x + ptsOf d x := by
  simp only [points, alpha_bump E E' d e w hD, eval_add]; rfl
theorem points_bump_zero (hd : ∀ t, (d t).eval 0 = 0) : points E' (bump D E d e w) 0 = points E' w 0 := by
  have : ∀ t, (alpha E' (bump D E d e w) (.inl t)).eval 0 = (alpha E' w (.inl t)).eval 0 := fun t => by
    rw [alpha_bump', eval_add, eval_finsetSum, Finset.sum_eq_zero fun j _ => by
      rw [eval_mul, spread_eval (p := L.plan s) _ (fun i => hd _), mul_zero], add_zero]
  simp only [points, this]
theorem squared_bump (hD : #D ≤ p.f s) (u : Fin 8224) :
    squared E (bump D E d e w) u = squared E w u + Polynomial.C (e u) * vanish (L.plan s) D := by
  have hz : zeta E (bump D E d e w) (L.mask s u) = zeta E w (L.mask s u) + (alpha E w (.inl (L.place s (.inl u))) ^ 2 -
      (alpha E w (.inl (L.place s (.inl u))) + d (L.place s (.inl u))) ^ 2 + Polynomial.C (e u) * vanish (L.plan s) D) := by
    simp only [zeta, bump, mul_add, Finset.sum_add_distrib]
    rw [sum_spread (p := L.plan s) hD, (L.mask s).injective.extend_apply]
    ring
  rw [squared, alpha_bump E E d e w hD, hz, squared]
  ring
theorem agree_bump (hd : ∀ t, ∀ h ∈ D, (d t).eval h.1 = 0) : Agree (L.plan s) D w (bump D E d e w) := by
  intro h hh
  have hv : (vanish (L.plan s) D).eval h.1 = 0 := vanish_mem (p := L.plan s) hh
  refine ⟨?_, fun j r => ⟨?_, ?_⟩, fun _ => rfl⟩
  · funext r; simp [bump, spread_mem (p := L.plan s) hh]
  · simp only [bump, eval_add]
    rw [spread_eval (p := L.plan s) r fun i => hd _ h hh, add_zero]
  · simp only [bump, eval_add]
    rw [spread_eval (p := L.plan s) r fun i => extend_ind (L.mask s) _ (fun q : Zp[X] => q.eval h.1 = 0) (by simp)
      (fun u => by simp [hd _ h hh, hv]) _, add_zero]
theorem valid_bump (hw : Valid w) (hd : ∀ t, (d t).eval 0 = 0) : Valid (bump D E d 0 w) := fun j r => by
  simp only [bump, eval_add]
  rw [spread_eval (p := L.plan s) r fun i => extend_ind (L.mask s) _ (fun q : Zp[X] => q.eval 0 = 0) (by simp)
    (fun u => by simp [hd]) _, add_zero]
  exact hw j r
theorem deg_bump (hD : #D ≤ p.f s) (hw : Deg (L.plan s) w) (hd : ∀ t, (d t).natDegree ≤ p.f s) :
    Deg (L.plan s) (bump D E d e w) := by
  have hsq : ∀ q : Zp[X], q.natDegree ≤ p.f s → (q ^ 2).natDegree ≤ 2 * p.f s := fun q hq =>
    natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hq)
  refine ⟨fun j r => ⟨?_, ?_⟩, hw.2⟩
  · exact (natDegree_add_le _ _).trans (max_le (hw.1 j r).1 (spread_deg (p := L.plan s) hd j r))
  · refine (natDegree_add_le _ _).trans (max_le (hw.1 j r).2 (spread_deg (p := L.plan s)
      (extend_ind (L.mask s) _ (fun q : Zp[X] => q.natDegree ≤ 2 * p.f s) (by simp) fun u => ?_) j r))
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact hsq _ (alpha_deg hw E _)
    · exact hsq _ ((natDegree_add_le _ _).trans (max_le (alpha_deg hw E _) (hd _)))
    · exact (natDegree_C_mul_le _ _).trans ((vanish_deg D).trans (hD.trans (by omega)))
theorem spread_zero (j : p.Party s) (r : R) : spread (p := L.plan s) D 0 j r = 0 := by simp [spread]
theorem bump_zero : bump D E 0 0 w = w := by
  refine Prod.ext (funext fun j => funext fun r => Prod.ext ?_ ?_) rfl
  · simp [bump, spread_zero]
  · have : (Function.extend (L.mask s) (fun _ => (0 : Zp[X])) 0 : Place (L.plan s) → Zp[X]) = 0 :=
      funext fun t => extend_ind (L.mask s) _ (fun q : Zp[X] => q = 0) rfl (fun _ => rfl) t
    simp [bump, this, spread_zero]

theorem clean_valid (hw : Valid w) (h : p.Party s) : clean (L.plan s) D h w = w := by
  refine Prod.ext (funext fun j => funext fun r => Prod.ext rfl ?_) rfl
  have : (fun t : Place (L.plan s) => Polynomial.C ((L.plan s).x h ^ t.2.val * (w.1 h t.1).2.eval 0) *
      vanish (L.plan s) D) = 0 := funext fun t => by simp [hw h]
  simp only [clean]
  rw [this, spread_zero]
  simp [hw h]
theorem strike_valid (hw : Valid w) : strike (L.plan s) D w = w :=
  Prod.ext (funext fun j => funext fun r => Prod.ext rfl (by simp [strike, hw j r])) rfl
theorem squared_clean {h : p.Party s} (hD : #(insert h D) ≤ p.f s) (u : Fin 8224) :
    squared E (clean (L.plan s) D h w) u = squared E w u := by
  rw [squared, squared, alpha_clean, zeta_clean (p := L.plan s) h E w hD]
theorem squared_valid (hw : Valid w) (u : Fin 8224) :
    (squared E w u).eval 0 = ((points E w 0).1 * (points E w 0).1) u := by
  simp [squared, zeta, eval_finsetSum, hw _, pair, poly_zero, points, sq]
theorem points_shift {w w' : BWorld p R s} (h : points E w 0 = points E w' 0) : points E' w 0 = points E' w' 0 := by
  have key : ∀ t, (alpha E w (.inl t)).eval 0 = (alpha E w' (.inl t)).eval 0 →
      (alpha E' w (.inl t)).eval 0 = (alpha E' w' (.inl t)).eval 0 := fun t ht => by
    simp only [alpha, eval_add] at ht ⊢
    rw [add_right_cancel ht]
  exact Prod.ext (funext fun u => key _ (congrFun (congrArg Prod.fst h) u))
    (funext fun u => key _ (congrFun (congrArg Prod.snd h) u))

variable (y : Fin 8224 → Zp) (r : Rho)
theorem shown_eq {w w' : BWorld p R s} {r r' : Rho} {τ τ' : Zp → Fin 205 → Zp} (h1 : ∀ u, squared E w u = squared E w' u)
    (h2 : HasKey y → ∀ x, forms k y r (points E w x) - (0, 0, τ x) = forms k y r' (points E w' x) - (0, 0, τ' x)) :
    shown k E w y r τ = shown k E w' y r' τ' := by
  funext x
  simp only [shown, h1]
  split_ifs with h
  · rw [h2 h x]
  · rfl

theorem ptsOf_placed (a : Vals) (m : Zp[X]) (x : Zp) :
    ptsOf (fun t => Polynomial.C (placed L s a t) * m) x = m.eval x • a := by
  refine Prod.ext (funext fun u => ?_) (funext fun u => ?_) <;>
    simp [ptsOf, placed, (L.place s).injective.extend_apply, mul_comm]
theorem ptsOf_add (d d' : Place (L.plan s) → Zp[X]) (x : Zp) : ptsOf (d + d') x = ptsOf d x + ptsOf d' x := by
  simp only [ptsOf, Pi.add_apply, eval_add]; rfl
theorem ptsOf_carry (m : Fin 205 → Zp[X]) (x : Zp) :
    ptsOf (carry k L s y r m) x = ∑ g, (m g).eval x • back k y r (0, 0, Pi.single g 1) := by
  refine Prod.ext (funext fun u => ?_) (funext fun u => ?_) <;>
    simp [ptsOf, carry, placed, (L.place s).injective.extend_apply, mul_comm, eval_finsetSum, Prod.fst_sum, Prod.snd_sum]
theorem lin_carry {a : Fin 8224 → Zp} (h : HasKey (a * a)) (m : Fin 205 → Zp[X]) (x : Zp) :
    lin k (a * a) r (ptsOf (carry k L s (a * a) r m) x) = (0, 0, fun g => (m g).eval x) := by
  rw [ptsOf_carry, map_sum]
  simp only [map_smul, lin_back k r h]
  refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum]) (funext fun g => ?_))
  simp [Prod.snd_sum, Pi.single_apply]
theorem carry_eval {m : Fin 205 → Zp[X]} {x : Zp} (h : ∀ g, (m g).eval x = 0) (t : Place (L.plan s)) :
    (carry k L s y r m t).eval x = 0 := by simp [carry, eval_finsetSum, h]
theorem carry_deg {m : Fin 205 → Zp[X]} {n : ℕ} (h : ∀ g, (m g).natDegree ≤ n) (t : Place (L.plan s)) :
    (carry k L s y r m t).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun g _ => (natDegree_C_mul_le _ _).trans (h g)
theorem carry_zero : carry k L s y r 0 = 0 := funext fun t => by simp [carry]

section StandIn
variable (L) (pt : p.Party s → Fin 205 → Zp) (z : Fin 205 → Zp) (g : Fin 205)
include L
theorem node_inj : Function.Injective fun o : Option (p.Party s) => o.elim (0 : Zp) Subtype.val := by
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd ((show b.1 = 0 from h.symm) ▸ b.2) (L.ne_zero s)
  · exact absurd ((show a.1 = 0 from h) ▸ a.2) (L.ne_zero s)
  · exact congrArg some (Subtype.ext h)
theorem standIn_zero : (standIn D pt z g).eval 0 = z g :=
  Lagrange.eval_interpolate_at_node (i := none) _ (node_inj L).injOn (by simp)
theorem standIn_mem {h : p.Party s} (hh : h ∈ D) : (standIn D pt z g).eval h.1 = pt h g :=
  Lagrange.eval_interpolate_at_node (i := some h) _ (node_inj L).injOn (by simpa using hh)
theorem standIn_deg : (standIn D pt z g).natDegree ≤ #D := by
  have := Lagrange.degree_interpolate_le (s := insertNone D) (fun o => o.elim (z g) fun h => pt h g) (node_inj L).injOn
  rw [Finset.card_insertNone, Nat.add_sub_cancel] at this
  exact natDegree_le_iff_degree_le.mpr this
theorem standIn_true {τ : Zp[X]} (hτ : τ.natDegree ≤ #D) (h0 : z g = τ.eval 0) (h : ∀ j ∈ D, pt j g = τ.eval j.1) :
    standIn D pt z g = τ := by
  refine (Lagrange.eq_interpolate_of_eval_eq _ (node_inj L).injOn ?_ ?_).symm
  · rw [Finset.card_insertNone]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hτ)
  · rintro (_ | j) hj
    · exact h0.symm
    · exact (h j (by simpa using hj)).symm
omit L in
theorem standIn_congr {pt pt' : p.Party s → Fin 205 → Zp} (h : ∀ j ∈ D, pt j = pt' j) : standIn D pt z = standIn D pt' z := by
  funext g
  refine Lagrange.interpolate_eq_of_values_eq_on _ _ ?_
  rintro (_ | j) hj
  · rfl
  · exact congrFun (h j (by simpa using hj)) g
end StandIn
end Seed.Setup.Bt
