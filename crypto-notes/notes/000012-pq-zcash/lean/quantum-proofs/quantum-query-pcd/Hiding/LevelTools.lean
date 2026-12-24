import Hiding.Hybrids
/-! Tools for steps (1) and (2). -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
namespace Lv
variable {M : Type} [Fintype M]
abbrev Sp (Cu Y : Type) := Zk.Sp Cu Y
lemma tab_upd (z : Sp Cu Y) {p p' : Cu} (n : p' ≠ p) (o) : tab (Function.update z (some p) o) p' = tab z p' := by
  simp [tab, Function.update_of_ne (show some p' ≠ some p by simpa using n)]
/-- V is uniform in the spare register of p -/
def Flat {I : Type} (p : Cu) (V : I → Sp Cu Y → ℂ) : Prop :=
  ∀ x z, V x (Function.update z (some p) none) = 0 ∧ ∀ o o', V x (Function.update z (some p) (some o)) = V x (Function.update z (some p) (some o'))
lemma flat_cut {I : Type} [Fintype I] {p : Cu} {V : I → Sp Cu Y → ℂ} (h : Flat p V) (y : Y) :
    ∑ x, nn (cut (fun z => tab z p = y) (V x)) = (Fintype.card Y : ℝ)⁻¹ * ∑ x, nn (V x) := by
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [nn, cut]
  rw [sum_fibre (some p), sum_fibre (some p) fun z => ‖V x z‖ ^ 2, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have u : Unique {q // (some q : Option Cu) = some p} := ⟨⟨⟨p, rfl⟩⟩, fun q => Subtype.ext (Option.some.inj q.2)⟩
  have c : Fintype.card (Val (some : Cu → Option Cu) Y (some p)) = Fintype.card Y := by simp
  have n : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.sum_option, (h x z).1, ite_self, norm_zero, (h x z).2 _ (fun _ => y), sum_const, card_univ, c]
  rw [sum_eq_single (fun _ => y) (fun o _ e => by
    rw [if_neg fun k => e (funext fun q => by rw [Subsingleton.elim q ⟨p, rfl⟩]; simpa [tab] using k)]; simp) (by simp)]
  simp [tab, n]
lemma flat_cuts {I : Type} [Fintype I] (pt : Fin m → Cu) (inj : Function.Injective pt) (y : Fin m → Y) (s : Finset (Fin m))
    {V : I → Sp Cu Y → ℂ} (h : ∀ k ∈ s, Flat (pt k) V) :
    ∑ x, nn (cut (fun z => ∀ k ∈ s, tab z (pt k) = y k) (V x)) = (Fintype.card Y : ℝ)⁻¹ ^ #s * ∑ x, nn (V x) := by
  induction s using Finset.induction_on with
  | empty => simp [cut_true]
  | insert k s n ih =>
    rw [card_insert_of_notMem n, pow_succ', mul_assoc, ← ih fun j hj => h j (mem_insert_of_mem hj),
      ← flat_cut (p := pt k) (V := fun x => cut (fun z => ∀ k ∈ s, tab z (pt k) = y k) (V x)) (fun x z => ?_) (y k)]
    · simp only [cut_cut, forall_mem_insert]
    · have e : ∀ o, (∀ j ∈ s, tab (Function.update z (some (pt k)) o) (pt j) = y j) ↔ ∀ j ∈ s, tab z (pt j) = y j := fun o =>
        forall₂_congr fun j hj => by rw [tab_upd z fun e => n (by rwa [← inj e])]
      simp only [cut, e, (h k (mem_insert_self _ _) x z).1, ite_self, true_and]
      exact fun o o' => by rw [(h k (mem_insert_self _ _) x z).2 o o']
lemma flat_unif (p : Cu) : Flat p fun (_ : Unit) (z : Sp Cu Y) => unif z := fun _ z => by simp [unif_update]
lemma nn_unif : nn (unif : Sp Cu Y → ℂ) = 1 := by
  simp only [nn, unif, norm_prod, ← prod_pow]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i (o : Option (Val (some : Cu → Option Cu) Y i)) =>
    ‖o.elim 0 fun _ => (((√(Fintype.card (Val (some : Cu → Option Cu) Y i)))⁻¹ : ℝ) : ℂ)‖ ^ 2]
  refine prod_eq_one fun i _ => ?_
  have : (Fintype.card (Val (some : Cu → Option Cu) Y i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.sum_option, Option.elim, norm_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) _), sum_const, card_univ, nsmul_eq_mul]
  simp [this]
lemma nn_sl (V : Zk.St C Cu Y (M × Sp Cu Y)) : nn V = ∑ x : Ix C (some : Cu → Option Cu) Y M, nn fun z => V (x.1, x.2.1, x.2.2, z) := by
  simp only [nn, Fintype.sum_prod_type]
lemma sum_slice (V : Zk.St C Cu Y (M × Sp Cu Y)) : ∑ z, nn (slice z V) = nn V := by
  rw [nn_sl]; simp only [nn, slice]; exact sum_comm
/-- the number of draws, weighted -/
lemma count (A : Fin m → Prop) (P : (Fin m → Y) → Fin m → Prop) (sub : ∀ v k, A k → P v k) (loc : ∀ v v', (∀ k, A k → v k = v' k) → P v = P v') :
    ∑ v : Fin m → Y, (if ∀ k, ¬ P v k → v k = 0 then (Fintype.card Y : ℝ)⁻¹ ^ #(univ.filter (P v)) else 0) = 1 := by
  have n : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← sum_fiberwise_of_maps_to (t := Fintype.piFinset fun k => if A k then univ else {0}) (g := fun v k => if A k then v k else 0)
    (fun v _ => Fintype.mem_piFinset.2 fun k => by split_ifs <;> simp)]
  have : ∀ v0 ∈ Fintype.piFinset fun k => if A k then (univ : Finset Y) else {0},
      ∑ v ∈ univ.filter fun v : Fin m → Y => (fun k => if A k then v k else 0) = v0,
        (if ∀ k, ¬ P v k → v k = 0 then (Fintype.card Y : ℝ)⁻¹ ^ #(univ.filter (P v)) else 0) =
      ∏ k, if A k then (Fintype.card Y : ℝ)⁻¹ else 1 := fun v0 h0 => by
    have h0 := Fintype.mem_piFinset.1 h0
    rw [← sum_filter, filter_filter, sum_congr (s₂ := Fintype.piFinset fun k => if A k then {v0 k} else if P v0 k then univ else {0})
      (g := fun _ => ∏ k, if P v0 k then (Fintype.card Y : ℝ)⁻¹ else 1) ?_ fun v hv => ?_]
    · rw [sum_const, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun k _ => ?_
      by_cases a : A k
      · simp [a, sub v0 k a]
      · by_cases b : P v0 k <;> simp [a, b, n]
    · ext v
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨rfl, z⟩ k
        rw [loc v (fun k => if A k then v k else 0) fun k a => by simp [a]] at z
        by_cases a : A k
        · simp [a]
        · by_cases b : P (fun k => if A k then v k else 0) k <;> simp [a, b, z k]
      · intro h
        have e : ∀ k, A k → v k = v0 k := fun k a => by simpa [a] using h k
        refine ⟨funext fun k => ?_, fun k b => ?_⟩
        · by_cases a : A k
          · simp [a, e k a]
          · simpa [a, eq_comm] using h0 k
        · rw [loc v v0 e] at b
          simpa [b, show ¬ A k from fun a => b (sub _ _ a)] using h k
    · rw [loc v v0 fun k a => by simpa [a] using Fintype.mem_piFinset.1 hv k, prod_ite, prod_const, prod_const_one, mul_one]
  rw [sum_congr rfl this, sum_const, Fintype.card_piFinset, nsmul_eq_mul, Nat.cast_prod, ← prod_mul_distrib]
  exact prod_eq_one fun k _ => by by_cases a : A k <;> simp [a, n]
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η)
lemma pt_inj (w v n) : Function.Injective (S.pt w v n) := fun k k' e => by
  have := congrArg S.L.pos (S.bits.injective e)
  rwa [S.L.pos_pnt, S.L.pos_pnt, S.types, S.types] at this
lemma cc (Q Q' : (Φ →ₗ[K] Y) → Prop) (u : Zk.St C Cu Y M) : S.calls Q (S.calls Q' u) = S.calls (fun f => Q f ∧ Q' f) u := by
  rw [Zk.calls, Zk.calls, mulVec_mulVec, S.π.hat_mul]
  unfold Zk.calls; congr 2; funext f
  simp only [Pic.dg, diagonal_mul_diagonal]; congr 1; funext _; by_cases Q f <;> by_cases Q' f <;> simp [*]
lemma ccongr {Q Q' : (Φ →ₗ[K] Y) → Prop} (h : ∀ f, Q f ↔ Q' f) (u : Zk.St C Cu Y M) : S.calls Q u = S.calls Q' u := by
  rw [show Q = Q' from funext fun f => propext (h f)]
lemma ccube (E : (Cu → Y) → Prop) (u : Zk.St C Cu Y M) : S.calls (fun f => E (S.π.r f)) u = cut (fun x => E (tab x.2.1)) u := by
  funext ⟨c, D, m0⟩
  rw [Zk.calls, hat_row, sum_eq_single c (fun c' _ n => sum_eq_zero fun m' _ => ?_) (by simp), sum_eq_single m0 (fun m' _ n => ?_) (by simp)]
  · simp only [Pic.hat, Pic.dg, diagonal_apply_eq, if_true, cut]
    rw [sum_congr rfl (g := fun f => star (S.π.ch c f) * S.π.ch c f * if E (tab D) then 1 else 0) fun f hf => by simp only [(mem_filter.1 hf).2],
      ← sum_mul, S.π.orth']
    split_ifs <;> simp_all [S.π.cardC]
  · simp [Pic.hat, Pic.dg, n.symm]
  · simp only [Pic.hat, Pic.dg, diagonal_apply, if_true]
    rw [sum_congr rfl (g := fun f => star (S.π.ch c f) * S.π.ch c' f * if m0 = m' then if E (tab D) then 1 else 0 else 0) fun f hf => by
      simp only [(mem_filter.1 hf).2], ← sum_mul, S.π.orth', if_neg n.symm]; simp
lemma chas (w v n P) (u : Zk.St C Cu Y M) :
    S.calls (S.has w v n P) u = cut (fun x => ∀ k, P k → tab x.2.1 (S.pt w v n k) = S.raw w v n k) u :=
  ccube S (fun H => ∀ k, P k → H (S.pt w v n k) = S.raw w v n k) u
lemma cten {Z : Type} [Fintype Z] (Q) (u : Zk.St C Cu Y M) (s : Z → ℂ) : S.calls Q (ten u fun _ => s) = ten (S.calls Q u) fun _ => s := by
  funext ⟨c, D, m0, z⟩
  rw [Zk.calls, ← dg_aside (Z := Z) fun (_ : M) => Q, hat_aside]
  simp only [ten, Zk.calls, hat_row, sum_mul, mul_assoc]
lemma csub (Q) (u v : Zk.St C Cu Y M) : S.calls Q (u - v) = S.calls Q u - S.calls Q v := mulVec_sub ..
lemma mem_cells {w v n P k} : some (S.pt w v n k) ∈ S.cells w v n P ↔ P k := by
  simp [Zk.cells, (pt_inj S w v n).eq_iff]
lemma none_cells {w v n P} : none ∉ S.cells w v n P := by simp [Zk.cells]
lemma tab_exch (X : Finset (Option Cu)) (D z : Sp Cu Y) (p : Cu) :
    tab (exch X (D, z)).1 p = (if some p ∈ X then tab z p else tab D p) ∧ tab (exch X (D, z)).2 p = if some p ∈ X then tab D p else tab z p := by
  constructor <;> simp only [tab, exch, Function.Involutive.toPerm, Equiv.coe_fn_mk] <;> split_ifs <;> rfl
lemma has_act (w v n) {P Q : Fin m → Prop} (d : ∀ k, Q k → ¬ P k) (V : Zk.St C Cu Y (M × Sp Cu Y)) :
    S.calls (S.has w v n Q) (act (fun _ _ => exch (S.cells w v n P)) V) = act (fun _ _ => exch (S.cells w v n P)) (S.calls (S.has w v n Q) V) := by
  rw [chas, chas]; funext x
  simp only [cut, act, (tab_exch _ _ _ _).1, mem_cells]
  congr 1
  exact propext (forall₂_congr fun k q => by rw [if_neg (d k q)])
lemma has_prog (w v n) {P Q : Fin m → Prop} (d : ∀ k, Q k → ¬ P k) (u : Zk.St C Cu Y M) :
    S.calls (S.has w v n Q) (S.prog w v n P u) = S.prog w v n P (S.calls (S.has w v n Q) u) := by
  rw [Zk.prog, has_act S w v n d, cten, Zk.prog]
lemma prog_more (w v n) {P P' : Fin m → Prop} (sub : ∀ k, P k → P' k) (u : Zk.St C Cu Y M) :
    S.prog w v n P' u = S.calls (S.has w v n fun k => P' k ∧ ¬ P k) (act (fun _ _ => exch (S.cells w v n P))
      (act (fun _ _ => exch (S.cells w v n fun k => P' k ∧ ¬ P k)) (ten u fun _ => S.spare w v n P))) := by
  rw [chas]; funext ⟨c, D, m0, z⟩
  have e : exch (S.cells w v n fun k => P' k ∧ ¬ P k) (exch (S.cells w v n P) (D, z)) = exch (S.cells w v n P') (D, z) := by
    have k : ∀ i, (i ∈ S.cells w v n P' ↔ i ∈ S.cells w v n P ∨ i ∈ S.cells w v n fun k => P' k ∧ ¬ P k) ∧
        ¬ (i ∈ S.cells w v n P ∧ i ∈ S.cells w v n fun k => P' k ∧ ¬ P k) := fun i => by
      by_cases h : ∃ k, some (S.pt w v n k) = i
      · obtain ⟨k, rfl⟩ := h
        simp only [mem_cells]; have := sub k; tauto
      · have : ∀ P, i ∉ S.cells w v n P := fun P hi => h (by obtain ⟨k, -, e⟩ := mem_image.1 hi; exact ⟨k, e⟩)
        simp [this]
    ext i <;> simp only [exch, Function.Involutive.toPerm, Equiv.coe_fn_mk, (k i).1] <;> have := (k i).2 <;> split_ifs <;> first | rfl | tauto
  simp only [Zk.prog, cut, act, ten, Prod.mk.eta, e, Zk.spare, (tab_exch _ _ _ _).2, mem_cells]
  by_cases a : ∀ k, P' k → tab D (S.pt w v n k) = S.raw w v n k
  · rw [if_pos fun k h => by rw [if_pos h, a k h], if_pos fun k h => a k h.1, if_pos fun k h => by rw [if_pos (sub k h), a k (sub k h)]]
  · rw [if_neg fun h => a fun k q => by simpa [q] using h k q]
    split_ifs with b c
    · exact absurd (fun k q => by by_cases p : P k; exacts [by simpa [q] using c k p, b k ⟨q, p⟩]) a
    all_goals simp
lemma nn_spare (w v n P) : nn (S.spare w v n P) = (Fintype.card Y : ℝ)⁻¹ ^ #(univ.filter P) := by
  have := flat_cuts (S.pt w v n) (pt_inj S w v n) (S.raw w v n) (univ.filter P) fun k _ => flat_unif (Y := Y) (S.pt w v n k)
  simpa [nn_unif, Zk.spare] using this
end Lv
end QueryPcd
