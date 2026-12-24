import Model.QM.HideDef
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
variable {X Y Q A σ U α : Type} [DecidableEq X] {R : Reg X Y}

namespace Hd
def part (p : X → Bool) (v : R.V) : R.V := fun b => if p (R.pt b) then v b else 0
omit [DecidableEq X] in
theorem orc_off {t t' : X → Y} (p : X → Bool) (h : ∀ x, p x = false → t x = t' x) (v : R.V) :
    R.nrm (fun b => R.orc t v b - R.orc t' v b) ≤ 4 * R.nrm (part p v) := by
  have e : (fun b => R.orc t v b - R.orc t' v b) = fun b => R.orc t (part p v) b - R.orc t' (part p v) b := funext fun b => by
    simp only [Reg.orc, part, R.pt_act]
    cases c : p (R.pt b) with
    | true => simp only [if_true]
    | false => rw [h _ c]; simp only [Bool.false_eq_true, if_false]; grind
  have := Reg.nrm_sub_le (R.orc t (part p v)) (R.orc t' (part p v))
  rw [Reg.nrm_orc, Reg.nrm_orc] at this
  rw [e]; grind
omit [DecidableEq X] in
theorem mean_part (d : Dist U) (p : U → X → Bool) {ε : Rat} (h : ∀ x, d.Pr (fun u => p u x) ≤ ε) (v : R.V) :
    d.E (fun u => R.nrm (part (p u) v)) ≤ ε * R.nrm v := by
  unfold Reg.nrm
  rw [E_lsum, ← lsum_mul_left]
  refine lsum_le fun b _ => ?_
  have e : ∀ u, part (p u) v b * part (p u) v b = ind (p u (R.pt b)) * (v b * v b) := fun u => by
    unfold part ind; split <;> grind
  rw [E_congr d e, E_mul_right]
  exact Rat.mul_le_mul_of_nonneg_right (h _) (sq_nn _)
theorem pv_askH {γ : Type} (h : X → Y) (G : γ → Rat) (ov : Table X Y) (x : X) (k : Y → γ) :
    pv h G (Pubs.askH ov x fun y => .ret (k y)) = G (k (over ov h x)) := by
  unfold Pubs.askH over
  cases look ov x <;> rfl
theorem over_off (w o : Table X Y) (h : X → Y) {x : X} (c : (look w x).isSome = false) : over (w ++ o) h x = over o h x := by
  rw [over_append]
  unfold over
  cases e : look w x with
  | none => rfl
  | some y => rw [e] at c; cases c
theorem E_aff (d : Dist U) (f : U → Rat) {c t : Rat} (hc : 0 ≤ c) (ht : 0 ≤ t) : d.E (fun u => c * (f u + t)) ≤ c * (d.E f + t) := by
  rw [E_mul_left, E_add]
  have := E_le_const d (f := fun _ => t) ht (fun _ _ => Rat.le_refl)
  exact Rat.mul_le_mul_of_nonneg_left (by grind) hc
theorem add2 {a b c d : Rat} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d := by grind
theorem ar_up {x f y z w : Rat} (h : x ≤ f * (y + z) + w) (f1 : 1 ≤ f) (w0 : 0 ≤ w) : x ≤ f * (y + (z + w)) := by
  have := Rat.mul_le_mul_of_nonneg_right f1 w0
  grind
def err (ε ε' e : Rat) (q a t : Nat) : Rat := ((1 + e⁻¹) * (4 * q) + a) * ε + t * ε'
theorem err_nn {ε ε' e : Rat} (h0 : 0 ≤ ε) (h1 : 0 ≤ ε') (he : 0 < e) (q a t : Nat) : 0 ≤ err ε ε' e q a t :=
  Rat.add_nonneg (Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (inv_add_nn he) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))
    Rat.natCast_nonneg) h0) (Rat.mul_nonneg Rat.natCast_nonneg h1)
theorem err_a (ε ε' e n : Rat) (q a t : Nat) : err ε ε' e q a t * n + ε * n = err ε ε' e q (a + 1) t * n := by
  unfold err; rw [Rat.natCast_add]; have : ((1 : Nat) : Rat) = 1 := rfl
  rw [this]; grind
theorem err_t (ε ε' e n : Rat) (q a t c : Nat) : err ε ε' e q a t * n + c * ε' * n = err ε ε' e q a (t + c) * n := by
  unfold err; rw [Rat.natCast_add]; grind
theorem err_q (ε ε' e n : Rat) (q a t : Nat) :
    err ε ε' e q a t * n + (1 + e⁻¹) * (4 * (ε * n)) = err ε ε' e (q + 1) a t * n := by
  unfold err; rw [Rat.natCast_add]; have : ((1 : Nat) : Rat) = 1 := rfl
  rw [this]; generalize e⁻¹ = i; grind

variable (S : Hider X Y Q A σ U) (h : X → Y) (g : α → Rat)
def VR (u : U) (T : QP R (X ⊕ Q) (Y ⊕ A) α) (s : σ) (v : R.V) : Rat :=
  ev h (fun r => g r.1) (T.via (S.implR u) (fun s => S.W s u ++ S.ov s) s) v
def VI (T : QP R (X ⊕ Q) (Y ⊕ A) α) (s : σ) (v : R.V) : Rat := ev h (fun r => g r.1) (T.via S.implI S.ov s) v
theorem VR_h (u : U) (x : X) (k) (s : σ) (v : R.V) :
    VR S h g u (.ask (.inl x) k) s v = VR S h g u (k (.inl (over (S.W s u ++ S.ov s) h x))) s v := by
  unfold VR; rw [QP.via, ev_ofProg_bind]; exact pv_askH h _ _ x fun y => ((Sum.inl y : Y ⊕ A), s)
theorem VI_h (x : X) (k) (s : σ) (v : R.V) : VI S h g (.ask (.inl x) k) s v = VI S h g (k (.inl (over (S.ov s) h x))) s v := by
  unfold VI; rw [QP.via, ev_ofProg_bind]; exact pv_askH h _ _ x fun y => ((Sum.inl y : Y ⊕ A), s)
theorem VR_q (u : U) (q : Q) (k) (s : σ) (v : R.V) :
    VR S h g u (.ask (.inr q) k) s v = (S.sR s u q).E fun r => VR S h g u (k (.inr r.1)) r.2 v := by
  unfold VR; rw [QP.via, ev_ofProg_bind]; rfl
theorem VI_q (q : Q) (k) (s : σ) (v : R.V) : VI S h g (.ask (.inr q) k) s v = (S.sI s q).E fun r => VI S h g (k (.inr r.1)) r.2 v := by
  unfold VI; rw [QP.via, ev_ofProg_bind]; rfl

theorem run {ε ε' e : Rat} (H : S.Ok ε ε') (he : 0 < e) (hg : Test g) (T : QP R (X ⊕ Q) (Y ⊕ A) α) :
    ∀ (q a t : Nat) (s : σ) (v : R.V), S.I s → T.Budget (fun _ => 0) 1 q → T.Budget Hider.isH 0 a → T.Budget S.isC 0 t →
      (S.D s).E (fun u => VR S h g u T s v) ≤ (1 + e) ^ q * (VI S h g T s v + err ε ε' e q a t * R.nrm v) := by
  have hg' : Test fun r : α × σ => g r.1 := fun r => hg r.1
  have e1 : (1 : Rat) ≤ 1 + e := by grind
  have f1 : ∀ q, (1 : Rat) ≤ (1 + e) ^ q := one_le_pow e1
  have f0 : ∀ q, (0 : Rat) ≤ (1 + e) ^ q := fun q => Rat.le_trans zero_le_one' (f1 q)
  have z : ∀ q a t (v : R.V), 0 ≤ err ε ε' e q a t * R.nrm v := fun q a t v =>
    Rat.mul_nonneg (err_nn H.e0 H.e1 he ..) (R.nrm_nonneg v)
  have r0 : ∀ u T s (v : R.V), 0 ≤ VR S h g u T s v ∧ VR S h g u T s v ≤ R.nrm v := fun u T s v =>
    ⟨ev_nonneg h (fun r => (hg' r).1) _ v, ev_le h hg' _ v⟩
  induction T with
  | ret x =>
    intro q a t s v _ _ _ _
    have x0 : 0 ≤ R.nrm v * g x := Rat.mul_nonneg (R.nrm_nonneg v) (hg x).1
    have a1 : (S.D s).E (fun u => VR S h g u (.ret x) s v) ≤ R.nrm v * g x := E_le_const _ x0 fun _ _ => Rat.le_refl
    have a2 := Rat.mul_le_mul_of_nonneg_right (f1 q) (Rat.add_nonneg x0 (z q a t v))
    have a3 := z q a t v
    show _ ≤ _ * (R.nrm v * g x + _)
    grind
  | coin d k ih =>
    intro q a t s v hI b1 b2 b3
    show (S.D s).E (fun u => d.E fun b => VR S h g u (k b) s v) ≤ _ * (d.E (fun b => VI S h g (k b) s v) + _)
    rw [E_comm]
    exact Rat.le_trans (E_mono_supp fun b hb => ih b q a t s v hI (b1 b hb) (b2 b hb) (b3 b hb)) (E_aff d _ (f0 q) (z ..))
  | meas I k ih =>
    intro q a t s v hI b1 b2 b3
    show (S.D s).E (fun u => lsum I.l fun o => VR S h g u (k o) s (R.app (I.M o) v)) ≤
      _ * (lsum I.l (fun o => VI S h g (k o) s (R.app (I.M o) v)) + _)
    rw [E_lsum]
    refine Rat.le_trans (lsum_le fun o _ => ih o q a t s _ hI (b1 o) (b2 o) (b3 o)) ?_
    rw [lsum_mul_left, lsum_add, lsum_mul_left]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_left.2
      (Rat.mul_le_mul_of_nonneg_left (I.le v) (err_nn H.e0 H.e1 he ..))) (f0 q)
  | qry w k ih =>
    intro q a t s v hI b1 b2 b3
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := b1.1; omega⟩
    have i := ih q a t s (R.orc (over (w ++ S.ov s) h) v) hI b1.2 b2.2 b3.2
    rw [Reg.nrm_orc] at i
    have one : ∀ u, VR S h g u (.qry w k) s v ≤ (1 + e) * VR S h g u k s (R.orc (over (w ++ S.ov s) h) v) +
        (1 + e⁻¹) * (4 * R.nrm (part (fun x => (look (S.W s u) x).isSome) v)) := fun u => by
      refine Rat.le_trans (ev_near h he hg' _ (R.orc (over (w ++ (S.W s u ++ S.ov s)) h) v) (R.orc (over (w ++ S.ov s) h) v))
        (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (orc_off _ (fun x c => ?_) v) (inv_add_nn he)))
      rw [over_append w, over_append w]
      show (look w x).getD _ = (look w x).getD _
      rw [over_off _ _ h c]
    have m := mean_part (S.D s) (fun u x => (look (S.W s u) x).isSome) (fun x => H.hit s x hI) v
    refine Rat.le_trans (E_mono _ one) ?_
    rw [E_add, E_mul_left, E_mul_left, E_mul_left, ← err_q, Rat.pow_succ, Rat.mul_comm _ (1 + e)]
    have m' := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left m (show (0 : Rat) ≤ 4 by decide)) (inv_add_nn he)
    have i' := Rat.mul_le_mul_of_nonneg_left i (Rat.le_trans zero_le_one' e1)
    rw [← Rat.mul_assoc] at i'
    refine ar_up (y := VI S h g k s (R.orc (over (w ++ S.ov s) h) v)) (add2 i' m') ?_ ?_
    · rw [Rat.mul_comm, ← Rat.pow_succ]; exact f1 _
    · exact Rat.mul_nonneg (inv_add_nn he) (Rat.mul_nonneg (by decide) (Rat.mul_nonneg H.e0 (R.nrm_nonneg v)))
  | ask c k ih =>
    intro q a t s v hI b1 b2 b3
    cases c with
    | inl x =>
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by have : 1 ≤ a := b2.1; omega⟩
      have i := ih (.inl (over (S.ov s) h x)) q a t s v hI (b1.2 _) (b2.2 _) (b3.2 _)
      have one : ∀ u, VR S h g u (.ask (.inl x) k) s v ≤
          VR S h g u (k (.inl (over (S.ov s) h x))) s v + ind (look (S.W s u) x).isSome * R.nrm v := fun u => by
        rw [VR_h]
        cases c : (look (S.W s u) x).isSome with
        | false => rw [over_off _ _ h c, ind_false, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
        | true =>
          have p1 := (r0 u (k (.inl (over (S.W s u ++ S.ov s) h x))) s v).2
          have p2 := (r0 u (k (.inl (over (S.ov s) h x))) s v).1
          rw [ind_true]; grind
      refine Rat.le_trans (E_mono _ one) ?_
      rw [E_add, E_mul_right, VI_h, ← err_a]
      exact ar_up (add2 i (Rat.mul_le_mul_of_nonneg_right (H.hit s x hI) (R.nrm_nonneg v))) (f1 q)
        (Rat.mul_nonneg H.e0 (R.nrm_nonneg v))
    | inr c =>
      obtain ⟨t, rfl⟩ : ∃ t', t = t' + S.cost c := ⟨t - S.cost c, by have : S.cost c ≤ t := b3.1; omega⟩
      have st := H.step s c (fun r s' u => VR S h g u (k (.inr r)) s' v) (R.nrm v) hI fun r s' u => r0 u _ s' v
      have i := Rat.le_trans (E_mono_supp (d := S.sI s c) fun r hr => ih (.inr r.1) q a t r.2 v (H.keep s c r hI hr) (b1.2 _) (b2.2 _)
        (by have := b3.2 (.inr r.1); rwa [show t + S.cost c - S.isC (.inr c) = t from Nat.add_sub_cancel ..] at this))
        (E_aff _ _ (f0 q) (z q a t v))
      simp only [VR_q]
      rw [VI_q, ← err_t]
      exact ar_up (Rat.le_trans st (Rat.add_le_add_right.2 i)) (f1 q)
        (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg H.e1) (R.nrm_nonneg v))
end Hd

theorem hide : StmtHide := fun _ _ _ _ _ _ _ _ _ S _ _ _ H he h g hg T q a t s v hI b1 b2 b3 =>
  Hd.run S h g H he hg T q a t s v hI b1 b2 b3

end Skel.Q
