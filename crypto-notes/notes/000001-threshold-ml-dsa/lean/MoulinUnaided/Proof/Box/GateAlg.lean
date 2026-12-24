import MoulinUnaided.Proof.Box.AlgSpec
import MoulinUnaided.Proof.Box.GateMean
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
variable {G : Setup}

theorem div_pair {m n : ℕ} (i : Fin m) (a : Fin n) : Fin.divNat (finProdFinEquiv (i, a)) = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, a))
theorem mod_pair {m n : ℕ} (i : Fin m) (a : Fin n) : Fin.modNat (finProdFinEquiv (i, a)) = a :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, a))
theorem pair_div {m n : ℕ} (l : Fin (m * n)) : finProdFinEquiv (Fin.divNat l, Fin.modNat l) = l :=
  finProdFinEquiv.apply_symm_apply l
def rowed (m n : ℕ) (α : Type) : (Fin (m * n) → α) ≃ (Fin m → Fin n → α) where
  toFun x i a := x (finProdFinEquiv (i, a))
  invFun x l := x l.divNat l.modNat
  left_inv x := funext fun l => congrArg x (pair_div l)
  right_inv x := funext₂ fun i a => by simp only [div_pair, mod_pair]
theorem row_ext {ι : Type} {x y : Row ι Fp} (h1 : x.tie = y.tie) (h2 : x.mask = y.mask) (h3 : x.key = y.key)
    (h4 : x.prod = y.prod) : x = y := by
  cases x; cases y; cases h1; cases h2; cases h3; cases h4; rfl

def maskB (z : Conversion Fp) (wb : Fin 21 → ℤ) : (Fin 21 → Fp) ≃ (Fin 7 → Fin 3 → Fp) := (rowed 7 3 Fp).trans
  (Equiv.addRight fun i a => (wb (third i a) : Fp) - (z.tie i).mask (.inr a) + (z.tie i).tie (.inr a))
theorem maskB_apply (z : Conversion Fp) (wb : Fin 21 → ℤ) (u : Fin 21 → Fp) (i : Fin 7) (a : Fin 3) : maskB z wb u i a =
    u (third i a) + ((wb (third i a) : Fp) - (z.tie i).mask (.inr a) + (z.tie i).tie (.inr a)) := rfl
theorem told_third (z : Conversion Fp) (v : Moved) (u : Fin 21 → Fp) (i : Fin 7) (a : Fin 3) : z.told v u (third i a) =
    v.Xi (third i a) + u (third i a) - (z.tie i).mask (.inr a) + (z.tie i).tie (.inr a) := by
  have h1 : Fin.divNat (m := 7) (n := 3) (third i a) = i := div_pair i a
  have h2 : Fin.modNat (m := 7) (n := 3) (third i a) = a := mod_pair i a
  simp only [Conversion.told, h1, h2]
theorem weighed_split (g : Weights) (s d t : Vec 5 Fp) (l : Fin 21) :
    weighed g (d + t) l + weighed g (s - d - t) l = weighed g s l := by
  simp only [weighed, ← sum_add_distrib, Pi.add_apply, Pi.sub_apply]
  exact sum_congr rfl fun i _ => by ring
variable (K : Known) (n : Noise)
theorem move_aim (z : Conversion Fp) {v : Moved} (u : Fin 21 → Fp) {wb : Fin 21 → ℤ} (hg : K.g = v.g) (hω : K.t.ω = v.ω)
    (hy : K.t.yq = z.told v u) (hX : v.Xi = weigh v.g K.s.1 + wb) :
    K.move n (z.aim v K.t.d.v.s.1 u) = z.plus K.base (maskB z wb u) (rowed 4 3 Fp v.ω) (fun i => n.α (.inr (.inl i)))
      fun i => n.α (.inl i) := by
  have hw (l) : weighed v.g (modP K.s).1 l = (weigh v.g K.s.1 l : Fp) := weighed_cast Fp _ _ l
  refine congrArg₂ Conversion.mk (funext fun i => row_ext rfl (funext fun k => ?_) rfl (funext₂ fun l k => ?_))
    (funext fun i => row_ext rfl ?_ rfl ?_)
  · cases k with
    | inl k => rfl
    | inr a =>
      have := weighed_split v.g (modP K.s).1 K.t.d.v.s.1 (fun k => (z.tie i).tie (.inl k)) (third i a)
      simp only [Known.ties, Conversion.aim, Row.put, Row.plus, Known.base, Pi.add_apply, Pi.sub_apply, Sum.elim_inr, maskB_apply,
        hg, hX, Int.cast_add, ← hw]
      linear_combination -this
  · cases k with
    | inl k => rfl
    | inr a =>
      simp only [Known.ties, Conversion.aim, Row.put, Row.plus, Pi.add_apply, Pi.sub_apply, Sum.elim_inr, maskB_apply, hg, hy,
        told_third, hX, Int.cast_add, ← hw]
      ring
  · exact add_zero _
  · rw [hω]; rfl
theorem sent_plus (z : Conversion Fp) (least : Prop) {v : Moved} {s : Pair} (d1 : Vec 5 Fp) (u : Fin 21 → Fp) {wm : Vec 5 ℤ}
    (wb : Fin 21 → ℤ) (ω α α') (hD : v.D = s.1 - wm) :
    (z.plus ((modP s).1 - d1) (maskB z wb u) ω α α').sent least (wm, wb) = z.first least v d1 u := by
  refine Prod.ext (funext fun k => ?_) (funext fun l => ?_)
  · simp only [Conversion.sent, Conversion.first, Conversion.plus, Row.plus, Row.put, Pi.add_apply, Pi.sub_apply, Sum.elim_inl, hD, modP,
      Int.cast_sub, Prod.fst_zero, Pi.zero_apply, Int.cast_zero]
    ring
  · have e : third (Fin.divNat (m := 7) (n := 3) l) (Fin.modNat (m := 7) l) = l := pair_div (m := 7) (n := 3) l
    simp only [Conversion.sent, Conversion.first, Conversion.plus, Row.plus, Row.put, Pi.add_apply, Pi.sub_apply, Sum.elim_inr, maskB_apply, e]
    ring

theorem vals_thirds (a b : Fin 3) : coords (thirds a) b = if a = b then 1 else 0 := by
  have : thirds a = elem (Pi.single a 1) := by
    rw [elem_eq, sum_eq_single a (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_smul]) (by simp), Pi.single_eq_same,
      one_smul, thirds]
  rw [this, LinearEquiv.apply_symm_apply, Pi.single_apply]
  exact if_congr eq_comm rfl rfl
theorem tz_put (x : Row (Fin 5 ⊕ Fin 3) Fp) (v : Fin 5 ⊕ Fin 3 → Fp) (T c : Fin 3 → Fp) (α : F)
    (h : ∀ a, T a + c a = v (.inr a)) :
    (x.add (Sum.elim 0 T)).put (Sum.elim (fun e => v (.inl e)) c) v α = x.put v v α := by
  refine row_ext rfl ((add_assoc _ _ _).trans (congrArg (x.mask + ·) (funext fun k => ?_))) rfl rfl
  cases k with
  | inl e => exact zero_add _
  | inr a => exact h a
theorem tz_base (x : Row (Fin 5 ⊕ Fin 3) Fp) (A : Mat) (y : Fin 256 × Fin 2) (a : Fin 3) :
    coords (x.line (teeCo A y) 0).base a = ∑ e, coords (teeCo A y (.inl e)) a * x.tie (.inl e) + x.tie (.inr a) := by
  simp only [Row.line, zero_add, Fintype.sum_sum_type, map_add, map_sum, map_smul, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm (x.tie (.inl _))]
  simp only [teeCo, Sum.elim_inr, vals_thirds, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
theorem meet_inl (s : Vec 5 Fp) (t : Vec 6 Fp) (y : Fin 256 × Fin 2) (e : Fin 5) :
    meet s t y (.inl e) = ntt (poly s e) y.1 := Sum.elim_inl _ _ e
theorem meet_inr (s : Vec 5 Fp) (t : Vec 6 Fp) (y : Fin 256 × Fin 2) (a : Fin 3) :
    meet s t y (.inr a) = ntt (poly t (finProdFinEquiv (y.2, a))) y.1 := Sum.elim_inr _ _ a
theorem tz_sum (N s t : Fin 5 → Fp) (R t' : Fp) :
    ∑ e, N e * s e + R - (∑ e, N e * t e + t') + -∑ e, N e * (s e - t e) = R - t' := by
  simp only [mul_sub, sum_sub_distrib]; ring
theorem tee_aim (hM : Meets) (z : Image Fp) : K.tee n (z.aim K.A (Proof.bits K.row K.s) (opened K.A K.s K.qm)) =
    z.plus K.row K.s K.qm (n.α (.inr (.inr (.inl ())))) fun y => n.α (.inr (.inr (.inr y))) := by
  refine congrArg₂ Image.mk (row_ext rfl (add_zero _) rfl rfl) (funext fun y => tz_put (z.tz y) _ _ _ _ fun a => ?_)
  have e (e : Fin 5) : coords (teeCo K.A y (.inl e)) a = ntt (entryP K.A (finProdFinEquiv (y.2, a)) e) y.1 :=
    congrFun (coords.apply_symm_apply _) a
  rw [hM K.A K.s K.qm (finProdFinEquiv (y.2, a)) y.1, tz_base]
  simp only [e, Pi.sub_apply, meet_inl, meet_inr]
  exact tz_sum _ _ _ _ _

def freeQ (g : Weights) : (Fin 127 → Vec 5 Fq) × (Fin 127 → Fin 21 → Fq) ≃ (Fin 127 → Mv Fq) where
  toFun x e := (x.1 e, x.2 e - weighed g (x.1 e))
  invFun y := (fun e => (y e).1, fun e => (y e).2 + weighed g (y e).1)
  left_inv _ := Prod.ext rfl (funext fun _ => sub_add_cancel _ _)
  right_inv _ := funext fun _ => Prod.ext rfl (add_sub_cancel_right _ _)
theorem held_loose (N : Named G) {P : Finset (Party G)} {h : Party G} (hP : h ∈ P) {v : Moved} {s : Pair} {wm : Vec 5 ℤ}
    {wb : Fin 21 → ℤ} (hD : v.D = s.1 - wm) (hX : v.Xi = weigh v.g s.1 + wb) (ψq : Fin 127 → Vec 5 Fq)
    (ψ : Fin 127 → Fin 21 → Fq) (j : Party G) :
    ∑ i ∈ P, (N.loose.at (G.t N.ρ) i (some j) +
      if i = h then curve Fq N.ρ (Mv.modq (wm, wb) - (N.loose.wide h).modq) (freeQ v.g (ψq, ψ)) j else 0) + N.offq j =
    N.simQ P h v ψ j + (curve Fq N.ρ (modq s.1) ψq j, -weighed v.g (curve Fq N.ρ (modq s.1) ψq j)) := by
  have e := map_curve (LinearMap.prod LinearMap.id (-weighing Fq v.g)) N.ρ (modq s.1) ψq j
  rw [sum_add_distrib, sum_ite_eq' P h, if_pos hP, Named.simQ, Named.heldQ, add_right_comm, add_assoc (_ + N.offq j)]
  refine congrArg _ (Eq.trans ?_ (congrArg _ e.symm))
  rw [curve_plus]
  refine congrArg₂ (curve Fq N.ρ · · j) (Prod.ext (funext fun k => ?_) (funext fun l => ?_)) (funext fun e => ?_)
  · show (wm k : Fq) - _ = ((-v.D) k : ℤ) - _ + (s.1 k : Fq)
    rw [hD]; simp only [Pi.neg_apply, Pi.sub_apply, Int.cast_neg, Int.cast_sub]; ring
  · show (wb l : Fq) - _ = (v.Xi l : Fq) - _ + -weighed v.g (fun i => (s.1 i : Fq)) l
    rw [hX, weighed_cast]; simp only [Pi.add_apply, Int.cast_add]; ring
  · exact Prod.ext (zero_add _).symm (sub_eq_add_neg _ _)
theorem held_key (ρ : ℕ) (w a k : Auth Fp) (ψ : Fin 127 → Auth Fp) (j : Party G) :
    w + curve Fp ρ (k + a) ψ j = w + curve Fp ρ a 0 j + curve Fp ρ k ψ j := by
  rw [add_assoc, curve_plus, zero_add, add_comm a]
theorem first_sub (x y : Auth Fp) : (x - y).v.s.1 = x.v.s.1 - y.v.s.1 := by
  funext i
  simp only [KeyVec.s, KeyVec.«at», nth, Pi.sub_apply]
  split_ifs
  · rfl
  · exact (sub_zero _).symm
theorem first_zero : (0 : Auth Fp).v.s.1 = 0 := by
  have := first_sub 0 0
  rwa [sub_self, sub_self] at this
end MoulinUnaided.Box.Gate
