import Sylvanite.Proof.Impl.NizkClientDefs
import Sylvanite.Proof.Impl.NizkList
import Sylvanite.Proof.Impl.NizkFlat
import Sylvanite.Proof.Math.Nizk.Client
/-! The client's statement as a flat matrix. -/
open Aeneas Aeneas.Std sylvanite_core Finset Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Client

/-- The flat matrix of the client's statement. -/
noncomputable def clM {P : Params} (p : nizk_a.ParamsA) (K : P.FullKey) (x : P.Rq) : ℕ → ℕ → ZMod P.q :=
  flatM (ringM p.shape (keyM K) (x * P.tinv) (-P.tinv))

/-- The ring elements `r | β` in order. -/
noncomputable def witRing {P : Params} (w : P.ClWit) : ℕ → P.Rq := ext0 fun u => ofWit w ((ixW P).symm u)

section
variable {P : Params} {p : nizk_a.ParamsA}

theorem ixW_r (g : Fin P.G) (j : Fin P.n) : (ixW P (.inl (g, j)) : ℕ) = g * P.n + j := by
  simp [ixW, cat, byCt, finProdFinEquiv]; ring

theorem ixW_β (g : Fin P.G) (c : P.Col) :
    (ixW P (.inr (g, c)) : ℕ) = P.G * P.n + g * ((P.e + 1) * P.m) + (c.1 * P.m + c.2) := by
  simp [ixW, cat, byCt, colIx, finProdFinEquiv]; ring

theorem ixW_β' (g : Fin P.G) (j : Fin ((P.e + 1) * P.m)) :
    (ixW P (.inr (g, finProdFinEquiv.symm j)) : ℕ) = P.G * P.n + g * ((P.e + 1) * P.m) + j := by
  rw [ixW_β]; simp [Nat.div_add_mod']

/-- The witness whose elements are `a 0, a 1, …`. -/
abbrev witOf (a : ℕ → P.Rq) : IW P → P.Rq := fun u => a (ixW P u)

/-- `M a` on ring elements. -/
noncomputable def mulR (p : nizk_a.ParamsA) (K : P.FullKey) (x : P.Rq) (a : ℕ → P.Rq) (E : ℕ) : P.Rq :=
  ∑ W ∈ range (nW P), ringM p.shape (keyM K) (x * P.tinv) (-P.tinv) E W * a W

theorem PaShape.nW_eq (hp : PaShape p P) : nW P = p.shape.copies.val * (p.shape.n.val + p.shape.nb.val) := by
  rw [hp.copies, hp.n, hp.nb, mul_add]

theorem clM_mul (hp : PaShape p P) (K : P.FullKey) (x : P.Rq) (f : ℕ → ZMod P.q) (a : ℕ) :
    ∑ i ∈ range p.nw.val, clM p K x a i * f i = coefF (mulR p K x (ringF P.N f)) a := by
  rw [hp.nw, clM, flatM_mul]; rfl

theorem mulR_row (hp : PaShape p P) (K : P.FullKey) (x : P.Rq) (a : ℕ → P.Rq) (g : Fin P.G) {i : ℕ}
    (hi : i < P.n + P.m + P.e * P.m) :
    mulR p K x a (Shape.epos p.shape g i) =
      ∑ j : Fin P.n, Shape.full p.shape (keyM K) (x * P.tinv) (-P.tinv) i j * (toWit (witOf a)).r g j +
      ∑ j : Fin ((P.e + 1) * P.m), Shape.full p.shape (keyM K) (x * P.tinv) (-P.tinv) i (P.n + j) *
        (toWit (witOf a)).β g (finProdFinEquiv.symm j) := by
  rw [mulR, hp.nW_eq, ringM_row (by rw [hp.copies]; exact g.2) (by rw [hp.n, hp.m, hp.nx]; exact hi), hp.n, hp.nb,
    sum_range_add, sum_range, sum_range]
  congr 1 <;> refine sum_congr rfl fun j _ => ?_
  · simp only [toWit, witOf, ixW_r, Shape.wpos, hp.n, j.2, if_true]
  · simp only [toWit, witOf, ixW_β', Shape.wpos, hp.n, hp.nb, hp.copies, Nat.add_sub_cancel_left,
      (Nat.le_add_right _ _).not_gt, if_false]

theorem mulR_e (hp : PaShape p P) (K : P.FullKey) (x : P.Rq) (a : ℕ → P.Rq) (g : Fin P.G) (i : Fin P.n) :
    mulR p K x a (g * P.n + i) = (K.Aᵀ *ᵥ (toWit (witOf a)).r g + K.U *ᵥ (toWit (witOf a)).β g) i := by
  have := i.2
  have e : Shape.epos p.shape g i = g * P.n + i := by simp [Shape.epos, hp.n]
  have l : (i : ℕ) < p.shape.n.val + p.shape.m.val := by rw [hp.n]; omega
  rw [← e, mulR_row hp K x a g (by omega), Pi.add_apply, mulVec, mulVec, dotProduct, dotProduct,
    ← finProdFinEquiv.symm.sum_comp]
  simp [Shape.full, l, keyM, ext0_coe, colAt]

theorem mulR_w (hp : PaShape p P) (K : P.FullKey) (x : P.Rq) (a : ℕ → P.Rq) (g : Fin P.G) (i : Fin P.m) :
    mulR p K x a (P.G * P.n + (g * P.m + i)) =
      P.tq * (K.Bᵀ *ᵥ (toWit (witOf a)).r g + K.V *ᵥ (toWit (witOf a)).β g) i := by
  have := i.2
  have e : Shape.epos p.shape g (P.n + i) = P.G * P.n + (g * P.m + i) := by
    simp [Shape.epos, hp.n, hp.m, hp.copies, add_assoc]
  have l : P.n + i < p.shape.n.val + p.shape.m.val := by rw [hp.n, hp.m]; omega
  rw [← e, mulR_row hp K x a g (by omega), Pi.add_apply, mulVec, mulVec, dotProduct, dotProduct,
    ← finProdFinEquiv.symm.sum_comp, mul_add, mul_sum, mul_sum]
  simp [Shape.full, l, keyM, ext0_coe, colAt, mul_assoc]

theorem mulR_x (hp : PaShape p P) (K : P.FullKey) {h : Fin P.e → P.F} {x : P.Rq}
    (hx : ∀ b, x = P.red (P.incl (P.short (h b)))) (a : ℕ → P.Rq) (g : Fin P.G) (b : Fin P.e) (i : Fin P.m) :
    mulR p K x a (P.G * P.n + P.G * P.m + (g * (P.e * P.m) + (b * P.m + i))) =
      -(toWit (witOf a)).e' h g (b, i) := by
  have hi := i.2
  have hb := b.2
  have he := hp.e_le
  have b0 : (b : ℕ) = 0 := by omega
  have e1 : P.e = 1 := by omega
  have em : P.e * P.m = P.m := by rw [e1, one_mul]
  have em' : (P.e + 1) * P.m = 2 * P.m := by rw [e1]
  have e : Shape.epos p.shape g (P.n + P.m + i) = P.G * P.n + P.G * P.m + (g * (P.e * P.m) + (b * P.m + i)) := by
    unfold Shape.epos; rw [hp.n, hp.m, hp.nx, hp.copies, if_neg (by omega), if_neg (by omega), b0]; omega
  have f : ∀ j, Shape.full p.shape (keyM K) (x * P.tinv) (-P.tinv) (P.n + P.m + i) j =
      (if j = P.n + i then x * P.tinv else 0) + if j = P.n + P.m + i then -P.tinv else 0 := by
    intro j; unfold Shape.full; rw [hp.n, hp.m, if_neg (by omega)]
    split_ifs <;> first | omega | simp
  rw [← e, mulR_row hp K x a g (by omega), sum_eq_zero fun j _ => by
    have := j.2; rw [f, if_neg (by omega), if_neg (by omega)]; simp, zero_add, ← finProdFinEquiv.sum_comp]
  simp only [f, add_mul, sum_add_distrib, Equiv.symm_apply_apply]
  rw [sum_eq_single (0, i), sum_eq_single (b.succ, i)]
  · simp [finProdFinEquiv, b0, Params.ClWit.e', ← hx, add_comm, add_left_comm]; ring
  · rintro ⟨c, j⟩ _ ne
    rw [if_neg, zero_mul]
    intro h; apply ne
    have := j.2; have := c.2
    simp only [finProdFinEquiv, Equiv.coe_fn_mk] at h
    have c1 : (c : ℕ) = 1 := by
      by_contra hc; have : (c : ℕ) = 0 := by omega
      rw [this] at h; omega
    rw [c1] at h
    exact Prod.ext (Fin.ext (by simp [c1, b0])) (Fin.ext (by simp; omega))
  · simp
  · rintro ⟨c, j⟩ _ ne
    rw [if_neg, zero_mul]
    intro h; apply ne
    have := j.2; have := c.2
    simp only [finProdFinEquiv, Equiv.coe_fn_mk] at h
    have c1 : (c : ℕ) = 0 := by
      by_contra hc; have : (c : ℕ) = 1 := by omega
      rw [this] at h; omega
    rw [c1] at h
    exact Prod.ext (Fin.ext (by simp [c1])) (Fin.ext (by simp; omega))
  · simp

/-- `gatherF` on offsets, lengths and weights. -/
def gatherL {q : ℕ} : List (ℕ × ℕ × ℕ) → (ℕ → ZMod q) → ℕ → ZMod q
  | [], _, _ => 0
  | g :: gs, s, j => if j < g.2.1 then (g.2.2 : ZMod q) * s (g.1 + j) else gatherL gs s (j - g.2.1)

theorem gatherF_eq {q : ℕ} (l : List nizk_proj.Seg) (s : ℕ → ZMod q) (j : ℕ) :
    gatherF l s j = gatherL (l.map fun g => (g.off.val, g.len.val, g.weight.val)) s j := by
  induction l generalizing j with
  | nil => rfl
  | cons g gs ih => simp only [gatherF, gatherL, List.map_cons, ih]

theorem gatherL_hit {q N : ℕ} (o n w : ℕ) (gs) (s : ℕ → ZMod q) {u : ℕ} (hu : u < n) (v : Fin N) :
    gatherL ((o, n * N, w) :: gs) s (u * N + v) = w * s (o + (u * N + v)) := if_pos (blk_lt hu v.2)

theorem gatherL_skip {q N : ℕ} (o n w : ℕ) (gs) (s : ℕ → ZMod q) (u v : ℕ) :
    gatherL ((o, n * N, w) :: gs) s ((n + u) * N + v) = gatherL gs s (u * N + v) := by
  rw [add_mul, add_assoc, gatherL, if_neg (by simp), Nat.add_sub_cancel_left]

theorem glue_lo {F : Type} {n N u : ℕ} (f g : ℕ → F) (hu : u < n) (v : Fin N) :
    glue (n * N) f g (u * N + v) = f (u * N + v) := if_pos (blk_lt hu v.2)

theorem glue_hi {F : Type} (n : ℕ) (f g : ℕ → F) (u : ℕ) : glue n f g (n + u) = g u := by
  simp [glue]

/-- The elements of the first projected vector, from committed elements `a` and derived elements `b`. -/
noncomputable def sel₀ (a b : ℕ → P.Rq) : I₀ P → P.Rq
  | .inl x => a (ixW P (.inl x))
  | .inr (.inl x) => b (x.1 * P.n + x.2)
  | .inr (.inr (.inl x)) => a (ixW P (.inr x))
  | .inr (.inr (.inr (.inl x))) => (P.L : P.Rq) * a (ixW P (.inr x))
  | .inr (.inr (.inr (.inr x))) => b (P.G * P.n + P.G * P.m + (x.1 * (P.e * P.m) + (x.2.1 * P.m + x.2.2)))

def sel₁ (b : ℕ → P.Rq) (x : I₁ P) : P.Rq := b (P.G * P.n + (x.1 * P.m + x.2))

theorem flat_ind {ι : Type} {n N : ℕ} (ix : ι ≃ Fin n) (j : Fin (n * N)) :
    ∃ u v, j = finProdFinEquiv (ix u, v) ∧ (j : ℕ) = ix u * N + v := by
  obtain ⟨⟨i, v⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨u, rfl⟩ := ix.surjective i
  exact ⟨u, v, rfl, by simp [finProdFinEquiv]; ring⟩

theorem gather₁ (hp : PaShape p P) (f : ℕ → ZMod P.q) (b : ℕ → P.Rq) (j : Fin (n₁ P * P.N)) :
    gatherF p.p2.segs.val (glue p.nw.val f (coefF b)) j = flat (ix₁ P) (sel₁ b) j := by
  obtain ⟨⟨g, i⟩, v, rfl, e⟩ := flat_ind (ix₁ P) j
  have h : (ix₁ P (g, i) : ℕ) = g * P.m + i := by simp [ix₁, byCt, finProdFinEquiv]; ring
  rw [e, flat_apply, gatherF_eq, hp.segs₁, h, gatherL_hit _ _ _ _ _ (blk_lt g.2 i.2), add_assoc, glue_hi,
    ← add_assoc, ← add_mul, coefF_blk, Nat.cast_one, one_mul, sel₁]

theorem gather₀ (hp : PaShape p P) (a b : ℕ → P.Rq) (j : Fin (n₀ P * P.N)) :
    gatherF p.p1.segs.val (glue p.nw.val (coefF a) (coefF b)) j = flat (ix₀ P) (sel₀ a b) j := by
  obtain ⟨u, v, rfl, e⟩ := flat_ind (ix₀ P) j
  have β (g : Fin P.G) (c : P.Col) : glue p.nw.val (coefF a) (coefF b) (P.G * P.n * P.N +
      ((g * ((P.e + 1) * P.m) + (c.1 * P.m + c.2)) * P.N + v)) = Neg.coeff (a (ixW P (.inr (g, c)))) v := by
    rw [← add_assoc, ← add_mul, ← add_assoc, ← ixW_β, hp.nw, glue_lo _ _ (Fin.is_lt _), coefF_blk]
  have cl (g : Fin P.G) (c : P.Col) := blk_lt g.2 (blk_lt c.1.2 c.2.2)
  rw [e, flat_apply, gatherF_eq, hp.segs₀]
  rcases u with ⟨g, i⟩ | ⟨g, i⟩ | ⟨g, c⟩ | ⟨g, c⟩ | ⟨g, c, i⟩
  · have h : (ix₀ P (.inl (g, i)) : ℕ) = g * P.n + i := by simp [ix₀, cat, byCt, finProdFinEquiv]; ring
    rw [h, gatherL_hit _ _ _ _ _ (blk_lt g.2 i.2), zero_add, ← ixW_r, hp.nw, glue_lo _ _ (Fin.is_lt _), coefF_blk,
      Nat.cast_one, one_mul, sel₀]
  · have h : (ix₀ P (.inr (.inl (g, i))) : ℕ) = P.G * P.n + (g * P.n + i) := by
      simp [ix₀, cat, byCt, finProdFinEquiv]; ring
    rw [h, gatherL_skip, gatherL_hit _ _ _ _ _ (blk_lt g.2 i.2), glue_hi, coefF_blk, Nat.cast_one, one_mul, sel₀]
  · have h : (ix₀ P (.inr (.inr (.inl (g, c)))) : ℕ) =
        P.G * P.n + (P.G * P.n + (g * ((P.e + 1) * P.m) + (c.1 * P.m + c.2))) := by
      simp [ix₀, cat, byCt, colIx, finProdFinEquiv]; ring
    rw [h, gatherL_skip, gatherL_skip, gatherL_hit _ _ _ _ _ (cl g c), β, Nat.cast_one, one_mul, sel₀]
  · have h : (ix₀ P (.inr (.inr (.inr (.inl (g, c))))) : ℕ) = P.G * P.n + (P.G * P.n +
        (P.G * ((P.e + 1) * P.m) + (g * ((P.e + 1) * P.m) + (c.1 * P.m + c.2)))) := by
      simp [ix₀, cat, byCt, colIx, finProdFinEquiv]; ring
    rw [h, gatherL_skip, gatherL_skip, gatherL_skip, gatherL_hit _ _ _ _ _ (cl g c), β, sel₀, ← nsmul_eq_mul,
      ← nsmul_eq_mul, map_nsmul, Pi.smul_apply]
  · have h : (ix₀ P (.inr (.inr (.inr (.inr (g, c, i))))) : ℕ) = P.G * P.n + (P.G * P.n +
        (P.G * ((P.e + 1) * P.m) + (P.G * ((P.e + 1) * P.m) + (g * (P.e * P.m) + (c * P.m + i))))) := by
      simp [ix₀, cat, byCt, finProdFinEquiv]; ring
    rw [h, gatherL_skip, gatherL_skip, gatherL_skip, gatherL_skip,
      gatherL_hit _ _ _ _ _ (blk_lt g.2 (blk_lt c.2 i.2)), add_assoc, add_assoc, glue_hi, ← add_assoc, ← add_assoc,
      ← add_mul, ← add_mul, coefF_blk, Nat.cast_one, one_mul, sel₀]

theorem sel₀_lin (hp : PaShape p P) (K : P.FullKey) {h : Fin P.e → P.F} {x : P.Rq}
    (hx : ∀ b, x = P.red (P.incl (P.short (h b)))) (a : ℕ → P.Rq) :
    sel₀ a (fun E => -mulR p K x a E) = lin₀ K h (witOf a) := by
  funext u
  rcases u with u | ⟨g, i⟩ | u | u | ⟨g, c, i⟩
  · rfl
  · simp only [sel₀, mulR_e hp, lin₀, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  · rfl
  · rfl
  · simp only [sel₀, mulR_x hp K hx, lin₀, LinearMap.coe_mk, AddHom.coe_mk, neg_neg]

theorem sel₁_lin (hp : PaShape p P) (K : P.FullKey) (x : P.Rq) (a : ℕ → P.Rq) :
    sel₁ (fun E => -mulR p K x a E) = lin₁ K (witOf a) := by
  funext ⟨g, i⟩
  simp only [sel₁, mulR_w hp, lin₁, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

theorem sel₀_off (c : P.Ct) : sel₀ (fun _ => 0) (ctRing c) = off₀ c := by
  funext u
  rcases u with u | ⟨g, i⟩ | u | u | ⟨g, b, i⟩
  · rfl
  · simp only [sel₀, off₀, ctRing, blk_lt g.2 i.2, if_true, blk_div _ i.2, blk_mod _ i.2, ext0_coe]
  · rfl
  · exact mul_zero _
  · simp only [sel₀, off₀, ctRing]
    rw [if_neg (by omega), ext0_ge, mul_zero]
    rw [Nat.le_div_iff_mul_le i.pos]; omega

theorem sel₁_off (c : P.Ct) : sel₁ (ctRing c) = off₁ c := by
  funext ⟨g, i⟩
  simp only [sel₁, off₁, ctRing, (Nat.le_add_right _ _).not_gt, if_false, Nat.add_sub_cancel_left,
    blk_div _ i.2, blk_mod _ i.2, ext0_coe]

theorem witOf_witRing (w : P.ClWit) : witOf (witRing w) = ofWit w := by
  funext u; simp [witOf, witRing, ext0_coe]

theorem derived_eq (hp : PaShape p P) (K : P.FullKey) (x : P.Rq) (a b : ℕ → P.Rq) :
    (fun E => coefF b E - ∑ i ∈ range p.nw.val, clM p K x E i * coefF a i) =
      coefF fun E => b E - mulR p K x a E := by
  funext E; rw [clM_mul hp, ringF_coefF, coefF_sub]
end

/-- `r | β` as the code receives them. -/
theorem wit_isVec {P : Params} {p : nizk_a.ParamsA} (hp : PaShape p P) (wit : P.ClWit) {wr wb : List U64}
    (lr : wr.length = P.G * P.n * P.N) (br : Bd P.q wr)
    (er : ∀ (g : Fin P.G) (i : Fin P.n), cf P.q P.N wr (g * P.n + i) = wit.r g i)
    (lb : wb.length = P.G * ((P.e + 1) * P.m) * P.N) (bb : Bd P.q wb)
    (eb : ∀ (g : Fin P.G) (j : Fin ((P.e + 1) * P.m)),
      cf P.q P.N wb (g * ((P.e + 1) * P.m) + j) = wit.β g (finProdFinEquiv.symm j)) :
    IsVec P.q p.nw.val (wr ++ wb) (coefF (witRing wit)) := by
  have a : IsVec P.q (P.G * P.n * P.N) wr (vw P.q wr) := ⟨lr, br, fun _ _ => rfl⟩
  have b : IsVec P.q (P.G * ((P.e + 1) * P.m) * P.N) wb (vw P.q wb) := ⟨lb, bb, fun _ _ => rfl⟩
  refine ((a.append b).cast (by rw [hp.nw, ← add_mul])).congr fun j hj => ?_
  obtain ⟨u, v, -, e⟩ := flat_ind (ixW P) ⟨j, hp.nw ▸ hj⟩
  simp only at e
  rw [e, coefF_blk, show witRing wit (ixW P u) = ofWit wit u from congrFun (witOf_witRing wit) u]
  rcases u with ⟨g, i⟩ | ⟨g, c⟩
  · rw [ixW_r, if_pos (blk_lt (blk_lt g.2 i.2) v.2)]
    simp only [ofWit, Sum.elim_inl, ← er, cf, Neg.coeff_ofCoeff, blk]
  · obtain ⟨c, rfl⟩ := finProdFinEquiv.symm.surjective c
    rw [ixW_β', add_assoc, add_mul, add_assoc, if_neg (by omega), Nat.add_sub_cancel_left]
    simp only [ofWit, Sum.elim_inr, ← eb, cf, Neg.coeff_ofCoeff, blk]

theorem gather_vec₀ {P : Params} {p : nizk_a.ParamsA} (hp : PaShape p P) (wit : P.ClWit) (K : P.FullKey)
    (h : Fin P.e → P.F) (ct : P.Ct) (x : P.Rq) (hx : ∀ b, x = P.red (P.incl (P.short (h b))))
    (j : Fin (n₀ P * P.N)) :
    gatherF p.p1.segs.val (glue p.nw.val (coefF (witRing wit)) fun a =>
      coefF (ctRing ct) a - ∑ i ∈ range p.nw.val, clM p K x a i * coefF (witRing wit) i) j =
      flat (ix₀ P) (vec₀ wit K h ct) j := by
  rw [derived_eq hp, gather₀ hp, ← toWit_ofWit wit, ← lin₀_add, toWit_ofWit, ← witOf_witRing, ← sel₀_lin hp K hx,
    ← sel₀_off]
  refine congrArg (flat _ · j) (funext fun u => ?_)
  rcases u with u | u | u | u | u <;> simp [sel₀, sub_eq_neg_add]

theorem gather_vec₁ {P : Params} {p : nizk_a.ParamsA} (hp : PaShape p P) (wit : P.ClWit) (K : P.FullKey)
    (ct : P.Ct) (x : P.Rq) (j : Fin (n₁ P * P.N)) :
    gatherF p.p2.segs.val (glue p.nw.val (coefF (witRing wit)) fun a =>
      coefF (ctRing ct) a - ∑ i ∈ range p.nw.val, clM p K x a i * coefF (witRing wit) i) j =
      flat (ix₁ P) (vec₁ wit K ct) j := by
  rw [derived_eq hp, gather₁ hp, ← toWit_ofWit wit, ← lin₁_add, toWit_ofWit, ← witOf_witRing, ← sel₁_lin hp K x,
    ← sel₁_off]
  refine congrArg (flat _ · j) (funext fun u => ?_)
  simp [sel₁, sub_eq_neg_add]

end Sylvanite.Impl
