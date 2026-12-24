import Sylvanite.Proof.Impl.NizkClientMath
import Sylvanite.Proof.Impl.NizkStmt
/-! The statement that the client-proof code holds is the one of SPEC 7.1. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Client
variable {P : Params} {H : Hashes P} {p : nizk_a.ParamsA} [NeZero p.e.val]
  [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod P.q)))] {bits B : ℕ}
  {fits : nW P * P.N + (p.p1.rows.val + p.p2.rows.val) ≤ p.m.val * p.k.val}

/-- The first projection of the client's statement under the key `K`. -/
noncomputable abbrev clP₀ (H : Hashes P) (hp : PaShape p P) (bits B : ℕ)
    (fits : nW P * P.N + (p.p1.rows.val + p.p2.rows.val) ≤ p.m.val * p.k.val) (K : P.FullKey) :
    Proj P.q (ClSt H) p.m.val p.k.val p.p1.rows.val p.p1.cols.val :=
  projAt (cfgOf p P bits B fits).proj₀ K hp.cols₀
noncomputable abbrev clP₁ (H : Hashes P) (hp : PaShape p P) (bits B : ℕ)
    (fits : nW P * P.N + (p.p1.rows.val + p.p2.rows.val) ≤ p.m.val * p.k.val) (K : P.FullKey) :
    Proj P.q (ClSt H) p.m.val p.k.val p.p2.rows.val p.p2.cols.val :=
  projAt (cfgOf p P bits B fits).proj₁ K hp.cols₁

theorem read_eq (W : (cfgOf p P bits B fits).Tab) :
    (cfgOf p P bits B fits).read W = witOf (ringF P.N (unroll p.m.val p.k.val W)) := by
  funext u
  refine congrArg Neg.ofCoeff (funext fun v => ?_)
  have h := (finProdFinEquiv (ixW P u, v)).2
  have e : (finProdFinEquiv (ixW P u, v) : ℕ) = ixW P u * P.N + v := by simp [finProdFinEquiv]; ring
  have hk : 0 < p.k.val := Nat.pos_of_ne_zero fun c => by rw [c] at fits; omega
  have hl : (ixW P u * P.N + v) / p.k.val < p.m.val := Nat.div_lt_of_lt_mul (by rw [mul_comm p.k.val]; omega)
  simp only [unroll, LinearMap.coe_mk, AddHom.coe_mk, dif_pos (And.intro hl hk), ClientCfg.cell]
  congr 1 <;> apply Fin.ext <;> simp [Fin.divNat, Fin.modNat, e]

theorem cell_val (j) : ((cfgOf p P bits B fits).cell j).1.val * p.k.val + ((cfgOf p P bits B fits).cell j).2.val = j := by
  simp [ClientCfg.cell, Fin.divNat, Fin.modNat, Nat.div_add_mod']

omit [NeZero p.e.val] [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod P.q)))] in
theorem PaShape.ne_eq (hp : PaShape p P) :
    p.ne.val = p.shape.copies.val * (p.shape.n.val + p.shape.m.val + p.shape.nx.val) * P.N := by
  rw [hp.ne, hp.copies, hp.n, hp.m, hp.nx]

omit [NeZero p.e.val] [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod P.q)))] in
theorem glue_eq (hp : PaShape p P) (K : P.FullKey) (x : P.Rq) (f : ℕ → ZMod P.q) :
    (glue p.nw.val f fun a => -∑ i ∈ range p.nw.val, clM p K x a i * f i) =
      glue p.nw.val (coefF (ringF P.N f)) (coefF fun E => -mulR p K x (ringF P.N f) E) := by
  rw [coefF_ringF]; congr 1; funext a; rw [clM_mul hp, coefF_neg]

theorem front_projAt {q m k J₀ J₁ c₀ c₁ d₀ d₁ B : ℕ} {St Ctx : Type} (p₀ : Proj q (St × Ctx) m k J₀ c₀)
    (p₁ : Proj q (St × Ctx) m k J₁ c₁) (x : Ctx) (h₀ : d₀ = c₀) (h₁ : d₁ = c₁) :
    Front.ofProj (B := B) (projAt p₀ x h₀) (projAt p₁ x h₁) =
      ⟨fun s => (Front.ofProj p₀ p₁).A (s, x), fun s => (Front.ofProj p₀ p₁).b (s, x),
        fun s => (Front.ofProj (B := B) p₀ p₁).zok (s, x)⟩ := by
  subst h₀ h₁; rfl

theorem stmtRep {z t logn ψ} (hn : NttOk z t P.q P.N logn ψ) (hp : PaShape p P) (key : Slice (alloc.vec.Vec VecU))
    (st : nizk_a.Stmt) (s : ClSt H) (K : P.FullKey) (x : P.Rq) (hx : ∀ b, x = P.red (P.incl (P.short (s.h b))))
    (hk : KeyMat logn hn.root p.shape key.val (keyM K)) (h0 : HatV logn hn.root st.x0.val (x * P.tinv))
    (h1 : HatV logn hn.root st.x1.val (-P.tinv)) (hc : IsVec P.q p.ne.val st.ct.val (coefF (ctRing s.ct))) :
    StmtRep z t p key st s (clP₀ H hp bits B fits K) (clP₁ H hp bits B fits K) (clM p K x)
      (coefF (ctRing s.ct)) := by
  refine ⟨fun ge f hg => ?_, hc, fun W j => ?_, fun W j => ?_, fun j => ?_, fun j => ?_, fun r => ?_, fun r => ?_,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · refine WP.spec_mono (adjoint_spec hn p.shape key _ _ ge (a0 := x * P.tinv) (a1 := -P.tinv) hp.wf hk (by rwa [val_deref]) (by rwa [val_deref])
      (hg.cast hp.ne_eq)) fun o ⟨a, ha, e⟩ => (ha.cast (by rw [hp.nw, hp.nW_eq])).congr fun i hi => ?_
    rw [hp.nw, hp.nW_eq] at hi
    obtain ⟨g, hg, j, hj, e'⟩ := wpos_surj (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hi) : i / P.N < _)
    rw [hp.ne_eq, clM, flatM_adj, coefF_eq, coefF_eq, e', e g hg j hj, ringM_col hg hj]
  · rw [glue_eq hp]
    exact (congrArg (fun v => flat (ix₀ P) v (Fin.cast hp.cols₀ j))
      ((congrArg _ (read_eq W)).trans (sel₀_lin hp K hx _).symm)).trans (gather₀ hp _ _ _).symm
  · rw [glue_eq hp]
    exact (congrArg (fun v => flat (ix₁ P) v (Fin.cast hp.cols₁ j))
      ((congrArg _ (read_eq W)).trans (sel₁_lin hp K x _).symm)).trans (gather₁ hp _ _ _).symm
  · rw [← coefF_zero (N := P.N)]
    exact (congrArg (fun v => flat (ix₀ P) v (Fin.cast hp.cols₀ j)) (sel₀_off _).symm).trans (gather₀ hp _ _ _).symm
  · exact (congrArg (fun v => flat (ix₁ P) v (Fin.cast hp.cols₁ j)) (sel₁_off _).symm).trans (gather₁ hp _ _ _).symm
  · rw [hp.nw]; exact cell_val _
  · rw [hp.nw, add_assoc]; exact cell_val _

omit [NeZero p.e.val] [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod P.q)))] in
theorem forward_flat {z t logn ψ} (hn : NttOk z t P.q P.N logn ψ) (hp : PaShape p P)
    (key : Slice (alloc.vec.Vec VecU)) (x0 x1 w : Slice U64) (K : P.FullKey) (x : P.Rq) {f}
    (hk : KeyMat logn hn.root p.shape key.val (keyM K)) (h0 : HatV logn hn.root x0.val (x * P.tinv))
    (h1 : HatV logn hn.root x1.val (-P.tinv)) (hw : IsVec P.q p.nw.val w.val f) :
    nizk_stmt.forward z t p.shape key x0 x1 w
      ⦃ o => IsVec P.q p.ne.val o.val fun a => ∑ i ∈ range p.nw.val, clM p K x a i * f i ⦄ := by
  refine WP.spec_mono (forward_spec hn p.shape key x0 x1 w hp.wf hk h0 h1 (hw.cast (by rw [hp.nw, hp.nW_eq])))
    fun o ⟨b, hb, e⟩ => (hb.cast hp.ne_eq.symm).congr fun a ha => ?_
  rw [hp.ne_eq] at ha
  obtain ⟨g, hg, i, hi, e'⟩ := epos_surj (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at ha) : a / P.N < _)
  rw [clM_mul hp, coefF_eq, coefF_eq, e', e g hg i hi, mulR, hp.nW_eq, ringM_row hg hi]

open Classical in
theorem iop_eq (hp : PaShape p P) (K : P.FullKey) :
    (ParamsA.tail p bits B (clP₀ H hp bits B fits K) (clP₁ H hp bits B fits K)).iop =
      ((cfgOf p P bits B fits).tail H).iop.comap (·, K) := by
  unfold ParamsA.tail clP₀ clP₁
  rw [front_projAt]; rfl

/-- The committed table for the witness `wit` and integer masks. -/
theorem table_eq (hp : PaShape p P) (wit : P.ClWit) (z0 z1 : List ℤ) {fy : ℕ → ZMod P.q}
    (h0 : ∀ i < p.p1.rows.val, fy i = (z0.getD i 0 : ℤ))
    (h1 : ∀ i < p.p2.rows.val, fy (p.p1.rows.val + i) = (z1.getD i 0 : ℤ)) :
    tableOf p.m.val p.k.val (glue p.nw.val (coefF (witRing wit)) (glue (p.p1.rows.val + p.p2.rows.val) fy 0)) =
      (cfgOf p P bits B fits).tab wit ((cfgOf p P bits B fits).maskOf z0 z1) := by
  funext i c
  have e : (finProdFinEquiv (i, c) : ℕ) = i * p.k.val + c := by simp [finProdFinEquiv]; ring
  simp only [tableOf, ClientCfg.tab, hp.nw]
  rw [← e]
  generalize (finProdFinEquiv (i, c) : ℕ) = t
  split_ifs with h
  · refine Fin.addCases (motive := fun u => glue _ _ _ (u : ℕ) = (cfgOf p P bits B fits).vec wit _ u)
      (fun u => ?_) (fun u => ?_) ⟨t, h⟩
    · obtain ⟨x, v, rfl, e⟩ := flat_ind (ixW P) u
      rw [ClientCfg.vec, Fin.append_left, flat_apply, Fin.val_castAdd, e, glue_lo _ _ (Fin.is_lt _), coefF_blk,
        ← witOf_witRing]
    · rw [ClientCfg.vec, Fin.append_right, Fin.val_natAdd, glue_hi, glue, if_pos u.2]
      refine Fin.addCases (fun r => ?_) (fun r => ?_) u
      · rw [Fin.append_left]; exact h0 _ r.2
      · rw [Fin.append_right]; exact h1 _ r.2
  · rw [glue, if_neg (by omega), glue, if_neg (by omega)]; rfl

end Sylvanite.Impl
