import Extraction.RowSystems
/-! A hash-linear test becomes the equations of a slot. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.NodeRounds
abbrev F2 := ZMod 2
variable {B K J I A1 A2 T2 E σ Q : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K]
  [IsScalarTower F2 B K] [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E]
  (S : Sys F2 B K J I A1 A2 T2 E σ Q)
/-- A state: symbols of the rate, packs of the capacity. -/
abbrev St (B K Rt Cp : Type) := (Rt → B) × (Cp → K)
def St.get {Rt Cp : Type} (s : St B K Rt Cp) : Rt ⊕ Cp → K := Sum.elim (fun x => algebraMap B K (s.1 x)) s.2
def up {k : ℕ} (w : Fin k → F2) (n : Fin k) : K := algebraMap F2 K (w n)
variable {Rt Cp H Rr Ep : Type} [Fintype Rt] [Fintype Cp] [Fintype H] [Fintype Rr] [Fintype Ep]
/-- The gates hold p: a call lies on rows Rr with equations Ep. hw h packs the sum of two halves of the rate. -/
structure Holds (p : St B K Rt Cp → St B K Rt Cp) (hw : H → Rt → K) (Rr Ep : Type) [Fintype Rr] where
  gp : Ep → Rr → Fin S.m → K
  upw : Ep → Rr → Fin S.k → K
  r0 : Rr
  /-- the input and the free bit, from the first row -/
  inp : (Fin S.k → F2) → St B K Rt Cp × F2
  (gi go : Rt ⊕ Cp → Rr × Fin S.m)
  gd : H → Fin S.m
  one : Fin S.m
  one_eq : S.gate one = 1
  sound : ∀ w : Rr → Fin S.k → F2, (∀ e, ∑ r, S.form (gp e r) (upw e r) (up (w r)) = 0) →
    (∀ x, MvPolynomial.eval (up (w (gi x).1)) (S.gate (gi x).2) = (inp (w r0)).1.get x ∧
      MvPolynomial.eval (up (w (go x).1)) (S.gate (go x).2) = (p (inp (w r0)).1).get x) ∧
    ∀ h, MvPolynomial.eval (up (w r0)) (S.gate (gd h)) =
      algebraMap F2 K (inp (w r0)).2 * ∑ x, hw h x * algebraMap B K ((inp (w r0)).1.1 x)
  complete : ∀ z, ∃ w : Rr → Fin S.k → F2, (∀ e, ∑ r, S.form (gp e r) (upw e r) (up (w r)) = 0) ∧ inp (w r0) = z
/-- The shape of a test: calls Ca, chained by prev into strings; forms on bits Bf; vectors Ve; conditions Cn; and
where the forms on bits enter conditions and vectors. -/
structure Shape (Ca Bf Ve Cn : Type) where
  prev : Ca → Option Ca
  x0 : Ca
  ub : Cn → Bf → K
  vb : Ve → Fin S.k → Bf → K
/-- An affine form: weights on symbols of blocks (false) and outputs (true), on the products of a
free bit with a packed sum of halves, and a constant. -/
abbrev Aff (K Ca Rt H : Type) := (Ca × Bool × Rt → K) × (Ca × H → K) × K
/-- The coefficients, computed from a record. -/
structure Coef (Rt H Ca Bf Ve Cn : Type) where
  ca : Cn → Aff K Ca Rt H
  γ : Bf → Ca × Bool × Rt → J → K
  va : Ve → Fin S.k → Aff K Ca Rt H
  g : Cn → Ve → Fin S.m → K
variable {S} {Ca Bf Ve Cn : Type} [Fintype Ca] [Fintype Bf] [Fintype Ve] [Fintype Cn] (p : St B K Rt Cp → St B K Rt Cp)
  (hw : H → Rt → K) (sh : Shape S Ca Bf Ve Cn) (cf : Coef S Rt H Ca Bf Ve Cn)
/-- st x is the input of call x when the blocks bl are absorbed, from capacity zero. -/
def Runs (bl : Ca → Rt → B) (st : Ca → St B K Rt Cp) : Prop := ∀ x, st x = (bl x, 0) + (sh.prev x).elim 0 fun x' => p (st x')
section
variable (bl : Ca → Rt → B) (st : Ca → St B K Rt Cp) (sel : Ca → F2)
def sym (v : Ca × Bool × Rt) : B := if v.2.1 then (p (st v.1)).1 v.2.2 else bl v.1 v.2.2
def aff (a : Aff K Ca Rt H) : K := ∑ v, a.1 v * algebraMap B K (sym p bl st v) +
  ∑ z, a.2.1 z * (algebraMap F2 K (sel z.1) * ∑ x, hw z.2 x * algebraMap B K ((st z.1).1 x)) + a.2.2
noncomputable def bits (φ : Bf) : K := ∑ v, ∑ j, cf.γ φ v j * algebraMap F2 K (S.β.coord j (sym p bl st v))
noncomputable def vec (w : Ve) (n : Fin S.k) : K := aff p hw bl st sel (cf.va w n) + ∑ φ, sh.vb w n φ * bits p cf bl st φ
/-- The test: its conditions; y e is the fixed combination of ports. -/
def Test (y : Cn → K) : Prop := ∀ e, aff p hw bl st sel (cf.ca e) + ∑ φ, sh.ub e φ * bits p cf bl st φ +
  ∑ w, ∑ j, cf.g e w j * MvPolynomial.eval (vec p hw sh cf bl st sel w) (S.gate j) = y e
end
variable {p hw} (h : Holds S p hw Rr Ep) (Ca Bf Ve Cn) in
/-- The shape fits slot c: places for cells, bit rows, extra bits (in rows Sp of their own) and equations; the word
gives input and free bit of each first row. -/
structure Fits (c : Fin S.cb) (JK Sp : Type) where
  βK : Module.Basis JK F2 K
  pc : (Ca × Rr) ⊕ Ve ⊕ Sp ↪ A1 × A2
  pr : (Ca × Rr) ⊕ (Ve × JK) ⊕ Sp ↪ I × J
  sp : (Bf × Fin (Module.finrank F2 B)) × JK ↪ Sp × Fin S.k
  pe : (Ca × Ep) ⊕ (Ca × Cp) ⊕ (Bf × Fin (Module.finrank F2 B)) ⊕ (Ve × Fin S.k) ⊕ Cn ↪ E
  rd : Ca → (T2 → K) → St B K Rt Cp × F2
  rd_eq : ∀ x (r : A2 → Fin S.k → K) w, r (pc (.inl (x, h.r0))).2 = up w →
    rd x (fun t => ∑ b, ∑ n, S.pk c b n t * r b n) = h.inp w

namespace Fits
variable {p hw} {h : Holds S p hw Rr Ep} {c : Fin S.cb} {JK Sp : Type} [Fintype JK] [Fintype Sp]
  (L : Fits Ca Bf Ve Cn h c JK Sp)
/-- The layout: cells hold one bit row or a wide row. -/
noncomputable def co (a : A1) (b : A2) : I × J → K := Function.extend L.pc (Sum.elim (fun x => Pi.single (L.pr (.inl x)) 1)
  (Sum.elim (fun w => ∑ j, Pi.single (L.pr (.inr (.inl (w, j)))) (L.βK j)) fun s => Pi.single (L.pr (.inr (.inr s))) 1)) 0 (a, b)
noncomputable def at' {n : ℕ} (ce : (Ca × Rr) ⊕ Ve ⊕ Sp) (j : Fin n) : A1 × A2 → Fin n → K := Pi.single (L.pc ce) (Pi.single j 1)
noncomputable def out (x : Ca) (z : Rt ⊕ Cp) := L.at' (.inl (x, (h.go z).1)) (h.go z).2
/-- Input minus the output before it. -/
noncomputable def dif (x : Ca) (z : Rt ⊕ Cp) := L.at' (.inl (x, (h.gi z).1)) (h.gi z).2 - (sh.prev x).elim 0 (L.out · z)
noncomputable def gA (a : Aff K Ca Rt H) : A1 × A2 → Fin S.m → K :=
  ∑ v, a.1 v • (if v.2.1 then L.out v.1 (.inl v.2.2) else L.dif sh v.1 (.inl v.2.2)) +
  ∑ z, a.2.1 z • L.at' (.inl (z.1, h.r0)) (h.gd z.2) + a.2.2 • L.at' (.inl (sh.x0, h.r0)) h.one
noncomputable def root (i : ℕ) : K → K := Function.invFun (· ^ 2 ^ i)
noncomputable def Ya (z : Bf × Fin (Module.finrank F2 B)) : Aff K Ca Rt H :=
  (fun v => ∑ j, root z.2 (cf.γ z.1 v j) * algebraMap B K (S.βs j), 0, 0)
noncomputable def uY (z : Bf × Fin (Module.finrank F2 B)) (i : ℕ) : A1 × A2 → Fin S.k → K :=
  ∑ j, L.βK j ^ 2 ^ i • L.at' (.inr (.inr (L.sp (z, j)).1)) (L.sp (z, j)).2
noncomputable def uB (u : Bf → K) : A1 × A2 → Fin S.k → K := ∑ φ, u φ • ∑ i, L.uY (φ, i) i
/-- U is free of the coefficients; Γ carries them. -/
noncomputable def U (e : E) (a : A1) (b : A2) : Fin S.k → K := Function.extend L.pe (Sum.elim
  (fun z => ∑ r, ∑ n, h.upw z.2 r n • L.at' (.inl (z.1, r)) n) (Sum.elim 0 (Sum.elim (fun z => -L.uY z 0) (Sum.elim
    (fun z => L.uB (sh.vb z.1 z.2) - L.at' (.inr (.inl z.1)) z.2) fun e => L.uB (sh.ub e))))) 0 e (a, b)
noncomputable def Γ (e : E) (a : A1) (b : A2) : Fin S.m → K := Function.extend L.pe (Sum.elim
  (fun z => ∑ r, ∑ j, h.gp z.2 r j • L.at' (.inl (z.1, r)) j) (Sum.elim (fun z => L.dif sh z.1 (.inr z.2)) (Sum.elim
    (fun z => L.gA sh (Ya cf z)) (Sum.elim (fun z => L.gA sh (cf.va z.1 z.2)) fun e => L.gA sh (cf.ca e) +
      ∑ w, ∑ j, cf.g e w j • L.at' (.inr (.inl w)) j)))) 0 e (a, b)
noncomputable def rhs (y : Cn → K) : E → K := Function.extend L.pe (Sum.elim 0 (Sum.elim 0 (Sum.elim 0 (Sum.elim 0 y)))) 0
/-- Blocks and free bits, read from the word. -/
noncomputable def parse (Ω : A1 → T2 → K) : (Ca → Rt → B) × (Ca → F2) :=
  let z := fun x => L.rd x (Ω (L.pc (.inl (x, h.r0))).1)
  (fun x => (z x).1.1 - (sh.prev x).elim 0 fun x' => (p (z x').1).1, fun x => (z x).2)

noncomputable def lin {n : ℕ} (t : A1 × A2 → Fin n → K) : (A1 × A2 → Fin n → K) →ₗ[K] K where
  toFun g := ∑ z, ∑ j, g z j * t z j
  map_add' _ _ := by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum, RingHom.id_apply]
theorem lin_at {n : ℕ} (t) (ce) (j : Fin n) : lin t (L.at' ce j) = t (L.pc ce) j := by
  simp [lin, at', Pi.single_apply, ite_apply]
theorem frob (i : ℕ) : ∃ φ : K →+* K, (∀ x, φ x = x ^ 2 ^ i) ∧ ∀ b, φ (algebraMap F2 K b) = algebraMap F2 K b := by
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
  exact ⟨iterateFrobenius K 2 i, fun _ => rfl, fun b => RingHom.congr_fun (Subsingleton.elim ((iterateFrobenius K 2 i).comp _) _) b⟩
/-- A form on bits is Σ Y_i^(2^i). -/
theorem bits_eq (ok : S.OK) (tr : S.tr = Algebra.trace F2 B) (bl st sel φ) :
    ∑ i : Fin (Module.finrank F2 B), aff p hw bl st sel (Ya cf (φ, i)) ^ 2 ^ (i : ℕ) = bits p cf bl st φ := by
  have e : ∀ j s, algebraMap F2 K (S.β.coord j s) =
      ∑ i : Fin (Module.finrank F2 B), (algebraMap B K (S.βs j) * algebraMap B K s) ^ 2 ^ (i : ℕ) := fun j s => by
    have : S.tr ∘ₗ LinearMap.mulLeft F2 (S.βs j) = S.β.coord j := S.β.ext fun j' => by simp [ok.dual, Finsupp.single_apply]
    rw [← this, tr, IsScalarTower.algebraMap_apply F2 B K, LinearMap.comp_apply, FiniteField.algebraMap_trace_eq_sum_pow,
      map_sum, sum_range]
    simp
  simp only [bits, e, mul_sum]
  refine (sum_congr rfl fun i _ => ?_).trans (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm))
  obtain ⟨f, hf, -⟩ := frob (K := K) i
  have r : ∀ x, f (root i x) = x := fun x => (hf _).trans (Function.rightInverse_invFun
    (funext hf ▸ Finite.surjective_of_injective f.injective : Function.Surjective fun x : K => x ^ 2 ^ (i : ℕ)) x)
  simp only [aff, Ya, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, ← hf, map_sum, sum_mul, mul_assoc, map_mul, r]
end Fits
end TapeTheorems.NodeRounds
