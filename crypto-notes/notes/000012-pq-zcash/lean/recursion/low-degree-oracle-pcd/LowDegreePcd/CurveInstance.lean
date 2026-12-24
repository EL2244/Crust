import LowDegreePcd.ChainFormat
import LowDegreePcd.SilentRounds
/-! The hypotheses of Theorem 4 hold together, with a child, for the one-curve protocol at the prototype's oracle:
a field of 2^128 elements, m = 1312, total degree 2048, answers of eight words, points of at most 32 type bits and
ten words. A statement (idx, o, 0) claims a point whose answer starts with o; a statement (idx, o, 1) claims an
accepted proof of (idx, o, 0). The verifier reads every committed word and makes one query off the cube. -/
namespace LowDegreeOracle.CurveInstance
open Finset Classical Chains
noncomputable section
variable (K : Type) [Field K] [Fintype K]

abbrev nT : ℕ := 340481
abbrev Y := Fin 8 → K
/-- the instance that the general statements carry -/
instance (priority := high) finY : Fintype (Fin 8 → K) := @Pi.instFintype _ _ (fun _ _ => propDecidable _) _ _
abbrev Dig := Fin 2 → K
abbrev Co := Fin 6 → K
/-- four data words; as a statement: index digest, message, level -/
abbrev Sym := Dig K × K × K
abbrev Pt := Fin 1312 → K
abbrev W := Call (Ty nT) (Dig K) (Sym K) 0 3
abbrev Wd := Word (Ty nT × Fin 1) (Sym K)
abbrev V := MvPolynomial.restrictTotalDegree (Fin 1312) K 2048
/-- the cube points that a verifier of level 0 queries: three cells and chains of 330, 1 and 330 points -/
abbrev I := Fin 3 ⊕ Fin 330 ⊕ Fin 1 ⊕ Fin 330
/-- rows: the child's accumulator and its cube queries -/
abbrev N := Option I
/-- a trace: one point with its value, or 665 rows and a mask -/
abbrev Wit := (Pt K × Y K) ⊕ ((N → Pt K × Y K) × Pt K)
instance : Finite (V K) := Module.finite_of_finite K
instance : Fintype (Module.Dual K (V K) →ₗ[K] Y K) :=
  have := Finite.of_equiv _ (orc K (V K) (Fin 8)).toEquiv
  Fintype.ofFinite _
instance : Nonempty (W K) := ⟨(.inr 0, 0, 0, 0)⟩
instance : Inhabited (Wit K) := ⟨.inl (0, 0)⟩

variable {K}
def τ (y : Y K) : Dig K := fun i => y (i.castLE (by norm_num))
def kap (y : Y K) : Co K := fun i => y (i.natAdd 2)
omit [Field K] in
theorem cardSym (k) : Fintype.card (Fin k → Sym K) = Fintype.card K ^ (4 * k) := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_mul]; congr 1; ring
theorem emb {α : Type} [Fintype α] {j k : ℕ} (h : Fintype.card α = Fintype.card K ^ j) (hj : j ≤ 4 * k) :
    Nonempty (α ↪ (Fin k → Sym K)) :=
  Function.Embedding.nonempty_of_card_le (by rw [h, cardSym]; exact Nat.pow_le_pow_right Fintype.card_pos hj)
omit [Field K] in
theorem cardY : Fintype.card (Y K) = Fintype.card K ^ 8 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
omit [Field K] in
theorem cardZ : Fintype.card (Pt K × Y K) = Fintype.card K ^ 1320 := by
  rw [Fintype.card_prod, cardY, Fintype.card_fun, Fintype.card_fin, ← pow_add]
theorem cardN : Fintype.card N = 665 := by simp
variable (K)
def eZ : Pt K × Y K ↪ (Fin 330 → Sym K) := (emb cardZ (by norm_num)).some
def eW : (N → Pt K × Y K) × Pt K ↪ (Fin 219778 → Sym K) := (emb (j := 1320 * 665 + 1312) (by
  rw [Fintype.card_prod, Fintype.card_fun, cardZ, cardN, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add])
  (by norm_num)).some
def eP0 : (Fin 1 → K) ↪ (Fin 1 → Sym K) := (emb (j := 1) (by rw [Fintype.card_fun, Fintype.card_fin]) (by norm_num)).some
def eP1 : (Fin 1361921 → K) ↪ (Fin 340481 → Sym K) :=
  (emb (j := 1361921) (by rw [Fintype.card_fun, Fintype.card_fin]) (by norm_num)).some

/-- what the field's size provides: the encoding of points as bits, interpolation nodes and probe parameters -/
structure Par where
  bits : W K → Fin 1312 → Bool
  hb : Function.Injective bits
  nd : N ⊕ Unit → K
  hn : Function.Injective nd
  Ts : Finset K
  hT : Ts.card = 2048 * 665 + 1
variable {K}
theorem par (hK : Fintype.card K = 2 ^ 128) : Nonempty (Par K) := by
  obtain ⟨b⟩ : Nonempty (W K ↪ (Fin 1312 → Bool)) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_ty, hK, Fintype.card_bool, ← pow_mul,
      ← pow_add]
    rw [show 1312 = 32 + (128 * 2 * 3 + (128 * 2 + (128 + 128))) by norm_num, pow_add 2 32, zero_add, one_mul]
    exact Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨n⟩ : Nonempty (N ⊕ Unit ↪ K) := Function.Embedding.nonempty_of_card_le (by
    rw [hK, Fintype.card_sum, cardN]; norm_num)
  obtain ⟨t, -, ht⟩ := exists_subset_card_eq (s := (univ : Finset K)) (n := 2048 * 665 + 1) (by
    rw [card_univ, hK]; norm_num)
  exact ⟨⟨b, b.injective, n, n.injective, t, ht⟩⟩

variable (A : Par K)
abbrev g := Gate1.std 8 A.nd (univ : Finset K)
theorem ge : (g A).e = 665 := by simp [Gate1.std]
def rows : Wit K → Rows1 (Fin 1312) (g A)
  | .inl a => ⟨fun _ => a.1, fun _ => a.2, fun i => Polynomial.C (a.1 i), fun _ => by simp, fun _ _ => by simp⟩
  | .inr a => Rows1.std 8 A.nd A.hn univ (fun r => (a.1 r).1) (fun r => (a.1 r).2) fun _ => a.2
def poly {d : ℕ} (a : Fin d → K) : Polynomial K := Polynomial.ofFn d a
def HasW (v : Wd K) : Wit K → Prop
  | .inl a => Has 0 (eZ K) (sub 0 v) a
  | .inr a => Has 0 (eW K) (sub 0 v) a
def HasP (v : Wd K) (p : Polynomial K) : Prop :=
  (∃ a, Has 1 (eP0 K) (sub 1 v) a ∧ p = poly a) ∨ ∃ a, Has 1 (eP1 K) (sub 1 v) a ∧ p = poly a
def lamW (v : Wd K) : List (Wit K) :=
  [.inl ((dec 0 (eZ K) v).getD (0, 0)), .inr ((dec 0 (eW K) v).getD (0, 0))]
def lamP (v : Wd K) : Finset (Polynomial K) :=
  {poly ((dec 1 (eP0 K) (sub 1 v)).getD 0), poly ((dec 1 (eP1 K) (sub 1 v)).getD 0)}
def k0 (ρ : Fin 1 → Co K) : (univ : Finset K) := ⟨ρ 0 0, mem_univ _⟩
def k1 (ρ : Fin 1 → Co K) : K := ρ 0 1
abbrev step := (layCurve ((ty 0 0 : Ty nT), (0 : Fin 1)) 2 2 (lamW (K := K)) (fun _ => le_rfl) lamP (fun _ => card_le_two)
  k0 k1 ⟨0, mem_univ _⟩).step1 (V K) 0 2048 2048 (fun p h => (MvPolynomial.mem_restrictTotalDegree _ _ _).1 h) (rows A)
def rd (p : Pre (Wd K) (Fin 1 → Co K)) : Sym K × Pt K × Y K :=
  ((p.first []).getD 0, (dec 2 (eZ K) (sub 2 p.top)).getD (0, 0))
/-- the verifier: read the trace, the polynomial and (Z, v); test the circuit and the fit -/
def Ver (Circ : Sym K → Wit K → Prop) (x : Sym K) (z : Pt K × Y K) (p : Pre (Wd K) (Fin 1 → Co K)) : Prop :=
  ∃ m0 ρ0 m1 ρ1 m2 c p1, p = .next (.next (.start m0) ρ0 m1) ρ1 m2 ∧ m0 [] = some x ∧ HasW m0 c ∧ HasP m1 p1 ∧
    Has 2 (eZ K) (sub 2 m2) z ∧ Circ x c ∧ (rows A c).Fits (2048) (k0 ρ0) p1 (k1 ρ1) z.1 z.2
theorem Ver.rd {Circ x z p' p} (v : Ver A Circ x z p') (r : Pre.Rel Word.Sub p' p) : rd p = (x, z) := by
  obtain ⟨m0, ρ0, m1, ρ1, m2, c, p1, rfl, a, -, -, b, -⟩ := v
  cases r with | next r s2 => cases r with | next r s1 => cases r with | start s0 =>
  simp [CurveInstance.rd, Pre.first, Pre.top, s0 _ _ a, (b.mono s2).dec]
def prox (Circ : Sym K → Wit K → Prop) : ProxBlocks (step A) Unit (Sym K) where
  pI := []
  aI := (.inr 0, 0)
  enc _ _ := none
  kap := kap
  V x z p _ := Ver A Circ x z p
  Circ _ := Circ
  rd p := ((), rd p)
  Bad _ _ := False
  ε0 _ := 0
  den _ := P_false.le
  sound ix x z p' p _ v r _ _ _ := by
    refine ⟨by rw [v.rd A r], ?_⟩
    obtain ⟨m0, ρ0, m1, ρ1, m2, c, p1, rfl, -, hw, hp, -, hc, fit⟩ := v
    cases r with | next r s2 => cases r with | next r s1 => cases r with | @start _ b0 s0 =>
    refine ⟨c, ?_, hc, _, ρ0, _, ρ1, ⟨⟨_, .step _ _ (.refl _)⟩, rfl, rfl⟩, ⟨⟨_, .refl _⟩, rfl, rfl⟩, rfl, p1, ?_, fit⟩
    · show c ∈ if (b0 [(ty 0 0, 0)]).isSome then lamW (sub 0 b0) else []
      rcases c with a | a
      · have h := Has.mono hw s0
        have h0 : b0 [(ty 0 0, 0)] = _ := h 0
        simp [h0, lamW, h.dec]
      · have h := Has.mono hw s0
        have h0 : b0 [(ty 0 0, 0)] = _ := h 0
        simp [h0, lamW, h.dec]
    · show p1 ∈ lamP _
      rcases hp with ⟨a, h, rfl⟩ | ⟨a, h, rfl⟩
      · simp [lamP, Pre.top, (h.mono s1).dec]
      · simp [lamP, Pre.top, (h.mono s1).dec]

omit [Field K] in
theorem word_mass [Nonempty K] (i : Fin 8) (c : K) :
    P (fun y : Fin 1 → Y K => y 0 i = c) ≤ 1 / Fintype.card K := by
  rw [← P_equiv ((Equiv.funUnique (Fin 1) (Y K)).trans (Equiv.piSplitAt i fun _ => K)).symm]
  simp only [P_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  have h : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have h' : (0:ℝ) < Fintype.card ({j // j ≠ i} → K) := by exact_mod_cast Fintype.card_pos
  rw [sum_eq_single c (fun b _ e => by simp [e]) (by simp)]
  simp only [Equiv.symm_trans_apply, Equiv.funUnique_symm_apply, uniqueElim_const, Equiv.piSplitAt_symm_apply, dite_true,
    if_true, sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_mul]
  exact le_of_eq (by field_simp)
def Lc := locTotal (F := K) (D := 2048) (dl := 127) (dl' := 23) A.bits A.hb (by simp)
def iop (Circ : Sym K → Wit K → Prop) := oneCurveIop ((ty 0 0 : Ty nT), (0 : Fin 1)) 2 2 (lamW (K := K)) (fun _ => le_rfl) lamP
  (fun _ => card_le_two) k0 k1 ⟨0, mem_univ _⟩ (V K) 0 2048 2048
  (fun p h => (MvPolynomial.mem_restrictTotalDegree _ _ _).1 h) (rows A) A.Ts (by rw [A.hT, ge]) (prox A Circ) le_rfl
  (fun _ => by simp) (1 / Fintype.card K) 0
  (fun c => le_trans (P_mono fun y h => congrArg Subtype.val h) (word_mass 2 c.1)) (fun c => word_mass 3 c)
  (fun p => by show (0:ℝ) ≤ _; split_ifs <;> exact le_rfl)
def tab (c : Wit K) : Db (W K) (Y K) := rowTab A.bits (rows A) c
def cube (w : W K) : Pt K := pt K (A.bits w)
/-- the child named by a trace of level 1 -/
def kids (x : Sym K) : Wit K → List (Sym K × (Pt K × Y K) × W K × (W K → Fin 1 → Co K))
  | .inl _ => []
  | .inr a => [((x.1, x.2.1, 0), a.1 none, Function.invFun (cube A) (a.1 (some (.inl 2))).1,
      fun w _ => kap ((tab A (.inr a) w).getD 0))]
def pcd (Circ : Sym K → Wit K → Prop) := (shape nT).pcd (Lc A) (iop A Circ) (fun t (e : t = (ty 0 0, 0)) => e ▸ rfl) τ 0
  (fun x (_ : Unit) => x.1) (fun _ => ()) (kids A)
/-- level 0: a point whose answer starts with o -/
def Circ0 (x : Sym K) (c : Wit K) : Prop := x.2.2 = 0 ∧ ∃ a, c = .inl a ∧ a.2 0 = x.2.1
/-- level 1: the verifier of level 0 accepts with its queries answered by the rows -/
def Circ1 (x : Sym K) (c : Wit K) : Prop := Circ0 x c ∨ (x.2.2 = 1 ∧ (∃ a, c = .inr a) ∧
  ∀ k ∈ kids A x c, (pcd A Circ0).Accept (tab A c) k.1 k.2.1 k.2.2.1 k.2.2.2)
theorem accept_mono {C C' : Sym K → Wit K → Prop} (h : ∀ x c, C x c → C' x c) {q x z ω cl}
    (a : (pcd A C).Accept q x z ω cl) : (pcd A C').Accept q x z ω cl := by
  obtain ⟨sk, p', a1, a2, a3, a4, a5, a6, ⟨m0, ρ0, m1, ρ1, m2, c, p1, b1, b2, b3, b4, b5, b6, b7⟩, a8⟩ := a
  exact ⟨sk, p', a1, a2, a3, a4, a5, a6, ⟨m0, ρ0, m1, ρ1, m2, c, p1, b1, b2, b3, b4, b5, h _ _ b6, b7⟩, a8⟩
theorem tab_true {f c} (h : (rows A c).True' (pol (V K) 0 f)) {w y} (e : tab A c w = some y) :
    (∃ r, (rows A c).x r = cube A w) ∧ y = f (pev (V K) (cube A w)) := by
  unfold tab rowTab at e
  split_ifs at e with c'
  cases e
  refine ⟨c', funext fun j => ?_⟩
  have := h c'.choose j
  rw [pol_val, c'.choose_spec] at this
  simpa [val, cube] using this.symm
/-- **(H3)** -/
theorem closed : (pcd A (Circ1 A)).Closed id := by
  rintro f x c ⟨hc, ht⟩ k hk
  rcases hc with ⟨-, a, rfl, -⟩ | ⟨-, ⟨a, rfl⟩, h⟩
  · cases hk
  have acc := h k hk
  obtain rfl := List.mem_singleton.1 hk
  refine ⟨rfl, fun j => ht none j, (accept_mono A (fun _ _ => .inl) acc).mono fun w y e => ?_⟩
  obtain ⟨⟨r, hr⟩, rfl⟩ := tab_true A ht e
  exact PCDBlocks.tab_some.2 ⟨⟨_, List.mem_map.2 ⟨r, by simp, rfl⟩, hr⟩, zero_add _⟩
def reads (C : Sym K → Wit K → Prop) : (pcd A C).Reads where
  encx x p := if p = [] then some x else none
  stmt := rd
  reads x z p' ρ v pos s e := by
    obtain ⟨m0, ρ0, m1, ρ1, m2, c, p1, rfl, a, -⟩ := v
    dsimp only at e
    split_ifs at e with c
    cases e; subst c; exact a
  bind x z p' p ρ v r := Ver.rd A v r
  injx x x' m a b := Option.some.inj ((a [] x (by simp)).symm.trans (b [] x' (by simp)))
  inji _ _ _ _ _ := rfl

/-- the third round has no bad challenge, so it may be silent -/
theorem silent (C : Sym K → Wit K → Prop) (a : W K) (q cv p f ρ) (h : a.1 = rt 2)
    (e : ((shape nT).fmtD (·.2.2.2) τ).parseHeads q cv a = some p) : ¬ (iop A C).Bad f p ρ := by
  have r : p.rnd = 2 := (shape nT).parse_rnd _ τ (φ := 0) le_rfl h e
  rintro (b | b | b)
  · exact b
  · exact absurd (r.symm.trans b.1) (by decide)
  · exact absurd (r.symm.trans b.1) (by decide)

/-! ### an accepted claim with a child, for every f -/
section honest
variable (f : Module.Dual K (V K) →ₗ[K] Y K)
def H (w : W K) : Y K := f (pev (V K) (cube A w))
abbrev hh (w : W K) : Dig K := τ (H A f w)
variable (x : Sym K) (c : Wit K) (kW : ℕ) (dW : ℕ → Sym K) (kP : ℕ) (dP : Polynomial K → ℕ → Sym K)
def c0 : W K := cell (hh A f) 0 0 dW kW 0 x.1 x
def p1 : Polynomial K := (rows A c).P1 (pol (V K) 0 f) (k0 fun _ => kap (H A f (c0 A f x kW dW)))
def c1 : W K := cell (hh A f) 0 1 (dP (p1 A f x c kW dW)) kP (hh A f (c0 A f x kW dW)) 0 0
def zz : Pt K × Y K :=
  (fun i => ((rows A c).γ i).eval (k1 fun _ => kap (H A f (c1 A f x c kW dW kP dP))), fun j => val (pol (V K) 0 f j)
    fun i => ((rows A c).γ i).eval (k1 fun _ => kap (H A f (c1 A f x c kW dW kP dP))))
def c2 : W K := cell (hh A f) 0 2 (seq (eZ K) (zz A f x c kW dW kP dP) 0) 330 (hh A f (c1 A f x c kW dW kP dP)) 0 0
/-- the cube points that the verifier queries -/
def pts : Fin 3 ⊕ Fin kW ⊕ Fin kP ⊕ Fin 330 → W K
  | .inl r => ![c0 A f x kW dW, c1 A f x c kW dW kP dP, c2 A f x c kW dW kP dP] r
  | .inr (.inl i) => node (hh A f) 0 0 dW kW i
  | .inr (.inr (.inl i)) => node (hh A f) 0 1 (dP (p1 A f x c kW dW)) kP i
  | .inr (.inr (.inr i)) => node (hh A f) 0 2 (seq (eZ K) (zz A f x c kW dW kP dP) 0) 330 i
theorem accept {C : Sym K → Wit K → Prop} (hc : C x c) (ht : (rows A c).True' (pol (V K) 0 f)) (h1 : kW ≤ nT) (h2 : kP ≤ nT)
    (hw : HasW (opened x 0 dW kW) c) (hp : HasP (opened 0 1 (dP (p1 A f x c kW dW)) kP) (p1 A f x c kW dW))
    (q : Db (W K) (Y K)) (hq : ∀ i, q (pts A f x c kW dW kP dP i) = some (H A f (pts A f x c kW dW kP dP i)))
    (cl : W K → Fin 1 → Co K)
    (hl : ∀ r, cl (pts A f x c kW dW kP dP (.inl r)) = fun _ => kap (H A f (pts A f x c kW dW kP dP (.inl r)))) :
    (pcd A C).Accept q x (zz A f x c kW dW kP dP) (c2 A f x c kW dW kP dP) cl := by
  have co : ∀ r, (pcd A C).Coins q cl (pts A f x c kW dW kP dP (.inl r)) := fun r i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨_, Eq.trans ?_ (hq (.inl r)), by rw [hl]; exact if_neg id⟩
    fin_cases r <;> rfl
  refine ⟨.next (.next (.start (c0 A f x kW dW)) () (c1 A f x c kW dW kP dP)) () (c2 A f x c kW dW kP dP),
    .next (.next (.start (opened x 0 dW kW)) (cl (c0 A f x kW dW)) (opened 0 1 (dP (p1 A f x c kW dW)) kP))
      (cl (c1 A f x c kW dW kP dP)) (opened 0 2 (seq (eZ K) (zz A f x c kW dW kP dP) 0) 330),
    .next (.next (.start rfl) ⟨hq (.inl 0), rfl, rfl⟩ rfl) ⟨hq (.inl 1), rfl, rfl⟩ rfl, rfl, ⟨_, hq (.inl 2)⟩,
    ⟨⟨trivial, co 0⟩, co 1⟩, co 2,
    .next (.next (.start (under h1 (fun i hi => hq (.inr (.inl ⟨i, hi⟩))) _ _ _))
      (under h2 (fun i hi => hq (.inr (.inr (.inl ⟨i, hi⟩)))) _ _ _))
      (under (by norm_num) (fun i hi => hq (.inr (.inr (.inr ⟨i, hi⟩)))) _ _ _),
    ⟨_, _, _, _, _, c, _, rfl, rfl, hw, hp, has_opened _ _ _ _, hc, ?_⟩, .inr ⟨_, .nil _, rfl⟩⟩
  rw [show cl (c0 A f x kW dW) = _ from hl 0, show cl (c1 A f x c kW dW kP dP) = _ from hl 1]
  exact (rows A c).complete _ (pol_deg (V K) 0 (fun p h => (MvPolynomial.mem_restrictTotalDegree _ _ _).1 h)
    (fun _ => by simp) f) ht _ _
end honest
omit [Fintype K] in
theorem poly_toFn {d : ℕ} {p : Polynomial K} (h : p.natDegree < d) : p = poly (Polynomial.toFn d p) :=
  (Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt h).symm
theorem cube_inj : Function.Injective (cube A) := fun _ _ e => (Lc A).e_inj (congrArg (pev (V K)) e)
/-- for every f and every point Z0 there is an accepted, indexed, true claim of level 1 on the message f(Z0)₀ -/
theorem deep (f : Module.Dual K (V K) →ₗ[K] Y K) (Z0 : Pt K) : ∃ idx z ω cl,
    (pcd A (Circ1 A)).Accept ((pcd A (Circ1 A)).tab f fun _ => True) (idx, f (pev (V K) Z0) 0, 1) z ω cl ∧
    (pcd A (Circ1 A)).Indexed ((pcd A (Circ1 A)).tab f fun _ => True) id (fun _ => idx) ∧
    (pcd A (Circ1 A)).O.tru f z := by
  have hf := pol_deg (V K) 0 (fun p h => (MvPolynomial.mem_restrictTotalDegree _ _ _).1 h) (D := 2048)
    (fun _ => by simp) f
  have pv : ∀ z j, val (pol (V K) 0 f j) z = f (pev (V K) z) j := fun z j => by rw [pol_val]; simp [val]
  let idx := hh A f (.inr 0, 0, 0, 0)
  let x0 : Sym K := (idx, f (pev (V K) Z0) 0, 0)
  let x1 : Sym K := (idx, f (pev (V K) Z0) 0, 1)
  let a0 : Pt K × Y K := (Z0, f (pev (V K) Z0))
  let dP0 := fun p : Polynomial K => seq (eP0 K) (Polynomial.toFn 1 p) 0
  let dP1 := fun p : Polynomial K => seq (eP1 K) (Polynomial.toFn 1361921 p) 0
  let P0 := pts A f x0 (.inl a0) 330 (seq (eZ K) a0 0) 1 dP0
  let a1 : (N → Pt K × Y K) × Pt K := (fun r => r.elim (zz A f x0 (.inl a0) 330 (seq (eZ K) a0 0) 1 dP0)
    fun i => (cube A (P0 i), H A f (P0 i)), 0)
  have t1 : (rows A (.inr a1)).True' (pol (V K) 0 f) := by
    rintro (_ | i) j
    · rfl
    · exact pv _ _
  have tb : ∀ i, tab A (.inr a1) (P0 i) = some (H A f (P0 i)) := fun i => by
    have : (tab A (.inr a1) (P0 i)).isSome := by
      unfold tab rowTab; rw [dif_pos ⟨some i, rfl⟩]; rfl
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 this
    rw [e, (tab_true A t1 e).2]; rfl
  have kid : Circ1 A x1 (.inr a1) := .inr ⟨rfl, ⟨_, rfl⟩, fun k hk => by
    obtain rfl := List.mem_singleton.1 hk
    have e : Function.invFun (cube A) (a1.1 (some (.inl 2))).1 = c2 A f x0 (.inl a0) 330 (seq (eZ K) a0 0) 1 dP0 :=
      Function.leftInverse_invFun (cube_inj A) _
    simp only [e]
    refine accept A f x0 (.inl a0) 330 _ 1 dP0 ⟨rfl, a0, rfl, rfl⟩ (fun _ j => pv _ j) (by norm_num) (by norm_num)
      (has_opened _ _ _ _) (.inl ⟨_, has_opened _ _ _ _, poly_toFn (Nat.lt_one_iff.2 (Nat.le_zero.1 ?_))⟩) _ tb _
      fun r => by rw [tb]; rfl
    unfold p1 Rows1.P1
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => (Polynomial.natDegree_C_mul_le _ _).trans
      ((curve_deg (e := 0) _ (hf j) _ fun i => (Polynomial.natDegree_C (Z0 i)).le).trans (Nat.mul_zero _).le)⟩
  refine ⟨idx, _, _, fun w _ => kap (H A f w), accept A f x1 (.inr a1) 219778 (seq (eW K) a1 0) 340481 dP1 kid t1
    (by norm_num) le_rfl (has_opened _ _ _ _) (.inr ⟨_, has_opened _ _ _ _, poly_toFn ?_⟩) _
    (fun _ => PCDBlocks.tab_some.2 ⟨trivial, zero_add _⟩) _ fun _ => rfl,
    .inr fun _ => ⟨(.inr 0, 0, 0, 0), PCDBlocks.inv_tab.2 ⟨rfl, trivial, congrArg τ (zero_add (H A f (.inr 0, 0, 0, 0)))⟩, fun _ _ e => nomatch e⟩,
    fun _ => rfl⟩
  exact ((rows A (.inr a1)).P1_deg _ hf _).trans_lt (by rw [ge]; norm_num)
/-- every good trace of a statement of level 1 has a child of level 0 on the same message -/
theorem has_child {f x c} (v : (pcd A (Circ1 A)).O.Valid f () x c) (h : x.2.2 = 1) :
    ∃ k ∈ (pcd A (Circ1 A)).kids x c, k.1 = (x.1, x.2.1, 0) := by
  rcases v.1 with ⟨h0, -⟩ | ⟨-, ⟨a, rfl⟩, -⟩
  · exact absurd (h.symm.trans h0) one_ne_zero
  · exact ⟨_, List.mem_singleton.2 rfl, rfl⟩

/-- what unfolding gives here: below an unsimulated claim of level 1 the extractor reads a point whose answer starts
with the message -/
theorem unfolds {q0 q f idx o z ω cl} (u : (pcd A (Circ1 A)).Unf q0 q f id (fun _ => False) ((idx, o, 1), z, ω, cl)) :
    ∃ ω' cl' a, (pcd A (Circ1 A)).ext q0 ω' cl' = some (.inl a) ∧ f (pev (V K) a.1) 0 = o := by
  cases u with
  | sim _ _ _ s => exact s.elim
  | mk c _ v _ _ _ k =>
    obtain ⟨⟨x', z', ω', cl'⟩, m, rfl⟩ := has_child A v rfl
    cases k _ m with
    | sim _ _ _ s => exact s.elim
    | mk c' e v' =>
      rcases v'.1 with ⟨-, a, rfl, h⟩ | ⟨h, -⟩
      · refine ⟨ω', cl', a, e, Eq.trans ?_ h⟩
        have := v'.2 none 0
        rw [pol_val] at this
        simpa [val, rows] using this
      · exact absurd h zero_ne_one

/-! ### the bound at these parameters -/
theorem prod_mass {α β : Type} [Fintype α] [Fintype β] (d : α) (r : β) :
    P (fun p : α × β => p.2 = r ∧ p.1 = d) = 1 / Fintype.card α * P (fun p : α × β => p.2 = r) := by
  have : Nonempty α := ⟨d⟩
  have n : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [P_eq_sum, Fintype.sum_prod_type]
  rw [sum_eq_single d (fun s _ h => by simp [h]) (by simp)]; simp [n]
  field_simp
omit [Field K] in
theorem eta [Nonempty K] (d : Dig K) (r : Co K) :
    P (fun y : Y K => kap y = r ∧ τ y = d) ≤ 1 / Fintype.card (Dig K) * P (fun y : Y K => kap y = r) := by
  let E : Dig K × Co K ≃ Y K := Fin.appendEquiv (α := K) 2 6
  rw [← P_equiv E, ← P_equiv E (fun y => kap y = r)]
  have a : ∀ p : Dig K × Co K, kap (E p) = p.2 := fun p => funext fun i => Fin.append_right ..
  have b : ∀ p : Dig K × Co K, τ (E p) = p.1 := fun p => funext fun i => Fin.append_left ..
  simp only [a, b]
  exact (prod_mass d r).le
theorem nonce {D : Type} [Fintype D] (d : D) : P (fun v : D => v = d) ≤ 1 / Fintype.card D := by
  unfold P
  refine div_le_div_of_nonneg_right (Nat.cast_le_one.2 (card_le_one.2 fun a ha b hb => ?_)) (by positivity)
  exact (of_filter ha).trans (of_filter hb).symm
omit [Field K] in
theorem cardDig (hK : Fintype.card K = 2 ^ 128) : (Fintype.card (Dig K) : ℝ) = 2 ^ 256 := by
  rw [Fintype.card_fun, hK, Fintype.card_fin]; norm_num
omit [Field K] in
/-- points of 32 type bits and ten words, any two of which can be a slot, fit 1312 bits -/
theorem ten_words (hK : Fintype.card K = 2 ^ 128) {T0 : Type} [Fintype T0] (h : Fintype.card T0 ≤ 2 ^ 32) :
    Nonempty (Call T0 (Dig K) Unit 0 5 ↪ (Fin 1312 → Bool)) := by
  refine Function.Embedding.nonempty_of_card_le ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit, Fintype.card_bool, hK, ← pow_mul]
  calc _ ≤ 2 ^ 32 * ((0 + 1) * (2 ^ (128 * 2 * 5) * 1)) := Nat.mul_le_mul_right _ h
    _ = _ := by rw [zero_add, one_mul, mul_one, ← pow_add]
/-- **The page's figure.** For any format whose points fit 1312 bits, any IOP with ε ≤ 2^-128, u, u' ≤ 2^24 - 3 and
rows of density 2^-256, and 2^40 simulated proofs, the failure probability is at most 1/2 up to T = 53·2^121 ≈ 2^126.7. -/
theorem page_level (hK : Fintype.card K = 2 ^ 128) {T0 S S' Ix St Wt Cl Nm : Type} [PartialOrder T0] [Fintype T0] [Fintype S]
    {b s : ℕ} (G : Game (Y K) (Pt K) T0 (Dig K) S (Co K) (Dig K) b s) (hτ : G.τ = τ) (hk : G.kap = kap) (hn : G.nn = id)
    (bits : Call T0 (Dig K) S b s → Fin 1312 → Bool) (hb : Function.Injective bits)
    (O : IOPBlocks K _ (Y K) (T0 × Fin (b+1)) S' (Fin (b+1)) Ix St Wt Cl (Co K) (Pt K)
      (locTotal (F := K) (D := 2048) (dl := 127) (dl' := 23) bits hb (by simp)).ev) (ht) (key : St → Nm → Dig K) (which kids)
    (dat mute hm plain hp) (R : (G.S.scheme _ O ht G.τ G.o key which kids dat mute hm plain hp).Reads) (ok : O.kap = kap)
    (hε : O.ε ≤ 1 / 2 ^ 128)
    (hu : O.u ≤ 2 ^ 24 - 3) (hu' : O.u' ≤ 2 ^ 24 - 3) (hδ0 : 0 ≤ O.δ) (hδ : O.δ ≤ 1 / 2 ^ 256)
    (hT : G.n ≤ 53 * 2 ^ 121) (hN : G.nS ≤ 2 ^ 40) :
    (G.sim (locTotal (F := K) (D := 2048) (dl := 127) (dl' := 23) bits hb (by simp))).Pr
      (fun ω f => ¬ (G.S.scheme _ O ht G.τ G.o key which kids dat mute hm plain hp).Full (G.R _ ω) R f) ≤ 1 / 2 := by
  refine (G.cell_pcd_extraction_full _ O ht key which kids dat mute hm plain hp R (ok.trans hk.symm) (η := 1 / 2 ^ 256)
    (hT.trans (show _ ≤ 2 ^ (127 + 1) - 2 by norm_num)) ((Nat.succ_le_succ hu).trans (show _ ≤ 2 ^ (23 + 1) - 2 by norm_num))
    (hu'.trans (show _ ≤ 2 ^ (23 + 1) - 2 by norm_num)) hδ0 hδ
    (fun d r => by rw [hτ, hk, ← cardDig hK]; exact eta d r) (fun d => by rw [hn, ← cardDig hK]; exact nonce d)).trans ?_
  have a : (G.n : ℝ) ≤ 53 * 2 ^ 121 := by exact_mod_cast hT
  have a' : (G.nS : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  have c : (O.u : ℝ) ≤ 16777213 := by exact_mod_cast hu
  have c' : (O.u' : ℝ) ≤ 16777213 := by exact_mod_cast hu'
  calc _ ≤ (53 * 2 ^ 121 : ℝ) * (1 / 2 ^ 128) + 53 * 2 ^ 121 * ((53 * 2 ^ 121 + 1) / 2 + 16777213 +
        2 ^ 40 * (16777213 + 2)) * (1 / 2 ^ 256) := by
        refine add_le_add ((mul_le_mul_of_nonneg_left hε (by positivity)).trans (by gcongr)) (by gcongr)
    _ ≤ _ := by norm_num
/-- the probes of the prototype's four formats (two and four children, mergeable and final) are within that limit -/
theorem page_probes : ∀ u ∈ [2802 * 2674, 2802 * 2953, 5716 * 2599, 5716 * 2907], u ≤ 2 ^ 24 - 3 := by decide
/-- the adversary with the simulator, in this format -/
def game (n nS : ℕ) (adv : List (Y K × Option (Dig K)) → Pt K ⊕ Spec (Dig K) (Sym K) (Y K) 0 3)
    (al : ∀ h sp, adv h = .inr sp → sp.OK (shape nT)) : Game (Y K) (Pt K) (Ty nT) (Dig K) (Sym K) (Co K) (Dig K) 0 3 :=
  ⟨shape nT, τ, kap, 0, id, n, nS, 0, (.inr 0, 0, 0, 0), 0, adv, al⟩
/-- **No hypothesis left.** For this instance every clause of Theorem 4 holds except with probability 2^-25,
for 2^80 points and 2^40 simulated proofs. -/
theorem extraction (hK : Fintype.card K = 2 ^ 128) {n nS} (adv al) (hT : n ≤ 2 ^ 80) (hN : nS ≤ 2 ^ 40) :
    ((game n nS adv al).sim (Lc A)).Pr (fun ω f => ¬ (pcd A (Circ1 A)).Full ((game n nS adv al).R (Lc A) ω) (reads A _) f)
      ≤ 1 / 2 ^ 25 := by
  have u : (iop A (Circ1 A)).u = 2723842 := by show 2 * (2048 * (g A).e + 1) = _; rw [ge]
  have u' : (iop A (Circ1 A)).u' = 2723842 := u
  have e : (iop A (Circ1 A)).ε ≤ 5447680 / 2 ^ 128 := by
    show max (0:ℝ) (max (((2:ℕ):ℝ) * (((8 - 1 : ℕ):ℝ) * (1 / Fintype.card K)))
      (((2:ℕ):ℝ) * ((2:ℕ):ℝ) * (((2048 * (g A).e : ℕ):ℝ) * (1 / Fintype.card K)))) ≤ _
    rw [ge, hK]; norm_num
  have d : (iop A (Circ1 A)).δ = 1 / (2 ^ 128) ^ 8 := by
    show 1 / (Fintype.card K : ℝ) ^ Fintype.card (Fin 8) = _
    rw [hK, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  refine ((game n nS adv al).cell_pcd_extraction_full (Lc A) (iop A (Circ1 A))
    (fun t (e : t = (ty 0 0, 0)) => e ▸ rfl) _ _ _ _ _ _ _ _ (reads A _) rfl (η := 1 / 2 ^ 256)
    (hT.trans (show _ ≤ 2 ^ (127 + 1) - 2 by norm_num)) (by rw [u]; show _ ≤ 2 ^ (23 + 1) - 2; norm_num)
    (by rw [u']; show _ ≤ 2 ^ (23 + 1) - 2; norm_num) (by rw [d]; positivity) (by rw [d]; norm_num)
    (fun d r => by rw [← cardDig hK]; exact eta d r) (fun d => by rw [← cardDig hK]; exact nonce d)).trans ?_
  rw [u, u']
  have a : (n : ℝ) ≤ 2 ^ 80 := by exact_mod_cast hT
  have a' : (nS : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hN
  show (n : ℝ) * _ + n * ((n + 1) / 2 + _ + nS * _) * _ ≤ _
  calc _ ≤ (2 ^ 80 : ℝ) * (5447680 / 2 ^ 128) + 2 ^ 80 * ((2 ^ 80 + 1) / 2 + (2723842 : ℕ) +
        2 ^ 40 * ((2723842 : ℕ) + 2)) * (1 / 2 ^ 256) := by
        refine add_le_add ((mul_le_mul_of_nonneg_left e (by positivity)).trans (by gcongr)) (by gcongr)
    _ ≤ _ := by norm_num
/-- such a field exists -/
theorem field_exists : ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = 2 ^ 128 ∧ Nonempty (Par K) := by
  have := Fintype.ofFinite (GaloisField 2 128)
  have h : Fintype.card (GaloisField 2 128) = 2 ^ 128 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)
  exact ⟨_, inferInstance, this, h, par h⟩
end
end LowDegreeOracle.CurveInstance
#print axioms LowDegreeOracle.CurveInstance.closed
#print axioms LowDegreeOracle.CurveInstance.silent
#print axioms LowDegreeOracle.CurveInstance.deep
#print axioms LowDegreeOracle.CurveInstance.has_child
#print axioms LowDegreeOracle.CurveInstance.unfolds
#print axioms LowDegreeOracle.CurveInstance.ten_words
#print axioms LowDegreeOracle.CurveInstance.page_level
#print axioms LowDegreeOracle.CurveInstance.page_probes
#print axioms LowDegreeOracle.CurveInstance.extraction
#print axioms LowDegreeOracle.CurveInstance.field_exists
