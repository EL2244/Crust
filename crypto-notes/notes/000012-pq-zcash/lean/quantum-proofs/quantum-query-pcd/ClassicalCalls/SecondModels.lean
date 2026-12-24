import ClassicalCalls.SecondLocator
import CompressedOracle.Models
/-! The second locator of a polynomial oracle. -/
open Finset Classical Module MvPolynomial LowDegreeOracle LowDegreeOracle.Stair.QuantumLocator QueryPcdResults
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K σ A : Type} [Field K] [Fintype K] [Fintype σ] [Fintype A]
/-- The spaces V₁ and V₂ of Lemma 10, and the space V₃ that defines R(Q). -/
structure Room (V V' : Submodule K (MvPolynomial σ K)) (ι n0 : ℕ) where
  (V1 V2 V3 : Submodule K (MvPolynomial σ K))
  [fin1 : FiniteDimensional K V1]
  [fin3 : FiniteDimensional K V3]
  hV : ∀ q ∈ V1, ∀ p ∈ V2, q * p ∈ V
  h4 : ∀ q ∈ V1, ∀ r ∈ V', ∀ t ∈ V3, ∀ w, q * r * (t * eqp K w) ∈ V2
  one : 1 ∈ V1
  N : ℕ
  piv : Piv K (fun w : σ → Bool => pev V1 (pt K w)) ι N
  hN : ∀ U : Submodule K (Dual K V1), finrank K U ≤ n0 → finrank K U ≤ N
  T0 : ℕ
  sys : Sys K (fun w : σ → Bool => pev V3 (pt K w)) (T0 + 1)
attribute [instance] Room.fin1 Room.fin3
namespace Room
variable {V V' : Submodule K (MvPolynomial σ K)} {ι n0 : ℕ} (s : Room V V' ι n0)
def ex (φ : V →ₗ[K] A → K) : MvPolynomial σ K →ₗ[K] A → K := φ ∘ₗ (V.subtype.exists_leftInverse_of_injective V.ker_subtype).choose
lemma ex_eq (φ : V →ₗ[K] A → K) {p} (h : p ∈ V) : ex φ p = φ ⟨p, h⟩ :=
  congrArg φ (LinearMap.congr_fun (V.subtype.exists_leftInverse_of_injective V.ker_subtype).choose_spec ⟨p, h⟩)
def I (Q : Finset (σ → K)) (φ : V →ₗ[K] A → K) : Submodule K s.V1 where
  carrier := {q | ∀ n ∈ s.V2, (∀ z ∈ offCube Q, eval z n = 0) → (∀ v, eval (pt K v) n = 0) → ex φ (q.1 * n) = 0}
  zero_mem' := by simp
  add_mem' a b n hn x y := by simp [add_mul, a n hn x y, b n hn x y]
  smul_mem' c q a n hn x y := by simp [a n hn x y]
def C (W : Submodule K s.V1) : Finset (σ → Bool) :=
  if finrank K W.dualAnnihilator ≤ s.N then s.piv.B W.dualAnnihilator else univ
lemma C_anti {W W' : Submodule K s.V1} (h : W ≤ W') : s.C W' ⊆ s.C W := by
  have := Submodule.dualAnnihilator_anti h
  unfold C
  by_cases a : finrank K W.dualAnnihilator ≤ s.N
  · rw [if_pos a, if_pos ((Submodule.finrank_mono this).trans a)]; exact s.piv.mono _ _ this a
  · rw [if_neg a]; exact subset_univ _
lemma kill {W : Submodule K s.V1} {w} (h : w ∉ s.C W) : ∃ q ∈ W, eval (pt K w) q.1 = 1 := by
  unfold C at h; split_ifs at h with a
  swap; · exact absurd (mem_univ w) h
  have : pev s.V1 (pt K w) ∉ W.dualAnnihilator := fun m => h (s.piv.mem _ w a m)
  rw [Submodule.mem_dualAnnihilator] at this
  push Not at this
  obtain ⟨q, hq, n⟩ := this
  rw [pev_apply] at n
  exact ⟨(eval (pt K w) q.1)⁻¹ • q, W.smul_mem _ hq, by simp [smul_eval, n]⟩
lemma dim (W : Submodule K s.V1) (J : Finset (σ → K)) :
    finrank K (W ⊓ vanV s.V1 J).dualAnnihilator ≤ finrank K W.dualAnnihilator + #J := by
  let L : s.V1 →ₗ[K] (J → K) := LinearMap.pi fun z => pev s.V1 z
  have k : LinearMap.ker L = vanV s.V1 J := by
    ext q; simp only [LinearMap.mem_ker, funext_iff, L, LinearMap.pi_apply, pev_apply, Pi.zero_apply, Subtype.forall]; rfl
  have a := L.finrank_range_add_finrank_ker
  have b : finrank K (LinearMap.range L) ≤ #J := (Submodule.finrank_le _).trans (by simp)
  have c := Submodule.finrank_sup_add_finrank_inf_eq W (vanV s.V1 J)
  have d := (W ⊔ vanV s.V1 J).finrank_le
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have f := Subspace.finrank_add_finrank_dualAnnihilator_eq (W ⊓ vanV s.V1 J)
  rw [k] at a; omega
lemma reads {J} {φ φ' : V →ₗ[K] A → K} (h : Reads J (φ' - φ)) {p} (hp : p ∈ V) (z : ∀ z ∈ J, eval z p = 0) : ex φ' p = ex φ p := by
  rw [ex_eq _ hp, ex_eq _ hp]; exact sub_eq_zero.1 (h ⟨p, hp⟩ z)
lemma neg {J} {φ φ' : V →ₗ[K] A → K} (h : Reads J (φ' - φ)) : Reads J (φ - φ') := fun p z => by
  rw [← neg_sub, LinearMap.neg_apply, h p z, neg_zero]
lemma cube {J : Finset (σ → K)} {p : MvPolynomial σ K} (a : ∀ z ∈ J, eval z p = 0) (b : ∀ v, eval (pt K v) p = 0) :
    ∀ z ∈ J ∪ univ.image (pt K), eval z p = 0 := fun z hz => (mem_union.1 hz).elim (a z) fun m => by
  obtain ⟨v, -, rfl⟩ := mem_image.1 m; exact b v
lemma IJ_eq (Q) {J} {φ φ' : V →ₗ[K] A → K} (h : Reads (J ∪ univ.image (pt K)) (φ' - φ)) :
    s.I Q φ ⊓ vanV s.V1 J = s.I Q φ' ⊓ vanV s.V1 J := by
  have k : ∀ {φ φ' : V →ₗ[K] A → K}, Reads (J ∪ univ.image (pt K)) (φ' - φ) → s.I Q φ ⊓ vanV s.V1 J ≤ s.I Q φ' ⊓ vanV s.V1 J :=
    fun h q hq => ⟨fun n hn x y => (reads h (s.hV _ q.2 n hn) (cube (fun z hz => by rw [map_mul, hq.2 z hz, zero_mul])
      fun v => by rw [map_mul, y v, mul_zero])).trans (hq.1 n hn x y), hq.2⟩
  exact le_antisymm (k h) (k (neg h))
lemma off_or {Q : Finset (σ → K)} {p : MvPolynomial σ K} (a : ∀ z ∈ offCube Q, eval z p = 0)
    (b : ∀ v, pt K v ∈ Q → eval (pt K v) p = 0) : ∀ z ∈ Q, eval z p = 0 := fun z hz => by
  by_cases o : ∀ v, pt K v ≠ z
  · exact a z (mem_filter.2 ⟨hz, o⟩)
  · push Not at o; obtain ⟨v, rfl⟩ := o; exact b v hz
lemma I_eq {Q J} (sub : J ⊆ Q) {φ φ' : V →ₗ[K] A → K} (h : Reads (J ∪ univ.image (pt K)) (φ' - φ)) : s.I Q φ = s.I Q φ' := by
  have k : ∀ {φ φ' : V →ₗ[K] A → K}, Reads (J ∪ univ.image (pt K)) (φ' - φ) → s.I Q φ ≤ s.I Q φ' :=
    fun h q hq n hn x y => (reads h (s.hV _ q.2 n hn) (cube (fun z hz => by
      rw [map_mul, off_or x (fun v _ => y v) z (sub hz), mul_zero]) fun v => by rw [map_mul, y v, mul_zero])).trans (hq n hn x y)
  exact le_antisymm (k h) (k (neg h))
lemma I_mono {Q Q'} (sub : Q ⊆ Q') (φ : V →ₗ[K] A → K) : s.I Q φ ≤ s.I Q' φ :=
  fun _ hq n hn x y => hq n hn (fun z hz => x z (filter_subset_filter _ sub hz)) y
/-- p stands for eq_w and is blind to Q -/
def Ind (Q : Finset (σ → K)) (w : σ → Bool) (p : MvPolynomial σ K) : Prop :=
  p ∈ s.V2 ∧ (∀ z ∈ offCube Q, eval z p = 0) ∧ ∀ v, eval (pt K v) p = if v = w then 1 else 0
def psi (Q : Finset (σ → K)) (φ : V →ₗ[K] A → K) (w : σ → Bool) : A → K :=
  if h : ∃ x : s.V1 × MvPolynomial σ K, x.1 ∈ s.I Q φ ∧ eval (pt K w) x.1.1 = 1 ∧ s.Ind Q w x.2 then ex φ (h.choose.1.1 * h.choose.2) else 0
lemma swap {Q w p p'} {φ : V →ₗ[K] A → K} {q} (hq : q ∈ s.I Q φ) (a : s.Ind Q w p) (b : s.Ind Q w p') : ex φ (q.1 * p) = ex φ (q.1 * p') := by
  have := hq _ (sub_mem a.1 b.1) (fun z hz => by rw [map_sub, a.2.1 z hz, b.2.1 z hz, sub_zero])
    fun v => by rw [map_sub, a.2.2, b.2.2, sub_self]
  rwa [mul_sub, map_sub, sub_eq_zero] at this
lemma ind {Q w} (hw : w ∉ locR s.V3 (pt K) Q) : pt K w ∉ Q ∧ ∃ e, (∀ z ∈ offCube Q, eval z e = 0) ∧ (∀ v, v ≠ w → eval (pt K v) e = 0) ∧
    ∀ q ∈ s.V1, ∀ r ∈ V', eval (pt K w) q = 1 → eval (pt K w) r = 1 → s.Ind Q w (q * r * e) := by
  obtain ⟨o, t, ht, t1, t0⟩ := locR_kill _ hw
  have z : ∀ z ∈ offCube Q, eval z (t * eqp K w) = 0 := fun z hz => by simp [t0 z (mem_filter.1 hz).1 (mem_filter.1 hz).2]
  refine ⟨o, t * eqp K w, z, fun v n => by simp [eval_eqp, n], fun q hq r hr q1 r1 => ⟨s.h4 q hq r hr t ht w,
    fun x hx => by rw [map_mul, z x hx, mul_zero], fun v => ?_⟩⟩
  by_cases e : v = w <;> simp [eval_eqp, e, q1, r1, t1]
lemma psi_eq (one : 1 ∈ V') {Q w p} {φ : V →ₗ[K] A → K} {q} (hw : w ∉ locR s.V3 (pt K) Q) (hq : q ∈ s.I Q φ)
    (q1 : eval (pt K w) q.1 = 1) (a : s.Ind Q w p) : s.psi Q φ w = ex φ (q.1 * p) := by
  have h : ∃ x : s.V1 × MvPolynomial σ K, x.1 ∈ s.I Q φ ∧ eval (pt K w) x.1.1 = 1 ∧ s.Ind Q w x.2 := ⟨(q, p), hq, q1, a⟩
  obtain ⟨b1, b2, b3⟩ := h.choose_spec
  obtain ⟨-, e, -, -, k⟩ := s.ind hw
  rw [psi, dif_pos h, s.swap b1 b3 (k q.1 q.2 1 one q1 (by simp)), s.swap hq a (k _ h.choose.1.2 1 one b2 (by simp))]
  congr 1; ring
def chr' (θ : AddChar K ℂ) (u : A → K) : AddChar (A → K) ℂ where
  toFun y := θ (∑ j, y j * u j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [add_mul, sum_add_distrib, AddChar.map_add_eq_mul]
variable [FiniteDimensional K V]
lemma lift (θ : AddChar K ℂ) {J w} {p} (hp : p ∈ V) (p0 : ∀ z ∈ J, eval z p = 0) (p1 : ∀ v, eval (pt K v) p = if v = w then 1 else 0)
    (y : A → K) (φ φ' : V →ₗ[K] A → K) : ∃ g ∈ vanF V J, rF V g = @Pi.single _ (fun _ => A → K) _ (fun a b => propDecidable (a = b)) w y ∧
      chF θ φ g = chr' θ (ex φ p) y ∧ chF θ φ' g = chr' θ (ex φ' p) y := by
  have ev : ∀ z j, orc K V A (fun j => y j • (⟨p, hp⟩ : V)) (pev V z) j = y j * eval z p := fun z j => by
    rw [← orc_eval, LinearEquiv.symm_apply_apply]; simp [smul_eval]
  have ch : ∀ φ : V →ₗ[K] A → K, chF θ φ (orc K V A fun j => y j • (⟨p, hp⟩ : V)) = chr' θ (ex φ p) y := fun φ => by
    rw [ex_eq _ hp]
    simp only [chF, chr, chr', AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, AddChar.coe_mk, map_smul, Pi.smul_apply, smul_eq_mul]
  generalize orc K V A (fun j => y j • (⟨p, hp⟩ : V)) = g at ev ch
  have vz : ∀ z ∈ J, g (pev V z) = 0 := fun z hz => funext fun j => by rw [ev, p0 z hz, mul_zero]; rfl
  refine ⟨g, vz, funext fun v => funext fun j => ?_, ch φ, ch φ'⟩
  refine (ev (pt K v) j).trans ?_
  rw [p1]; by_cases x : v = w
  · subst x; simp
  · simp [x]
variable [FiniteDimensional K V'] {B : (V →ₗ[K] A → K) → Finset (σ → Bool)} {ψ : (V →ₗ[K] A → K) → (σ → Bool) → A → K}
  (h : Locates (Z := A → K) V V' ι n0 B ψ) (one : 1 ∈ V') {θ : AddChar K ℂ} (hθ : θ ≠ 1) (i1 : 1 ≤ ι)
def second : Second (polyPic h one hθ i1) where
  van0 g z hz := absurd hz (notMem_empty z)
  T0 := s.T0
  R := locR s.V3 (pt K)
  R_mono _ _ := locR_mono _
  R_card Q a := locR_card _ pt_inj s.sys Q (by omega)
  B Q c := s.C (s.I Q c.1)
  s Q c w := chr' θ (s.psi Q c.1 w)
  start Q := by
    have e : s.I Q (0 : V →ₗ[K] A → K) = ⊤ := eq_top_iff.2 fun q _ n _ _ _ => rfl
    refine ⟨?_, fun w y => ?_⟩
    · show s.C (s.I Q 0) = ∅
      rw [e, C, Submodule.dualAnnihilator_top, finrank_bot, if_pos (Nat.zero_le _), s.piv.bot]
    · show chr' θ (s.psi Q 0 w) y = 1
      have : s.psi Q (0 : V →ₗ[K] A → K) w = 0 := by unfold psi; split_ifs <;> rfl
      simp [this, chr']
  Bp Q J c := if J ⊆ Q then s.C (s.I Q c.1) else s.C (s.I Q c.1 ⊓ vanV s.V1 J)
  sub Q J c := by
    split_ifs
    exacts [subset_rfl, s.C_anti inf_le_left]
  Bp_eq Q J c c' n := by
    split_ifs with a
    · rw [s.I_eq a (near hθ n)]
    · rw [s.IJ_eq Q (near hθ n)]
  Bp_call Q J c a := if_pos a
  few Q J j c c' := fun ⟨S, rs, t⟩ l n => by
    suffices k : #((if J ⊆ Q then s.C (s.I Q c'.1) else s.C (s.I Q c'.1 ⊓ vanV s.V1 J)) \ s.C (s.I Q c'.1)) ≤ ι * #J by
      rw [polyPic_iota]; convert k
    split_ifs
    · simp
    have l : j + #J ≤ n0 := l
    have d : finrank K (s.I Q c'.1 ⊓ vanV s.V1 J).dualAnnihilator ≤ s.N := s.hN _ (by
      rw [← s.IJ_eq Q (near hθ n)]
      have a := s.dim ⊤ (offCube S)
      have b := s.dim (⊤ ⊓ vanV s.V1 (offCube S)) J
      rw [Submodule.dualAnnihilator_top, finrank_bot] at a
      refine (Submodule.finrank_mono (Submodule.dualAnnihilator_anti (inf_le_inf_right _ fun q hq n hn _ y => ?_))).trans
        (b.trans (by omega))
      rw [ex_eq _ (s.hV _ q.2 n hn)]
      exact rs _ (off_or (fun z hz => by rw [map_mul, hq.2 z hz, zero_mul]) fun v _ => by rw [map_mul, y v, mul_zero]))
    have le := Submodule.dualAnnihilator_anti (inf_le_left : s.I Q c'.1 ⊓ vanV s.V1 J ≤ _)
    rw [card_sdiff_of_subset (s.C_anti inf_le_left), C, C, if_pos d, if_pos ((Submodule.finrank_mono le).trans d)]
    have g := s.piv.grow _ _ le
    have := Nat.mul_le_mul_left ι (s.dim (s.I Q c'.1) J)
    rw [mul_add] at this
    omega
  loc Q J c c' n w hw hb y := by
    obtain ⟨o, e, e0, e1, k⟩ := s.ind hw
    have i := k 1 s.one 1 one (by simp) (by simp)
    rw [one_mul, one_mul] at i
    have fin : ∀ q : s.V1, q ∈ s.I Q c.1 → q ∈ s.I Q c'.1 → eval (pt K w) q.1 = 1 → (∀ z ∈ J, eval z (q.1 * e) = 0) → _ :=
      fun q a a' q1 z => by
        have := lift θ (s.hV _ q.2 e i.1) z (w := w) (fun v => by rw [map_mul, i.2.2]; split_ifs with x <;> simp [x, q1]) y c.1 c'.1
        rw [← s.psi_eq one hw a q1 i, ← s.psi_eq one hw a' q1 i] at this
        exact this
    split_ifs at hb with a
    · obtain ⟨q, hq, q1⟩ := s.kill hb
      exact fin q hq (s.I_eq a (near hθ n) ▸ hq) q1 fun z hz => by
        rw [map_mul, off_or e0 (fun v m => e1 v fun x => o (x ▸ m)) z (a hz), mul_zero]
    · obtain ⟨q, hq, q1⟩ := s.kill hb
      exact fin q hq.1 (s.IJ_eq Q (near hθ n) ▸ hq).1 q1 fun z hz => by rw [map_mul, hq.2 z hz, zero_mul]
  far Q J c c' n w hw hr b b' y := by
    obtain ⟨-, e, -, e1, k⟩ := s.ind hw
    obtain ⟨o, r, rV, r1, r0⟩ := locR_kill _ hr
    obtain ⟨q, hq, q1⟩ := s.kill b
    obtain ⟨q', hq', q1'⟩ := s.kill b'
    have i := k q.1 q.2 r rV q1 r1
    have i' := k q'.1 q'.2 r rV q1' r1
    have := lift θ (J := J) (s.hV _ q.2 _ i'.1) (off_or (fun z hz => by simp [r0 z (mem_filter.1 hz).1 (mem_filter.1 hz).2])
      fun v m => by simp [e1 v fun x => o (x ▸ m)]) (w := w) (fun v => by rw [map_mul, i'.2.2]; split_ifs with x <;> simp [x, q1]) y c.1 c'.1
    rw [← s.psi_eq one hw hq q1 i', show q.1 * (q'.1 * r * e) = q'.1 * (q.1 * r * e) by ring, ← s.psi_eq one hw hq' q1' i] at this
    exact this
  anti Q Q' c a := s.C_anti (s.I_mono a _)
  s_eq Q Q' c w a hw b := by
    obtain ⟨-, e, -, -, k⟩ := s.ind hw
    obtain ⟨q, hq, q1⟩ := s.kill b
    have i := k 1 s.one 1 one (by simp) (by simp)
    rw [s.psi_eq one hw (s.I_mono a _ hq) q1 i, s.psi_eq one (fun m => hw (locR_mono _ a m)) hq q1
      ⟨i.1, fun z hz => i.2.1 z (filter_subset_filter _ a hz), i.2.2⟩]
end Room
variable (K σ A)
def roomInd {d : ℕ} (hd : 5 ≤ d) (n0 T0 : ℕ) : Room (restrictDegree σ K d) (restrictDegree σ K 1) 1 n0 :=
  letI := LinearOrder.lift' _ (Fintype.equivFin (σ → Bool)).injective
  { V1 := restrictDegree σ K 1
    V2 := restrictDegree σ K (d - 1)
    V3 := restrictDegree σ K 1
    hV := (setInd K σ d (by omega)).hV
    h4 := fun q hq r hr t ht w => mem_indiv.2 fun i => by
      have := mem_indiv.1 hq i; have := mem_indiv.1 hr i; have := mem_indiv.1 ht i
      have := mem_indiv.1 (eqp_mem (F := K) w le_rfl) i
      have := degreeOf_mul_le i q r; have := degreeOf_mul_le i t (eqp K w)
      exact (degreeOf_mul_le _ _ _).trans (by omega)
    one := mem_indiv.2 fun i => by simp
    N := finrank K (Dual K (restrictDegree σ K 1))
    piv := pivLead (sys_indiv le_rfl) _
    hN := fun U _ => U.finrank_le
    T0 := T0
    sys := sys_indiv le_rfl _ }
def roomTot {D δ δ' δ'' n0 : ℕ} (hD : Fintype.card σ + 2 * δ + δ' + δ'' ≤ D) (hn : 2 * n0 < 2 ^ δ) :
    Room (restrictTotalDegree σ K D) (restrictTotalDegree σ K δ') 2 n0 :=
  letI := LinearOrder.lift' _ (Fintype.equivFin (σ → Bool)).injective
  { V1 := restrictTotalDegree σ K δ
    V2 := restrictTotalDegree σ K (D - δ)
    V3 := restrictTotalDegree σ K δ''
    hV := (setTot K σ D δ δ' (by omega)).hV
    h4 := fun q hq r hr t ht w => by
      rw [mem_restrictTotalDegree] at *
      have := td_eqp (F := K) w
      have := totalDegree_mul q r; have := totalDegree_mul t (eqp K w)
      exact (totalDegree_mul _ _).trans (by omega)
    one := (mem_restrictTotalDegree _ _ _).2 (by simp)
    N := n0
    piv := pivMarg (sys_total δ) (by rw [pow_succ]; omega)
    hN := fun _ a => a
    T0 := 2 ^ (δ'' + 1) - 2
    sys := (sys_total δ'').mono (by have : 0 < 2 ^ δ'' := by positivity
                                    rw [pow_succ]; omega) }
/-- individual degree d ≥ 5, any number T0 of called points -/
def secondInd {d : ℕ} (hd : 5 ≤ d) (n0 T0 : ℕ) : Second (picInd K σ A (d := d) (by omega) n0) := (roomInd K σ hd n0 T0).second _ _ _ _
/-- total degree D ≥ m + 2δ + δ' + δ'', and up to 2^(δ''+1) - 2 called points -/
def secondTot {D δ δ' δ'' n0 : ℕ} (hD : Fintype.card σ + 2 * δ + δ' + δ'' ≤ D) (hn : 2 * n0 < 2 ^ δ) :
    Second (picTot K σ A (D := D) (δ := δ) (δ' := δ') (by omega) hn) := (roomTot K σ hD hn).second _ _ _ _
theorem secondInd_T0 {d : ℕ} (hd : 5 ≤ d) (n0 T0 : ℕ) : (secondInd K σ A hd n0 T0).T0 = T0 := rfl
theorem secondTot_T0 {D δ δ' δ'' n0 : ℕ} (hD : Fintype.card σ + 2 * δ + δ' + δ'' ≤ D) (hn : 2 * n0 < 2 ^ δ) :
    (secondTot K σ A hD hn).T0 = 2 ^ (δ'' + 1) - 2 := rfl
end QueryPcd
