import IncrementalProofs.ProofFormats
import IncrementalProofs.ConcreteStreamability
import IncrementalProofs.SmallClaims
/-! The composed theorems for the chosen protocol and parameters, no hypothesis left. -/
open Classical MeasureTheory
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {n s : ℕ}
abbrev Ckt (n s : ℕ) := {C : Circ n s // Function.Injective C.out}
/-- the next Boolean configuration -/
def Circ.FB (C : Circ n s) (c : Fin s → Bool) : Fin s → Bool :=
  C.gates (fun a b => !(a && b)) fun i => c (C.out i)
def delS (k lam l : ℕ) : ℕ :=
  (2 * l ^ 2 + 2) * Nat.clog 2 (Nat.clog 2 (4 * k)) + Nat.clog 2 (l * lam) + 5
/-- R_j at level bound l -/
def parR (k lam l j : ℕ) : ℕ :=
  2 * 4 ^ j * (l ^ 2 + 2) * (bits lam j + 2) + delS k lam l * (bits lam j + 1)
theorem parR_mono (k lam : ℕ) {l l' j j' : ℕ} (h : l ≤ l') (h' : j ≤ j') :
    parR k lam l j ≤ parR k lam l' j' := by
  have := Nat.clog_mono_right 2 (Nat.mul_le_mul_right lam h)
  simp only [parR, delS, bits_eq]; gcongr

/-- k, lam and for each level bound l a field K_l with elements g_1..g_m -/
structure Par where
  (k lam : ℕ)
  hk : 6 ≤ k
  hlam : 1 ≤ lam
  K : ℕ → Type
  [fld : ∀ l, Field (K l)]
  [fin : ∀ l, Fintype (K l)]
  [alg : ∀ l, Algebra (ZMod 2) (K l)]
  [chr : ∀ l, CharP (K l) 2]
  g : ∀ l, ℕ → K l
  hg : ∀ l, LinearIndependent (ZMod 2) fun i : Fin (l * lam) => g l i
  hK : ∀ l, 2 ^ k * (parD k lam l + 2 ^ parLg k lam l + 2) ≤ Fintype.card (K l)
attribute [instance] Par.fld Par.fin Par.alg Par.chr

/-- non-vacuity: K_l = GF(2^M) for every k ≥ 6, lam ≥ 1 and every large enough M(l) -/
theorem par_exists {k lam : ℕ} (hk : 6 ≤ k) (hlam : 1 ≤ lam) (M : ℕ → ℕ) (h0 : ∀ l, M l ≠ 0)
    (h1 : ∀ l, l * lam ≤ M l) (h2 : ∀ l, 2 ^ k * (parD k lam l + 2 ^ parLg k lam l + 2) ≤ 2 ^ M l) :
    ∃ P : Par, P.k = k ∧ P.lam = lam ∧ P.K = fun l => GaloisField 2 (M l) := by
  let _ := fun l => Fintype.ofFinite (GaloisField 2 (M l))
  choose g hg hK using fun l => field_exists (h0 l) (h1 l) (h2 l)
  exact ⟨{ k := k, lam := lam, hk := hk, hlam := hlam, K := _, g := g, hg := hg, hK := hK },
    rfl, rfl, rfl⟩

namespace Par
variable (P : Par)
theorem card (l) : 2 ^ P.k * 2 ≤ Fintype.card (P.K l) :=
  (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (P.hK l)
theorem card3 (l) : 2 < Fintype.card (P.K l) := by
  have := P.card l
  have : 2 ^ 1 ≤ 2 ^ P.k := Nat.pow_le_pow_right (by norm_num) (by have := P.hk; omega)
  omega
theorem eps2 (l) : (2:ℝ) / Fintype.card (P.K l) ≤ (1/2) ^ P.k := by
  have h : ((2:ℝ) ^ P.k * 2) ≤ Fintype.card (P.K l) := by exact_mod_cast P.card l
  rw [one_div, inv_pow, div_le_iff₀ (lt_of_lt_of_le (by positivity) h), le_inv_mul_iff₀ (by positivity)]
  exact h
theorem eps1 : ((1:ℝ)/2) ^ P.k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by have := P.hk; omega)
theorem FK_iter (l) (C : Circ n s) (t : ℕ) (c) :
    C.FK^[t] (bv c : Fin s → P.K l) = bv (C.FB^[t] c) :=
  (Function.Semiconj.iterate_right (f := (bv : _ → Fin s → P.K l)) (ga := C.FB) (gb := C.FK)
    (fun c => (C.FK_bool (bv c) (fun i => c (C.out i)) rfl).1.symm) t c).symm
theorem bv_inj (l) : Function.Injective (bv : (Fin s → Bool) → Fin s → P.K l) := fun a b h =>
  funext fun i => by have := congrFun h i; unfold bv at this; cases ha : a i <;> cases hb : b i <;> simp_all

variable [NeZero s]
/-- w = 2^a* (L+1) s -/
noncomputable def w (l s : ℕ) : ℕ := 2 ^ ((parA P.k P.lam l + 1) * P.lam) * ((2 ^ P.lam + 1) * s)
theorem szH (C : Circ n s) (l) :
    (sysI P.k P.lam l (P.g l) C).SzH (Le (Fintype.card (P.K l)) (P.w l s)) := by
  have hs := NeZero.pos s
  obtain ⟨b1, -, b3⟩ := par_bounds l P.hk P.hlam
  have hL : 2 ^ 1 ≤ 2 ^ P.lam := Nat.pow_le_pow_right (by norm_num) P.hlam
  have hq : 0 < Fintype.card (P.K l) := Fintype.card_pos
  have k1 : Le (Fintype.card (P.K l)) 1 (P.K l) := ⟨inferInstance, by simp⟩
  have k2 := k1.fn (Fin s)
  have h3 : 3 * s ≤ (2 ^ P.lam + 1) * s := Nat.mul_le_mul_right _ (by omega)
  have key : ∀ (ι : Type) [Fintype ι] {M}, Le (Fintype.card (P.K l)) ((2 ^ P.lam + 1) * s) M →
      Fintype.card ι ≤ 2 ^ ((parA P.k P.lam l + 1) * P.lam) → Le (Fintype.card (P.K l)) (P.w l s) M ∧
      Le (Fintype.card (P.K l)) (P.w l s) (ι → M) := fun ι _ M h hι =>
    ⟨h.mono hq (Nat.le_mul_of_pos_left _ (by positivity)), (h.fn ι).mono hq (Nat.mul_le_mul_right _ hι)⟩
  have mv := (k2.fn (Fin (2 ^ P.lam + 1))).mono hq (w' := (2 ^ P.lam + 1) * s) (by simp)
  have hD : Fintype.card (Fin (parD P.k P.lam l + 2)) ≤ _ := (Fintype.card_fin _).trans_le b3
  refine ⟨key _ ((k1.prod (k2.prod k2)).mono hq (by simp; omega)) hD,
    key _ ((k2.prod k2).mono hq (by simp; omega)) hD, key _ mv hD,
    (key Unit ((k2.fn (Fin 3)).mono hq (by simpa using h3)) Nat.one_le_two_pow).1,
    fun a ha => (key _ mv ?_).2, (key _ mv ?_).2, ((mv.fn _).fn _).mono hq ?_⟩
  · refine (Fintype.card_congr (eB Bool P.lam a)).trans_le ?_
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, bits_eq]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ ha)
  · exact (Fintype.card_fin _).trans_le ((Nat.le_mul_of_pos_left _ (by positivity)).trans b1.le)
  · rw [← mul_assoc]
    refine Nat.mul_le_mul_right _ (le_trans (le_of_eq ?_) b1.le)
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rfl
/-- extra wires of a layer: 3w + (L+1) 2^a* poly(M); also the bound on the products in a layer -/
noncomputable def wid (l s : ℕ) : ℕ := P.w l s + (2 * P.w l s + parSz (P.K l) P.k P.lam l l)
theorem qt_sp (C : Circ n s) (l) {B} (h : 3 * s ≤ B) : SP (P.K l) B (C.qt (K := P.K l)) := by
  let a : _ × (Fin s → P.K l) × (Fin s → P.K l) →ₗ[P.K l] P.K l := LinearMap.fst _ _ _
  let v : Fin s → P.K l × (Fin s → P.K l) × (Fin s → P.K l) →ₗ[P.K l] P.K l := fun g =>
    LinearMap.proj g ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _
  let w : Fin s → Bool → P.K l × (Fin s → P.K l) × (Fin s → P.K l) →ₗ[P.K l] P.K l := fun g b =>
    Sum.elim (fun i => LinearMap.proj (C.out i) ∘ₗ LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _)
      (fun g' => v g') (C.inp g b)
  have hw : ∀ g b x, w g b x = C.wire (fun i => x.2.1 (C.out i)) x.2.2 g b := fun g b x => by
    simp only [w, Circ.wire]; cases C.inp g b <;> rfl
  refine ⟨Fin 3 × Fin s, inferInstance, fun i x => ![a, a, w i.2 false] i.1 x * ![v i.2, a, w i.2 true] i.1 x,
    fun i => Pi.single i.2 1, 0, by simpa using h, fun i => ⟨![a, a, w i.2 false] i.1, ![v i.2, a, w i.2 true] i.1,
      0, 0, fun x => by rw [add_zero, add_zero]⟩, fun x => funext fun g => ?_⟩
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.sum_apply, Pi.single_apply, hw, Circ.qt, a, v]

noncomputable def root (C : Circ n s) (l : ℕ) : Qr.Root (P.K l) ((1/2) ^ P.k) P.lam C.FB
    (fun c => ((bv c, bv (C.FB c)) : (Fin s → P.K l) × (Fin s → P.K l)))
    (bits P.lam l) (P.wid l s) l (delS P.k P.lam l)
    (fun j => 2 * 4 ^ j * (l ^ 2 + 2) * (bits P.lam j + 2)) where
  rt j Γ c c' := (sysI P.k P.lam l (P.g l) C).rootT j Γ (bv c, bv c')
  tight j hj Γ c c' := by
    have := Sys.rootT_tight (sysI_hyp P.hk P.hlam (P.hg l) (P.hK l) C) hj Γ (bv c, bv c')
    simp only [show (sysI P.k P.lam l (P.g l) C).F = C.FK from rfl, FK_iter, (P.bv_inj l).eq_iff] at this
    simp only [← Function.iterate_succ_apply' C.FB]
    exact this
  fam j hj p hp w := by
    have hz := P.szH C l
    have := (sysI_famX P.hk P.hlam (P.hg l) (P.hK l) C hj (fun c : Fin s → Bool => bv c) w).sz
      fun _ => (Sys.bs_batch hz _ _ _ _ _ _).bind fun _ => .check trivial
    simp only [FK_iter, Function.iterate_succ_apply' C.FB] at this
    have hb := bits_mono (lam := P.lam) hj
    refine this.mono (fun M x h => Qr.strm_qcls (r0 := fun c => ((1 : P.K l), bv c, bv (C.FB c)))
      (P.card3 l) ⟨inferInstance, ?_⟩ C.qt_quad (P.qt_sp C l ?_) hj ⟨?_, ?_⟩ hb ?_
      (le_add_left (le_add_left ?_)) p hp M x
      ⟨h.1, h.2.mono Fintype.card_pos (Nat.le_add_right _ _)⟩) fun _ => id
    · exact ((Nat.card_le_card_of_surjective _ Prod.fst_surjective).trans hz.b.1.2).trans
        (Nat.pow_le_pow_right Fintype.card_pos (Nat.le_add_right _ _))
    · have : s ≤ P.w l s := (Nat.le_mul_of_pos_left _ (by positivity)).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
      omega
    · unfold parNK; positivity
    · have hs := NeZero.pos s
      have : (2 ^ P.lam + 1) * parNK P.k P.lam l * (3 * s) = 3 * P.w l s := by
        rw [parNK, Par.w, bits_eq]; ring
      refine (Nat.mul_le_mul_left _ (show _ ≤ 3 * s by simp; omega)).trans ?_
      rw [this]; omega
    · have := Nat.clog_mono_right 2 hb
      rw [bits_eq _ l] at this; rw [delS, cI]; omega
    · unfold parSz; gcongr
  cnt j hj Γ c c' := (Sys.root_cnt (S := sysI P.k P.lam l (P.g l) C) hj _ _).mono le_rfl
    (Nat.le_mul_of_pos_left _ two_pos)

noncomputable def lvl (C : Ckt n s) (l : ℕ) := Qr.lvl (P.root C.1 l) (P.card3 l) (P.eps2 l)
noncomputable def ini (C : Ckt n s) (z : Fin n → Bool) : Fin s → Bool :=
  Function.extend C.1.out z fun _ => false

/-- P sends c'; V checks z = out(c'); Pf_l with the empty query -/
noncomputable def protS (C : Ckt n s) (l : ℕ) (z0 z : Fin n → Bool) : Frag Unit :=
  msg (Fin s → Bool) fun c' => check (z = fun i => c' (C.1.out i))
    (Qr.pf (P.root C.1 l) l (ini C z0) (Qr.syn P.lam).emp c' 0)
theorem step_prot_tight (C : Ckt n s) (l : ℕ) (z0 z : Fin n → Bool) :
    TightAt ((1/2) ^ P.k) (P.protS C l z0 z) (z = C.1.fB^[(2 ^ P.lam) ^ l] z0) (fun _ => True) ∧
    Cnt (P.protS C l z0 z) (parR P.k P.lam l l + 1) (2 * parR P.k P.lam l l) := by
  have hw := (P.lvl C l).wf_emp
  have ht := fun c' => Qr.pf_tight (P.root C.1 l) (P.card3 l) (P.eps2 l) (c := ini C z0) (c' := c')
    (y := 0) hw
  have e : ∀ t, (fun i => (C.1.FB^[t] (ini C z0)) (C.1.out i)) = C.1.fB^[t] z0 := by
    intro t; induction t with
    | zero => exact funext fun i => C.2.extend_apply z0 (fun _ => false) i
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  refine ⟨⟨fun h => ⟨_, ok_check.2 ⟨h.trans (e _).symm, (ht _).1 ⟨rfl, ?_⟩⟩, fun c' hc =>
    dm_check.2 fun _ => (ht c').2 fun x => hc x.1⟩, fun h c' => dm_check.2 fun hz =>
    (ht c').2 fun x => h (by rw [hz, x.1, e])⟩, .msg' fun _ => .check (Qr.pf_cnt _ hw)⟩
  exact (Qr.ans_off (P.card3 l) (by simp [Qr.syn])).symm

/-- so any prover gets a false z, or a message that is not prescribed, accepted with probability ≤ 2Rε -/
theorem step_prot_error (C : Ckt n s) (l : ℕ) (z0 z : Fin n → Bool) (σ : Strat (P.protS C l z0 z)) :
    pr _ σ (fun τ => res _ τ = some () ∧ (¬ z = C.1.fB^[(2 ^ P.lam) ^ l] z0 ∨
      ¬ Pres ((1/2) ^ P.k) (fun _ => True) (fun _ => ¬ True) _ τ))
      ≤ (2 * parR P.k P.lam l l : ℕ) * (1/2) ^ P.k :=
  tight_interactive (by positivity) (P.step_prot_tight C l z0 z).1 (P.step_prot_tight C l z0 z).2.coins σ
/-- every message of the root, so of protS, fits in w field elements -/
theorem root_sz (C : Circ n s) (l j Γ c c') :
    Sz (Le (Fintype.card (P.K l)) (P.w l s)) ((P.root C l).rt j Γ c c') :=
  (Sys.bs_batch (P.szH C l) _ _ _ _ _ _).bind fun _ => .check trivial
theorem step_prot_size (C : Ckt n s) (l z0 z) :
    Sz (Le (Fintype.card (P.K l)) (P.w l s)) (P.protS C l z0 z) := by
  refine ⟨⟨inferInstance, ?_⟩, fun _ => .check (.check (P.root_sz _ _ _ _ _ _))⟩
  have := (P.szH C.1 l).b.1
  have _ := this.1
  exact (Nat.card_le_card_of_injective (fun c => ((bv c, 0) : _ × (Fin s → P.K l)))
    fun a b h => P.bv_inj l (Prod.mk.inj h).1).trans this.2

/-- the oracle is on bit strings, with len y answer bits at y; enc encodes (statement, prefix) -/
structure Enc (n s : ℕ) [NeZero s] where
  enc : (Σ X, (protG (P.lvl (n := n) (s := s)) X).fr.Node) ↪ List Bool
  len : List Bool → ℕ
  dec : ∀ X x, (Fin (len (enc ⟨X, x⟩)) → Bool) ≃ (protG P.lvl X).fr.Coin x
abbrev Enc.Ω {P : Par} (E : P.Enc n s) (y : List Bool) := Fin (E.len y) → Bool
theorem enc_exists : Nonempty (P.Enc n s) := by
  have : Countable (Circ n s) := Function.Injective.countable (f := fun C => (C.out, C.inp))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)
  have := dom_count (P.lvl (n := n) (s := s)) fun _ _ _ => Qr.wf_count
  obtain ⟨e, he⟩ := exists_injective_nat (Σ X, (protG (P.lvl (n := n) (s := s)) X).fr.Node)
  have hi := (List.replicate_left_injective true).comp he
  have hm : ∀ l (M : Type) [AddCommGroup M] [Module (P.K l) M] [Module.Finite (P.K l) M],
      ∃ b, Nat.card M = 2 ^ b := fun l M _ _ _ => by
    obtain ⟨b, -, hb⟩ := FiniteField.card (P.K l) 2
    exact ⟨_, by rw [Module.natCard_eq_pow_finrank (K := P.K l), Nat.card_eq_fintype_card, hb, ← pow_mul]⟩
  have h2 : ∀ y : Σ X, (protG (P.lvl (n := n) (s := s)) X).fr.Node,
      ∃ b, Nat.card ((protG P.lvl y.1).fr.Coin y.2) = 2 ^ b := fun ⟨X, x⟩ => by
    refine Cz.node (p := fun C => ∃ b, Nat.card C = 2 ^ b) _ x ?_
    have hr : ∀ Γ, Cz (fun C => ∃ b, Nat.card C = 2 ^ b) ((P.root X.F.1 X.J).rt (X.j+1) Γ X.c X.c') :=
      fun _ => (Sys.bz_batch (S := sysI P.k P.lam X.J (P.g _) X.F.1) ⟨hm X.J (P.K X.J), fun a => by
        rw [Nat.card_congr (eB _ _ a)]; exact hm X.J _, fun _ => hm X.J ((Fin _ → P.K X.J) × (Fin _ → P.K X.J)),
        hm X.J (Fin _ → P.K X.J)⟩
        _ _ _ _ _ _).bind fun _ => .check trivial
    unfold protG; split
    · refine zip_cz _ _ _ ?_
      show Cz _ (Qr.pf _ _ _ _ _ _)
      unfold Qr.pf; split
      · refine Cz.bind ?_ fun _ => .check (hr _)
        split
        · exact ⟨hm X.J (P.K X.J), fun _ => cz_chain (hm X.J (P.K X.J)) _ _ _ _⟩
        · exact .check (cz_chain (hm X.J (P.K X.J)) _ _ _ _)
      · exact .check (hr _)
    · trivial
  choose b hb using h2
  refine ⟨⟨⟨_, hi⟩, Function.extend ((fun x => List.replicate x true) ∘ e) b 0, fun X x => ?_⟩⟩
  let _ := Frag.coinFin _ x
  refine Fintype.equivOfCardEq ?_
  rw [← Nat.card_eq_fintype_card (α := Frag.Coin _ x), hb ⟨X, x⟩, ← hi.extend_apply b 0 ⟨X, x⟩]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rfl
variable {P} (E : P.Enc n s)
noncomputable def stk :=
  stkG (Ω := E.Ω) (P.lvl (n := n) (s := s)) P.eps1 (Nat.pow_le_pow_right (n := 2) two_pos P.hlam)
    (fun C => C.1.fB) (fun C c i => c (C.1.out i)) ini (fun _ _ => rfl)
    (fun C _ => funext fun i => C.2.extend_apply _ _ i) E.enc E.enc.injective
    (fun X x => E.dec X x) fun X x => @dens_equiv _ _ _ (Frag.coinFin _ x) (E.dec X x)
theorem Prot_mono {A Qy} : ∀ (p : Prot A Qy) {a b}, p.CoinLe a → a ≤ b → p.CoinLe b
  | .acc, _, _, _, _ => trivial
  | .rej, _, _, _, _ => trivial
  | .msg _ k, _, _, h, e => fun m => Prot_mono (k m) (h m) e
  | @Prot.coin _ _ _ _ _ _, 0, _, h, _ => h.elim
  | @Prot.coin _ _ _ _ _ _, _+1, 0, _, e => by omega
  | @Prot.coin _ _ _ _ _ k, _+1, _+1, h, e => fun c => Prot_mono (k c) (h c) (by omega)
theorem coins (l) (X) (h : X.j < X.J) (h' : X.J < l) :
    ((stk E).prot X).CoinLe (2 * parR P.k P.lam l l) :=
  Prot_mono _ (protG_le P.lvl X) (Nat.mul_le_mul_left 2
    (parR_mono P.k P.lam (j := X.j+1) h'.le (by omega)))

theorem ivc_complete (O) (C : Ckt n s) (z0) : ((stk E).sch O C).V z0 z0 0 (.st Sch.empty) ∧
    ∀ z t π, ((stk E).sch O C).V z0 z t π →
      ((stk E).sch O C).V z0 (C.1.fB z) (t+1) (((stk E).sch O C).U z0 t π) :=
  (stk E).ivc_complete O C z0
theorem ivc_unique (l q : ℕ) (Adv : Alg (List Bool) E.Ω _) (hA : Adv.Depth q) :
    (rom (List Bool) E.Ω).real {O | ∃ C z0 z t π, Adv.run O = (C, z0, z, t, π) ∧
      t < (2 ^ P.lam) ^ l ∧ ((stk E).sch O C).V z0 z t π ∧
      (z, π) ≠ (C.1.fB^[t] z0, ((stk E).sch O C).Pi z0 t)}
    ≤ (q + Stk.vB l (2 ^ P.lam) (parR P.k P.lam l l) (2 * parR P.k P.lam l l) : ℕ) * (1/2) ^ P.k :=
  (stk E).ivc_unique (by positivity) P.eps1 (coins E l)
    (fun _ j h h' => parR_mono P.k P.lam (j := j+1) h'.le (by omega)) q Adv hA
theorem tiled_sound_par (l q : ℕ) (Adv : Alg (List Bool) E.Ω _) (hA : Adv.Depth q) :
    (rom (List Bool) E.Ω).real {O | ∃ C z0 z t tl, Adv.run O = (C, z0, z, t, tl) ∧
      t < (2 ^ P.lam) ^ l ∧ ((stk E).sch O C).VA z0 z t tl ∧ z ≠ C.1.fB^[t] z0}
    ≤ (q + l * (2 * 2 ^ P.lam * (2 * parR P.k P.lam l l)) : ℕ) * (1/2) ^ P.k :=
  (stk E).tiled_sound (by positivity) P.eps1 (coins E l) q Adv hA
/-- Size: a record V accepts has exactly R_k messages; they and the answer are level-J objects
of 3(m + 2s + 1 + wid) field elements. With records_le: |Pi| = O(l^2 L R) (R+1) O(wid). -/
theorem rec_size (O) (C : Ckt n s) (J k x r) (h : (((stk E).sch O C).job J).acc k x r) :
    r.2.2.length = (if k = 0 then 0 else parR P.k P.lam J k) ∧
    (∀ m ∈ r.2.1 :: r.2.2, m ∈ Set.range (inA (fun _ => Qr.syn P.lam) J)) ∧
    Le (Fintype.card (P.K J)) (3 * (bits P.lam J + (1 + (s + s) + P.wid J s)))
      (Fin 3 → VV (P.K J) (P.K J × (Fin s → P.K J) × (Fin s → P.K J)) (bits P.lam J) (P.wid J s)) := by
  have k1 : Le (Fintype.card (P.K J)) 1 (P.K J) := ⟨inferInstance, by simp⟩
  refine and_assoc.1 ⟨?_, by simpa using ((k1.fn (Fin (bits P.lam J))).prod ((k1.prod ((k1.fn (Fin s)).prod
    (k1.fn (Fin s)))).prod (k1.fn (Fin (P.wid J s))))).fn (Fin 3)⟩
  rcases k with _ | j
  · cases h; exact ⟨rfl, List.forall_mem_cons.2 ⟨⟨_, rfl⟩, by simp⟩⟩
  · obtain ⟨τ, h1, h2⟩ := h
    rw [← h2]; exact protG_acc P.lvl _ τ h1.2
end Par

/-- for t < L^(l+1) the schedule makes at most 2 om_l micro-steps if om_(J+1) ≥ 2 om_J -/
theorem Sch.mid_le {Cf Z In Rec} (S : Sch Cf Z In Rec) (h : ∀ J, 2 * S.om J ≤ S.om (J+1)) {t l}
    (ht : t < S.L ^ (l+1)) : (S.mid t).length ≤ 2 * S.om l := by
  have a : ∀ l, ∑ j ∈ Finset.range (l+1), S.om j ≤ 2 * S.om l := by
    intro l; induction l with
    | zero => simp; omega
    | succ l ih => have := h l; rw [Finset.sum_range_succ]; omega
  rw [S.mid_length, ← Finset.sum_filter]
  refine (Finset.sum_le_sum_of_subset fun j hj => Finset.mem_range.2 ?_).trans (a l)
  exact (Nat.pow_lt_pow_iff_right (by have := S.hL; omega)).1 ((Finset.mem_filter.1 hj).2.2.trans_lt ht)
theorem Par.mid_le {P : Par} [NeZero s] (E : P.Enc n s) (O) (C : Ckt n s) {t l} (ht : t < (2 ^ P.lam) ^ (l+1)) :
    (((Par.stk E).sch O C).mid t).length ≤ 2 * ∏ i ∈ Finset.range l, (parR P.k P.lam l (i+1) + 1) := by
  refine Sch.mid_le _ (fun J => ?_) ht
  show 2 * ∏ i ∈ Finset.range J, (parR P.k P.lam J (i+1) + 1) ≤
    ∏ i ∈ Finset.range (J+1), (parR P.k P.lam (J+1) (i+1) + 1)
  rw [Finset.prod_range_succ, mul_comm]
  refine Nat.mul_le_mul (Finset.prod_le_prod' fun i _ =>
    Nat.succ_le_succ (parR_mono _ _ (by omega) le_rfl)) (Nat.succ_le_succ ?_)
  exact Nat.add_pos_left (by positivity) _
#print axioms par_exists
#print axioms Par.enc_exists
#print axioms Par.step_prot_tight
#print axioms Par.step_prot_size
#print axioms Par.rec_size
#print axioms Par.mid_le
#print axioms Par.tiled_sound_par
#print axioms Par.ivc_complete
#print axioms Par.ivc_unique
end IncrementalProofs
