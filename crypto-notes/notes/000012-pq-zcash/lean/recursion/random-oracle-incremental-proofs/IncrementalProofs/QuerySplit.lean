import IncrementalProofs.FragmentToStack
import IncrementalProofs.MessageLengths
import IncrementalProofs.BatchCounts
import IncrementalProofs.TensorWeight
import IncrementalProofs.StreamDepthSize
/-! Queries, the split lemma as the stack uses it, and a generator for the stream forms. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace IncrementalProofs
variable {K : Type} [Field K] [Fintype K]
section
variable {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
noncomputable def coef (f : K → V) : Fin 3 → V := if h : PD 2 f then h.choose else 0
theorem ev_coef {f : K → V} (h : PD 2 f) (X : K) : ev (coef f) X = f X := by
  rw [coef, dif_pos h]; exact (h.choose_spec X).symm
theorem coef_eq (hK : 2 < Fintype.card K) {f : K → V} {p : Fin 3 → V} (h : ∀ X, ev p X = f X) :
    p = coef f := by
  by_contra hn
  have := card_ev_eq (K := K) (d := 2) hn
  rw [Finset.filter_true_of_mem fun X _ => by rw [h, ev_coef ⟨p, fun X => (h X).symm⟩]] at this
  simp at this; omega
def pt (v : V) : Fin 3 → V := ![v, 0, 0]
def ptL : V →ₗ[K] Fin 3 → V where
  toFun := pt
  map_add' _ _ := by funext i; fin_cases i <;> simp [pt]
  map_smul' _ _ := by funext i; fin_cases i <;> simp [pt]
theorem ev_pt (v : V) (X : K) : ev (pt v) X = v := by simp [ev, pt, Fin.sum_univ_three]
theorem PD.map {d} {f : K → V} (φ : V →ₗ[K] V') : PD d f → PD d fun X => φ (f X)
  | ⟨p, hp⟩ => ⟨fun i => φ (p i), fun X => by simp [hp, ev]⟩
theorem PD.pair {d} {f : K → V} {g : K → V'} : PD d f → PD d g → PD d fun X => (f X, g X)
  | ⟨p, hp⟩, ⟨q, hq⟩ => ⟨fun i => (p i, q i), fun X => by
      ext <;> simp [hp, hq, ev, Prod.fst_sum, Prod.snd_sum]⟩
theorem S_nat {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']
    (φ : W →ₗ[K] V) (E : W' →ₗ[K] V') {q : W → W'} {q' : V → V'} (h : ∀ w, q' (φ w) = E (q w)) :
    ∀ m b U (th : Ten K m), S q' m b (fun t => φ (U t)) th = E (S q m b U th)
  | _, 0, U, th => by simp [S, tsum', h]
  | 0, _+1, U, _ => by simp [S, h]
  | m+1, b+1, U, th => by
      rw [S, S, ← S_nat φ E h]; congr 1; funext t; simp [foldT]
end
/-- a linear map plus at most B products of two affine forms, each times a fixed vector -/
def SP (K : Type) [Field K] {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (B : ℕ) (q : V → V') : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (π : ι → V → K) (e : ι → V') (φ : V →ₗ[K] V'),
    Fintype.card ι ≤ B ∧ (∀ i, Pr2 K (π i)) ∧ ∀ v, q v = φ v + ∑ i, π i v • e i
/-- a layer: index bits (t,p), the row, extra wires -/
abbrev VV (K W : Type) (nb N : ℕ) := (Fin nb → K) × W × (Fin N → K)
/-- (p; C,b,th), point or line; on = false is the empty query; C = [C_del,..,C_1] -/
structure Qr (K W : Type) (nb N : ℕ) where
  p : ℕ → Bool
  on : Bool
  C : List (VV K W nb N → VV K W nb N)
  b : ℕ
  line : Bool
  th : ℕ → Bool → K
variable {W Cb : Type} [AddCommGroup W] [Module K W] {nb N : ℕ}
def gx {α : Type} {m : ℕ} (t : Fin m → α) (p : ℕ → α) (k : ℕ) : α := if h : k < m then t ⟨k, h⟩ else p k
def rs (m : ℕ) (θ : ℕ → Bool → K) : Ten K m := fun i => θ i
theorem rs_gx {m} (θ : Ten K m) (p) : rs m (gx θ p) = θ := by funext i; simp [rs, gx]
theorem rs_upd {m} (θ : ℕ → Bool → K) (i : Fin m) (v) :
    rs m (Function.update θ i v) = Function.update (rs m θ) i v := by
  funext k; by_cases h : k = i
  · subst h; simp [rs]
  · simp [rs, h, Fin.val_ne_of_ne h]
namespace Qr
variable (lam : ℕ) (F : Cb → Cb) (r0 : Cb → W)
def V0 (m : ℕ) (p : ℕ → Bool) (c : Cb) (t : Fin m → Bool) : VV K W nb N :=
  (fun k => if gx t p k then 1 else 0, r0 (F^[num t] c), 0)
def thX (Q : Qr K W nb N) (X : K) : ℕ → Bool → K :=
  if Q.line then Function.update Q.th (Q.b - 1) (ln X) else Q.th
def val (j : ℕ) (c : Cb) (Q : Qr K W nb N) (X : K) : VV K W nb N :=
  if Q.on then ansPt Q.C Q.b (rs (bits lam j) (Q.thX X)) (V0 F r0 _ Q.p c) else 0
/-- answers: coefficient vectors of degree ≤ 2 (constant for a point query, 0 for the empty one) -/
noncomputable def ans (j : ℕ) (c : Cb) (Q : Qr K W nb N) : Fin 3 → VV K W nb N := coef (val lam F r0 j c Q)
def wf (J δ j : ℕ) (Q : Qr K W nb N) : Prop := j ≤ J ∧ (∀ q ∈ Q.C, Quad K q) ∧ Q.C.length ≤ δ ∧
  Q.b ≤ bits lam j ∧ (Q.line → 0 < Q.b) ∧ (Q.C = [] → Q.b = 0) ∧
  (∀ k, bits lam J ≤ k → Q.p k = false) ∧ (∀ k, bits lam J ≤ k → Q.th k = 0) ∧ ∀ q ∈ Q.C, SP K N q
def sp (j d : ℕ) (p : ℕ → Bool) (k : ℕ) : Bool :=
  if k < bits lam (j+1) then d.testBit (k - bits lam j) else p k
def split (j d : ℕ) (Q : Qr K W nb N) : Qr K W nb N :=
  if Q.b ≤ bits lam j then { Q with p := sp lam j d Q.p }
  else ⟨sp lam j d Q.p, Q.on, Q.C.tail, 0, false, Q.th⟩
noncomputable def comb (j : ℕ) (Q : Qr K W nb N) (ys : List (Fin 3 → VV K W nb N)) : Fin 3 → VV K W nb N :=
  coef fun X => if Q.on then
    (if Q.b ≤ bits lam j then tsum' (m := lam) (fun i => Q.thX X (bits lam j + i))
        fun d => ev (ys.getD (num d) 0) X
      else S (Q.C.headD id) lam (Q.b - bits lam j) (fun d => ev (ys.getD (num d) 0) (0:K))
        fun i => Q.thX X (bits lam j + i)) else 0
noncomputable def syn : QSyn (Qr K W nb N) (Fin 3 → VV K W nb N) :=
  ⟨⟨fun _ => false, false, [], 0, false, 0⟩, split lam, comb lam,
    fun Q => ⟨Q.p, false, [], 0, false, 0⟩, 0⟩

variable {lam F r0} {J δ : ℕ}
theorem gx_can {j} (hj : j ≤ J) (θ : Ten K (bits lam j)) (k) (hk : bits lam J ≤ k) : gx θ 0 k = 0 :=
  dif_neg (by have := bits_mono (lam := lam) hj; omega)
theorem wf_split {j d} {Q : Qr K W nb N} (h : wf lam J δ (j+1) Q) : wf lam J δ j (split lam j d Q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have h9 : ∀ k, bits lam J ≤ k → sp lam j d Q.p k = false := fun k hk => by
    rw [sp, if_neg (by have := bits_mono (lam := lam) h1; omega), h7 k hk]
  unfold split; split
  · exact ⟨by omega, h2, h3, ‹_›, h5, h6, h9, h8⟩
  · exact ⟨by omega, fun q h => h2 q (List.mem_of_mem_tail h), by simp; omega, Nat.zero_le _,
      by simp, fun _ => rfl, h9, h8.1, fun q h => h8.2 q (List.mem_of_mem_tail h)⟩
theorem pd_val {j c} {Q : Qr K W nb N} (h : wf lam J δ j Q) : PD 2 (val lam F r0 j c Q) := by
  obtain ⟨p, on, C, b, line, th⟩ := Q
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  unfold val thX
  cases on
  · exact PD.const (0 : VV K W nb N)
  cases line
  · exact PD.const (ansPt C b (rs _ th) (V0 F r0 (bits lam j) p c))
  have h5 := h5 rfl
  obtain ⟨b, rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by dsimp only at h5; omega⟩
  rcases C with _ | ⟨q, C⟩
  · cases h6 rfl
  · have := fun X => rs_upd (m := bits lam j) th ⟨b, h4⟩ (ln X)
    simp only [if_true, Nat.add_sub_cancel, this, ansPt]
    exact pd_line (h2 q List.mem_cons_self) _ ⟨b, h4⟩ _ _
theorem V0_merge (j) (h : bits lam j + lam = bits lam (j+1)) (p c t d) :
    (V0 F r0 _ p c (merge h t d) : VV K W nb N) =
      V0 F r0 _ (sp lam j (num d) p) (F^[num d * (2 ^ lam) ^ j] c) t := by
  have e : (2 ^ lam) ^ j = 2 ^ bits lam j := by rw [bits_eq, ← pow_mul, mul_comm]
  have : gx (merge h t d) p = gx t (sp lam j (num d) p) := by
    funext k; simp only [gx, merge, sp]
    split_ifs
    · rfl
    · exact (num_bit d ⟨_, by omega⟩).symm
    · omega
    · rfl
  simp only [V0, run_merge, e, this]
theorem answer_split {j c} {Q : Qr K W nb N} (h : wf lam J δ (j+1) Q) :
    comb lam j Q ((List.range (2 ^ lam)).map fun d =>
      ans lam F r0 j (F^[d * (2 ^ lam) ^ j] c) (split lam j d Q)) = ans lam F r0 (j+1) c Q := by
  have hm : bits lam j + lam = bits lam (j+1) := Nat.add_comm _ _
  have hy : ∀ (d : Fin lam → Bool) X, ev (((List.range (2 ^ lam)).map fun d =>
      ans lam F r0 j (F^[d * (2 ^ lam) ^ j] c) (split lam j d Q)).getD (num d) 0) X =
      val lam F r0 j (F^[num d * (2 ^ lam) ^ j] c) (split lam j (num d) Q) X := by
    intro d X
    rw [List.getD_eq_getElem _ _ (by simpa using num_ltp d)]
    simp only [List.getElem_map, List.getElem_range]
    exact ev_coef (pd_val (wf_split h)) X
  unfold comb; simp only [hy]
  unfold ans; congr 1; funext X
  obtain ⟨p, on, C, b, line, th⟩ := Q
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  cases on
  · rfl
  simp only [if_true, val, split]
  split
  · rename_i hb
    simp only [if_true]
    rcases C with _ | ⟨q, C⟩
    · simp only [ansPt]; rw [tsum_split hm]; simp only [V0_merge]; rfl
    · simp only [ansPt]; rw [split_lo q lam b _ _ hb hm]
      simp only [layer, V0_merge]; rfl
  · rename_i hb
    rcases C with _ | ⟨q, C⟩
    · have := h6 rfl; dsimp only at this; omega
    · simp only [if_true, ansPt_zero, List.tail_cons, List.headD_cons]
      rw [ansPt]
      conv_rhs => rw [show b = (b - bits lam j) + bits lam j by omega, split_hi q lam _ _ _ hm]
      rw [show (b - bits lam j) + bits lam j = b by omega]
      congr 1; funext d
      simp only [layer, V0_merge]
      congr 1
      funext i
      simp only [rs, low, thX]
      cases line
      · rfl
      · simp only [if_true, Bool.false_eq_true, if_false]
        rw [Function.update_of_ne]; have := i.2; omega

/-! the generator: circuits of the stream forms as layers of width nb + dim W + N -/
section
variable {m : ℕ} (hm : m ≤ nb) {ι : Type} (e : ι ↪ Fin N)
def rdW : VV K W nb N →ₗ[K] (Fin m → K) × (ι → K) :=
  (LinearMap.funLeft K K (Fin.castLE hm)).prodMap (LinearMap.funLeft K K e ∘ₗ LinearMap.snd K _ _)
noncomputable def Cs (q : ℕ → (Fin m → K) × (ι → K) → ι → K) : ℕ → List (VV K W nb N → VV K W nb N)
  | 0 => []
  | n+1 => (fun v => (v.1, v.2.1, Function.ExtendByZero.linearMap K e (q n (rdW hm e v)))) :: Cs q n
theorem quad_Cs [Fintype ι] {q} (hq : ∀ i j, Pr2 K fun x => q i x j) :
    ∀ n, ∀ c ∈ (Cs hm e q n : List (VV K W nb N → _)), Quad K c
  | 0, _, h => by cases h
  | n+1, c, h => by
      rcases List.mem_cons.1 h with rfl | h
      · intro v w
        refine ((PD.line _ _).mono (by omega)).pair (((PD.line _ _).mono (by omega)).pair (PD.map _ ?_))
        simp only [map_add, map_smul]
        exact (quad_layer (hq n) _ _).map (LinearMap.snd K _ _)
      · exact quad_Cs hq n c h
theorem sp_Cs [Fintype ι] {q} (hq : ∀ i j, Pr2 K fun x => q i x j) :
    ∀ n, ∀ c ∈ (Cs hm e q n : List (VV K W nb N → _)), SP K N c
  | 0, _, h => by cases h
  | n+1, c, h => by
      rcases List.mem_cons.1 h with rfl | h
      · refine ⟨ι, ‹_›, fun j v => q n (rdW hm e v + 0) j,
          fun j => (0, 0, Function.ExtendByZero.linearMap K e (Pi.single j 1)),
          LinearMap.id.prodMap (LinearMap.id.prodMap 0),
          by simpa using Fintype.card_le_of_embedding e, fun j => (hq n j).aff _ _, fun v => ?_⟩
        refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum]) ?_)
        simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, ← map_smul, ← map_sum, add_zero,
          LinearMap.prodMap_apply, LinearMap.zero_apply, zero_add]
        congr 1; funext j; simp [Finset.sum_apply, Pi.single_apply]
      · exact sp_Cs hq n c h
theorem len_Cs (q) : ∀ n, (Cs hm e q n : List (VV K W nb N → _)).length = n
  | 0 => rfl
  | n+1 => by simp [Cs, len_Cs q n]
theorem layer_Cs (q p c) (t : Fin m → Bool) : ∀ n,
    (layer (Cs hm e q n) (V0 (K := K) F r0 m p c) t).2.1 = r0 (F^[num t] c) ∧
    rdW hm e (layer (Cs hm e q n) (V0 (K := K) F r0 m p c) t) = (bv t, wires q (bv t) n)
  | 0 => ⟨rfl, Prod.ext (funext fun i => by simp [rdW, layer, Cs, V0, gx, bv]) rfl⟩
  | n+1 => by
      obtain ⟨h1, h2⟩ := layer_Cs q p c t n
      refine ⟨h1, Prod.ext (congrArg Prod.fst h2 :) (funext fun i => ?_)⟩
      rw [wires, ← h2]
      exact e.injective.extend_apply _ _ i
end
theorem gen [Module.Finite K W] {m d s} (hm : m ≤ nb) (hs : s ≤ N) {ι : Type} [Fintype ι]
    (hn : Fintype.card ι * Module.finrank K W ≤ N) {G : (Fin m → Bool) → ι → K}
    (hG : Nx K (bv : _ → _ → K) d s G) (Λ : ι → W →ₗ[K] VV K W nb N) :
    ∃ C : List (VV K W nb N → VV K W nb N), (∀ q ∈ C, Quad K q) ∧ (∀ q ∈ C, SP K N q) ∧
      C.length = d + 1 ∧
      ∀ p c, layer C (V0 F r0 m p c) = fun t => ∑ a, G t a • Λ a (r0 (F^[num t] c)) := by
  obtain ⟨ι', _, q, φ, c0, h1, h2, h3⟩ := hG.layered
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ι') (β := Fin N) (by simp; omega)
  refine ⟨(fun v => ∑ a, (φ (rdW hm e v) + c0) a • Λ a v.2.1) :: Cs hm e q d, ?_, ?_, by simp [len_Cs],
    fun p c => funext fun t => ?_⟩
  · refine List.forall_mem_cons.2 ⟨fun v w => PD.sum _ fun a _ => PD.smul (d := 1) (e := 1) ?_
      ((PD.line v.2.1 w.2.1).map (Λ a)), quad_Cs hm e h2 d⟩
    exact ((PD.line v w).map (LinearMap.proj a ∘ₗ φ ∘ₗ rdW hm e)).add (PD.const (c0 a))
  · let b := Module.finBasis K W
    refine List.forall_mem_cons.2 ⟨⟨ι × Fin (Module.finrank K W), inferInstance,
      fun x v => (φ (rdW hm e v) + c0) x.1 * b.repr v.2.1 x.2, fun x => Λ x.1 (b x.2), 0, by simpa using hn,
      fun x => ⟨LinearMap.proj x.1 ∘ₗ φ ∘ₗ rdW hm e, b.coord x.2 ∘ₗ LinearMap.fst K _ _ ∘ₗ LinearMap.snd K _ _,
        c0 x.1, 0, fun v => by simp⟩, fun v => ?_⟩, sp_Cs hm e h2 d⟩
    simp only [Fintype.sum_prod_type, mul_smul, ← Finset.smul_sum]
    simp only [← map_smul (Λ _) (b.repr _ _), ← map_sum, b.sum_repr, LinearMap.zero_apply, zero_add]
  · obtain ⟨a, b⟩ := layer_Cs (F := F) (r0 := r0) hm e q p c t d
    rw [h3, ← a, ← b]; rfl
theorem ex_emb (M : Type) [AddCommGroup M] [Module K M] (h : Le (Fintype.card K) N M) :
    ∃ E : M →ₗ[K] VV K W nb N, Function.Injective E := by
  have := h.1
  have h2 := h.2
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card,
    Nat.pow_le_pow_iff_right Fintype.one_lt_card] at h2
  let b := Module.finBasis K M
  refine ⟨LinearMap.inr K _ _ ∘ₗ LinearMap.inr K _ _ ∘ₗ
    Function.ExtendByZero.linearMap K (Fin.castLE h2) ∘ₗ b.equivFun.toLinearMap, ?_⟩
  exact LinearMap.inr_injective.comp (LinearMap.inr_injective.comp
    ((Function.extend_injective (Fin.castLE_injective h2) 0).comp b.equivFun.injective))
/-- both stream forms are answers to queries of depth ≤ d+2 with the same prefix p -/
theorem strm_qcls [Module.Finite K W] (hK : 2 < Fintype.card K) {Cq : Type} [AddCommGroup Cq] [Module K Cq] [MsgSpace K Cq]
    (hC : Le (Fintype.card K) N Cq) {q : W → Cq} (hq : Quad K q) (hq' : SP K N q) {j d s n} (hj : j ≤ J)
    (hn : 0 < n ∧ n * Module.finrank K W ≤ N)
    (hm : bits lam j ≤ nb) (hδ : d + 2 ≤ δ) (hs : s ≤ N) (p : ℕ → Bool)
    (hp : ∀ k, bits lam J ≤ k → p k = false) (M) (x : Cb → M)
    (h : StrmX K q (fun c (t : Fin (bits lam j) → Bool) => r0 (F^[num t] c)) d s n M x ∧
      Le (Fintype.card K) N M) :
    QCls K (fun Q : Qr K W nb N => wf lam J δ j Q ∧ Q.p = p) (ans lam F r0 j) M x := by
  obtain ⟨h, hM⟩ := h
  cases h with
  | lin M x hx =>
    obtain ⟨ι, _, G, Λ, hι, hG, hx⟩ := hx
    obtain ⟨E, hE⟩ := ex_emb (K := K) (W := W) (nb := nb) M hM
    obtain ⟨C, c1, c4, c2, c3⟩ := gen (F := F) (r0 := r0) hm hs
      ((Nat.mul_le_mul_right _ hι).trans hn.2) hG fun a => E ∘ₗ Λ a
    refine ⟨_, _, ‹_›, ptL ∘ₗ E,
      ⟨p, true, C, 0, false, gx (1 : Ten K (bits lam j)) 0⟩, fun a b e => hE (congrFun e 0),
      ⟨⟨hj, c1, by simp; omega, by simp, by simp, by simp, hp, gx_can hj _, c4⟩, rfl⟩, fun c => coef_eq hK fun X => ?_⟩
    simp only [val, if_true, ansPt_zero, c3]
    refine (ev_pt _ X).trans ?_
    simp [hx, tsum', tw, rs_gx, thX]
  | line A b th x hA hx =>
    obtain ⟨E, hE⟩ := ex_emb (K := K) (W := W) (nb := nb) Cq hC
    let φ : W →ₗ[K] VV K W nb N := LinearMap.inr K _ _ ∘ₗ LinearMap.inl K _ _
    obtain ⟨C, c1, c4, c2, c3⟩ := gen (F := F) (r0 := r0) (ι := Unit) hm hs
      ((Nat.mul_le_mul_right _ hn.1).trans hn.2)
      (hA.map (LinearMap.pi fun _ => LinearMap.id)) fun _ => φ
    refine ⟨_, _, inferInstance, E.compLeft (Fin 3),
      ⟨p, true, (fun v => E (q v.2.1)) :: C, b+1, true, gx th 0⟩,
      fun a b e => funext fun i => hE (congrFun e i),
      ⟨⟨hj, List.forall_mem_cons.2 ⟨fun v w => (hq v.2.1 w.2.1).map E, c1⟩, by simp; omega, b.2,
        by simp, by simp, hp, gx_can hj _, List.forall_mem_cons.2 ⟨?_, c4⟩⟩, rfl⟩,
      fun c => coef_eq hK fun X => ?_⟩
    · obtain ⟨ι, _, π, e, ψ, g1, g2, g3⟩ := hq'
      let r : VV K W nb N →ₗ[K] W := LinearMap.fst K _ _ ∘ₗ LinearMap.snd K _ _
      exact ⟨ι, ‹_›, fun i v => π i (r v + 0), fun i => E (e i), E ∘ₗ ψ ∘ₗ r, g1,
        fun i => (g2 i).aff _ _, fun v => by simp [g3, r]⟩
    simp only [val, if_true, ansPt, c3, thX, Nat.add_sub_cancel, rs_upd, rs_gx, Finset.univ_unique,
      Finset.sum_singleton, LinearMap.pi_apply, LinearMap.id_apply, ← map_smul]
    rw [S_nat φ E (q := q) (fun _ => rfl), ← hx]
    simp [ev]
end Qr
#print axioms Qr.answer_split
#print axioms Qr.strm_qcls
end IncrementalProofs
