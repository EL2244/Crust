import SentCoefficients
import PastaParameters
/-! The row mask as the hiding node weighs it: by the power g^m of the challenge g that batches the other
claims, whose weights have degree below m in g. The free rows are 1^l and its neighbors. -/
open Polynomial Finset
open MultilinearGauss (pasta)
namespace LaneMaskMaps
variable {F : Type*} [Field F] {Λ : Type*} [Fintype Λ] {d l : ℕ}

/-- T injective: g^m T + sum_(k<m) g^k O_k is injective but for m.dim K values of g -/
theorem pencil_power {K W : Type*} [AddCommGroup K] [Module F K] [FiniteDimensional F K]
    [AddCommGroup W] [Module F W] {m : ℕ} (T : K →ₗ[F] W) (O : Fin m → K →ₗ[F] W)
    (hT : Function.Injective T) (s : Finset F)
    (hs : ∀ g ∈ s, ∃ v, v ≠ 0 ∧ g ^ m • T v + ∑ k : Fin m, g ^ (k : ℕ) • O k v = 0) :
    s.card ≤ m * Module.finrank F K := by
  obtain ⟨L, hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hT)
  have hLT : ∀ v, L (T v) = v := fun v => by simpa using LinearMap.congr_fun hL v
  let E : (Fin m → K) →ₗ[F] (Fin m → K) := LinearMap.pi fun i =>
    if h : (i : ℕ) + 1 < m then -LinearMap.proj (⟨i + 1, h⟩ : Fin m)
    else ∑ k, L ∘ₗ O k ∘ₗ LinearMap.proj k
  refine (pencil LinearMap.id E Function.injective_id s fun g hg => ?_).trans
    (by simp [Module.finrank_pi_fintype])
  obtain ⟨v, hv, h⟩ := hs g hg
  have h2 : g ^ m • v + ∑ k : Fin m, g ^ (k : ℕ) • L (O k v) = 0 := by
    simpa [map_sum, hLT] using congrArg L h
  refine ⟨fun k : Fin m => g ^ (k : ℕ) • v, fun h0 => hv ?_, funext fun i => ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using h2
    · simpa using congrFun h0 ⟨0, hm⟩
  · simp only [E, Pi.add_apply, Pi.smul_apply, LinearMap.id_apply, LinearMap.pi_apply, smul_smul,
      Pi.zero_apply, ← pow_succ']
    split_ifs with hi
    · simp
    · have : (i : ℕ) + 1 = m := by have := i.2; omega
      rw [this]
      simpa [LinearMap.sum_apply] using h2

/-- the row mask sum_e (prod_i X_i)^e a_e~(X) -/
def Gup {R : Type*} [CommRing R] (a : Fin d → Row l → R) (x : Fin l → R) : R :=
  ∑ e, (∏ i, x i) ^ e.val * mle (a e) x

/-- free cells: row 1^l of every lane, and its l neighbors in the d masking lanes -/
def FreeUp (sp : Fin d → Λ) (lam : Λ) (row : Row l) : Prop :=
  row = (fun _ => true) ∨ ((∃ e, sp e = lam) ∧ ∃ k, row = fun j => !decide (j = k))

/-- a agrees with a0 off the free cells -/
def CosetUp (sp : Fin d → Λ) (a0 : Λ → Row l → F) : Set (Λ → Row l → F) :=
  {a | ∀ lam row, ¬ FreeUp sp lam row → a lam row = a0 lam row}

/-- what the verifier is shown: the mask's sum, d coefficients a round, the lanes' values.
oth a is the other claims' part of the round messages, and w is the weight of the mask. -/
noncomputable def viewUp (sp : Fin d → Λ) (oth : (Λ → Row l → F) → Fin l → F[X]) (w : F)
    (r : Fin l → F) (a : Λ → Row l → F) : F × (Fin l → Fin d → F) × (Λ → F) :=
  (∑ b : Row l, Gup (fun e => a (sp e)) fun j => bit (b j),
   sent d l (oth a + w • msg l (Gup fun e row => C (a (sp e) row)) r),
   fun lam => mle (a lam) r)

/-- the row with every bit flipped -/
def flipE (l : ℕ) : Row l ≃ Row l :=
  Function.Involutive.toPerm (fun b j => !b j) fun b => by funext j; simp

lemma flipE_apply (b : Row l) (j : Fin l) : flipE l b j = !b j := rfl

lemma flipE_flipE (b : Row l) : flipE l (flipE l b) = b := by funext j; simp [flipE_apply]

lemma mle_flip {R : Type*} [CommRing R] (f : Row l → R) (x : Fin l → R) :
    mle (fun b => f (flipE l b)) (fun j => 1 - x j) = mle f x := by
  unfold mle
  rw [← (flipE l).sum_comp]
  refine sum_congr rfl fun b _ => ?_
  simp only [flipE_flipE]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rcases h : b j <;> simp [flipE_apply, h]

lemma G_flip {R : Type*} [CommRing R] (a : Fin d → Row l → R) (x : Fin l → R) :
    G (fun e b => a e (flipE l b)) (fun j => 1 - x j) = Gup a x := by
  simp [G, Gup, mle_flip, Finset.prod_pow]

lemma bit_flip {R : Type*} [CommRing R] (b : Row l) :
    (fun j => (1 : R) - bit (b j)) = fun j => bit (flipE l b j) := by
  funext j; rw [flipE_apply]; cases b j <;> simp [bit]

lemma sum_flip (a : Fin d → Row l → F) :
    (∑ b : Row l, G (fun e b => a e (flipE l b)) fun j => bit (b j)) =
      ∑ b : Row l, Gup a fun j => bit (b j) := by
  rw [← (flipE l).sum_comp]
  exact sum_congr rfl fun b _ => by rw [← G_flip, bit_flip]

lemma free_flip {sp : Fin d → Λ} {lam : Λ} {row : Row l} :
    FreeUp sp lam (flipE l row) ↔ Free sp lam row := by
  have e : ∀ t : Row l, (flipE l row = fun j => !t j) ↔ row = t := fun t => (flipE l).apply_eq_iff_eq
  exact or_congr (e fun _ => false) (and_congr_right fun _ => exists_congr fun k => e _)

lemma msg_flip : ∀ (l : ℕ) (g g' : (Fin l → F[X]) → F[X]) (r : Fin l → F),
    (∀ x, g' x = (g fun j => 1 - (x j).comp (1 - X)).comp (1 - X)) →
    ∀ i, msg l g' r i = (msg l g (fun j => 1 - r j) i).comp (1 - X)
  | 0, _, _, _, _, i => i.elim0
  | l + 1, g, g', r, h, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [msg, Fin.cons_zero, Polynomial.sum_comp, h]
      rw [← (flipE l).sum_comp]
      refine sum_congr rfl fun b _ => ?_
      congr 2
      funext j
      refine Fin.cases (by simp) (fun j => ?_) j
      simp only [Fin.cons_succ, flipE_apply]
      cases b j <;> simp [bit]
    · simp only [msg, Fin.cons_succ]
      refine msg_flip l _ _ (Fin.tail r) (fun x => ?_) i
      rw [h]
      congr 2
      funext j
      exact Fin.cases (by simp) (fun j => by simp) j

lemma flip_flip (p : F[X]) : (p.comp (1 - X)).comp (1 - X) = p := by simp [comp_assoc]

lemma msg_Gup (a : Fin d → Row l → F) (r : Fin l → F) (i : Fin l) :
    msg l (Gup fun e row => C (a e row)) r i =
      (msg l (G fun e row => C (a e (flipE l row))) (fun j => 1 - r j) i).comp (1 - X) := by
  refine msg_flip l _ _ r (fun x => ?_) i
  rw [← G_flip, ← coe_compRingHom_apply, G_map]
  simp [flip_flip]

lemma chain_flip : ∀ (l : ℕ) (c : F) (m : Fin l → F[X]) (r : Fin l → F) (f : F),
    chain l c m (fun j => 1 - r j) f → chain l c (fun i => (m i).comp (1 - X)) r f
  | 0, _, _, _, _, h => h
  | l + 1, c, m, r, f, h => by
    refine ⟨by simpa [eval_comp, add_comm] using h.1, ?_⟩
    have e : ((m 0).comp (1 - X)).eval (r 0) = (m 0).eval (1 - r 0) := by simp [eval_comp]
    simp only [e]
    exact chain_flip l _ (Fin.tail m) (Fin.tail r) f h.2

/-- flipping the rows of a table -/
def flipL (Λ : Type*) (l : ℕ) : (Λ → Row l → F) ≃ₗ[F] (Λ → Row l → F) where
  toFun a lam b := a lam (flipE l b)
  invFun a lam b := a lam (flipE l b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv a := by funext lam b; simp only [flipE_flipE]
  right_inv a := by funext lam b; simp only [flipE_flipE]

/-- X ↦ 1 - X in every round polynomial -/
noncomputable def turn (l : ℕ) : (Fin l → F[X]) →ₗ[F] (Fin l → F[X]) where
  toFun m i := (m i).comp (1 - X)
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp [smul_comp]

/-- a nonzero difference of free cells that the view at (g, r) does not show -/
def Unseen (sp : Fin d → Λ) {m : ℕ} (O : Fin m → (Fin l → F) → (Λ → Row l → F) →ₗ[F] (Fin l → F[X]))
    (g : F) (r : Fin l → F) : Prop :=
  ∃ v ∈ Ker sp (fun j => 1 - r j) ⊓ LinearMap.ker (maskSum sp l), v ≠ 0 ∧
    g ^ m • sent d l (turn l (maskL sp (fun j => 1 - r j) v)) +
      ∑ k : Fin m, g ^ (k : ℕ) • sent d l (O k r (flipL Λ l v)) = 0

lemma fixed_r_power (hd : 0 < d) (sp : Fin d → Λ) {m : ℕ}
    (O : Fin m → (Fin l → F) → (Λ → Row l → F) →ₗ[F] (Fin l → F[X])) (r : Fin l → F)
    (hr : ∀ i, r i ≠ 0) (s : Finset F) (hs : ∀ g ∈ s, Unseen sp O g r) : s.card ≤ m * (d * l) := by
  have hr' : ∀ i, (fun j => 1 - r j) i ≠ 1 := fun i => by simpa using hr i
  let K : Submodule F (Λ → Row l → F) := Ker sp (fun j => 1 - r j) ⊓ LinearMap.ker (maskSum sp l)
  have hT : Function.Injective
      ((sent d l ∘ₗ turn l ∘ₗ maskL sp (fun j => 1 - r j)).domRestrict K) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ok := mask_ok l (fun e => a.1 (sp e)) (fun j => 1 - r j)
    have h0 : (∑ b : Row l, G (fun e => a.1 (sp e)) fun j => bit (b j)) = 0 := a.2.2
    rw [h0] at ok
    have hY : (1 - X : F[X]).natDegree ≤ 1 := by compute_degree
    have z := sent_zero hd l _ _ _ (chain_flip l _ _ r _ ok.1)
      (fun i => natDegree_comp_le.trans (by simpa using Nat.mul_le_mul (ok.2 i) hY)) ha
    have := (injective_iff_map_eq_zero _).1 (mask_inj sp hr') ⟨a.1, a.2.1⟩ (funext fun i => by
      have e := congrArg (fun p : F[X] => p.comp (1 - X)) (congrFun z i)
      simp only [flip_flip, Pi.zero_apply, zero_comp] at e
      exact e)
    have e : a.1 = 0 := congrArg (fun x : Ker sp (fun j => 1 - r j) => x.1) this
    exact Subtype.ext e
  refine (pencil_power _ (fun k => (sent d l ∘ₗ O k r ∘ₗ (flipL Λ l).toLinearMap).domRestrict K) hT s
    fun g hg => ?_).trans
    (Nat.mul_le_mul_left _ ((Submodule.finrank_mono inf_le_left).trans (finrank_ker sp hr')))
  obtain ⟨v, hv, h0, h⟩ := hs g hg
  exact ⟨⟨v, hv⟩, fun e => h0 (congrArg Subtype.val e), h⟩

open Classical in
lemma count_power [Fintype F] (hd : 0 < d) (sp : Fin d → Λ) {m : ℕ}
    (O : Fin m → (Fin l → F) → (Λ → Row l → F) →ₗ[F] (Fin l → F[X])) :
    (univ.filter fun p : F × (Fin l → F) => Unseen sp O p.1 p.2).card ≤
      (m * (d * l) + l) * Fintype.card F ^ l := by
  set B := univ.filter fun p : F × (Fin l → F) => Unseen sp O p.1 p.2
  rw [← Finset.card_filter_add_card_filter_not (s := B) (fun p => ∀ i, p.2 i ≠ 0), add_mul]
  refine add_le_add ?_ ?_
  · have : Fintype.card F ^ l = (univ : Finset (Fin l → F)).card := by simp
    rw [this]
    refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.snd) (by simp) _ fun r _ => ?_
    set S := (B.filter fun p => ∀ i, p.2 i ≠ 0).filter fun p => p.2 = r with hS
    rcases S.eq_empty_or_nonempty with h | ⟨p, hp⟩
    · simp [h]
    have hr : ∀ i, r i ≠ 0 := by
      simp only [hS, mem_filter] at hp
      rw [← hp.2]; exact hp.1.2
    rw [← Finset.card_image_of_injOn (f := Prod.fst)]
    · refine fixed_r_power hd sp O r hr _ fun γ hγ => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hγ
      simp only [hS, B, mem_filter] at hp
      rw [← hp.2]; exact hp.1.1.2
    · intro p hp q hq h
      simp only [hS, coe_filter, Set.mem_setOf_eq] at hp hq
      exact Prod.ext h (hp.2.trans hq.2.symm)
  · calc _ ≤ (univ.biUnion fun i : Fin l =>
            univ.filter fun p : F × (Fin l → F) => p.2 i = 0).card := by
          refine card_le_card fun p hp => ?_
          have := (mem_filter.1 hp).2
          push Not at this
          simpa using this
      _ ≤ ∑ _i : Fin l, Fintype.card F ^ l := by
          refine card_biUnion_le.trans (sum_le_sum fun i _ => le_trans ?_ (card_one i))
          refine card_le_card_of_injOn (fun p => (p.1, fun j => 1 - p.2 j)) (fun p hp => ?_)
            fun p _ q _ h => ?_
          · simpa using hp
          · simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1 (funext fun j => by simpa using congrFun h.2 j)
      _ = _ := by simp

/-- The mask has weight g^m, and the linear part of the other claims' messages is sum_(k<m) g^k O_k r.
One set of at most (m.d.l + l)|F|^l pairs (g, r) holds the exceptions for every table a0 of fixed
readings and every affine part, which may depend on g and r in any way. -/
theorem readings_injective_power [Fintype F] (hd : 0 < d) (sp : Fin d → Λ) {m : ℕ}
    (O : Fin m → (Fin l → F) → (Λ → Row l → F) →ₗ[F] (Fin l → F[X])) :
    ∃ Bad : Finset (F × (Fin l → F)), Bad.card ≤ (m * (d * l) + l) * Fintype.card F ^ l ∧
      ∀ g r, (g, r) ∉ Bad → ∀ (a0 : Λ → Row l → F) (oth : (Λ → Row l → F) → Fin l → F[X]),
        (∀ a ∈ CosetUp sp a0, ∀ a' ∈ CosetUp sp a0,
          oth a - oth a' = ∑ k : Fin m, g ^ (k : ℕ) • O k r (a - a')) →
        Set.InjOn (viewUp sp oth (g ^ m) r) (CosetUp sp a0) := by
  classical
  refine ⟨_, count_power hd sp O, fun g r hp a0 oth hO a ha a' ha' hv => ?_⟩
  by_contra hne
  simp only [viewUp, Prod.mk.injEq] at hv
  have mk : ∀ a : Λ → Row l → F, msg l (Gup fun e row => C (a (sp e) row)) r =
      turn l (maskL sp (fun j => 1 - r j) (flipL Λ l a)) := fun a => funext fun i => msg_Gup _ r i
  have sm : ∀ a : Λ → Row l → F, (∑ b : Row l, Gup (fun e => a (sp e)) fun j => bit (b j)) =
      maskSum sp l (flipL Λ l a) := fun a => (sum_flip _).symm
  rw [mk, mk, sm, sm] at hv
  refine hp (mem_filter.2 ⟨mem_univ _, flipL Λ l (a - a'), ⟨⟨fun lam row hf => ?_, fun lam => ?_⟩, ?_⟩,
    fun h => hne (sub_eq_zero.1 ((flipL Λ l).map_eq_zero_iff.1 h)), ?_⟩)
  · have hf' := mt free_flip.1 hf
    exact sub_eq_zero.2 ((ha lam _ hf').trans (ha' lam _ hf').symm)
  · refine (mle_flip ((a - a') lam) r).trans ?_
    have := sub_eq_zero.2 (congrFun hv.2.2 lam)
    simpa [mle, sub_mul, Finset.sum_sub_distrib] using this
  · show maskSum sp l _ = 0
    rw [map_sub, map_sub, hv.1, sub_self]
  · have ff : flipL (F := F) Λ l (flipL Λ l (a - a')) = a - a' := (flipL Λ l).left_inv (a - a')
    have e := congrArg (sent d l) (hO a ha a' ha')
    simp only [map_sum, map_smul] at e
    show g ^ m • _ + ∑ k : Fin m, g ^ (k : ℕ) • sent d l (O k r (flipL Λ l (flipL Λ l (a - a')))) = 0
    rw [ff, ← e, ← sub_eq_zero.2 hv.2.1]
    simp only [map_sub, map_add, map_smul, smul_sub]
    abel

/-- the view with whole round polynomials -/
noncomputable def fullUp (sp : Fin d → Λ) (oth : (Λ → Row l → F) → Fin l → F[X]) (w : F)
    (r : Fin l → F) (a : Λ → Row l → F) : F × (Fin l → F[X]) × (Λ → F) :=
  (∑ b : Row l, Gup (fun e => a (sp e)) fun j => bit (b j),
   oth a + w • msg l (Gup fun e row => C (a (sp e) row)) r,
   fun lam => mle (a lam) r)

/-- views passing the verifier's checks: degree ≤ d, and a chain from c0 + w.sum to the final value
computed from the lane values -/
def ChkUp (sp : Fin d → Λ) (c0 : F) (φ : (Λ → F) → F) (w : F) (r : Fin l → F) :
    Set (F × (Fin l → F[X]) × (Λ → F)) :=
  {v | (∀ i, (v.2.1 i).natDegree ≤ d) ∧ chain l (c0 + w * v.1) v.2.1 r
    (φ v.2.2 + w * ∑ e, (∏ i, r i) ^ e.val * v.2.2 (sp e))}

lemma turn_turn (m : Fin l → F[X]) : turn l (turn l m) = m := funext fun _ => flip_flip _

lemma turn_deg (m : Fin l → F[X]) : (∀ i, (turn l m i).natDegree ≤ d) ↔ ∀ i, (m i).natDegree ≤ d := by
  have hY : (1 - X : F[X]).natDegree ≤ 1 := by compute_degree
  have h : ∀ m : Fin l → F[X], (∀ i, (m i).natDegree ≤ d) → ∀ i, (turn l m i).natDegree ≤ d :=
    fun m hm i => natDegree_comp_le.trans (by simpa using Nat.mul_le_mul (hm i) hY)
  exact ⟨fun hm => by simpa only [turn_turn] using h _ hm, h m⟩

lemma turn_chain (c : F) (m : Fin l → F[X]) (r : Fin l → F) (f : F) :
    chain l c (turn l m) (fun j => 1 - r j) f ↔ chain l c m r f := by
  refine ⟨fun h => ?_, fun h => chain_flip l c m _ f (by simpa using h)⟩
  rw [← turn_turn m]
  exact chain_flip l c _ r f h

/-- If the other claims are true for all free cells, w ≠ 0, the masking lanes are distinct and the view is
injective, then every view that passes the checks comes from exactly one value of the free cells. -/
theorem onto_up [Fintype F] (sp : Fin d → Λ) (hsp : Function.Injective sp) (a0 : Λ → Row l → F)
    (oth : (Λ → Row l → F) → Fin l → F[X]) (c0 : F) (φ : (Λ → F) → F) (w : F) (hw : w ≠ 0)
    (r : Fin l → F) (hdeg : ∀ a ∈ CosetUp sp a0, ∀ i, (oth a i).natDegree ≤ d)
    (hch : ∀ a ∈ CosetUp sp a0, chain l c0 (oth a) r (φ fun lam => mle (a lam) r))
    (hinj : Set.InjOn (viewUp sp oth w r) (CosetUp sp a0)) :
    Set.BijOn (fullUp sp oth w r) (CosetUp sp a0) (ChkUp sp c0 φ w r) := by
  have ff : ∀ a : Λ → Row l → F, flipL Λ l (flipL Λ l a) = a := (flipL Λ l).left_inv
  have hc : ∀ a, flipL Λ l a ∈ Coset sp (flipL Λ l a0) ↔ a ∈ CosetUp sp a0 := fun a =>
    ⟨fun h lam row hf => by
      have := h lam (flipE l row) fun h' => hf (by rw [← flipE_flipE row]; exact free_flip.2 h')
      rw [← flipE_flipE row]; exact this,
    fun h lam row hf => h lam _ (mt free_flip.1 hf)⟩
  have hc' : ∀ a ∈ Coset sp (flipL Λ l a0), flipL Λ l a ∈ CosetUp sp a0 := fun a ha =>
    (hc _).1 (by rwa [ff])
  have inj : Set.InjOn (fullUp sp oth w r) (CosetUp sp a0) := fun a ha a' ha' e =>
    hinj ha ha' (congrArg (fun v : F × (Fin l → F[X]) × (Λ → F) => (v.1, sent d l v.2.1, v.2.2)) e)
  let Φ : F × (Fin l → F[X]) × (Λ → F) → F × (Fin l → F[X]) × (Λ → F) :=
    fun v => (v.1, turn l v.2.1, v.2.2)
  have ΦΦ : Function.Involutive Φ := fun v => by simp only [Φ, turn_turn]
  have key : ∀ a, view sp (fun _ a => turn l (oth (flipL Λ l a))) w (fun j => 1 - r j) (flipL Λ l a) =
      Φ (fullUp sp oth w r a) := fun a => by
    refine Prod.ext (sum_flip _) (Prod.ext ?_ (funext fun lam => mle_flip _ _))
    have mk : msg l (Gup fun e row => C (a (sp e) row)) r =
        turn l (maskL sp (fun j => 1 - r j) (flipL Λ l a)) := funext fun i => msg_Gup _ r i
    simp only [view, Φ, fullUp, ff, mk, map_add, map_smul, turn_turn]
    rfl
  have hΦ : ∀ v, Φ v ∈ Chk sp c0 φ w (fun j => 1 - r j) ↔ v ∈ ChkUp sp c0 φ w r := fun v => by
    simp only [Chk, ChkUp, Φ, Set.mem_setOf_eq, turn_deg, turn_chain, sub_sub_cancel, Finset.prod_pow]
  have B := onto sp hsp (flipL Λ l a0) (fun _ a => turn l (oth (flipL Λ l a))) c0 φ w hw
    (fun j => 1 - r j) (fun a ha => (turn_deg _).2 (hdeg _ (hc' a ha)))
    (fun a ha => (turn_chain _ _ _ _).2 (by
      have e : (fun lam => mle (a lam) fun j => 1 - r j) = fun lam => mle (flipL Λ l a lam) r := by
        funext lam
        conv_lhs => rw [← ff a]
        exact mle_flip (flipL Λ l a lam) r
      rw [e]; exact hch _ (hc' a ha)))
    (fun a ha a' ha' e => by
      rw [← ff a, ← ff a', key, key] at e
      exact (flipL Λ l).injective (inj (hc' a ha) (hc' a' ha') (ΦΦ.injective e)))
  refine ⟨fun a ha => (hΦ _).1 (key a ▸ B.mapsTo ((hc a).2 ha)), inj, fun v hv => ?_⟩
  obtain ⟨a, ha, e⟩ := B.surjOn ((hΦ v).2 hv)
  rw [← ff a, key] at e
  exact ⟨_, hc' a ha, ΦΦ.injective e⟩

/-- Let the other claims be linear, with weights sum_(k<m) g^k ω_k that vanish on the free cells. Outside one
set of exceptions, and for g ≠ 0, the free cells are in bijection with the transcripts that pass the checks.
That set of transcripts depends on the fixed readings a0 only through the claimed sum. -/
theorem mask_hides_power [Fintype F] (hd : 2 ≤ d) (sp : Fin d → Λ) (hsp : Function.Injective sp) {m : ℕ}
    (ω : Fin m → Λ → Row l → F) (hω : ∀ k lam row, FreeUp sp lam row → ω k lam row = 0) :
    ∃ Bad : Finset (F × (Fin l → F)), Bad.card ≤ (m * (d * l) + l) * Fintype.card F ^ l ∧
      ∀ g r, (g, r) ∉ Bad → g ≠ 0 → ∀ (a0 W : Λ → Row l → F), W = ∑ k : Fin m, g ^ (k : ℕ) • ω k →
        Set.BijOn
          (fullUp sp (fun a => msg l (H (fun e row => C (W e row)) fun e row => C (a e row)) r) (g ^ m) r)
          (CosetUp sp a0)
          (ChkUp sp (∑ b, ∑ lam, W lam b * a0 lam b) (fun v => ∑ lam, mle (W lam) r * v lam) (g ^ m) r) := by
  obtain ⟨Bad, h1, h2⟩ := readings_injective_power (F := F) (l := l) (by omega : 0 < d) sp
    fun k => laneL fun lam => mle fun row => C (ω k lam row)
  refine ⟨Bad, h1, fun g r hp hg a0 W hW => onto_up sp hsp a0 _ _ _ _ (pow_ne_zero _ hg) r
    (fun a _ i => ((claim_ok l W a r).2 i).trans hd) (fun a ha => ?_) (h2 g r hp a0 _ fun a _ a' _ => ?_)⟩
  · have e : ∀ b lam, W lam b * a0 lam b = W lam b * a lam b := fun b lam => by
      by_cases hf : FreeUp sp lam b
      · simp [hW, Finset.sum_apply, fun k => hω k lam b hf]
      · rw [ha lam b hf]
    simp only [e]
    exact (claim_ok l W a r).1
  · have sym : ∀ u v : Λ → Row l → F, laneL (fun lam => mle fun row => C (u lam row)) r v =
        laneL (fun lam => mle fun row => C (v lam row)) r u := fun u v =>
      congrArg (fun g => msg l g r) (funext fun x => sum_congr rfl fun _ _ => mul_comm _ _)
    refine (map_sub (laneL (fun lam => mle fun row => C (W lam row)) r) a a').symm.trans ?_
    rw [sym, hW, map_sum]
    exact sum_congr rfl fun k _ => by rw [map_smul, sym]

/-- The hiding node: 16 lanes, three of them masking, 11 rounds, weight g^12 and the Pasta prime.
The exceptions are at most 407 p^11 of the p^12 pairs (g, r), a share below 2^-245. -/
theorem three_lanes_pasta (sp : Fin 3 → Fin 16)
    (O : Fin 12 → (Fin 11 → ZMod pasta) → (Fin 16 → Row 11 → ZMod pasta) →ₗ[ZMod pasta]
      (Fin 11 → (ZMod pasta)[X])) :
    ∃ Bad : Finset (ZMod pasta × (Fin 11 → ZMod pasta)),
      Bad.card ≤ 407 * pasta ^ 11 ∧ Bad.card * 2 ^ 245 ≤ pasta ^ 12 ∧
      ∀ g r, (g, r) ∉ Bad → ∀ a0 oth,
        (∀ a ∈ CosetUp sp a0, ∀ a' ∈ CosetUp sp a0,
          oth a - oth a' = ∑ k : Fin 12, g ^ (k : ℕ) • O k r (a - a')) →
        Set.InjOn (viewUp sp oth (g ^ 12) r) (CosetUp sp a0) := by
  obtain ⟨Bad, h1, h2⟩ := readings_injective_power (by norm_num : 0 < 3) sp O
  rw [ZMod.card] at h1
  refine ⟨Bad, h1, ?_, h2⟩
  have hp : 407 * 2 ^ 245 ≤ pasta := by unfold pasta; norm_num
  calc Bad.card * 2 ^ 245 ≤ 407 * pasta ^ 11 * 2 ^ 245 := Nat.mul_le_mul_right _ h1
    _ = pasta ^ 11 * (407 * 2 ^ 245) := by ring
    _ ≤ pasta ^ 11 * pasta := Nat.mul_le_mul_left _ hp
    _ = pasta ^ 12 := (pow_succ _ _).symm

/-- The count for an independent weight, (d.l + l)|F|^l, does not hold under the premise of
readings_injective_power: with one lane and two rounds it is 4|F|^2, while any m values of g can be
exceptions for every r. Here the other claims are multiples of the mask. -/
theorem power_roots_not_injective (s : Finset F) :
    ∃ O : Fin s.card → (Fin 2 → F) → (Unit → Row 2 → F) →ₗ[F] (Fin 2 → F[X]), ∀ g ∈ s, ∀ r,
      ¬ Set.InjOn (viewUp (d := 1) (fun _ => ()) (fun a => ∑ k : Fin s.card, g ^ (k : ℕ) • O k r a)
        (g ^ s.card) r) (CosetUp (fun _ : Fin 1 => ()) 0) := by
  let P : F[X] := ∏ c ∈ s, (X - C c)
  have hm : P.Monic := monic_prod_X_sub_C _ _
  have hn : P.natDegree = s.card := by simp [P, natDegree_prod_of_monic, monic_X_sub_C]
  let M : (Fin 2 → F) → (Unit → Row 2 → F) →ₗ[F] (Fin 2 → F[X]) := fun r =>
    turn 2 ∘ₗ maskL (d := 1) (fun _ => ()) (fun j => 1 - r j) ∘ₗ (flipL Unit 2).toLinearMap
  refine ⟨fun k r => P.coeff k • M r, fun g hg r h => gamma_zero_not_injective (fun j => 1 - r j) ?_⟩
  have hP : ∑ k : Fin s.card, g ^ (k : ℕ) * P.coeff k + g ^ s.card = 0 := by
    have e : P.eval g = 0 := by
      simp only [P, eval_prod]
      exact prod_eq_zero hg (by simp)
    rw [hm.as_sum, hn] at e
    simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C] at e
    rw [Fin.sum_univ_eq_sum_range (fun k => g ^ k * P.coeff k), add_comm, ← e]
    simp only [mul_comm]
  have z : ∀ a : Unit → Row 2 → F, ∑ k : Fin s.card, g ^ (k : ℕ) • (P.coeff k • M r) a +
      g ^ s.card • msg 2 (Gup (d := 1) fun _ row => C (a () row)) r = 0 := fun a => by
    have e : msg 2 (Gup (d := 1) fun _ row => C (a () row)) r = M r a :=
      funext fun i => msg_Gup (fun _ => a ()) r i
    rw [e]
    simp only [LinearMap.smul_apply, smul_smul, ← Finset.sum_smul, ← add_smul, hP, zero_smul]
  have ff : ∀ a : Unit → Row 2 → F, flipL Unit 2 (flipL Unit 2 a) = a := (flipL Unit 2).left_inv
  have hc : ∀ a ∈ Coset (fun _ : Fin 1 => ()) (0 : Unit → Row 2 → F),
      flipL Unit 2 a ∈ CosetUp (fun _ : Fin 1 => ()) 0 := fun a ha lam row hf =>
    ha lam _ fun h => hf (by rw [← flipE_flipE row]; exact free_flip.2 h)
  intro a ha a' ha' hv
  refine (flipL Unit 2).injective (h (hc a ha) (hc a' ha') ?_)
  simp only [view, Prod.mk.injEq] at hv
  have sm : ∀ a : Unit → Row 2 → F,
      (∑ b : Row 2, Gup (d := 1) (fun _ => flipL Unit 2 a ()) fun j => bit (b j)) =
        ∑ b : Row 2, G (d := 1) (fun _ => a ()) fun j => bit (b j) := fun a => by
    rw [← sum_flip]
    conv_rhs => rw [← ff a]
    rfl
  have vl : ∀ a : Unit → Row 2 → F, mle (flipL Unit 2 a ()) r = mle (a ()) fun j => 1 - r j := fun a => by
    rw [← mle_flip]
    conv_rhs => rw [← ff a]
    rfl
  refine Prod.ext ((sm a).trans (hv.1.trans (sm a').symm)) (Prod.ext ?_ (funext fun _ => ?_))
  · exact congrArg (sent 1 2) ((z _).trans (z _).symm)
  · exact (vl a).trans ((congrFun hv.2.2 ()).trans (vl a').symm)
end LaneMaskMaps
#print axioms LaneMaskMaps.readings_injective_power
#print axioms LaneMaskMaps.three_lanes_pasta
#print axioms LaneMaskMaps.power_roots_not_injective
#print axioms LaneMaskMaps.mask_hides_power
