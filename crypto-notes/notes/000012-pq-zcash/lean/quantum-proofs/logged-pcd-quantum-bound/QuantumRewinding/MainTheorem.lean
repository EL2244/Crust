import QuantumRewinding.NameBound
/-! The main theorem. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical in
/-- The fork bound, counting only the sites that an accepted path can show. -/
theorem forks_live {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
    {T : Type} [Fintype T] (f : Pt → Frames T (Sp A Pt Val)) (φ : Sp A Pt Val) {rb τ0 B : ℝ} (ok : Pt → Finset Val)
    (L3 : ∀ {Site : Type} [Fintype Site] (pt : Site → Pt) (s : Pt → ℝ)
      (_ : ∀ z, ((univ.filter fun β => pt β = z).card : ℝ) ≤ s z) (acc : Bas A Pt Val → Prop) (shows : Site → A → Prop)
      (_ : ∀ a, ((univ.filter fun β => shows β a).card : ℝ) ≤ rb)
      (_ : ∀ β b, acc b → shows β b.1 → b.2 (pt β) ∈ ok (pt β)),
      ∑ β, ev ((f (pt β)).filt (pj fun b => acc b ∧ shows β b.1) (cell (pt β) (avg (ok (pt β))))
        (τ0 / (dens ok (pt β) * s (pt β)))) φ ≤ B)
    {Site : Type} [Fintype Site] (pt : Site → Pt) (s : Pt → ℝ) (acc : Bas A Pt Val → Prop) (shows : Site → A → Prop)
    (hs : ∀ z, ((univ.filter fun β => pt β = z ∧ ∃ b, acc b ∧ shows β b.1).card : ℝ) ≤ s z)
    (hshow : ∀ a, ((univ.filter fun β => shows β a).card : ℝ) ≤ rb)
    (hz : ∀ β b, acc b → shows β b.1 → b.2 (pt β) ∈ ok (pt β)) :
    ∑ β, ev ((f (pt β)).filt (pj fun b => acc b ∧ shows β b.1) (cell (pt β) (avg (ok (pt β))))
      (τ0 / (dens ok (pt β) * s (pt β)))) φ ≤ B := by
  rw [← Fintype.sum_subtype_add_sum_subtype fun β => ∃ b, acc b ∧ shows β b.1,
    Finset.sum_eq_zero (s := (univ : Finset {β // ¬ ∃ b, acc b ∧ shows β b.1})) fun β _ => by
      rw [pj_false (not_exists.1 β.2), Frames.filt, mul_zero, ev_zero], add_zero]
  refine L3 (Site := {β // ∃ b, acc b ∧ shows β b.1}) (fun β => pt β.1) s (fun z => le_trans ?_ (hs z)) acc
    (fun β => shows β.1) (fun a => le_trans ?_ (hshow a)) fun β => hz β.1
  · exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
      (fun β hβ => by simpa using ⟨by simpa using hβ, by simpa using β.2⟩) Subtype.val_injective.injOn
  · exact_mod_cast Finset.card_le_card_of_injOn Subtype.val (fun β hβ => by simpa using hβ)
      Subtype.val_injective.injOn

namespace Data
open Classical
variable {M : Data}
/-- r̄ = r(d+1). -/
def rb (M : Data) : ℝ := M.r * (M.d + 1)
theorem Hyp.showT_card (h : M.Hyp) (a : M.A) : ((univ.filter fun β => M.showT β a).card : ℝ) ≤ M.rb := by
  have : (univ.filter fun β => M.showT β a) ⊆ (range M.r ×ˢ range (M.d + 1)).image
      fun x => (M.pt (M.rc a x.2) x.1, M.sl a x.2) := fun β hβ => by
    obtain ⟨j, hj, i, hi, e⟩ := (mem_filter.1 hβ).2
    exact mem_image.2 ⟨(i, j), mem_product.2 ⟨mem_range.2 (hi.trans_le (h.rd_le _)),
      mem_range.2 (Nat.lt_succ_of_le (hj.trans (h.dep_le a)))⟩, e⟩
  have c := (Finset.card_le_card this).trans Finset.card_image_le
  rw [Finset.card_product, card_range, card_range] at c
  rw [rb]; exact_mod_cast c
theorem Hyp.showR_card (h : M.Hyp) (a : M.A) : ((univ.filter fun β => M.showR β a).card : ℝ) ≤ M.rb := by
  have : (univ.filter fun β => M.showR β a) ⊆ (range M.d).image (M.rs a) := fun β hβ => by
    obtain ⟨j, hj, e⟩ := (mem_filter.1 hβ).2
    exact mem_image.2 ⟨j, mem_range.2 (hj.trans_le (h.dep_le a)), e⟩
  have c := (Finset.card_le_card this).trans Finset.card_image_le
  have r : 1 ≤ M.r := (h.rd_pos (M.pt (M.rc a 0) 0)).trans_le (h.rd_le _)
  rw [card_range] at c
  rw [rb]; exact_mod_cast c.trans (by nlinarith)
/-- The hypotheses make the games of the name bound valid: the content is a preimage of the name in the point. -/
theorem Hyp.name_valid (h : M.Hyp) {u : M.Item} {b : M.Bs} (hu : M.hasI u b) : M.hnm u.2.2 = M.name u.1 u.2.1 := by
  obtain ⟨ac, j, hj, rfl⟩ := hu
  exact (h.AName b ac j hj).symm
end Data

namespace Par
open Classical
variable {M : Data} (P : Par M)
/-- s_β bounds the number of sites of its kind at z. -/
structure Sites : Prop where
  test : ∀ z, ((univ.filter fun β : M.TS => β.1 = z ∧ ∃ b, M.acc b ∧ M.showT β b.1).card : ℝ) ≤ P.sT z
  read : ∀ z, ((univ.filter fun β : M.RS => β.1 = z ∧ ∃ b, M.acc b ∧ M.showR β b.1).card : ℝ) ≤ P.sR z
variable {P}
theorem forks_of (h : M.Hyp) (s : P.Sites) (φ : M.Hs) {B : ℝ}
    (L3 : ∀ {Site : Type} [Fintype Site] (pt : Site → M.Pt) (s : M.Pt → ℝ)
      (_ : ∀ z, ((univ.filter fun β => pt β = z).card : ℝ) ≤ s z) (acc : M.Bs → Prop) (shows : Site → M.A → Prop)
      (_ : ∀ a, ((univ.filter fun β => shows β a).card : ℝ) ≤ M.rb)
      (_ : ∀ β b, acc b → shows β b.1 → b.2 (pt β) ∈ M.ok (pt β)),
      ∑ β, ev ((P.f (pt β)).filt (pj fun b => acc b ∧ shows β b.1) (cell (pt β) (avg (M.ok (pt β))))
        (P.τ0 / (dens M.ok (pt β) * s (pt β)))) φ ≤ P.τ0 * B) : P.Forks φ B :=
  ⟨forks_live P.f φ M.ok L3 Prod.fst P.sT M.acc M.showT s.test h.showT_card (by
      rintro β b ac ⟨j, hj, i, hi, rfl⟩; exact h.AOk b ac j hj i hi),
   forks_live P.f φ M.ok L3 Prod.fst P.sR M.acc M.showR s.read h.showR_card (by
      rintro β b ac ⟨j, hj, rfl⟩; exact h.AOk b ac (j + 1) hj _ (h.io_lt' ac hj))⟩

/-- The hash terms: bounds on the advantages of the explicit games. -/
structure Games (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) (φ : M.Hs) (lb Cdg Ctr Cnm Col : ℝ) : Prop where
  dg0 : 0 ≤ Cdg
  tr0 : 0 ≤ lb * Ctr
  nm0 : 0 ≤ Cnm
  nameT : P.nameT1 φ - P.nameT2 φ ≤ M.rb * Cnm
  nameR : P.nameR1 φ - P.nameR0 φ ≤ M.d * Cnm
  nameR' : P.nameR2 φ - P.nameR1 φ ≤ M.d * Cnm
  fill : ∀ i < M.r, ∀ j < Φ.Jmax, fillGame hP h Φ φ i j ≤ Cdg + if i = 0 then lb * Ctr else 0
  col : colGame hP h Φ φ ≤ Col

/-- The name bound. -/
theorem names (hP : P.Hyp) (h : M.Hyp) {φ : M.Hs} {B Cnm : ℝ} (k : P.Forks φ B)
    (g : P.nameT1 φ - P.nameT2 φ ≤ M.rb * Cnm) : P.nameT1 φ ≤ 1.03 * (P.τ0 * B) + M.rb * Cnm := by
  linarith [k.nameT2 hP h]
theorem Games.fills {hP : P.Hyp} {h : M.Hyp} {Φ : FP M} {φ : M.Hs} {lb Cdg Ctr Cnm Col : ℝ}
    (g : Games hP h Φ φ lb Cdg Ctr Cnm Col) :
    6 / 14.21 * ∑ a ∈ range M.r ×ˢ range Φ.Jmax, fillGame hP h Φ φ a.1 a.2 + colGame hP h Φ φ
      ≤ Φ.Jmax / 2 * (M.r * Cdg + lb * Ctr) + Col := by
  have c : ∑ a ∈ range M.r ×ˢ range Φ.Jmax, fillGame hP h Φ φ a.1 a.2 ≤ Φ.Jmax * (M.r * Cdg + lb * Ctr) := by
    rw [Finset.sum_product_right]
    refine (Finset.sum_le_card_nsmul _ _ (M.r * Cdg + lb * Ctr) fun j hj => ?_).trans (by rw [card_range, nsmul_eq_mul])
    refine (Finset.sum_le_sum fun i hi => g.fill i (mem_range.1 hi) j (mem_range.1 hj)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul, Finset.sum_ite_eq']
    split_ifs <;> linarith [g.tr0]
  have c0 : 0 ≤ Φ.Jmax * (M.r * Cdg + lb * Ctr) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) g.dg0) g.tr0)
  linarith [g.col]
theorem core (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) (hΦ : Φ.Hyp P.ν) (φ : M.Hs) (hφ : ‖φ‖ ^ 2 = 1) {B : ℝ}
    (k : P.Forks φ B) {lb Cdg Ctr Cnm Col : ℝ} (g : Games hP h Φ φ lb Cdg Ctr Cnm Col) :
    ‖pj M.acc φ‖ ^ 2 - (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ ≤
      1.03 * B * (P.εh + P.τ0) + P.nameR2 φ + Φ.ζ + M.d * (eta M.K P.C + Φ.ζ')
        + (M.d + 1) * (Φ.Jmax / 2 * (M.r * Cdg + lb * Ctr) + Col + M.r * P.α * Cnm) := by
  have t := total hP h Φ hΦ φ
  have a := mul_le_mul_of_nonneg_left (names hP h k g.nameT) hP.α_pos
  have e : P.α * P.τ0 = P.τ0 + P.εh := by have := hP.τ0.ne'; rw [α]; field_simp
  have c2 := mul_le_mul_of_nonneg_left g.fills (show (0 : ℝ) ≤ M.d + 1 by positivity)
  have e2 : P.α * (1.03 * (P.τ0 * B) + M.rb * Cnm) = 1.03 * B * (P.τ0 + P.εh) + (M.d + 1) * (M.r * P.α * Cnm) := by
    rw [← e, Data.rb]; ring
  rw [hφ] at t
  linarith
/-- The main theorem for any frames that obey the fork bound with Λ² = B. -/
theorem main_forks (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) (hΦ : Φ.Hyp P.ν) (φ : M.Hs) (hφ : ‖φ‖ ^ 2 = 1) {B : ℝ}
    (k : P.Forks φ B) {lb Cdg Ctr Cnm Col : ℝ} (g : Games hP h Φ φ lb Cdg Ctr Cnm Col) :
    ‖pj M.acc φ‖ ^ 2 - (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ ≤
      1.03 * B * (P.εh + 2 * P.τ0) + Φ.ζ + M.d * (eta M.K P.C + Φ.ζ')
        + (M.d + 1) * (Φ.Jmax / 2 * (M.r * Cdg + lb * Ctr) + Col + (3 + M.r * P.α) * Cnm) := by
  have t := core hP h Φ hΦ φ hφ k g
  have d0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) M.d) g.nm0
  linarith [k.nameR0 hP h, g.nameR, g.nameR', g.nm0]
theorem depth_zero_bound (hP : P.Hyp) (h : M.Hyp) (d : M.d = 0) (Φ : FP M) (hΦ : Φ.Hyp P.ν) (φ : M.Hs) (hφ : ‖φ‖ ^ 2 = 1) {B : ℝ}
    (k : P.Forks φ B) {lb Cdg Ctr Cnm Col : ℝ} (g : Games hP h Φ φ lb Cdg Ctr Cnm Col) :
    ‖pj M.acc φ‖ ^ 2 - (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ ≤
      1.03 * B * (P.εh + P.τ0) + Φ.ζ + (Φ.Jmax / 2 * (M.r * Cdg + lb * Ctr) + Col + (1 + M.r * P.α) * Cnm) := by
  have t := core hP h Φ hΦ φ hφ k g
  have z : P.nameR2 φ = 0 := by simp [nameR2, no_read h d]
  rw [z, d] at t
  push_cast at t
  linarith [g.nm0]

/-- The parameters P with the frames of the adversary 𝒜. -/
def on (P : Par M) (𝒜 : Adv M.A M.Pt M.Val) (hr : 0 < M.rb) : Par M :=
  { T := Fin (𝒜.q + 1), f := fun _ => 𝒜.frames hr, ψ := P.ψ, τ0 := P.τ0, εh := P.εh, sT := P.sT, sR := P.sR, μT := P.μT,
    μR := P.μR, nT := P.nT, nR := P.nR, n := P.n, C := P.C }
theorem forks_on (h : M.Hyp) (𝒜 : Adv M.A M.Pt M.Val) (hr : 0 < M.rb) (hτ : 0 < P.τ0) (s : (P.on 𝒜 hr).Sites) :
    (P.on 𝒜 hr).Forks 𝒜.φ (Lam 𝒜.q M.rb ^ 2) :=
  forks_of h s _ fun pt s a acc shows b c => forks 𝒜 hr hτ M.ok h.ok_ne pt s a acc shows b c
end Par

end QuantumRewinding
