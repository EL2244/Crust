import Glaze.Statement.Verifiers
import Common.Tools.Mean

/-! # Lemma V (a) of proofs/glaze-variants.md: answers under pairwise masks

Given the answers so far, the distribution of the masks fits every recorded answer, and is unchanged by each shift that
keeps the pads of the parties that have answered. While another honest party has not answered under the label, a shift
along the mask with that party moves the next pad by any amount, so the next answer is uniform. At the last answer the
pads sum to zero. -/
noncomputable section
namespace Glaze.Proof
open Finset Common Classical Glaze

variable {N : ℕ} {L Γ α : Type} [AddCommGroup Γ] (H : L → Finset (Fin N))

lemma padOf_add (m e : Masks N L Γ) (ℓ : L) (i : Fin N) : padOf H (m + e) ℓ i = padOf H m ℓ i + padOf H e ℓ i := by
  unfold padOf
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · simp only [Pi.add_apply, neg_add]
  · simp

/-- The pads of the honest signers of a label sum to zero. -/
lemma sum_padOf (m : Masks N L Γ) (ℓ : L) : ∑ i ∈ H ℓ, padOf H m ℓ i = 0 := by
  have e : ∀ i j : Fin N, (if i < j then m ℓ i j else if j < i then -m ℓ j i else 0) =
      (if i < j then m ℓ i j else 0) - (if j < i then m ℓ j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  simp only [padOf, e, sum_sub_distrib]
  rw [sum_comm (s := H ℓ) (t := H ℓ) (f := fun i j => if j < i then m ℓ j i else 0), sub_self]

/-- The shift by `δ` along the mask of `i` and `j` under `ℓ`. -/
def along (ℓ : L) (i j : Fin N) (δ : Γ) : Masks N L Γ := fun ℓ' a b =>
  if ℓ' = ℓ ∧ a = i ∧ b = j then δ else if ℓ' = ℓ ∧ a = j ∧ b = i then -δ else 0

lemma padOf_along_eq {ℓ : L} {i j : Fin N} (hij : j ≠ i) (δ : Γ) (ℓ' : L) (k : Fin N) :
    padOf H (along ℓ i j δ) ℓ' k = ∑ t ∈ H ℓ', along ℓ i j δ ℓ' k t := by
  unfold padOf
  refine sum_congr rfl fun t _ => ?_
  rcases lt_trichotomy k t with h | h | h
  · rw [if_pos h]
  · subst h
    rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), along, if_neg, if_neg]
    · rintro ⟨-, rfl, h⟩; exact hij h.symm.symm |>.elim
    · rintro ⟨-, rfl, h⟩; exact hij h.symm
  · rw [if_neg h.not_gt, if_pos h]
    unfold along
    by_cases h1 : ℓ' = ℓ ∧ t = i ∧ k = j
    · rw [if_pos h1, if_neg, if_pos ⟨h1.1, h1.2.2, h1.2.1⟩]
      rintro ⟨-, h2, -⟩; exact hij (h1.2.2.symm.trans h2)
    · rw [if_neg h1]
      by_cases h2 : ℓ' = ℓ ∧ t = j ∧ k = i
      · rw [if_pos h2, if_pos ⟨h2.1, h2.2.2, h2.2.1⟩, neg_neg]
      · rw [if_neg h2, if_neg fun h => h2 ⟨h.1, h.2.2, h.2.1⟩, if_neg fun h => h1 ⟨h.1, h.2.2, h.2.1⟩, neg_zero]

lemma padOf_along_self {ℓ : L} {i j : Fin N} (hj : j ∈ H ℓ) (hij : j ≠ i) (δ : Γ) :
    padOf H (along ℓ i j δ) ℓ i = δ := by
  rw [padOf_along_eq H hij, sum_eq_single_of_mem j hj]
  · simp [along]
  · intro t _ ht
    simp [along, ht, hij.symm]

lemma padOf_along_other {ℓ ℓ' : L} {i j k : Fin N} (hij : j ≠ i) (δ : Γ) (hi : ¬ (ℓ' = ℓ ∧ k = i))
    (hj : ¬ (ℓ' = ℓ ∧ k = j)) : padOf H (along ℓ i j δ) ℓ' k = 0 := by
  rw [padOf_along_eq H hij]
  refine sum_eq_zero fun t _ => ?_
  rw [along, if_neg fun h => hi ⟨h.1, h.2.1⟩, if_neg fun h => hj ⟨h.1, h.2.1⟩]

/-- The distribution `μ` of the masks fits the book `b`, and each shift that keeps the recorded pads keeps it. -/
structure Fitting (b : Book N L Γ) (μ : PMF (Masks N L Γ)) : Prop where
  fits : ∀ m ∈ μ.support, ∀ ℓ j p, b ℓ j = some p → p.1 + padOf H m ℓ j = p.2
  shift : ∀ e : Masks N L Γ, (∀ ℓ j, b ℓ j ≠ none → padOf H e ℓ j = 0) → μ.map (· + e) = μ

lemma noted_ne_none {b : Book N L Γ} (x : Request N L Γ) (a : Γ) {ℓ : L} {j : Fin N} (h : b ℓ j ≠ none) :
    x.noted b a ℓ j ≠ none := by
  unfold Request.noted
  split_ifs
  · simp
  · exact h

lemma noted_self (b : Book N L Γ) (x : Request N L Γ) (a : Γ) : x.noted b a x.label x.party = some (x.value, a) :=
  if_pos ⟨rfl, rfl⟩

variable {H}

/-- At the last answer under a label, the masked value is the closing value. -/
lemma Fitting.last {b : Book N L Γ} {μ : PMF (Masks N L Γ)} (h : Fitting H b μ) {x : Request N L Γ} (hx : x.Allowed H b)
    (hl : x.Last H b) {m : Masks N L Γ} (hm : m ∈ μ.support) :
    x.value + padOf H m x.label x.party = x.closing H b := by
  have h0 := sum_padOf H m x.label
  rw [← add_sum_erase _ _ hx.1] at h0
  rw [Request.closing, eq_neg_of_add_eq_zero_left h0, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 (hl j (mem_of_mem_erase hj) (ne_of_mem_erase hj))
  rw [hp, Option.elim_some, ← h.fits m hm _ _ p hp]
  abel

lemma Fitting.noted_last {b : Book N L Γ} {μ : PMF (Masks N L Γ)} (h : Fitting H b μ) {x : Request N L Γ}
    (hx : x.Allowed H b) (hl : x.Last H b) : Fitting H (x.noted b (x.closing H b)) μ := by
  refine ⟨fun m hm ℓ j p hp => ?_, fun e he => h.shift e fun ℓ j hb => he ℓ j (noted_ne_none x _ hb)⟩
  unfold Request.noted at hp
  split_ifs at hp with c
  · obtain ⟨rfl, rfl⟩ := c
    obtain rfl := Option.some.inj hp
    exact h.last hx hl hm
  · exact h.fits m hm ℓ j p hp

/-- The masks moved along the pair of the party and `j`, so that the answer is `a`. -/
def moved (H : L → Finset (Fin N)) (x : Request N L Γ) (j : Fin N) (a : Γ) (m : Masks N L Γ) : Masks N L Γ :=
  m + along x.label x.party j (a - (x.value + padOf H m x.label x.party))

lemma Fitting.noted_moved {b : Book N L Γ} {μ : PMF (Masks N L Γ)} (h : Fitting H b μ) {x : Request N L Γ}
    {j : Fin N} (hj : j ∈ H x.label) (hji : j ≠ x.party) (hb : b x.label j = none) (a : Γ) :
    Fitting H (x.noted b a) (μ.map (moved H x j a)) := by
  refine ⟨fun m' hm' ℓ k p hp => ?_, fun e he => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm'
    unfold Request.noted at hp
    split_ifs at hp with c
    · obtain ⟨rfl, rfl⟩ := c
      obtain rfl := Option.some.inj hp
      rw [moved, padOf_add, padOf_along_self H hj hji]
      abel
    · rw [moved, padOf_add, padOf_along_other H hji _ c, add_zero]
      · exact h.fits m hm ℓ k p hp
      · rintro ⟨rfl, rfl⟩
        rw [hb] at hp
        cases hp
  · have h0 : padOf H e x.label x.party = 0 := he _ _ (by rw [noted_self]; simp)
    have hc : (· + e) ∘ moved H x j a = moved H x j a ∘ (· + e) := by
      funext m
      simp only [Function.comp, moved, padOf_add, h0, add_zero]
      abel
    rw [PMF.map_comp, hc, ← PMF.map_comp, h.shift e fun ℓ k hk => he ℓ k (noted_ne_none x a hk)]

lemma bind_congr_support {β γ : Type} (p : PMF β) {f g : β → PMF γ} (h : ∀ b ∈ p.support, f b = g b) :
    p.bind f = p.bind g := by
  ext c
  simp only [PMF.bind_apply]
  refine tsum_congr fun b => ?_
  by_cases z : p b = 0
  · simp [z]
  · rw [h b z]

/-- Before the last answer, the masked value is uniform, and the masks given it are the moved masks. -/
lemma Fitting.fresh [Fintype Γ] {γ : Type} {b : Book N L Γ} {μ : PMF (Masks N L Γ)} (h : Fitting H b μ)
    {x : Request N L Γ} (hx : x.Allowed H b) {j : Fin N} (hj : j ∈ H x.label) (hji : j ≠ x.party)
    (hb : b x.label j = none) (F : Γ → Masks N L Γ → PMF γ) :
    (μ.bind fun m => F (x.value + padOf H m x.label x.party) m) =
      (Common.unif Γ).bind fun a => (μ.map (moved H x j a)).bind (F a) := by
  have inv : ∀ δ, μ.map (· + along x.label x.party j δ) = μ := fun δ => h.shift _ fun ℓ k hk =>
    padOf_along_other H hji δ (by rintro ⟨rfl, rfl⟩; exact hk hx.2) (by rintro ⟨rfl, rfl⟩; exact hk hb)
  calc (μ.bind fun m => F (x.value + padOf H m x.label x.party) m)
      = (Common.unif Γ).bind fun δ => (μ.map (· + along x.label x.party j δ)).bind
          fun m => F (x.value + padOf H m x.label x.party) m := by simp only [inv, PMF.bind_const]
    _ = μ.bind fun m => (Common.unif Γ).bind fun δ =>
          F (x.value + padOf H m x.label x.party + δ) (m + along x.label x.party j δ) := by
        rw [PMF.bind_comm]
        congr 1
        funext δ
        rw [PMF.bind_map]
        congr 1
        funext m
        simp only [Function.comp, padOf_add, padOf_along_self H hj hji, add_assoc]
    _ = μ.bind fun m => (Common.unif Γ).bind fun a => F a (moved H x j a m) := by
        congr 1
        funext m
        conv_rhs => rw [← unif_map_add (x.value + padOf H m x.label x.party), PMF.bind_map]
        congr 1
        funext δ
        simp only [Function.comp, moved, add_sub_cancel_left]
    _ = (Common.unif Γ).bind fun a => (μ.map (moved H x j a)).bind (F a) := by
        rw [PMF.bind_comm]
        congr 1
        funext a
        rw [PMF.bind_map]
        rfl

variable [Fintype L] [Fintype Γ]

lemma run_eq (A : Prog (Request N L Γ) (fun _ => Option Γ) α) : ∀ (b : Book N L Γ) (μ : PMF (Masks N L Γ)),
    Fitting H b μ → (μ.bind fun m => (lawWith (masked H).answer A (m, b)).map Prod.fst) =
      (lawWith (simulated H).answer A b).map Prod.fst := by
  induction A with
  | ret a =>
    intro b μ _
    simp only [lawWith, PMF.pure_map, PMF.bind_const]
  | draw p k ih =>
    intro b μ h
    simp only [lawWith, PMF.map_bind]
    rw [PMF.bind_comm]
    congr 1
    funext c
    exact ih c b μ h
  | ask x k ih =>
    intro b μ h
    by_cases hx : x.Allowed H b
    · have left : ∀ m : Masks N L Γ, lawWith (masked H).answer (.ask x k) (m, b) =
          lawWith (masked H).answer (k (some (x.value + padOf H m x.label x.party)))
            (m, x.noted b (x.value + padOf H m x.label x.party)) := fun m => by
        simp only [lawWith, masked, if_pos hx, PMF.pure_bind]
      simp only [left]
      by_cases hl : x.Last H b
      · have right : lawWith (simulated H).answer (.ask x k) b =
            lawWith (simulated H).answer (k (some (x.closing H b))) (x.noted b (x.closing H b)) := by
          simp only [lawWith, simulated, if_pos hx, if_pos hl, PMF.pure_map, PMF.pure_bind]
        rw [right, ← ih _ _ μ (h.noted_last hx hl)]
        exact bind_congr_support μ fun m hm => by rw [h.last hx hl hm]
      · have right : lawWith (simulated H).answer (.ask x k) b = (Common.unif Γ).bind fun a =>
            lawWith (simulated H).answer (k (some a)) (x.noted b a) := by
          simp only [lawWith, simulated, if_pos hx, if_neg hl, PMF.bind_map]
          rfl
        obtain ⟨j, hj, hji, hb⟩ : ∃ j ∈ H x.label, j ≠ x.party ∧ b x.label j = none := by
          by_contra c
          exact hl fun j hj hji hb => c ⟨j, hj, hji, hb⟩
        rw [right, PMF.map_bind, h.fresh hx hj hji hb fun a m =>
          (lawWith (masked H).answer (k (some a)) (m, x.noted b a)).map Prod.fst]
        congr 1
        funext a
        exact ih _ _ _ (h.noted_moved hj hji hb a)
    · have left : ∀ m : Masks N L Γ, lawWith (masked H).answer (.ask x k) (m, b) =
          lawWith (masked H).answer (k none) (m, b) := fun m => by
        simp only [lawWith, masked, if_neg hx, PMF.pure_bind]
      have right : lawWith (simulated H).answer (.ask x k) b = lawWith (simulated H).answer (k none) b := by
        simp only [lawWith, simulated, if_neg hx, PMF.pure_bind]
      simp only [left, right]
      exact ih _ b μ h

theorem masked : Masked := by
  intro N L Γ α _ _ _ H A
  have h : Fitting H (fun _ _ => none) (Common.unif (Masks N L Γ)) :=
    ⟨fun _ _ _ _ _ hp => (by cases hp), fun e _ => by
      simpa only [add_comm] using unif_map_add (α := Masks N L Γ) e⟩
  exact (PMF.bind_map _ _ _).trans ((run_eq A _ _ h).trans (PMF.pure_bind _ fun s =>
    (lawWith (simulated H).answer A s).map Prod.fst).symm)

end Glaze.Proof
