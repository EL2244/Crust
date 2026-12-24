import Model.Lighter.GaDef
import Model.Skel.FSMain
/-! The count of fresh presignatures, and the size of the table, along a run. -/
namespace Lighter.Layer
open Skel Sig E2E Classical
open Sig.Assemble (coef toq)
open Skel.Dist Skel.Prog
variable {K : Layer} {sb : Ball} {A : Mat} {s : Nat → Int}
namespace Pl
theorem close_inv {Q A α σ : Type} (Inv : σ → Prop) (c₁ c₂ : Q → Nat) (Φ : σ → Nat → Nat → Rat)
    (hΦ : ∀ s n m, 0 ≤ Φ s n m) {st₁ st₂ : Step σ Q A}
    (h : ∀ s q n m, Inv s → c₁ q ≤ n → c₂ q ≤ m → ∃ δ, Close δ (st₁ s q) (st₂ s q) ∧ δ ≤ Φ s n m ∧
      ∀ r, (st₁ s q).Supp r → Inv r.2 ∧ δ + Φ r.2 (n - c₁ q) (m - c₂ q) ≤ Φ s n m)
    (T : Prog Q A α) (n m : Nat) (h₁ : Budget c₁ T n) (h₂ : Budget c₂ T m) (s : σ) (hs : Inv s) :
    Close (Φ s n m) (T.run st₁ s) (T.run st₂ s) := by
  induction T generalizing n m s with
  | ret x => exact (Close.refl _).mono (hΦ s n m)
  | ask q k ih =>
    obtain ⟨δ, hc, hδ, hr⟩ := h s q n m hs h₁.1 h₂.1
    have := hc.bind (δ' := Φ s n m - δ) (by grind)
      (fun r hs => (ih r.1 _ _ (h₁.2 r.1) (h₂.2 r.1) r.2 (hr r hs).1).mono (by have := (hr r hs).2; grind))
    exact this.mono (by grind)
  | coin d k ih => exact Close.mix d (hΦ s n m) (fun x hx => ih x n m (h₁ x hx) (h₂ x hx) s hs)
theorem hash_budget : ∀ l : List Bytes, Budget (fun _ => 1) (hashAll l) l.length
  | [] => trivial
  | _ :: l => ⟨by simp, fun _ => (hash_budget l).bind (m := 0) fun _ => trivial⟩
def isF : Pre → Bool
  | .fresh .. => true
  | _ => false
def cnt (n : Nat) (p : Nat → Bool) : Nat := (List.range n).countP p
theorem cnt_succ (n : Nat) (p : Nat → Bool) : cnt (n + 1) p = cnt n p + if p n then 1 else 0 := by
  simp [cnt, List.range_succ, List.countP_append, List.countP_cons]
theorem cnt_mono {p p' : Nat → Bool} : ∀ n, (∀ i, i < n → p i = true → p' i = true) → cnt n p ≤ cnt n p'
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    have := cnt_mono n fun i hi => h i (by omega)
    have := h n (by omega)
    rw [cnt_succ, cnt_succ]
    cases e : p n <;> cases e' : p' n <;> simp_all <;> omega
theorem cnt_lt {p p' : Nat → Bool} {k : Nat} (h1 : p k = false) (h2 : p' k = true) :
    ∀ n, k < n → (∀ i, i < n → p i = true → p' i = true) → cnt n p + 1 ≤ cnt n p'
  | 0, hk, _ => by omega
  | n + 1, hk, h => by
    rw [cnt_succ, cnt_succ]
    by_cases e : k = n
    · subst e
      have := cnt_mono k fun i hi => h i (by omega)
      simp only [h1, h2, if_true, Bool.false_eq_true, if_false]; omega
    · have := cnt_lt h1 h2 n (by omega) fun i hi => h i (by omega)
      have := h n (by omega)
      cases e : p n <;> cases e' : p' n <;> simp_all <;> omega
theorem cnt_add (n : Nat) (p : Nat → Bool) : ∀ m, cnt (n + m) p ≤ cnt n p + m
  | 0 => Nat.le_refl _
  | m + 1 => by
    have := cnt_add n p m
    rw [← Nat.add_assoc, cnt_succ]; split <;> omega
def fr (σ : Flat Pre) : Nat := cnt (σ.nb * 32) fun j => isF (σ.pre (j / 32, j % 32))
def Inv (K : Layer) (σ : Flat Pre) : Prop := ∀ j R f x xa, σ.pre j = .fresh R f x xa → R ∈ K.rows ∧ 1 ≤ f ∧ f ≤ 63
theorem get_ne {σ : Flat Pre} {i a : Nat} {p : Pre} (h : σ.get .done i a = p) (hp : p ≠ .done) : i < σ.nb ∧ a < 32 ∧ σ.pre (i, a) = p := by
  unfold Flat.get at h
  split at h
  · rename_i g; exact ⟨g.1, g.2, h⟩
  · exact absurd h.symm hp
theorem put_mono (σ : Flat Pre) (i a : Nat) {p : Pre} (hp : isF p = false) (j : Nat × Nat) (h : isF (setAt σ.pre (i, a) p j) = true) : isF (σ.pre j) = true := by
  unfold setAt at h
  split at h
  · rw [hp] at h; cases h
  · exact h
theorem put_inv {σ : Flat Pre} (h : Inv K σ) (i a : Nat) {p : Pre} (hp : isF p = false) {σ' : Flat Pre} (e : σ'.pre = setAt σ.pre (i, a) p) : Inv K σ' := by
  intro j R f x xa g
  rw [e] at g
  unfold setAt at g
  split at g
  · rw [g] at hp; cases hp
  · exact h j R f x xa g
theorem put_le (σ : Flat Pre) (i a : Nat) {p : Pre} (hp : isF p = false) : fr (σ.put i a p) ≤ fr σ :=
  cnt_mono _ fun _ _ h => put_mono σ i a hp _ h
theorem put_lt {σ σ' : Flat Pre} {i a : Nat} (hi : i < σ.nb) (ha : a < 32) (hf : isF (σ.pre (i, a)) = true) {p : Pre} (hp : isF p = false)
    (e : σ'.pre = setAt σ.pre (i, a) p) (e' : σ'.nb = σ.nb) : fr σ' + 1 ≤ fr σ := by
  unfold fr
  rw [e, e']
  have a1 : (i * 32 + a) / 32 = i := by omega
  have a2 : (i * 32 + a) % 32 = a := by omega
  refine cnt_lt (k := i * 32 + a) ?_ ?_ _ (by omega) fun _ _ h => put_mono σ i a hp _ h
  · simp only [a1, a2, setAt_self]; exact hp
  · simp only [a1, a2]; exact hf
theorem add_le (σ : Flat Pre) (b : Nat → Pre) : fr (σ.add b) ≤ fr σ + 32 := by
  unfold fr
  show cnt ((σ.nb + 1) * 32) _ ≤ _
  rw [Nat.add_mul, Nat.one_mul]
  refine Nat.le_trans (cnt_add _ _ 32) (Nat.add_le_add_right (cnt_mono _ fun j hj h => ?_) _)
  have : ¬ j / 32 = σ.nb := by omega
  simpa only [Flat.add, this, if_false] using h
def hot (σ : Flat Pre) : Call → Nat
  | .opn i a _ _ => if isF (σ.get .done i a) then 1 else 0
  | _ => 0
def Good (K : Layer) (σ : Flat Pre) (q : Call) (σ' : Flat Pre) : Prop :=
  Inv K σ' ∧ fr σ' + hot σ q ≤ fr σ + 32 * q.isSample ∧ σ'.tbl.length ≤ σ.tbl.length + q.isHash + 32 * hot σ q
theorem good_same {σ σ' : Flat Pre} {q : Call} (h : Inv K σ) (h0 : hot σ q = 0) (e1 : σ'.pre = σ.pre) (e2 : σ'.nb = σ.nb) (e3 : σ'.tbl = σ.tbl) :
    Good K σ q σ' := by
  refine ⟨fun j R f x xa g => h j R f x xa (e1 ▸ g), ?_, by rw [e3]; omega⟩
  have : fr σ' = fr σ := by unfold fr; rw [e1, e2]
  omega
theorem good_put {σ : Flat Pre} {q : Call} (h : Inv K σ) (h0 : hot σ q = 0) (i a : Nat) {p : Pre} (hp : isF p = false) : Good K σ q (σ.put i a p) :=
  ⟨put_inv h i a hp rfl, by have := put_le σ i a hp; omega, by show σ.tbl.length ≤ _; omega⟩
theorem facts (hK : K.Fit) {sd tt : Nat → Nat} {σ : Flat Pre} (hs : Inv K σ) (q : Call) {r : Ans × Flat Pre}
    (h : (K.stepL sb A s false sd tt σ q).Supp r) : Good K σ q r.2 := by
  cases q with
  | hash x =>
    obtain ⟨u, hu, e⟩ := supp_map h
    rw [e]
    exact ⟨hs, Nat.le_add_right _ _, lazy_length hu⟩
  | key =>
    simp only [stepL] at h; split at h
    · obtain ⟨_, _, e⟩ := supp_map h; rw [e]; exact good_same hs rfl rfl rfl rfl
    · rw [supp_pure h]; exact good_same hs rfl rfl rfl rfl
  | convert V =>
    simp only [stepL] at h; split at h
    · obtain ⟨_, _, e⟩ := supp_map h; rw [e]; exact good_same hs rfl rfl rfl rfl
    · rw [supp_pure h]; exact good_same hs rfl rfl rfl rfl
  | sample row f xa void =>
    simp only [stepL] at h; split at h
    · rename_i R hR
      split at h
      · rename_i hf
        obtain ⟨x, _, e⟩ := supp_map h
        rw [e]
        refine ⟨fun j R' f' x' xa' g => ?_, add_le σ fun a => if void a then .done else .fresh R f (R.nonce x a) (xa a), Nat.le_add_right _ _⟩
        simp only [Flat.add] at g
        split at g
        · split at g
          · cases g
          · cases g; exact ⟨List.mem_of_getElem? hR, hf⟩
        · exact hs j _ _ _ _ g
      · rw [supp_pure h]; exact good_same hs rfl rfl rfl rfl
    · rw [supp_pure h]; exact good_same hs rfl rfl rfl rfl
  | opn i a μ wa =>
    simp only [stepL] at h; split at h
    · rename_i R f x xa hg
      obtain ⟨y, _, h⟩ := supp_bind h
      simp only [Bool.false_eq_true, if_false] at h
      obtain ⟨u, hu, e⟩ := supp_map h
      obtain ⟨g1, g2, g3⟩ := get_ne hg (by simp)
      have h1 : hot σ (.opn i a μ wa) = 1 := by simp only [hot, hg, isF, if_true]
      have h2 := run_lazy_length _ _ (hash_budget _) _ hu
      have h3 : (K.points A μ fun i => K.abar A y i + wa i).length ≤ 32 := by unfold points; rw [List.length_map]; exact (hK.2 A _).1
      rw [e]
      refine ⟨put_inv hs i a rfl rfl, ?_, ?_⟩
      · rw [h1]; exact put_lt g1 g2 (by rw [g3]; rfl) rfl rfl rfl
      · rw [h1]; show u.2.length ≤ _; omega
    · rename_i hg
      rw [supp_pure h]
      refine good_same hs ?_ rfl rfl rfl
      simp only [hot]
      cases e : σ.get .done i a with
      | fresh R f x xa => exact absurd e (hg R f x xa)
      | _ => rfl
  | test i a c =>
    simp only [stepL] at h; split at h
    · split at h
      · obtain ⟨_, _, e⟩ := supp_map h; rw [e]; exact good_put hs rfl i a rfl
      · rw [supp_pure h]; exact good_same hs rfl rfl rfl rfl
    · rw [supp_pure h]; exact good_same hs rfl rfl rfl rfl
  | release i a =>
    simp only [stepL] at h; split at h
    · rw [supp_pure h]; split
      · exact good_put hs rfl i a rfl
      · exact good_same hs rfl rfl rfl rfl
    · rw [supp_pure h]; exact good_same hs rfl rfl rfl rfl
theorem hot_le (σ : Flat Pre) (q : Call) : hot σ q ≤ fr σ ∧ hot σ q ≤ 1 := by
  cases q with
  | opn i a μ wa =>
    simp only [hot]
    split
    · rename_i h
      obtain ⟨g1, g2, g3⟩ := get_ne (σ := σ) (i := i) (a := a) rfl (fun e => by rw [e] at h; cases h)
      have := put_lt (σ' := σ.put i a .done) g1 g2 (by rw [g3]; exact h) (p := .done) rfl rfl rfl
      omega
    · omega
  | _ => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
theorem nat_key {X X' Z Z' t d : Nat} (h1 : X' + d ≤ X) (h2 : Z' ≤ Z) (h3 : t ≤ Z) : d * t + X' * Z' ≤ X * Z := by
  have a := Nat.mul_le_mul_left d h3
  have b := Nat.mul_le_mul_left X' h2
  have c := Nat.mul_le_mul_right Z h1
  rw [Nat.add_mul] at c
  omega
theorem cast_key {a b c : Nat} {p : Rat} (hp : 0 ≤ p) (h : a + b ≤ c) : (a : Rat) * p + (b : Rat) * p ≤ (c : Rat) * p := by
  rw [← Rat.add_mul, ← Rat.natCast_add]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) hp
end Pl
end Lighter.Layer
