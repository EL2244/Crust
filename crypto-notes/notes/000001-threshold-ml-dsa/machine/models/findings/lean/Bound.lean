import Steps
import Skew
namespace Moulin.Ident
open Classical

variable {N : Nat}

theorem disjB_symm {p q : Pair N} (h : disjB p q = true) : disjB q p = true := by
  simp only [disjB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨⟨fun e => h.1.1.1 e.symm, fun e => h.1.2 e.symm⟩, fun e => h.1.1.2 e.symm⟩, fun e => h.2 e.symm⟩

theorem card_ends_matching {M : List (Pair N)} (hM : Matching M) (hne : ∀ p ∈ M, p.1 ≠ p.2) :
    card (ends M) = 2 * M.length := by
  induction M with
  | nil => simp
  | cons q M ih =>
    have hM' := List.pairwise_cons.1 hM
    have h1 := ih hM'.2 (fun p hp => hne p (List.mem_cons_of_mem _ hp))
    have hnm : meets (ends M) q = false := by
      rw [meets_ends]; simp only [Bool.not_eq_false', List.all_eq_true]
      intro p hp; exact disjB_symm (hM'.1 p hp)
    have h2 : card (ends [q]) = 2 := by
      have : ends [q] = union (single q.1) (single q.2) := by
        funext x; simp [ends_single, union, single, eq_comm]
      rw [this, card_union_disj]
      · simp
      · intro x hx; simp only [single, decide_eq_true_eq] at hx; subst hx
        simp [single, hne q (by simp)]
    rw [ends_cons, card_union_disj, h1, h2]
    · simp; omega
    · intro x hx
      simp only [meets, Bool.or_eq_false_iff] at hnm
      simp only [ends_single, Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with e | e <;> subst e
      · exact hnm.1
      · exact hnm.2

def GA (e j : Nat) (O : PSet N) (D : List (Pair N)) (m : Nat) : Prop :=
  m ≤ card O + min (apartB O D).length (e - j)

structure GB (e j : Nat) (O : PSet N) (D : List (Pair N)) (m : Nat) (Ob : PSet N) (Pf : List (Pair N))
    (L : List (Pair N × PSet N)) : Prop where
  pre : Pf <+: apartB O D
  len : Pf.length = e - j
  ob : Sub Ob O
  cnt : m ≤ (e - j) + card Ob + L.length
  size : ∀ a ∈ L, card a.2 + card Ob + 2 * (e - j) ≤ e
  self : ∀ a ∈ L, meets a.2 a.1 = false
  skew : L.Pairwise (fun earlier later => meets later.2 earlier.1 = true)
  recd : ∀ a ∈ L, meets (union Ob (ends Pf)) a.1 = false ∧ ((a.1.1 = a.1.2 ∧ O a.1.1 = true) ∨ a.1 ∈ D)

def G (e j : Nat) (O : PSet N) (D : List (Pair N)) (m : Nat) : Prop :=
  GA e j O D m ∨ ∃ Ob Pf L, GB e j O D m Ob Pf L

theorem G_zero (e j : Nat) (O : PSet N) (D) : G e j O D 0 := Or.inl (Nat.zero_le _)

theorem le_Phi {e j : Nat} (h : j ≤ e) : j ≤ Phi e j := by
  simp only [Phi, binom2]; split
  · exact Nat.le_refl _
  · rename_i h'
    obtain ⟨k, hk⟩ : ∃ k, 2 * j - e = k := ⟨_, rfl⟩
    rw [hk]
    have : 2 * (k + 1) ≤ (k + 2) * (k + 2 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega

theorem G.le_Phi {e : Nat} {B O : PSet N} {D m} (hj : card B ≤ e) (hO : Sub O B) (hD : Covers B D)
    (h : G e (card B) O D m) : m ≤ Phi e (card B) := by
  rcases h with h | ⟨Ob, Pf, L, h⟩
  · have := psi_le_bad hO hD
    have := Moulin.Ident.le_Phi hj
    simp only [GA] at h; omega
  · have hPf : ∀ p ∈ Pf, p ∈ D ∧ meets O p = false := fun p hp => mem_apartB (h.pre.subset hp)
    have h1 := matching_count (List.Pairwise.sublist h.pre.sublist (matching_apartB O D)) B Ob
      (fun p hp => hD p (hPf p hp).1) (fun p hp => not_meets_of_sub h.ob (hPf p hp).2)
    have h2 := card_diff_add (a := B) (b := Ob) (fun x hx => hO x (h.ob x hx))
    rw [h.len] at h1
    obtain ⟨d, hd⟩ : ∃ d, d = e - card Ob - 2 * (e - card B) := ⟨_, rfl⟩
    have h3 := skew_pairs d L (fun a ha => by have := h.size a ha; omega) h.self h.skew
      (diff (diff B Ob) (ends Pf)) (by omega) (fun a ha => by
        obtain ⟨r1, r2⟩ := h.recd a ha
        have hB : meets B a.1 = true := by
          rcases r2 with ⟨_, r⟩ | r
          · simp [meets, hO _ r]
          · exact hD _ r
        simp only [meets, union, Bool.or_eq_false_iff, diff] at r1 hB ⊢
        simp [r1.1.1, r1.1.2, r1.2.1, r1.2.2, hB])
    have h4 := h.cnt
    obtain ⟨s, hs⟩ : ∃ s, s = card Ob := ⟨_, rfl⟩
    rw [← hs] at h2 h4 hd
    have h5 : (d + 1) * (d + 2) + 2 * s ≤ (d + s + 2) * (d + s + 2 - 1) := by
      have : (d + s + 2) * (d + s + 2 - 1) = (d + 1) * (d + 2) + 2 * s + s * (2 * d + s + 1) := by
        have : d + s + 2 - 1 = d + s + 1 := by omega
        rw [this]; grind
      omega
    simp only [Phi, binom2]; split
    · have a : d = 0 := by omega
      subst a; omega
    · have a : 2 * card B - e = d + s := by omega
      rw [a]; omega

theorem GB.step {e j : Nat} {O Z X : PSet N} {D ex m Ob Pf L} (h : GB e j O D m Ob Pf L)
    (hne : ∀ p ∈ D, p.1 ≠ p.2) (hX : Sub (union O (ends ((apartB O D).take (e - j)))) X)
    (hcov : Covers X D) (hcard : card X ≤ e)
    (hZ : ∀ x, Z x = true → X x = false) (hex : ∀ p ∈ ex, meets X p = false)
    (hs : (∃ x, Z x = true) ∨ ex ≠ []) : ∃ L', GB e j (union O Z) (D ++ ex) (m + 1) Ob Pf L' := by
  have ePf : Pf = (apartB O D).take (e - j) := by rw [← h.len]; exact List.prefix_iff_eq_take.1 h.pre
  rw [← ePf] at hX
  have hOX : Sub O X := fun x hx => hX x (by simp [union, hx])
  have hbase : Sub (union Ob (ends Pf)) X := fun x hx => by
    simp only [union, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact hOX x (h.ob x hx)
    · exact hX x (by simp [union, hx])
  have hPf : ∀ p ∈ Pf, p ∈ D ∧ meets O p = false := fun p hp => mem_apartB (h.pre.subset hp)
  have hcb : card (union Ob (ends Pf)) = card Ob + 2 * (e - j) := by
    rw [card_union_disj, card_ends_matching (List.Pairwise.sublist h.pre.sublist (matching_apartB O D))
      (fun p hp => hne p (hPf p hp).1), h.len]
    intro x hx
    cases he : ends Pf x
    · rfl
    · obtain ⟨p, hp, hp'⟩ := mem_ends.1 he
      have := (hPf p hp).2
      have := h.ob x hx
      simp only [meets, Bool.or_eq_false_iff] at *
      rcases hp' with e | e <;> subst e <;> simp_all
  obtain ⟨A, hA1, hA2⟩ : ∃ A : Pair N, meets X A = false ∧
      ((A.1 = A.2 ∧ union O Z A.1 = true) ∨ A ∈ D ++ ex) := by
    rcases hs with ⟨x, hx⟩ | hs
    · exact ⟨(x, x), by simp [meets, hZ x hx], Or.inl ⟨rfl, by simp [union, hx]⟩⟩
    · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hs
      exact ⟨p, hex p hp, Or.inr (by simp [hp])⟩
  refine ⟨L ++ [(A, diff X (union Ob (ends Pf)))], ?_, h.len, fun x hx => by simp [union, h.ob x hx], ?_, ?_, ?_, ?_, ?_⟩
  · apply prefix_apartB D ex O Z Pf h.pre
    intro p hp
    have a := hX p.1 (by simp only [union, Bool.or_eq_true]; exact Or.inr (mem_ends.2 ⟨p, hp, Or.inl rfl⟩))
    have b := hX p.2 (by simp only [union, Bool.or_eq_true]; exact Or.inr (mem_ends.2 ⟨p, hp, Or.inr rfl⟩))
    have c := hZ p.1; have d := hZ p.2
    simp only [meets]
    cases h1 : Z p.1 <;> cases h2 : Z p.2 <;> simp_all
  · have := h.cnt; simp; omega
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact h.size a ha
    · simp only [List.mem_singleton] at ha; subst ha
      have := card_diff_add hbase
      simp only; omega
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact h.self a ha
    · simp only [List.mem_singleton] at ha; subst ha
      exact not_meets_of_sub (fun x hx => by simp only [diff, Bool.and_eq_true] at hx; exact hx.1) hA1
  · refine List.pairwise_append.2 ⟨h.skew, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    obtain ⟨r1, r2⟩ := h.recd a ha
    have hXa : meets X a.1 = true := by
      rcases r2 with ⟨_, r⟩ | r
      · simp [meets, hOX _ r]
      · exact hcov _ r
    simp only [meets, Bool.or_eq_false_iff, diff] at r1 hXa ⊢
    simp [r1.1, r1.2, hXa]
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨r1, r2⟩ := h.recd a ha
      refine ⟨r1, ?_⟩
      rcases r2 with ⟨r, r'⟩ | r
      · exact Or.inl ⟨r, by simp [union, r']⟩
      · exact Or.inr (by simp [r])
    · simp only [List.mem_singleton] at ha; subst ha
      exact ⟨not_meets_of_sub hbase hA1, hA2⟩

theorem G.step {e j : Nat} {O Z X : PSet N} {D ex m} (h : G e j O D m)
    (hne : ∀ p ∈ D, p.1 ≠ p.2) (hX : Sub (union O (ends ((apartB O D).take (e - j)))) X)
    (hcov : Covers X D) (hcard : card X ≤ e)
    (hZ : ∀ x, Z x = true → X x = false) (hex : ∀ p ∈ ex, meets X p = false)
    (hs : (∃ x, Z x = true) ∨ ex ≠ []) : G e j (union O Z) (D ++ ex) (m + 1) := by
  rcases h with h | ⟨Ob, Pf, L, h⟩
  · by_cases hl : (apartB O D).length < e - j
    · left
      rw [List.take_of_length_le (by omega)] at hX
      have := apart_grow hX hZ hex hs
      simp only [GA] at h ⊢; omega
    · right
      have : GB e j O D m O ((apartB O D).take (e - j)) [] :=
        ⟨List.take_prefix _ _, by simp; omega, fun _ h => h, by simp only [GA] at h; simp; omega,
          by simp, by simp, by simp, by simp⟩
      obtain ⟨L', h'⟩ := this.step hne hX hcov hcard hZ hex hs
      exact ⟨_, _, L', h'⟩
  · obtain ⟨L', h'⟩ := h.step hne hX hcov hcard hZ hex hs
    exact Or.inr ⟨_, _, L', h'⟩

end Moulin.Ident
