import Model.PE.Shift
namespace E2E.AD
open Lean.Grind MM Fields Classical E2E.PE

section
variable {F : Type} [Field F]
/-- Amounts on the pairs of the head of H with the others, that move the pad of each i ∈ H by u i if the u i sum to 0. -/
def star : List Id → (Id → F) → Id → Id → F
  | [], _ => fun _ _ => 0
  | h :: T, u => fun a b => if a = h ∧ b ∈ T then - u b else if b = h ∧ a ∈ T then u a else 0

theorem star_zero (H : List Id) (u : Id → F) {a b : Id} (x : ¬ (a ∈ H ∧ b ∈ H)) : star H u a b = 0 := by
  cases H with
  | nil => rfl
  | cons h T =>
    simp only [star]
    by_cases h1 : a = h ∧ b ∈ T
    · exact absurd ⟨h1.1 ▸ List.mem_cons_self, List.mem_cons_of_mem _ h1.2⟩ x
    · by_cases h2 : b = h ∧ a ∈ T
      · exact absurd ⟨List.mem_cons_of_mem _ h2.2, h2.1 ▸ List.mem_cons_self⟩ x
      · simp only [h1, h2, if_false]
theorem star_congr (H : List Id) {u v : Id → F} (e : ∀ i ∈ H, u i = v i) : star H u = star H v := by
  cases H with
  | nil => rfl
  | cons h T =>
    funext a b; simp only [star]
    split
    · rename_i x; rw [e b (List.mem_cons_of_mem _ x.2)]
    · split
      · rename_i x; rw [e a (List.mem_cons_of_mem _ x.2)]
      · rfl
theorem star_neg (H : List Id) (u : Id → F) (a b : Id) : star H (fun i => - u i) a b = - star H u a b := by
  cases H with
  | nil => simp only [star]; grind
  | cons h T => simp only [star]; split; rfl; split; rfl; grind
theorem star_cancel (H : List Id) {u v : Id → F} (e : ∀ i ∈ H, u i + v i = 0) (a b : Id) : star H u a b + star H v a b = 0 := by
  have x : star H v = star H fun i => - u i := star_congr H fun i hi => by have := e i hi; grind
  rw [x, star_neg]; grind
theorem star_spec {G H : List Id} (hG : G.Nodup) (hH : H.Nodup) (hs : H ⊆ G) {u : Id → F} (hu : lsum H u = 0) :
    ∀ i ∈ H, pad Fin.val G (star H u) i = u i := by
  have hord : ∀ i j : Id, i.val = j.val → i = j := fun _ _ x => Fin.ext x
  cases H with
  | nil => exact fun i hi => absurd hi (by simp)
  | cons h H =>
    rw [List.nodup_cons] at hH
    have hG' : ∀ j ∈ H, j ∈ G := fun j hj => hs (List.mem_cons_of_mem _ hj)
    have hh : h ∈ G := hs List.mem_cons_self
    intro i hi
    unfold pad star
    rcases List.mem_cons.1 hi with rfl | hi'
    · rw [lsum_subset hG hH.2 hG', lsum_congr (g := fun j => - u j), lsum_neg]
      · rw [lsum_cons] at hu; grind
      · intro j hj
        have hne : j ≠ i := fun e => hH.1 (e ▸ hj)
        have : i.val ≠ j.val := fun e => hne (hord i j e).symm
        by_cases a : i.val < j.val
        · simp [a, hj]
        · have b : j.val < i.val := by omega
          simp [a, b, hj, hne]
      · intro j _ hj
        by_cases e : j = i
        · simp [e]
        · by_cases a : i.val < j.val
          · simp [a, hj, e]
          · by_cases b : j.val < i.val <;> simp [a, b, hj, e] <;> grind
    · have hne : i ≠ h := fun e => hH.1 (e ▸ hi')
      rw [lsum_single hG hh]
      · have : i.val ≠ h.val := fun e => hne (hord i h e)
        by_cases a : i.val < h.val
        · simp [a, hne, hi']
        · have b : h.val < i.val := by omega
          simp [a, b, hi']; grind
      · intro j _ hj
        by_cases a : i.val < j.val
        · simp [a, hne, hj]
        · by_cases b : j.val < i.val <;> simp [a, b, hne, hj] <;> grind
theorem star_hon (R : Par) (G : List Id) (u : Id → F) {a b : Id} (x : R.C a = true ∨ R.C b = true) : star (R.hon G) u a b = 0 :=
  star_zero _ _ fun z => by
    have := (mem_hon.1 z.1).2; have := (mem_hon.1 z.2).2
    rcases x with x | x <;> simp_all
theorem star_hon_spec (R : Par) {G : List Id} (hG : G.Nodup) {u : Id → F} (hu : lsum (R.hon G) u = 0) :
    ∀ i ∈ R.hon G, pad Fin.val G (star (R.hon G) u) i = u i :=
  star_spec hG (hG.filter _) List.filter_sublist.subset hu
end

theorem tr_cancel {d e : Strm} (hp : ∀ l a b n, d.p l a b n + e.p l a b n = 0) (hq : ∀ l a b n, d.q l a b n + e.q l a b n = 0)
    (ω : Om) : tr e (tr d ω) = ω := by
  obtain ⟨a, b, c⟩ := ω
  simp only [tr, Prod.mk.injEq, and_true]
  constructor <;> funext x <;> simp only [trF]
  · have := hp x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.val; grind
  · have := hq x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.val; grind

end E2E.AD
