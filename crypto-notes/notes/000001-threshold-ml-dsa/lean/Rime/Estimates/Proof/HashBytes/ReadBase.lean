import Rime.Estimates.Proof.HashBytes.Base
import Rime.Estimates.Proof.HashBytes.Game
open Common Common.Digits Rime.Encoding
noncomputable section
namespace Rime.Estimates.Whole
open Classical Finset Function Shared.Games Rime.Estimates.Encoding
variable {n k a : ℕ} {o : Encoding.Stream} {A : Type}
def At (o : Encoding.Stream) (a : ℕ) (l : Bytes) : Prop := ∀ j (h : j < l.length), o (a + j) = l[j]
theorem At.left {l l' : Bytes} (h : At o a (l ++ l')) : At o a l := fun j hj => by
  rw [h j (by simp; omega), List.getElem_append_left hj]
theorem At.right {l l' : Bytes} (h : At o a (l ++ l')) {m : ℕ} (e : m = a + l.length) : At o m l' := fun j hj => by
  rw [e, add_assoc, h _ (by simp; omega), List.getElem_append_right (by omega)]; simp
theorem At.cut {x : B n} (h : At o a x.bytes) : o.cut a n = x := funext fun i => by
  have := h i (by simp); simpa [B.bytes, Stream.cut] using this
theorem At.part {f : A → Bytes} {m : ℕ} (hf : ∀ x, (f x).length = m) {l : List A} (h : At o a (l.flatMap f)) (j : ℕ)
    (hj : j < l.length) : At o (a + m * j) (f l[j]) := by
  induction l generalizing a j with
  | nil => simp at hj
  | cons x l ih =>
    rw [List.flatMap_cons] at h
    cases j with
    | zero => simpa using h.left
    | succ j => have := ih (h.right (m := a + m) (by rw [hf])) j (by simpa using hj); simpa [mul_add, add_assoc, add_comm m] using this
theorem At.each {f : A → Bytes} {m : ℕ} (hf : ∀ x, (f x).length = m) {v : Fin k → A} (h : At o a ((List.ofFn v).flatMap f)) (j : Fin k) :
    At o (a + m * j) (f (v j)) := by simpa using h.part hf j (by simp)
theorem field_bytes {N p s b c₀ c₁ c₂ c₃ : ℕ} (hs : s < 8) (hb : b ≤ 25) (h₀ : 0 < s + b → c₀ = N / 256 ^ p % 256)
    (h₁ : 8 < s + b → c₁ = N / 256 ^ (p + 1) % 256) (h₂ : 16 < s + b → c₂ = N / 256 ^ (p + 2) % 256)
    (h₃ : 24 < s + b → c₃ = N / 256 ^ (p + 3) % 256) :
    (c₀ + 256 * c₁ + 256 ^ 2 * c₂ + 256 ^ 3 * c₃) / 2 ^ s % 2 ^ b = N / 2 ^ (8 * p + s) % 2 ^ b := by
  simp only [pow_add, ← Nat.div_div_eq_div_mul] at h₁ h₂ h₃
  rw [pow_add, pow_mul, ← Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 8 = 256 by norm_num]
  generalize N / 256 ^ p = M at *
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_add]
  congr 1
  have key (q : ℕ) (hq : s + b ≤ q) (e : (c₀ + 256 * c₁ + 256 ^ 2 * c₂ + 256 ^ 3 * c₃) % 2 ^ q = M % 2 ^ q) :
      (c₀ + 256 * c₁ + 256 ^ 2 * c₂ + 256 ^ 3 * c₃) % 2 ^ (s + b) = M % 2 ^ (s + b) := by
    rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hq), e, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hq)]
  by_cases a₀ : s + b = 0
  · rw [a₀, pow_zero, Nat.mod_one, Nat.mod_one]
  by_cases a₁ : s + b ≤ 8
  · exact key 8 a₁ (by have := h₀ (by omega); omega)
  by_cases a₂ : s + b ≤ 16
  · exact key 16 a₂ (by have := h₀ (by omega); have := h₁ (by omega); omega)
  by_cases a₃ : s + b ≤ 24
  · exact key 24 a₃ (by have := h₀ (by omega); have := h₁ (by omega); have := h₂ (by omega); omega)
  · exact key 32 (by omega) (by have := h₀ (by omega); have := h₁ (by omega); have := h₂ (by omega); have := h₃ (by omega); omega)
theorem At.field {b : ℕ} {v : Fin n → ℕ} (hn : n * b / 8 * 8 = n * b) (hb : b ≤ 25) (hv : ∀ i, v i < 2 ^ b)
    (h : At o a (bitPack b v)) (i : Fin n) : o.field a b i = v i := by
  have hi : b * i + b ≤ n * b := by have := i.2; nlinarith
  have byte (u : ℕ) (hu : 8 * u < b * i % 8 + b) :
      (o (a + b * i / 8 + u)).val = (∑ i, v i * 2 ^ (b * i)) / 256 ^ (b * i / 8 + u) % 256 := by
    rw [add_assoc, h _ (by rw [bitPack_length]; omega)]; simp [bitPack, Fin.ofNat]
  have := field_bytes (p := b * i / 8) (Nat.mod_lt (b * i) (by norm_num)) hb (byte 0) (byte 1) (byte 2) (byte 3)
  rw [Nat.div_add_mod, pow_mul, bitPack_sum, digit_sum (nth_lt (by positivity) hv) i.2, nth_val] at this
  exact this
theorem At.wide {x : Wide} (h : At o a (Encoding.wide x)) : o.wide a = x := funext fun i => Fin.ext (by
  rw [Stream.wide, At.field (by norm_num) (by norm_num) (fun i => (x i).2) h i]; exact Nat.mod_eq_of_lt (x i).2)
theorem At.wrap {t : ℕ} (ht : bits t ≤ 25) {x : Rime.Wrap t} (h : At o a (wrapBytes x)) : o.wrap t a = x := funext fun i => by
  rw [Stream.wrap, At.field (by omega) ht (fun i => ZMod.val_lt _) h i, ZMod.natCast_zmod_val]
theorem wrap_len {t : ℕ} (x : Rime.Wrap t) : (wrapBytes x).length = 192 * bits t := by rw [wrapBytes, bitPack_length]; omega
theorem at_fill {L : ℕ} {l : Bytes} (hl : l.length ≤ L) (r : B L) : At (stream fun i : Fin L => l.getD i (r i)) 0 l := fun j hj => by
  simp [stream, show j < L by omega, List.getD_eq_getElem?_getD, hj]

theorem law_of_pack [Fintype A] [Nonempty A] {L m : ℕ} (pack : A → Bytes) (len : ∀ a, (pack a).length = m) (hm : m ≤ L)
    (inj : Injective pack) (card : Fintype.card A = 256 ^ m) :
    ((unif A).bind fun a => (unif (B L)).map fun r (i : Fin L) => (pack a).getD i (r i)) = unif (B L) := by
  let p : A → B m := fun a i => (pack a).getD i 0
  have pi : Injective p := fun a a' e => inj (List.ext_getElem (by rw [len, len]) fun j h h' => by
    have := congrFun e ⟨j, len a ▸ h⟩; simpa [p, List.getD_eq_getElem?_getD, h, h'] using this)
  let e : A ≃ B m := .ofBijective p ((Fintype.bijective_iff_injective_and_card p).2 ⟨pi, by simp [card]⟩)
  let F : A × B L → B L × B m := fun x => (fun i => (pack x.1).getD i (x.2 i), fun i => x.2 (i.castLE hm))
  have Fi : Injective F := by
    rintro ⟨a, r⟩ ⟨a', r'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have ea : a = a' := pi (funext fun i => by
      have := congrFun h1 (i.castLE hm); simpa [F, p, List.getD_eq_getElem?_getD, len] using this)
    subst ea
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases hi : i.val < m
    · exact congrFun h2 ⟨i, hi⟩
    · have := congrFun h1 i; simpa [F, List.getD_eq_getElem?_getD, List.getElem?_eq_none (len a ▸ not_lt.1 hi)] using this
  let E : A × B L ≃ B L × B m := .ofBijective F ((Fintype.bijective_iff_injective_and_card F).2 ⟨Fi, by simp [card, mul_comm]⟩)
  have prod {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
      ((unif X).bind fun x => (unif Y).map (x, ·)) = unif (X × Y) := by
    ext ⟨x, y⟩
    rw [PMF.bind_apply, tsum_eq_single x fun x' hx => by simp [PMF.map_apply, hx.symm]]
    rw [PMF.map_apply, tsum_eq_single y fun y' hy => by simp [hy.symm]]
    simp [ENNReal.mul_inv]
  calc _ = (((unif A).bind fun a => (unif (B L)).map (a, ·)).map E).map Prod.fst := by
        simp only [PMF.map_bind, PMF.map_comp]; rfl
    _ = ((unif (B L)).bind fun x => (unif (B m)).map (x, ·)).map Prod.fst := by rw [prod, prod, unif_map_equiv]
    _ = unif (B L) := by
        simp only [PMF.map_bind, PMF.map_comp]
        exact (congrArg _ (funext fun x => PMF.map_const _ x)).trans (PMF.bind_pure _)
end Rime.Estimates.Whole
