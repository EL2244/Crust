import Faest.Proof.CSDefs
import Faest.Proof.GFIrred
import Faest.Proof.CSEnc
/-! The key-schedule constraints at byte level. -/
namespace Faest
open Lean.Grind

theorem allB8k {p : B8 → Bool} (h : (List.range 256).all (fun i => p (byte i)) = true) (b : B8) :
    p b = true := by
  have := List.all_eq_true.1 h b.val.toNat (List.mem_range.2 b.val.isLt)
  simpa [byte] using this

theorem mul_pow254 (a : B8) (h : a ≠ 0) : a * a ^ 254 = 1 := by
  rw [Enc.pow254]
  have := allB8k (p := fun a => decide (a = 0) || decide (a * Enc.inv8 a = 1)) (by decide +kernel) a
  simpa [h] using this

theorem zero_pow254 : (0 : B8) ^ 254 = 0 := by rw [Enc.pow254]; decide +kernel

theorem pair_iff (a b : B8) : (a * a * b + a = 0 ∧ a * (b * b) + b = 0) ↔ b = a ^ 254 := by
  by_cases h : a = 0
  · subst h; rw [zero_pow254]
    simp [GF.zero_mul, GF.zero_add]
  · have hi := mul_pow254 a h
    generalize a ^ 254 = c at *
    constructor
    · rintro ⟨h1, _⟩; grind
    · rintro rfl; constructor <;> grind

theorem sboxAffine_invAffine (a : B8) : sboxAffine (invAffine a) = a := (Enc.aff_inv a).2

theorem invAffine_sboxAffine (a : B8) : invAffine (sboxAffine a) = a := (Enc.aff_inv a).1

theorem invAffine_eq_iff (t k : B8) : invAffine t = k ^ 254 ↔ t = sbox k := by
  constructor
  · intro h; rw [sbox_affine, ← h, sboxAffine_invAffine]
  · rintro rfl; rw [sbox_affine, invAffine_sboxAffine]

/-! ## Lists built word by word -/

theorem word_append {α : Type} (k e : List α) (j : Nat) (h : 4 * j + 4 ≤ k.length) :
    word (k ++ e) j = word k j := by
  unfold word
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem word_length {α : Type} (k : List α) (j : Nat) (h : 4 * j + 4 ≤ k.length) :
    (word k j).length = 4 := by simp [word]; omega

theorem word_eq (k : List B8) (j : Nat) (h : 4 * j + 4 ≤ k.length) :
    word k j = [k.getD (4 * j) 0, k.getD (4 * j + 1) 0, k.getD (4 * j + 2) 0, k.getD (4 * j + 3) 0] := by
  apply List.ext_getElem
  · rw [word_length k j h]; rfl
  · intro i h1 h2
    have : i < 4 := h2
    have hl : 4 * j + i < k.length := by omega
    have e : (word k j)[i] = k.getD (4 * j + i) 0 := by
      simp [word, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    rw [e]
    match i, this with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

theorem take_succ_word {α : Type} (k : List α) (i : Nat) :
    k.take (4 * (i + 1)) = k.take (4 * i) ++ word k i := by
  rw [show 4 * (i + 1) = 4 * i + 4 by omega, List.take_add]; rfl

def build {α : Type} (step : List α → Nat → List α) (init : List α) (s n : Nat) : List α :=
  (List.range' s n).foldl (fun k i => k ++ step k i) init

/-- `step k i` reads only the first `i` words. -/
def Local {α : Type} (step : List α → Nat → List α) (s : Nat) : Prop :=
  ∀ k e i, s ≤ i → k.length = 4 * i → step (k ++ e) i = step k i

theorem build_spec {α : Type} {step : List α → Nat → List α} {init : List α} {s : Nat}
    (hloc : Local step s) (hi : init.length = 4 * s) (n : Nat)
    (hl : ∀ k i, s ≤ i → i < s + n → k.length = 4 * i → (step k i).length = 4) :
    (build step init s n).length = 4 * (s + n) ∧ (build step init s n).take (4 * s) = init ∧
      ∀ i, s ≤ i → i < s + n → word (build step init s n) i = step (build step init s n) i := by
  induction n with
  | zero => exact ⟨by simpa [build] using hi, by simp [build, ← hi], fun i _ _ => by omega⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun k i a b c => hl k i a (by omega) c
    have e : build step init s (n + 1) =
        build step init s n ++ step (build step init s n) (s + n) := by
      simp [build, List.range'_concat]
    have h4 := hl _ (s + n) (by omega) (by omega) h1
    rw [e]
    generalize build step init s n = F at *
    refine ⟨by simp [h1, h4]; omega, by rw [List.take_append_of_le_length (by omega), h2], ?_⟩
    intro i a b
    by_cases hin : i = s + n
    · subst hin
      rw [hloc _ _ _ a h1, word, ← h1, List.drop_left, List.take_of_length_le (by omega)]
    · rw [word_append _ _ _ (by omega), h3 i a (by omega)]
      have ht : (F.take (4 * i)).length = 4 * i := by simp; omega
      conv => rhs; rw [← List.take_append_drop (4 * i) F, List.append_assoc, hloc _ _ _ a ht]
      conv => lhs; rw [← List.take_append_drop (4 * i) F, hloc _ _ _ a ht]

theorem rec_unique {α : Type} {step : List α → Nat → List α} {s n : Nat} (hloc : Local step s)
    {F G : List α} (hF : F.length = 4 * (s + n)) (hG : G.length = 4 * (s + n))
    (h0 : F.take (4 * s) = G.take (4 * s))
    (rF : ∀ i, s ≤ i → i < s + n → word F i = step F i)
    (rG : ∀ i, s ≤ i → i < s + n → word G i = step G i) : F = G := by
  have key : ∀ j, j ≤ n → F.take (4 * (s + j)) = G.take (4 * (s + j)) := by
    intro j
    induction j with
    | zero => intro _; exact h0
    | succ j ih =>
      intro hj
      have e := ih (by omega)
      rw [← Nat.add_assoc, take_succ_word, take_succ_word, rF _ (by omega) (by omega),
        rG _ (by omega) (by omega), e]
      congr 1
      rw [← List.take_append_drop (4 * (s + j)) F, ← List.take_append_drop (4 * (s + j)) G,
        hloc _ _ _ (by omega) (by simp; omega), hloc _ _ _ (by omega) (by simp; omega), e]
  have := key n (Nat.le_refl _)
  rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at this

theorem word_flatten_tab {α : Type} (n : Nat) (f : Nat → List α) (h : ∀ j, j < n → (f j).length = 4) :
    (tab n f).flatten.length = 4 * n ∧ ∀ t, t < n → word (tab n f).flatten t = f t := by
  induction n with
  | zero => exact ⟨rfl, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (by omega)
    have e : (tab (n + 1) f).flatten = (tab n f).flatten ++ f n := by simp [tab, List.range_succ]
    have h4 := h n (by omega)
    rw [e]
    refine ⟨by simp only [List.length_append]; omega, fun t ht => ?_⟩
    by_cases htn : t = n
    · subst htn; rw [word, ← h1, List.drop_left, List.take_of_length_le (by omega)]
    · rw [word_append _ _ _ (by omega), h2 t (by omega)]

theorem addBytes_len (a b : List B8) : (addBytes a b).length = min a.length b.length := by
  simp [addBytes]

namespace OWF
variable (p : OWF)

def stepE (Nk : Nat) (k : List B8) (i : Nat) : List B8 :=
  let tmp := word k (i - 1)
  let tmp := if i % Nk = 0 then addBytes ((rotWord tmp).map sbox) [rcon (i / Nk - 1), 0, 0, 0] else tmp
  let tmp := if Nk > 6 ∧ i % Nk = 4 then tmp.map sbox else tmp
  addBytes (word k (i - Nk)) tmp

theorem stepE_local {Nk : Nat} (h : 1 ≤ Nk) : Local (stepE Nk) Nk := by
  intro k e i a b
  simp only [stepE]
  rw [word_append k e (i - 1) (by omega), word_append k e (i - Nk) (by omega)]

theorem stepE_length {Nk : Nat} (h : 1 ≤ Nk) (k : List B8) (i : Nat) (a : Nk ≤ i)
    (b : k.length = 4 * i) : (stepE Nk k i).length = 4 := by
  have h1 := word_length k (i - 1) (by omega)
  have h2 := word_length k (i - Nk) (by omega)
  simp only [stepE]
  split <;> split <;> simp [addBytes_len, rotWord, h1, h2]

theorem expand_spec (hp : p.Std) (k : List B8) (hk : k.length = 4 * p.Nk) :
    (p.expand k).length = 4 * p.Nst * (p.R + 1) ∧ (p.expand k).take (4 * p.Nk) = k ∧
      ∀ i, p.Nk ≤ i → i < p.Nst * (p.R + 1) → word (p.expand k) i = stepE p.Nk (p.expand k) i := by
  have h1 : 1 ≤ p.Nk ∧ p.Nk ≤ p.Nst * (p.R + 1) := by
    obtain ⟨l, em⟩ := p
    rcases hp with h | h | h <;> simp only at h <;> subst h <;> cases em <;> decide
  have := build_spec (stepE_local h1.1) hk (p.Nst * (p.R + 1) - p.Nk)
    fun k i a _ c => stepE_length h1.1 k i a c
  rw [show p.Nk + (p.Nst * (p.R + 1) - p.Nk) = p.Nst * (p.R + 1) by omega, ← Nat.mul_assoc] at this
  exact this

theorem expand_length (hp : p.Std) (k : List B8) (hk : k.length = 4 * p.Nk) :
    (p.expand k).length = 4 * p.Nst * (p.R + 1) := (p.expand_spec hp k hk).1

def cnt (j : Nat) : Nat := p.Nk + (j - p.Nk + p.step - 1) / p.step

def stepF (w y : List B8) (j : Nat) : List B8 :=
  if j % p.Nk = 0 ∨ (p.Nk > 6 ∧ j % p.Nk = 4) then word w (p.cnt j)
  else addBytes (word y (j - p.Nk)) (word y (j - 1))

theorem nums (hp : p.Std) (he : p.em = false) :
    (p.lam = 128 ∧ p.Nk = 4 ∧ p.step = 4 ∧ p.R = 10 ∧ p.Ske = 40 ∧ p.lke = 448 ∧ p.Nst = 4) ∨
    (p.lam = 192 ∧ p.Nk = 6 ∧ p.step = 6 ∧ p.R = 12 ∧ p.Ske = 32 ∧ p.lke = 448 ∧ p.Nst = 4) ∨
    (p.lam = 256 ∧ p.Nk = 8 ∧ p.step = 4 ∧ p.R = 14 ∧ p.Ske = 52 ∧ p.lke = 672 ∧ p.Nst = 4) := by
  obtain ⟨l, em⟩ := p
  simp only at he; subst he
  rcases hp with h | h | h <;> simp only at h <;> subst h <;> decide

theorem keyFwdB_eq (hp : p.Std) (he : p.em = false) (w : List B8) :
    p.keyFwdB w = build (p.stepF w) (w.take (4 * p.Nk)) p.Nk (4 * (p.R + 1) - p.Nk) := by
  have hc : ∀ j, p.Nk ≤ j → p.cnt (j + 1) =
      if j % p.Nk = 0 ∨ (p.Nk > 6 ∧ j % p.Nk = 4) then p.cnt j + 1 else p.cnt j := by
    intro j hj
    unfold cnt
    rcases p.nums hp he with h | h | h <;> obtain ⟨_, a, b, _⟩ := h <;> rw [a] at hj <;>
      rw [a, b] <;> split <;> omega
  have h0 : p.cnt p.Nk = p.Nk := by
    unfold cnt
    rcases p.nums hp he with h | h | h <;> obtain ⟨_, a, b, _⟩ := h <;> rw [a, b]
  have gen : ∀ n s y, p.Nk ≤ s → ((List.range' s n).foldl (init := (y, p.cnt s)) fun (y, iwd) j =>
      if j % p.Nk = 0 ∨ (p.Nk > 6 ∧ j % p.Nk = 4) then (y ++ word w iwd, iwd + 1)
      else (y ++ addBytes (word y (j - p.Nk)) (word y (j - 1)), iwd)).1 = build (p.stepF w) y s n := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro s y hs
      have := hc s hs
      simp only [build, List.range'_succ, List.foldl_cons, stepF]
      split
      · rename_i h; rw [ite_eq_left h] at this; rw [← this]; exact ih _ _ (by omega)
      · rename_i h; rw [ite_eq_right h] at this; rw [← this]; exact ih _ _ (by omega)
  have := gen (4 * (p.R + 1) - p.Nk) p.Nk (w.take (4 * p.Nk)) (Nat.le_refl _)
  rw [h0] at this
  exact this

theorem stepF_local (w : List B8) (h : 1 ≤ p.Nk) : Local (p.stepF w) p.Nk := by
  intro k e i a b
  simp only [stepF]
  rw [word_append k e (i - 1) (by omega), word_append k e (i - p.Nk) (by omega)]

theorem keyFwdB_spec (hp : p.Std) (he : p.em = false) (w : List B8) (hw : w.length = p.lke / 8) :
    (p.keyFwdB w).length = 16 * (p.R + 1) ∧ (p.keyFwdB w).take (4 * p.Nk) = w.take (4 * p.Nk) ∧
      ∀ i, p.Nk ≤ i → i < 4 * (p.R + 1) → word (p.keyFwdB w) i = p.stepF w (p.keyFwdB w) i := by
  have hn := p.nums hp he
  have := build_spec (init := w.take (4 * p.Nk)) (p.stepF_local w (by omega)) (by simp; omega)
    (4 * (p.R + 1) - p.Nk) fun k i a b c => by
      unfold stepF
      split
      · rename_i h
        apply word_length
        unfold cnt
        rcases hn with h | h | h <;> obtain ⟨_, a1, a2, a3, _, a5, _⟩ := h <;>
          rw [a1] at h a <;> rw [a1, a3] at b <;> rw [a1, a2, hw, a5] <;> omega
      · rw [addBytes_len, word_length _ _ (by omega), word_length _ _ (by omega)]; rfl
  rw [show p.Nk + (4 * (p.R + 1) - p.Nk) = 4 * (p.R + 1) by omega, ← keyFwdB_eq p hp he] at this
  exact ⟨by omega, this.2⟩

theorem keyFwdB_length (hp : p.Std) (he : p.em = false) (w : List B8) (hw : w.length = p.lke / 8) :
    (p.keyFwdB w).length = 16 * (p.R + 1) := (p.keyFwdB_spec hp he w hw).1

theorem keyCstrB_length (hp : p.Std) (he : p.em = false) (w : List B8) :
    (p.keyCstrB w).length = 2 * p.Ske := by
  have : ∀ (n : Nat) (f : Nat → List B8), (∀ j, (f j).length = 8) → (tab n f).flatten.length = 8 * n := by
    intro n f h
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : (tab (n + 1) f).flatten = (tab n f).flatten ++ f n := by simp [tab, List.range_succ]
      rw [e, List.length_append, ih, h]; omega
  unfold keyCstrB
  rw [this _ _ (fun j => by simp [tab, List.range_succ])]
  have := p.nums hp he
  omega

theorem getD_tab' {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (h : i < n) (d : α) :
    (tab n f).getD i d = f i := by
  simp [tab, List.getD_eq_getElem?_getD, List.getElem?_range h]

theorem eq_add_iff (x y s : B8) : x + y = s ↔ x = y + s := by constructor <;> intro h <;> grind
theorem eq_add_iff' (x y r s : B8) : x + y + r = s ↔ x = y + (s + r) := by
  constructor <;> intro h <;> grind

theorem mem_flatten_tab {α : Type} {n : Nat} {f : Nat → List α} {P : α → Prop} :
    (∀ c ∈ (tab n f).flatten, P c) ↔ ∀ j, j < n → ∀ c ∈ f j, P c := by
  simp only [tab, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · intro h j hj c hc; exact h c ⟨_, ⟨j, hj, rfl⟩, hc⟩
  · rintro h c ⟨_, ⟨j, hj, rfl⟩, hc⟩; exact h j hj c hc

theorem cstr_iff (hp : p.Std) (he : p.em = false) (w : List B8) (hw : w.length = p.lke / 8) :
    (∀ c ∈ p.keyCstrB w, c = 0) ↔
      ∀ t, t < p.Ske / 4 → word w (p.Nk + t) = stepE p.Nk (p.keyFwdB w) (p.Nk + p.step * t) := by
  have hn := p.nums hp he
  have hF := p.keyFwdB_length hp he w hw
  unfold keyCstrB
  simp only [mem_flatten_tab, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    pair_iff]
  generalize p.keyFwdB w = F at *
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have hb : ∀ r, r < 4 → (p.keyBkwdB (w.drop (p.lam / 8)) F).getD (4 * t + r) 0 =
      invAffine (if (4 * t + r) % (4 * (p.lam / 128)) = 0 then
        w.getD (4 * (p.Nk + t) + r) 0 + F.getD (4 * (p.step * t) + r) 0 +
          rcon ((4 * t + r) / (4 * (p.lam / 128)))
        else w.getD (4 * (p.Nk + t) + r) 0 + F.getD (4 * (p.step * t) + r) 0) := by
    intro r hr
    unfold keyBkwdB
    rw [getD_tab' _ _ _ (by omega), show (4 * t + r) / 4 = t by omega, show (4 * t + r) % 4 = r by omega]
    have : (w.drop (p.lam / 8)).getD (4 * t + r) 0 = w.getD (4 * (p.Nk + t) + r) 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]; congr 2; omega
    simp only [this]
  have h4 : ∀ Q : Nat → Prop, (∀ r, r < 4 → Q r) ↔ Q 0 ∧ Q 1 ∧ Q 2 ∧ Q 3 := fun Q =>
    ⟨fun h => ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩, fun ⟨a, b, c, d⟩ r hr =>
      match r, hr with | 0, _ => a | 1, _ => b | 2, _ => c | 3, _ => d⟩
  rw [h4, hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
  simp only [invAffine_eq_iff, stepE]
  rw [show p.Nk + p.step * t - p.Nk = p.step * t by omega,
    show p.Nk + p.step * t - 1 = p.Nk - 1 + p.step * t by omega]
  have l1 : 4 * (p.Nk + t) + 4 ≤ w.length ∧ 4 * (p.step * t) + 4 ≤ F.length ∧
      4 * (p.Nk - 1 + p.step * t) + 4 ≤ F.length := by
    rcases hn with h | h | h <;> obtain ⟨_, a1, a2, a3, a4, a5, _⟩ := h <;> rw [a2] <;> omega
  rw [word_eq w _ l1.1, word_eq F _ l1.2.1, word_eq F _ l1.2.2]
  simp only [Nat.add_zero]
  generalize w.getD (4 * (p.Nk + t)) 0 = w0; generalize w.getD (4 * (p.Nk + t) + 1) 0 = w1
  generalize w.getD (4 * (p.Nk + t) + 2) 0 = w2; generalize w.getD (4 * (p.Nk + t) + 3) 0 = w3
  generalize F.getD (4 * (p.step * t)) 0 = a0; generalize F.getD (4 * (p.step * t) + 1) 0 = a1
  generalize F.getD (4 * (p.step * t) + 2) 0 = a2; generalize F.getD (4 * (p.step * t) + 3) 0 = a3
  generalize F.getD (4 * (p.Nk - 1 + p.step * t)) 0 = b0
  generalize F.getD (4 * (p.Nk - 1 + p.step * t) + 1) 0 = b1
  generalize F.getD (4 * (p.Nk - 1 + p.step * t) + 2) 0 = b2
  generalize F.getD (4 * (p.Nk - 1 + p.step * t) + 3) 0 = b3
  have n1 : ¬ (4 * t + 1) % (4 * (p.lam / 128)) = 0 := by
    rcases hn with h | h | h <;> rw [h.1] <;> omega
  have n2 : ¬ (4 * t + 2) % (4 * (p.lam / 128)) = 0 := by
    rcases hn with h | h | h <;> rw [h.1] <;> omega
  have n3 : ¬ (4 * t + 3) % (4 * (p.lam / 128)) = 0 := by
    rcases hn with h | h | h <;> rw [h.1] <;> omega
  rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right n3]
  by_cases hc : p.lam = 256 ∧ t % 2 = 1
  · have c1 : ¬ (4 * t) % (4 * (p.lam / 128)) = 0 := by rw [hc.1]; omega
    have c2 : ¬ (p.Nk + p.step * t) % p.Nk = 0 ∧ (p.Nk > 6 ∧ (p.Nk + p.step * t) % p.Nk = 4) := by
      rcases hn with h | h | h <;> obtain ⟨_, a1, a2, _⟩ := h <;> rw [a1, a2] <;> omega
    rw [ite_eq_left hc, ite_eq_right c1, ite_eq_right c2.1, ite_eq_left c2.2]
    simp [addBytes, eq_add_iff]
  · have c1 : (4 * t) % (4 * (p.lam / 128)) = 0 ∧
        (4 * t) / (4 * (p.lam / 128)) = (p.Nk + p.step * t) / p.Nk - 1 ∧
        (p.Nk + p.step * t) % p.Nk = 0 ∧ ¬ (p.Nk > 6 ∧ (p.Nk + p.step * t) % p.Nk = 4) := by
      rcases hn with h | h | h <;> obtain ⟨a0, a1, a2, _⟩ := h <;> rw [a0] at hc <;> rw [a0, a1, a2] <;>
        omega
    rw [ite_eq_right hc, ite_eq_left c1.1, c1.2.1, ite_eq_left c1.2.2.1, ite_eq_right c1.2.2.2]
    simp only [eq_add_iff']
    simp [addBytes, rotWord, eq_add_iff, GF.add_zero]

theorem special (hp : p.Std) (he : p.em = false) (i : Nat) (a : p.Nk ≤ i) (b : i < 4 * (p.R + 1))
    (h : i % p.Nk = 0 ∨ (p.Nk > 6 ∧ i % p.Nk = 4)) :
    ∃ t, t < p.Ske / 4 ∧ i = p.Nk + p.step * t ∧ p.cnt i = p.Nk + t := by
  refine ⟨(i - p.Nk) / p.step, ?_⟩
  unfold cnt
  rcases p.nums hp he with g | g | g <;> obtain ⟨_, a1, a2, a3, a4, _⟩ := g <;>
    rw [a1] at h a <;> rw [a3] at b <;> rw [a1, a2, a4] <;> omega

theorem stepE_plain (k : List B8) (i : Nat) (h : ¬ (i % p.Nk = 0 ∨ (p.Nk > 6 ∧ i % p.Nk = 4))) :
    stepE p.Nk k i = addBytes (word k (i - p.Nk)) (word k (i - 1)) := by
  simp only [stepE]
  rw [ite_eq_right (fun e => h (.inr e)), ite_eq_right (fun e => h (.inl e))]

theorem key_sound (hp : p.Std) (he : p.em = false) (w : List B8) (hw : w.length = p.lke / 8)
    (h : ∀ c ∈ p.keyCstrB w, c = 0) : p.keyFwdB w = p.expand (w.take (p.lam / 8)) := by
  have hn := p.nums hp he
  rw [p.cstr_iff hp he w hw] at h
  obtain ⟨f1, f2, f3⟩ := p.keyFwdB_spec hp he w hw
  rw [show p.lam / 8 = 4 * p.Nk by omega]
  obtain ⟨e1, e2, e3⟩ := p.expand_spec hp (w.take (4 * p.Nk)) (by simp; omega)
  have hN : p.Nst = 4 := by omega
  rw [hN] at e1 e3
  refine rec_unique (n := 4 * (p.R + 1) - p.Nk) (stepE_local (Nk := p.Nk) (by omega)) (by omega)
    (by omega) (by rw [f2, e2]) (fun i a b => ?_) (fun i a b => e3 i a (by omega))
  rw [f3 i a (by omega), stepF]
  split
  · rename_i hs
    obtain ⟨t, t1, t2, t3⟩ := p.special hp he i a (by omega) hs
    rw [t3, h t t1, ← t2]
  · rename_i hs; rw [p.stepE_plain _ _ hs]

theorem key_complete (hp : p.Std) (he : p.em = false) (k : List B8) (hk : k.length = p.lam / 8) :
    let kbar := p.expand k
    let w := kbar.take (4 * p.Nk) ++ (tab (p.Ske / 4) fun j => word kbar (p.Nk + p.step * j)).flatten
    w.length = p.lke / 8 ∧ kbar.take (4 * p.Nk) = k ∧ (∀ c ∈ p.keyCstrB w, c = 0) ∧
      p.keyFwdB w = kbar := by
  intro kbar w
  have hn := p.nums hp he
  obtain ⟨e1, e2, e3⟩ := p.expand_spec hp k (by omega)
  have hN : p.Nst = 4 := by omega
  rw [hN] at e1 e3
  have hr : ∀ t, t < p.Ske / 4 → p.Nk + p.step * t < 4 * (p.R + 1) := by
    intro t ht
    rcases hn with h | h | h <;> obtain ⟨_, a1, a2, a3, a4, _⟩ := h <;> rw [a2] <;> omega
  obtain ⟨g1, g2⟩ := word_flatten_tab (p.Ske / 4) (fun j => word kbar (p.Nk + p.step * j))
    fun j hj => word_length _ _ (by have := hr j hj; show _ ≤ (p.expand k).length; omega)
  have ht : (kbar.take (4 * p.Nk)).length = 4 * p.Nk := by
    show ((p.expand k).take _).length = _; rw [e2]; omega
  have hw : w.length = p.lke / 8 := by
    show (_ ++ _ : List B8).length = _; rw [List.length_append, ht, g1]; omega
  have hww : ∀ t, t < p.Ske / 4 → word w (p.Nk + t) = word kbar (p.Nk + p.step * t) := by
    intro t h
    rw [← g2 t h]
    show word (_ ++ _) _ = _
    unfold word
    rw [Nat.mul_add, ← List.drop_drop]
    conv => lhs; enter [2, 2, 1]; rw [← ht]
    rw [List.drop_left]
  obtain ⟨f1, f2, f3⟩ := p.keyFwdB_spec hp he w hw
  have hF : p.keyFwdB w = kbar := by
    refine rec_unique (n := 4 * (p.R + 1) - p.Nk) (p.stepF_local w (by omega)) (by omega)
      (by show (p.expand k).length = _; omega) ?_ (fun i a b => f3 i a (by omega)) (fun i a b => ?_)
    · rw [f2]; exact List.take_left' ht
    · unfold stepF
      split
      · rename_i hs
        obtain ⟨t, t1, t2, t3⟩ := p.special hp he i a (by omega) hs
        rw [t3, hww t t1, ← t2]
      · rename_i hs; rw [← p.stepE_plain _ _ hs]; exact e3 i a (by omega)
  refine ⟨hw, e2, ?_, hF⟩
  rw [p.cstr_iff hp he w hw, hF]
  intro t h
  rw [hww t h]; exact e3 _ (by omega) (hr t h)

end OWF
end Faest
