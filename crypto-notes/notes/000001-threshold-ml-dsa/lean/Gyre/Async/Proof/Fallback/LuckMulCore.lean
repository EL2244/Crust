import Gyre.Async.Proof.Signing.LuckCore
open Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Count
open scoped ENNReal

namespace Reader
variable {X Y : Type} [Fintype Y] [Nonempty Y] {Q σ α : Type} {R : Q → Type} (D : Reader X Y Q R σ)
structure Good₂ (w : ℕ) (ε : ℝ≥0∞) : Prop where
  loc : ∀ U τ τ' x s, D.Ok U s → D.Off τ τ' → (∀ y, U y → τ' y = τ y) → (∀ y ∈ D.reads τ x s, τ' y = τ y) → D.h τ' x s = D.h τ x s
  ord : ∀ U τ τ' x s j, D.Ok U s → D.Off τ τ' → (∀ y ∈ (D.reads τ x s).take j, τ' y = τ y) →
    (D.reads τ' x s).take (j + 1) = (D.reads τ x s).take (j + 1)
  len : ∀ U τ x s, D.Ok U s → (D.reads τ x s).length ≤ w
  isCall : ∀ τ x s, ∀ y ∈ D.reads τ x s, D.call y
  before : ∀ U τ x s j y, D.Ok U s → (D.reads τ x s)[j]? = some y → ∀ z ∈ D.pre y, z ∈ (D.reads τ x s).take j
  badLoc : ∀ τ τ' y, D.Off τ τ' → (∀ z ∈ D.pre y, τ' z = τ z) → D.bad τ' y = D.bad τ y
  share : ∀ τ (y : X), (uY Y).toOuterMeasure (D.bad τ y) ≤ ε
  mono : ∀ (U U' : X → Prop) s, D.Ok U s → (∀ y, U y → U' y) → D.Ok U' s
  keep : ∀ U τ x s, D.Ok U s → (∀ y ∈ D.reads τ x s, U y) → D.Ok U (D.h τ x s).2
  last : ∀ U τ s, D.Ok U s → (∀ y, U y → τ y ∉ D.bad τ y) → ¬ D.E τ s

variable {D} {w : ℕ} {ε : ℝ≥0∞} {S : List X}

theorem one_call₂ (hD : D.Good₂ w ε) (x : Q) (s : σ) (V : (X → Y) → ℝ≥0∞) (hV : ∀ τ, V τ ≤ 1) (B : ℝ≥0∞)
    (J : List X → (X → Y) → Prop) (hJ : ∀ L ρ y a, y ∈ L → J L ρ → J (L.filter (· ≠ y)) (update ρ y a))
    (hB : ∀ L ρ, J L ρ → D.Clean S L ρ → D.Ok (D.Seen S L) s → (∀ y ∈ D.reads ρ x s, y ∉ L) → mean (anew ρ L) V ≤ B) (d : ℕ) :
    ∀ j L ρ, w ≤ j + d → J L ρ → D.Clean S L ρ → D.Ok (D.Seen S L) s → (∀ y ∈ (D.reads ρ x s).take j, y ∉ L) →
      mean (anew ρ L) V ≤ d * ε + B := by
  induction d with
  | zero =>
    intro j L ρ hj hl hc ho hr
    rw [List.take_of_length_le (i := j) ((hD.len _ ρ x s ho).trans hj)] at hr
    simpa using hB L ρ hl hc ho hr
  | succ d ih =>
    intro j L ρ hj hl hc ho hr
    have hstep : d * ε + B ≤ (d + 1 : ℕ) * ε + B := by
      gcongr
      exact_mod_cast Nat.le_succ d
    cases hy : (D.reads ρ x s)[j]? with
    | none =>
      refine (ih (j + 1) L ρ (by omega) hl hc ho ?_).trans hstep
      rwa [List.take_add_one, hy, Option.toList_none, List.append_nil]
    | some y =>
      by_cases hL : y ∈ L
      swap
      · refine (ih (j + 1) L ρ (by omega) hl hc ho ?_).trans hstep
        rw [List.take_add_one, hy]
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact hr z hz
        · obtain rfl : z = y := by simpa using hz
          exact hL
      have hpre : ∀ z ∈ D.pre y, z ∉ L := fun z hz => hr z (hD.before _ ρ x s j y ho hy z hz)
      have hoff : ∀ a, D.Off ρ (update ρ y a) := fun a z hz => update_of_ne (fun e => hz (by rw [e]; exact hc.1 y hL)) _ _
      have hne : ∀ a z, z ∉ L → update ρ y a z = ρ z := fun a z hz => update_of_ne (fun e => hz (by rw [e]; exact hL)) _ _
      rw [mean_over_again ρ hL, mean_over_filter]
      have key : ∀ a, mean (anew (update ρ y a) (L.filter (· ≠ y))) V ≤ ind (a ∈ D.bad ρ y) + (d * ε + B) := by
        intro a
        by_cases ha : a ∈ D.bad ρ y
        · refine (mean_le _ fun τ _ => hV τ).trans ?_
          simp [ind, ha]
        refine le_trans (ih (j + 1) _ _ (by omega) (hJ L ρ y a hL hl) ⟨fun z hz => hc.1 z (List.mem_filter.1 hz).1, fun z hz => ?_⟩
          (hD.mono _ _ s ho fun z hz => ⟨hz.1, hz.2.1, fun e => hz.2.2 (List.mem_filter.1 e).1⟩) ?_) le_add_self
        · by_cases e : z = y
          · subst e
            refine ⟨fun u hu e => hpre u hu (List.mem_filter.1 e).1, ?_⟩
            rw [hD.badLoc ρ _ z (hoff a) fun u hu => hne a u (hpre u hu), update_self]
            exact ha
          · have hz' : z ∉ L := fun m => hz.2.2 (List.mem_filter.2 ⟨m, by simpa using e⟩)
            obtain ⟨h1, h2⟩ := hc.2 z ⟨hz.1, hz.2.1, hz'⟩
            refine ⟨fun u hu e => h1 u hu (List.mem_filter.1 e).1, ?_⟩
            rw [hD.badLoc ρ _ z (hoff a) fun u hu => hne a u (h1 u hu), hne a z hz']
            exact h2
        · rw [hD.ord _ ρ _ x s j ho (hoff a) fun z hz => hne a z (hr z hz), List.take_add_one, hy]
          intro z hz e
          rcases List.mem_append.1 hz with hz | hz
          · exact hr z hz (List.mem_filter.1 e).1
          · obtain rfl : z = y := by simpa using hz
            simpa using (List.mem_filter.1 e).2
      refine (mean_mono _ fun a _ => key a).trans ?_
      rw [mean_add, mean_const, mean_ind_mem, Nat.cast_succ, add_mul, one_mul, add_comm (d * ε) ε, add_assoc]
      exact add_le_add_left (hD.share ρ y) _

theorem run_le₂ (hD : D.Good₂ w ε) (p : Coin.Prog Q R α) (hp : Plain p) : ∀ (s : σ) (N n : ℕ) (L : List X) (ρ : X → Y),
    p.Calls (fun _ => true) N → D.Holds S p s L ρ → D.Clean S L ρ → D.Ok (D.Seen S L) s →
    mean (anew ρ L) (fun τ => D.val τ p s n) ≤ N * (w * ε) := by
  induction p with
  | ret a =>
    intro s N n L ρ _ _ hc ho
    refine le_trans (mean_le _ fun τ hτ => ?_) zero_le
    have hn : ¬ D.E τ s := hD.last _ τ s ho fun y hy => by
      obtain ⟨h1, h2⟩ := hc.2 y hy
      rw [hD.badLoc ρ τ y (off_over hc hτ) fun z hz => over_support hτ (h1 z hz), over_support hτ hy.2.2]
      exact h2
    simp [val, stage_ret, ind, hn]
  | coin m k ih => exact absurd hp id
  | ask x k ih =>
    intro s N n L ρ hn hS hc ho
    obtain ⟨h1, h2⟩ := hn
    obtain ⟨N, rfl⟩ : ∃ n', N = n' + 1 := ⟨N - 1, by simp at h1; omega⟩
    cases n with
    | zero =>
      refine le_trans (mean_le _ fun τ hτ => ?_) zero_le
      have hn : ¬ D.E τ s := hD.last _ τ s ho fun y hy => by
        obtain ⟨h1, h2⟩ := hc.2 y hy
        rw [hD.badLoc ρ τ y (off_over hc hτ) fun z hz => over_support hτ (h1 z hz), over_support hτ hy.2.2]
        exact h2
      simp [val, stage, ind, hn]
    | succ n =>
    have h := one_call₂ hD x s (fun τ => D.val τ (.ask x k) s (n + 1)) (fun τ => ind_le_one _) (N * (w * ε))
      (D.Holds S (.ask x k) s) (fun L ρ y a hy hl τ hτ => hl τ fun z hz => by
        have e : z ≠ y := fun e => hz (e ▸ hy)
        rw [hτ z fun m => hz (List.mem_filter.1 m).1, update_of_ne e])
      (fun L ρ hS hc ho hr => ?_) w 0 L ρ (by omega) hS hc ho (by simp)
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm (N * (w * ε))]
      exact h
    · refine le_trans (le_of_eq (mean_congr _ fun τ hτ => ?_)) (ih (D.h ρ x s).1 (hp _) (D.h ρ x s).2 N n L ρ
        (by simpa using h2 _) (fun τ hτ => ?_) hc
        (hD.keep _ ρ x s ho fun y hy => ⟨(hS ρ fun _ _ => rfl).1 hy, hD.isCall ρ x s y hy, hr y hy⟩))
      · simp only [val, stage_ask]
        rw [hD.loc _ ρ τ x s ho (off_over hc hτ) (fun y hy => over_support hτ hy.2.2) fun y hy => over_support hτ (hr y hy)]
      · rw [← hD.loc _ ρ τ x s ho (fun y hy => hτ y fun e => hy (hc.1 y e)) (fun y hy => hτ y hy.2.2) fun y hy => hτ y (hr y hy)]
        exact (hS τ hτ).2

theorem core_le₂ (hD : D.Good₂ w ε) (p : Coin.Prog Q R α) (hp : Plain p) (s : σ) (N n : ℕ)
    (hN : p.Calls (fun _ => true) N) (ho : D.Ok (fun _ => False) s) (ρ : X → Y) (hS : D.Holds S p s S ρ) :
    mean (anew ρ S) (fun τ => D.val τ p s n) ≤ N * (w * ε) := by
  rw [mean_over_twice _ (L := S.filter fun y => decide (D.call y)) (fun y hy => (List.mem_filter.1 hy).1)]
  refine mean_le _ fun ρ' hρ => run_le₂ hD p hp s N n _ ρ' hN (fun τ hτ => hS τ fun y hy => by
    rw [hτ y fun m => hy (List.mem_filter.1 m).1, over_support hρ hy]) ⟨fun y hy => by simpa using (List.mem_filter.1 hy).2,
    fun y hy => absurd (List.mem_filter.2 ⟨hy.1, by simpa using hy.2.1⟩) hy.2.2⟩ (hD.mono _ _ s ho fun _ h => h.elim)

end Reader

section Tail
variable {X A : Type}
def rndsX (rp : List A → X) (v : List A) : List X := (List.range ((v.length - 1) / 2)).map fun b => rp (v.take (2 * b + 2))
variable (rp lp : List A → X)
def tailX (v : List A) : List (X) :=
  rndsX rp (v.take 58) ++ [if v.length ≤ 58 then lp v else rp (v.take 58)]
theorem rndsX_get (v : List A) {b : ℕ} (hb : b < (v.length - 1) / 2) : (rndsX rp v)[b]? = some (rp (v.take (2 * b + 2))) := by
  simp [rndsX, hb]
theorem rndsX_length (v : List A) : (rndsX rp v).length = (v.length - 1) / 2 := by simp [rndsX]
theorem tailX_get (v : List A) (b : ℕ) : (tailX rp lp v)[b]? =
    if b < (min 58 v.length - 1) / 2 then some (rp (v.take (2 * b + 2)))
    else if b = (min 58 v.length - 1) / 2 then
      some (if v.length ≤ 58 then lp (v.take (2 * b + 2)) else rp (v.take (2 * b + 2))) else none := by
  have hl : (rndsX rp (v.take 58)).length = (min 58 v.length - 1) / 2 := by rw [rndsX_length, List.length_take]
  unfold tailX
  by_cases h1 : b < (min 58 v.length - 1) / 2
  · rw [if_pos h1, List.getElem?_append_left (hl ▸ h1), rndsX_get _ _ (by rw [List.length_take]; exact h1), List.take_take,
      min_eq_left (show 2 * b + 2 ≤ 58 by omega)]
  rw [if_neg h1]
  by_cases h2 : b = (min 58 v.length - 1) / 2
  · rw [if_pos h2, List.getElem?_append_right (by omega), hl, ← h2, Nat.sub_self]
    by_cases h3 : v.length ≤ 58
    · rw [if_pos h3, if_pos h3, List.take_of_length_le (show v.length ≤ 2 * b + 2 by omega)]
      rfl
    · rw [if_neg h3, if_neg h3, show 2 * b + 2 = 58 by omega]
      rfl
  · rw [if_neg h2]
    exact List.getElem?_eq_none (by simp only [List.length_append, hl, List.length_singleton]; omega)
theorem tailX_take {v v' : List A} (hl : v'.length = v.length) {j : ℕ} (h : v'.take (2 * j + 2) = v.take (2 * j + 2)) :
    (tailX rp lp v').take (j + 1) = (tailX rp lp v).take (j + 1) := by
  refine List.ext_getElem? fun b => ?_
  rw [List.getElem?_take, List.getElem?_take]
  split_ifs with hb
  · have e : v'.take (2 * b + 2) = v.take (2 * b + 2) := by
      have := congrArg (List.take (2 * b + 2)) h
      rwa [List.take_take, List.take_take, min_eq_left (by omega)] at this
    rw [tailX_get, tailX_get, hl, e]
  · rfl
variable {rp lp} {cls : X → Prop} {Y : Type} {τ τ' : X → Y}
theorem tailX_rnd (hr : ∀ w, cls (rp w) → w.length ≤ 58) (ho : ∀ y, ¬ cls y → τ' y = τ y) {v : List A} {j : ℕ}
    (h : ∀ y ∈ (tailX rp lp v).take j, τ' y = τ y) {b : ℕ} (hb : 2 * b + 2 < v.length) (hj : b < j) :
    τ' (rp (v.take (2 * b + 2))) = τ (rp (v.take (2 * b + 2))) := by
  by_cases h58 : 2 * b + 2 ≤ 58
  · refine h _ (List.mem_of_getElem? (i := b) ?_)
    rw [List.getElem?_take, if_pos hj, tailX_get]
    split_ifs <;> first | rfl | omega
  · exact ho _ fun hc => by have := hr _ hc; rw [List.length_take] at this; omega
theorem tailX_last (hr : ∀ w, cls (lp w) → w.length ≤ 58) (ho : ∀ y, ¬ cls y → τ' y = τ y) {v : List A}
    (h : ∀ y ∈ tailX rp lp v, τ' y = τ y) : τ' (lp v) = τ (lp v) := by
  by_cases h58 : v.length ≤ 58
  · exact h _ (by simp [tailX, h58])
  · exact ho _ fun hc => h58 (hr _ hc)
end Tail
end Gyre.Async.Base.Luck
