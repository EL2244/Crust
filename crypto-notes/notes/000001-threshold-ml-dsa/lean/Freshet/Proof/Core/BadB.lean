import Freshet.Proof.Core.BadD
/-! # The chance that the game that reads `H` at showing meets a bad state

Game B differs from game D only at a showing, which also draws the slot's value `v` and reads `H` at its first 48 bytes.
Its bad states are those of game D, two slots sharing a hidden point, challenges beyond the budget, and clashes of the
first 64 bytes among the values of `H` as the adversary sees it, the slots' private digests and the slots' values. Each
fresh value lands among at most a few known strings, so each step raises the chance of a bad state by a small amount, and
a potential bounds the chance of a bad end. The challenges are handled by a potential of their own, whose start is the
chance that fresh challenges exceed the budget. -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The new slot that game B shows. -/
def slotB (a : Rho × Mat) (o₀ : S.Off) (g : ZMod 512) (d : Fin 64 → Fin 256) (y : Pair) (h0 hD v : Out) : WSlot :=
  ⟨y, g, take 64 h0 ++ ([1] ++ List.ofFn d), take 64 hD ++ w1Encode (S.point o₀ (S.form (image a.2 (rotP g y)))),
    take 64 hD, hD, some v, none, none, none, false⟩

theorem show_lawB (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} {t : Vec 6 Fq} {k : ℕ} (g : ZMod 512)
    (ht : w.t = some t) (hs : w.slots k = none) (hk : k < S.cap) :
    lawWith roH (host S a o₀ true true false none (.show k g) w) T =
      (unif (Fin 64 → Fin 256)).bind fun d => S.nonce.bind fun y => (roH (PK.of a t).encode T).bind fun r =>
        (unif Out).bind fun hD => (unif Out).bind fun v => (roH (take 48 v) r.2).map fun r2 =>
          ((some (S.form (image a.2 (rotP g y))),
            { w with slots := update w.slots k (some (slotB a o₀ g d y r.1 hD v)) }), r2.2) := by
  simp only [host, showing, ht, hs, if_pos hk, showPre, showPost, fresh, if_true, LawfulMonad.bind_assoc,
    pure_bind, lawWith_pure, lawWith_seq, lawWith_sample, lawWith_call, PMF.bind_map, Function.comp_def, lawWith_map,
    map_eq_bind_pure_comp]
  simp only [Bool.false_eq_true, if_false]
  rfl
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- A slot's value whose first 64 bytes are a slot's private digest, or another bound slot's salted digest. -/
def PrivClash (w : W) : Prop :=
  ∃ k ek vk m em, w.slots k = some ek ∧ ek.v = some vk ∧ w.slots m = some em ∧
    (take 64 vk = em.muD ∨ (m ≠ k ∧ ∃ p, em.bound.isSome ∧ em.salted = some p ∧ take 64 vk = List.take 64 p))

/-- The bad states of game B other than the budget's: hidden points answered early or shared, and salted points met
before their binding. -/
def B124 (w : W) (T : Tb) : Prop :=
  (∃ k e, w.slots k = some e ∧ (T e.inp ≠ none ∨ T e.pt ≠ none)) ∨
  (∃ j k ej ek, j ≠ k ∧ w.slots j = some ej ∧ w.slots k = some ek ∧
    (ej.inp = ek.inp ∨ ej.pt = ek.pt ∨ ej.inp = ek.pt ∨ ej.pt = ek.inp)) ∨
  (∃ k e pt, w.slots k = some e ∧ e.bound.isSome ∧ e.salted = some pt ∧ (T pt ≠ none ∨ w.own pt ≠ none ∨
    ∃ j ej, j ≠ k ∧ w.slots j = some ej ∧ ej.bound.isSome ∧ ej.salted = some pt))

/-- The budget's bad state. -/
def B3 (w : W) (T : Tb) : Prop :=
  ∃ k, (∀ i ≤ k, ∃ e v u, w.slots i = some e ∧ e.v = some v ∧ T (take 48 v) = some u) ∧
    ¬ ∀ j, load (sessOf w T) k j ≤ S.B * 2 ^ 32

theorem badB_split {w : W} {T : Tb} (h : BadB (S := S) w T) : B124 w T ∨ B3 (S := S) w T := by
  rcases h with h | h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inr h
  · exact .inl (.inr (.inr h))

/-- All bad states of game B but the budget's. -/
def Bad13 (a : Rho × Mat) (w : W) (T : Tb) : Prop := B124 w T ∨ ClashB a w T ∨ PrivClash w

/-- The first 64 bytes a new value of the view must avoid: the slots' private digests, the bound slots' salted digests,
and its point's first 64 bytes. -/
def Avoid (w : W) (y : Bytes) : Set Bytes :=
  insert (List.take 64 y) ({b | ∃ k e, w.slots k = some e ∧ b = e.muD} ∪
    {b | ∃ k e p, w.slots k = some e ∧ e.bound.isSome ∧ e.salted = some p ∧ b = List.take 64 p})

theorem avoid_encard {w : W} (hb : Bounded S w) (y : Bytes) : (Avoid w y).encard ≤ (2 * S.cap + 1 : ℕ) := by
  have h1 : {b | ∃ k e, w.slots k = some e ∧ b = e.muD} ⊆
      (fun k => ((w.slots k).map WSlot.muD).getD []) '' (↑(range S.cap) : Set ℕ) := by
    rintro b ⟨k, e, hk, rfl⟩
    exact ⟨k, by simpa using hb k (by simp [hk]), by simp [hk]⟩
  have h2 : {b | ∃ k e p, w.slots k = some e ∧ e.bound.isSome ∧ e.salted = some p ∧ b = List.take 64 p} ⊆
      (fun k => (((w.slots k).bind WSlot.salted).map (List.take 64)).getD []) '' (↑(range S.cap) : Set ℕ) := by
    rintro b ⟨k, e, p, hk, -, hp, rfl⟩
    exact ⟨k, by simpa using hb k (by simp [hk]), by simp [hk, hp]⟩
  have c1 := (Set.encard_le_encard h1).trans (Set.encard_image_le _ _)
  have c2 := (Set.encard_le_encard h2).trans (Set.encard_image_le _ _)
  rw [Set.encard_coe_eq_coe_finsetCard, card_range] at c1 c2
  refine (Set.encard_insert_le _ _).trans ?_
  refine le_trans (add_le_add ((Set.encard_union_le _ _).trans (add_le_add c1 c2)) le_rfl) (le_of_eq ?_)
  push_cast; ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The potential for all bad states but the budget's. -/
def Psi13 (S : Signer) (a : Rho × Mat) (δs δb : ℝ≥0∞) (w : W) (T : Tb) : ℝ≥0∞ :=
  ind (Bad13 a w T) + (S.cap - nShown S w : ℕ) * δs + (S.cap - nBound S w : ℕ) * δb

/-- Once a slot is bound, the adversary's view holds a value at the key's encoding. -/
def PkSeen (a : Rho × Mat) (w : W) (T : Tb) : Prop :=
  (∃ k e, w.slots k = some e ∧ e.bound.isSome) → view w T (pkOf a w) ≠ none

/-- The lookup of the view: its answer, and the view after it. -/
theorem look_view {w : W} {T : Tb} {y : Bytes} {r : (Out × W) × Tb} (hr : r ∈ (lawWith roH (look w y) T).support) :
    (r.1.2 = w ∧ r.2 = T) ∨
    (view w T y = none ∧ view r.1.2 r.2 y = some r.1.1 ∧ (∀ x, x ≠ y → view r.1.2 r.2 x = view w T x) ∧
      r.1.2.slots = w.slots ∧ r.1.2.table = w.table ∧ (∀ z, r.1.2.own z ≠ none → w.own z ≠ none ∨ z = y) ∧
      (∀ z, r.2 z ≠ none → T z ≠ none ∨ z = y) ∧ w.table y = none ∧ (w.Hides y → w.own y = none) ∧
      (¬ w.Hides y → T y = none) ∧ (r.2 ≠ T → ¬ w.Hides y) ∧ (r.1.2.own ≠ w.own → w.Hides y)) := by
  rcases look_support hr with ⟨h1, h2⟩ | ⟨htab, hh, hown, h1, h2⟩ | ⟨htab, hh, hT, h1, h2⟩
  · exact .inl ⟨h1, h2⟩
  · right
    rw [h1, h2]
    refine ⟨by simp [view, htab, hh, hown], by simp [view, htab, hides_own, hh], fun x hx => ?_, rfl, rfl, fun z hz => ?_,
      fun z hz => .inl hz, htab, fun _ => hown, fun c => absurd hh c, fun c => absurd rfl c, fun _ => hh⟩
    · simp only [view, hides_own]; rw [update_of_ne hx]
    · by_cases c : z = y
      · exact .inr c
      · left; simpa [update_of_ne c] using hz
  · right
    rw [h1, h2]
    refine ⟨by simp [view, htab, hh, hT], by simp [view, htab, hh], fun x hx => ?_, rfl, rfl, fun z hz => .inl hz,
      fun z hz => ?_, htab, fun c => absurd c hh, fun _ => hT, fun _ => hh, fun c => absurd rfl c⟩
    · simp only [view]; rw [update_of_ne hx]
    · by_cases c : z = y
      · exact .inr c
      · left; simpa [update_of_ne c] using hz

/-- **A call of `H` raises the chance of a bad state by at most `(2 cap + 1) / 2^512`.** -/
theorem psi13_hash (a : Rho × Mat) {w : W} {T : Tb} (y : Bytes) (hb : Bounded S w)
    (hsal : ∀ j ej p, w.slots j = some ej → ej.bound.isSome → ej.salted = some p → w.table p ≠ none)
    (hpk : PkSeen a w T) (δs δb : ℝ≥0∞) :
    mean (lawWith roH (look w y) T) (fun r => Psi13 S a δs δb r.1.2 r.2) ≤
      Psi13 S a δs δb w T + ((2 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  have pw : ∀ r ∈ (lawWith roH (look w y) T).support, Psi13 S a δs δb r.1.2 r.2 ≤
      Psi13 S a δs δb w T + ind (view w T y = none ∧ take 64 r.1.1 ++ [] ∈ Avoid w y) := by
    intro r hr
    rcases look_view hr with ⟨h1, h2⟩ | ⟨hy0, hy1, hx, hs, htab, hown, hT, htab0, -, -, hTne, hownne⟩
    · rw [h1, h2]; exact le_self_add
    · have key : ind (Bad13 a r.1.2 r.2) ≤ ind (Bad13 a w T) + ind (view w T y = none ∧ take 64 r.1.1 ++ [] ∈ Avoid w y) := by
        by_cases hbad : Bad13 a r.1.2 r.2
        · rw [ind_pos hbad]
          by_cases hold : Bad13 a w T
          · rw [ind_pos hold]; exact le_self_add
          · have hnew : view w T y = none ∧ take 64 r.1.1 ++ [] ∈ Avoid w y := by
              refine ⟨hy0, ?_⟩
              rw [List.append_nil]
              obtain ⟨-, -, ht1, -, -, -, -⟩ := look_support' hr
              have hpk' : pkOf a r.1.2 = pkOf a w := by unfold pkOf; rw [ht1]
              have hh_y : ∀ k e, w.slots k = some e → (y = e.inp ∨ y = e.pt) → r.2 = T := fun k e hk hy => by
                by_contra c; exact hTne c ⟨k, e, hk, hy⟩
              rcases hbad with hB | hC | hP
              · exfalso; apply hold; left
                rcases hB with ⟨k, e, hk, hc⟩ | ⟨j, k, ej, ek, hjk, hj, hk, hc⟩ | ⟨k, e, pt, hk, hbd, hsa, hc⟩
                · rw [hs] at hk
                  refine .inl ⟨k, e, hk, ?_⟩
                  rcases hc with c | c
                  · rcases hT _ c with c' | c'
                    · exact .inl c'
                    · rw [hh_y k e hk (.inl c'.symm)] at c; exact .inl c
                  · rcases hT _ c with c' | c'
                    · exact .inr c'
                    · rw [hh_y k e hk (.inr c'.symm)] at c; exact .inr c
                · rw [hs] at hj hk; exact .inr (.inl ⟨j, k, ej, ek, hjk, hj, hk, hc⟩)
                · rw [hs] at hk
                  have htp := hsal k e pt hk hbd hsa
                  refine .inr (.inr ⟨k, e, pt, hk, hbd, hsa, ?_⟩)
                  rcases hc with c | c | ⟨j, ej, hjk, hj, hbj, hsj⟩
                  · rcases hT _ c with c' | c'
                    · exact .inl c'
                    · subst c'; exact absurd htab0 htp
                  · rcases hown _ c with c' | c'
                    · exact .inr (.inl c')
                    · subst c'; exact absurd htab0 htp
                  · rw [hs] at hj; exact .inr (.inr ⟨j, ej, hjk, hj, hbj, hsj⟩)
              · obtain ⟨x, vx, hvx, hc⟩ := hC
                by_cases hxy : x = y
                · subst hxy
                  rw [hy1] at hvx; cases hvx
                  rcases hc with ⟨k, e, hk, hm⟩ | ⟨k, e, msg, salt, p, h0, hk, hbd, hsa, hm, -, -⟩ | hm
                  · rw [hs] at hk; exact .inr (.inl ⟨k, e, hk, hm⟩)
                  · rw [hs] at hk; exact .inr (.inr ⟨k, e, p, hk, by rw [hbd]; rfl, hsa, hm⟩)
                  · exact .inl hm
                · exfalso; apply hold; right; left
                  rw [hx x hxy] at hvx
                  refine ⟨x, vx, hvx, ?_⟩
                  rcases hc with ⟨k, e, hk, hm⟩ | ⟨k, e, msg, salt, p, h0, hk, hbd, hsa, hm, hv0, hne⟩ | hm
                  · rw [hs] at hk; exact .inl ⟨k, e, hk, hm⟩
                  · rw [hs] at hk
                    rw [hpk'] at hv0
                    by_cases hpy : pkOf a w = y
                    · exfalso; exact hpk ⟨k, e, hk, by rw [hbd]; rfl⟩ (by rw [hpy]; exact hy0)
                    · rw [hx _ hpy] at hv0
                      exact .inr (.inl ⟨k, e, msg, salt, p, h0, hk, hbd, hsa, hm, hv0, hne⟩)
                  · exact .inr (.inr hm)
              · exfalso; apply hold; right; right
                obtain ⟨k, ek, vk, m, em, hk, hv, hm, hc⟩ := hP
                rw [hs] at hk hm
                exact ⟨k, ek, vk, m, em, hk, hv, hm, hc⟩
            rw [ind_pos hnew]; exact le_add_self
        · rw [ind_neg hbad]; exact bot_le
      unfold Psi13 nShown nBound
      rw [hs]
      calc _ ≤ (ind (Bad13 a w T) + ind (view w T y = none ∧ take 64 r.1.1 ++ [] ∈ Avoid w y)) +
            ((S.cap - ((range S.cap).filter fun k => (w.slots k).isSome).card : ℕ) : ℝ≥0∞) * δs +
            ((S.cap - ((range S.cap).filter fun k => ∃ e, w.slots k = some e ∧ e.bound.isSome).card : ℕ) : ℝ≥0∞) * δb := by
            gcongr
        _ = _ := by ring
  refine (mean_mono _ pw).trans ?_
  rw [mean_add, mean_const]
  gcongr
  by_cases h0 : view w T y = none
  · have htab : w.table y = none := by
      unfold view at h0; split at h0
      · cases h0
      · assumption
    have hh1 : w.Hides y → w.own y = none := fun hh => by simpa [view, htab, hh] using h0
    have hh2 : ¬ w.Hides y → T y = none := fun hh => by simpa [view, htab, hh] using h0
    simp only [h0, true_and]
    unfold look
    rw [htab]
    by_cases hh : w.Hides y
    · rw [if_pos hh, hh1 hh, lawWith_sample_seq]
      simp only [lawWith_pure, mean_bind, mean_pure]
      exact mean_take_place [] _ _ (avoid_encard hb y)
    · rw [if_neg hh, lawWith_map, lawWith_call, roH_none (hh2 hh)]
      simp only [mean_map]
      exact mean_take_place [] _ _ (avoid_encard hb y)
  · simp only [h0, false_and, ind_false, mean_const]; exact bot_le
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- Fixing the key changes no bad state, since no slot is shown before the key. -/
theorem psi13_key (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} (r : ZMod 512) (o : Vec 6 Fq)
    (hst : w.t = none → ∀ k, w.slots k = none) (δs δb : ℝ≥0∞) :
    mean (lawWith roH (host S a o₀ true true false none (.key r o) w) T) (fun r => Psi13 S a δs δb r.1.2 r.2) ≤
      Psi13 S a δs δb w T := by
  show mean (lawWith roH (pure _) T) _ ≤ _
  rw [lawWith_pure, mean_pure]
  rcases ht : w.t with _ | t
  · simp only [ht]
    have hs := hst ht
    unfold Psi13
    gcongr ?_ + ((S.cap - ?_ : ℕ) : ℝ≥0∞) * _ + ((S.cap - ?_ : ℕ) : ℝ≥0∞) * _
    rotate_left; exact le_rfl; exact le_rfl
    refine ind_mono fun hb => ?_
    rcases hb with hB | ⟨x, vx, hvx, hc⟩ | hP
    · rcases hB with ⟨k, e, hk, -⟩ | ⟨j, k, ej, ek, -, hj, -⟩ | ⟨k, e, pt, hk, -⟩ <;> simp [hs] at *
    · right; left
      refine ⟨x, vx, hvx, ?_⟩
      rcases hc with ⟨k, e, hk, -⟩ | ⟨k, e, -, -, -, -, hk, -⟩ | hm
      · simp [hs] at hk
      · simp [hs] at hk
      · exact .inr (.inr hm)
    · obtain ⟨k, ek, vk, m, em, hk, -⟩ := hP; simp [hs] at hk
  · simp only [ht]; exact le_rfl

theorem bad13_answered {a : Rho × Mat} {w : W} {T : Tb} {k : ℕ} {e : WSlot} (hs : w.slots k = some e)
    (h : Bad13 a { w with slots := update w.slots k (some { e with answered := true }) } T) : Bad13 a w T := by
  have hsl : ∀ j ej, (update w.slots k (some { e with answered := true })) j = some ej →
      ∃ ej', w.slots j = some ej' ∧ ej'.inp = ej.inp ∧ ej'.pt = ej.pt ∧ ej'.muD = ej.muD ∧ ej'.v = ej.v ∧
        ej'.bound = ej.bound ∧ ej'.salted = ej.salted := fun j ej hj => by
    by_cases c : j = k
    · subst c; simp at hj; subst hj; exact ⟨e, hs, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [update_of_ne c] at hj; exact ⟨ej, hj, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hview : ∀ x, view { w with slots := update w.slots k (some { e with answered := true }) } T x = view w T x :=
    fun x => by
      unfold view
      have := hides_update_same (w := w) (we' := { e with answered := true }) hs rfl rfl x
      simp only [this]
  rcases h with hB | ⟨x, vx, hvx, hc⟩ | ⟨i, ei, vi, m, em, hi, hv, hm, hc⟩
  · left
    rcases hB with ⟨j, ej, hj, hc⟩ | ⟨j, i, ej, ei, hji, hj, hi, hc⟩ | ⟨j, ej, pt, hj, hbd, hsa, hc⟩
    · obtain ⟨ej', hj', i1, i2, -⟩ := hsl j ej hj
      exact .inl ⟨j, ej', hj', by rw [i1, i2]; exact hc⟩
    · obtain ⟨ej', hj', i1, i2, -⟩ := hsl j ej hj
      obtain ⟨ei', hi', i3, i4, -⟩ := hsl i ei hi
      exact .inr (.inl ⟨j, i, ej', ei', hji, hj', hi', by rw [i1, i2, i3, i4]; exact hc⟩)
    · obtain ⟨ej', hj', -, -, -, -, i5, i6⟩ := hsl j ej hj
      refine .inr (.inr ⟨j, ej', pt, hj', by rw [i5]; exact hbd, by rw [i6]; exact hsa, ?_⟩)
      rcases hc with c | c | ⟨i, ei, hij, hi, hbi, hsi⟩
      · exact .inl c
      · exact .inr (.inl c)
      · obtain ⟨ei', hi', -, -, -, -, i7, i8⟩ := hsl i ei hi
        exact .inr (.inr ⟨i, ei', hij, hi', by rw [i7]; exact hbi, by rw [i8]; exact hsi⟩)
  · right; left
    rw [hview] at hvx
    refine ⟨x, vx, hvx, ?_⟩
    rcases hc with ⟨j, ej, hj, hm⟩ | ⟨j, ej, msg, salt, p, h0, hj, hbd, hsa, hm, hv0, hne⟩ | hm
    · obtain ⟨ej', hj', -, -, i3, -⟩ := hsl j ej hj
      exact .inl ⟨j, ej', hj', by rw [i3]; exact hm⟩
    · obtain ⟨ej', hj', -, -, -, -, i5, i6⟩ := hsl j ej hj
      rw [hview] at hv0
      exact .inr (.inl ⟨j, ej', msg, salt, p, h0, hj', by rw [i5]; exact hbd, by rw [i6]; exact hsa, hm,
        by simpa [pkOf] using hv0, hne⟩)
    · exact .inr (.inr hm)
  · right; right
    obtain ⟨ei', hi', -, -, -, i4, -⟩ := hsl i ei hi
    obtain ⟨em', hm', -, -, i3, -, i5, i6⟩ := hsl m em hm
    refine ⟨i, ei', vi, m, em', hi', by rw [i4]; exact hv, hm', ?_⟩
    rcases hc with c | ⟨hmi, p, hbd, hsa, c⟩
    · exact .inl (by rw [i3]; exact c)
    · exact .inr ⟨hmi, p, by rw [i5]; exact hbd, by rw [i6]; exact hsa, c⟩

/-- An answer changes no bad state. -/
theorem psi13_answer (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} (k : ℕ) (δs δb : ℝ≥0∞) :
    mean (lawWith roH (host S a o₀ true true false none (.answer k) w) T) (fun r => Psi13 S a δs δb r.1.2 r.2) ≤
      Psi13 S a δs δb w T := by
  show mean (lawWith roH (pure _) T) _ ≤ _
  rw [lawWith_pure, mean_pure]
  rcases hs : w.slots k with _ | e
  · simp only [hs]; exact le_rfl
  · simp only [hs]
    split
    · dsimp only
      have hsl : ∀ j, ((update w.slots k (some { e with answered := true })) j).isSome = (w.slots j).isSome := fun j => by
        by_cases c : j = k
        · subst c; simp [hs]
        · simp [update_of_ne c]
      have hbl : ∀ j, (∃ e', update w.slots k (some { e with answered := true }) j = some e' ∧ e'.bound.isSome) ↔
          ∃ e', w.slots j = some e' ∧ e'.bound.isSome := fun j => by
        by_cases c : j = k
        · subst c; simp [hs]
        · simp [update_of_ne c]
      unfold Psi13 nShown nBound
      simp only [hsl, hbl]
      gcongr
      exact ind_mono (bad13_answered hs)
    · exact le_rfl
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The slots' hidden points. -/
def PrivPts (w : W) : Set Bytes := {z | ∃ j ej, w.slots j = some ej ∧ (z = ej.inp ∨ z = ej.pt)}

theorem privPts_encard {w : W} (hb : Bounded S w) : (PrivPts w).encard ≤ (2 * S.cap : ℕ) := by
  have h : PrivPts w ⊆ ((fun k => ((w.slots k).map WSlot.inp).getD []) '' (↑(range S.cap) : Set ℕ)) ∪
      ((fun k => ((w.slots k).map WSlot.pt).getD []) '' (↑(range S.cap) : Set ℕ)) := by
    rintro z ⟨j, ej, hj, hz | hz⟩
    · exact .inl ⟨j, by simpa using hb j (by simp [hj]), by simp [hj, hz]⟩
    · exact .inr ⟨j, by simpa using hb j (by simp [hj]), by simp [hj, hz]⟩
  refine (Set.encard_le_encard h).trans ((Set.encard_union_le _ _).trans ?_)
  have c1 := Set.encard_image_le (fun k => ((w.slots k).map WSlot.inp).getD []) (↑(range S.cap) : Set ℕ)
  have c2 := Set.encard_image_le (fun k => ((w.slots k).map WSlot.pt).getD []) (↑(range S.cap) : Set ℕ)
  rw [Set.encard_coe_eq_coe_finsetCard, card_range] at c1 c2
  refine (add_le_add c1 c2).trans (le_of_eq ?_)
  push_cast; ring

/-- **The view after a showing.** A value that the view holds after a showing was held before, or is the new value at
the key's encoding or at the first 48 bytes of the slot's value. -/
theorem view_show {w : W} {T : Tb} {k : ℕ} (hs : w.slots k = none) (e : WSlot) (pk ct : Bytes) (h0 u : Out)
    (hown : ∀ z, w.own z ≠ none → w.Hides z)
    (hpkT : T pk = none ∨ T pk = some h0) (hctT : update T pk (some h0) ct = none ∨ update T pk (some h0) ct = some u)
    (hpk : w.table pk = none ∧ ¬ w.Hides pk ∧ pk ≠ e.inp ∧ pk ≠ e.pt)
    (hct : w.table ct = none ∧ ¬ w.Hides ct ∧ ct ≠ e.inp ∧ ct ≠ e.pt) (hpc : pk ≠ ct) (x : Bytes) (vx : Out)
    (hv : view { w with slots := update w.slots k (some e) } (update (update T pk (some h0)) ct (some u)) x = some vx) :
    view w T x = some vx ∨ (x = pk ∧ vx = h0 ∧ T pk = none) ∨
      (x = ct ∧ vx = u ∧ update T pk (some h0) ct = none) := by
  have hH := hides_newslot hs e
  unfold view at hv ⊢
  simp only [hH] at hv
  rcases htab : w.table x with _ | tv
  · rw [htab] at hv
    simp only at hv ⊢
    by_cases hx : w.Hides x
    · rw [if_pos (.inl hx)] at hv; rw [if_pos hx]; exact .inl hv
    · rw [if_neg hx]
      by_cases hnew : x = e.inp ∨ x = e.pt
      · rw [if_pos (.inr hnew)] at hv
        exact absurd (hown x (by rw [hv]; simp)) hx
      · rw [if_neg (by tauto)] at hv
        by_cases xc : x = ct
        · subst xc
          rw [update_self] at hv; cases hv
          rcases hctT with c | c
          · exact .inr (.inr ⟨rfl, rfl, c⟩)
          · left; rwa [update_of_ne (Ne.symm hpc)] at c
        · rw [update_of_ne xc] at hv
          by_cases xp : x = pk
          · subst xp; rw [update_self] at hv; cases hv
            rcases hpkT with c | c
            · exact .inr (.inl ⟨rfl, rfl, c⟩)
            · exact .inl c
          · rw [update_of_ne xp] at hv; exact .inl hv
  · rw [htab] at hv; simp only at hv ⊢; exact .inl hv
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The first 64 bytes of the view's values, and of the slots' values. -/
def PreView (w : W) (T : Tb) : Set Bytes :=
  {b | ∃ x vx, view w T x = some vx ∧ b = take 64 vx} ∪ {b | ∃ j ej vj, w.slots j = some ej ∧ ej.v = some vj ∧ b = take 64 vj}

/-- **A showing makes a bad state only through its fresh values.** -/
theorem bad13_show {a : Rho × Mat} {w : W} {T : Tb} {k : ℕ} (hs : w.slots k = none) (e : WSlot) (v hD : Out)
    (hb : e.bound = none) (hvv : e.v = some v) (hmu : e.muD = take 64 hD) (pk ct : Bytes) (h0 u : Out)
    (hown : ∀ z, w.own z ≠ none → w.Hides z)
    (hpkT : T pk = none ∨ T pk = some h0) (hctT : update T pk (some h0) ct = none ∨ update T pk (some h0) ct = some u)
    (hpk : w.table pk = none ∧ ¬ w.Hides pk ∧ pk ≠ e.inp ∧ pk ≠ e.pt)
    (hct : w.table ct = none ∧ ¬ w.Hides ct ∧ ct ≠ e.inp ∧ ct ≠ e.pt) (hpc : pk ≠ ct)
    (hold_pts : ∀ j ej, w.slots j = some ej → ∀ p, (p = ej.inp ∨ p = ej.pt ∨ ej.salted = some p) → p ≠ pk ∧ p ≠ ct)
    (hPk : PkSeen a w T) (hpkOf : pkOf a { w with slots := update w.slots k (some e) } = pkOf a w)
    (hpkIs : pkOf a w = pk)
    (hold : ¬ Bad13 a w T)
    (hnew : Bad13 a { w with slots := update w.slots k (some e) } (update (update T pk (some h0)) ct (some u))) :
    e.inp ∈ Tab.dom T ∪ PrivPts w ∨ e.pt ∈ Tab.dom T ∪ PrivPts w ∨
    take 64 hD ∈ PreView w (update T pk (some h0)) ∨ take 64 v ∈ insert (take 64 hD) (Avoid w []) ∨
    (update T pk (some h0) ct = none ∧ take 64 u ∈ insert (take 64 hD) (Avoid w ct)) ∨
    (T pk = none ∧ take 64 h0 ∈ Avoid w pk) := by
  set T1 := update T pk (some h0) with hT1
  set T2 := update T1 ct (some u) with hT2
  have hT2old : ∀ z, z ≠ pk → z ≠ ct → T2 z = T z := fun z h1 h2 => by rw [hT2, hT1, update_of_ne h2, update_of_ne h1]
  have hsl : ∀ j ej, (update w.slots k (some e)) j = some ej → (j = k ∧ ej = e) ∨ (j ≠ k ∧ w.slots j = some ej) :=
    fun j ej hj => by
      by_cases c : j = k
      · subst c; simp at hj; exact .inl ⟨rfl, hj.symm⟩
      · simp only [update_of_ne c] at hj; exact .inr ⟨c, hj⟩
  rcases hnew with hB | hC | hP
  · -- the bad states other than clashes
    rcases hB with ⟨j, ej, hj, hc⟩ | ⟨j, i, ej, ei, hji, hj, hi, hc⟩ | ⟨j, ej, p, hj, hbd, hsa, hc⟩
    · rcases hsl j ej hj with ⟨rfl, rfl⟩ | ⟨-, hj'⟩
      · rcases hc with c | c
        · left; left; show T ej.inp ≠ none
          rwa [hT2old _ hpk.2.2.1.symm hct.2.2.1.symm] at c
        · right; left; left; show T ej.pt ≠ none
          rwa [hT2old _ hpk.2.2.2.symm hct.2.2.2.symm] at c
      · exfalso; apply hold; left; left
        obtain ⟨a1, a2⟩ := hold_pts j ej hj' _ (.inl rfl)
        obtain ⟨b1, b2⟩ := hold_pts j ej hj' _ (.inr (.inl rfl))
        refine ⟨j, ej, hj', ?_⟩
        rcases hc with c | c
        · exact .inl (by rwa [hT2old _ a1 a2] at c)
        · exact .inr (by rwa [hT2old _ b1 b2] at c)
    · rcases hsl j ej hj with ⟨rfl, rfl⟩ | ⟨hjk, hj'⟩ <;> rcases hsl i ei hi with ⟨rfl, rfl⟩ | ⟨hik, hi'⟩
      · exact absurd rfl hji
      · rcases hc with c | c | c | c
        · left; right; exact ⟨i, ei, hi', .inl c⟩
        · right; left; right; exact ⟨i, ei, hi', .inr c⟩
        · left; right; exact ⟨i, ei, hi', .inr c⟩
        · right; left; right; exact ⟨i, ei, hi', .inl c⟩
      · rcases hc with c | c | c | c
        · left; right; exact ⟨j, ej, hj', .inl c.symm⟩
        · right; left; right; exact ⟨j, ej, hj', .inr c.symm⟩
        · right; left; right; exact ⟨j, ej, hj', .inl c.symm⟩
        · left; right; exact ⟨j, ej, hj', .inr c.symm⟩
      · exfalso; apply hold; left; right; left; exact ⟨j, i, ej, ei, hji, hj', hi', hc⟩
    · rcases hsl j ej hj with ⟨rfl, rfl⟩ | ⟨hjk, hj'⟩
      · rw [hb] at hbd; cases hbd
      · exfalso; apply hold; left; right; right
        obtain ⟨c1, c2⟩ := hold_pts j ej hj' p (.inr (.inr hsa))
        refine ⟨j, ej, p, hj', hbd, hsa, ?_⟩
        rcases hc with c | c | ⟨i, ei, hij, hi, hbi, hsi⟩
        · exact .inl (by rwa [hT2old _ c1 c2] at c)
        · exact .inr (.inl c)
        · rcases hsl i ei hi with ⟨rfl, rfl⟩ | ⟨-, hi'⟩
          · rw [hb] at hbi; cases hbi
          · exact .inr (.inr ⟨i, ei, hij, hi', hbi, hsi⟩)
  · -- clashes of the view
    obtain ⟨x, vx, hvx, hc⟩ := hC
    have hview1 : ∀ z vz, view w T z = some vz → view w T1 z = some vz := fun z vz hz => by
      unfold view at hz ⊢
      rcases htz : w.table z with _ | tz
      · rw [htz] at hz; simp only at hz ⊢
        by_cases hh : w.Hides z
        · rw [if_pos hh] at hz ⊢; exact hz
        · rw [if_neg hh] at hz ⊢
          by_cases zp : z = pk
          · subst zp; rw [hT1, update_self]
            rcases hpkT with c | c
            · rw [c] at hz; cases hz
            · rw [c] at hz; exact hz
          · rw [hT1, update_of_ne zp]; exact hz
      · rw [htz] at hz; simp only at hz ⊢; exact hz
    have hpkview : view w T1 pk = some h0 := by
      simp [view, hpk.1, hpk.2.1, hT1]
    rcases view_show hs e pk ct h0 u hown hpkT hctT hpk hct hpc x vx hvx with hold' | ⟨rfl, rfl, hTpk⟩ | ⟨rfl, rfl, hTct⟩
    · -- an old value
      rcases hc with ⟨m, em, hm, c⟩ | ⟨m, em, msg, salt, p, h0', hm, hbd, hsa, c, hv0, hne⟩ | c
      · rcases hsl m em hm with ⟨rfl, rfl⟩ | ⟨-, hm'⟩
        · right; right; left; left; rw [hmu] at c; exact ⟨x, vx, hview1 x vx hold', c.symm⟩
        · exfalso; apply hold; right; left; exact ⟨x, vx, hold', .inl ⟨m, em, hm', c⟩⟩
      · rcases hsl m em hm with ⟨rfl, rfl⟩ | ⟨-, hm'⟩
        · rw [hb] at hbd; cases hbd
        · exfalso; apply hold; right; left
          refine ⟨x, vx, hold', .inr (.inl ⟨m, em, msg, salt, p, h0', hm', hbd, hsa, c, ?_, hne⟩)⟩
          rw [hpkOf, hpkIs] at hv0
          rw [hpkIs]
          rcases view_show hs e pk ct h0 u hown hpkT hctT hpk hct hpc pk h0' hv0 with c' | ⟨-, -, c'⟩ | ⟨c', -⟩
          · exact c'
          · exfalso; apply hPk ⟨m, em, hm', by rw [hbd]; rfl⟩; rw [hpkIs]; simp [view, hpk.1, hpk.2.1, c']
          · exact absurd c' hpc
      · exfalso; apply hold; right; left; exact ⟨x, vx, hold', .inr (.inr c)⟩
    · -- the new value at the key's encoding
      rcases hc with ⟨m, em, hm, c⟩ | ⟨m, em, msg, salt, p, h0', hm, hbd, hsa, c, -, -⟩ | c
      · rcases hsl m em hm with ⟨rfl, rfl⟩ | ⟨-, hm'⟩
        · right; right; left; left; rw [hmu] at c; exact ⟨x, vx, hpkview, c.symm⟩
        · right; right; right; right; right; exact ⟨hTpk, .inr (.inl ⟨m, em, hm', c⟩)⟩
      · rcases hsl m em hm with ⟨rfl, rfl⟩ | ⟨-, hm'⟩
        · rw [hb] at hbd; cases hbd
        · right; right; right; right; right
          exact ⟨hTpk, .inr (.inr ⟨m, em, p, hm', by rw [hbd]; rfl, hsa, c⟩)⟩
      · right; right; right; right; right; exact ⟨hTpk, .inl c⟩
    · -- the new value at the seed's point
      right; right; right; right; left
      refine ⟨hTct, ?_⟩
      rcases hc with ⟨m, em, hm, c⟩ | ⟨m, em, msg, salt, p, h0', hm, hbd, hsa, c, -, -⟩ | c
      · rcases hsl m em hm with ⟨rfl, rfl⟩ | ⟨-, hm'⟩
        · rw [hmu] at c; exact .inl c
        · exact .inr (.inr (.inl ⟨m, em, hm', c⟩))
      · rcases hsl m em hm with ⟨rfl, rfl⟩ | ⟨-, hm'⟩
        · rw [hb] at hbd; cases hbd
        · exact .inr (.inr (.inr ⟨m, em, p, hm', by rw [hbd]; rfl, hsa, c⟩))
      · exact .inr (.inl c)
  · -- clashes of the slots' values
    obtain ⟨i, ei, vi, m, em, hi, hvi, hm, hc⟩ := hP
    rcases hsl i ei hi with ⟨rfl, rfl⟩ | ⟨hik, hi'⟩
    · rw [hvv] at hvi; cases hvi
      right; right; right; left
      rcases hsl m em hm with ⟨rfl, rfl⟩ | ⟨hmk, hm'⟩
      · rcases hc with c | ⟨c, -⟩
        · rw [hmu] at c; exact .inl c
        · exact absurd rfl c
      · rcases hc with c | ⟨-, p, hbd, hsa, c⟩
        · exact .inr (.inr (.inl ⟨m, em, hm', c⟩))
        · exact .inr (.inr (.inr ⟨m, em, p, hm', hbd, hsa, c⟩))
    · rcases hsl m em hm with ⟨rfl, rfl⟩ | ⟨hmk, hm'⟩
      · rcases hc with c | ⟨-, p, hbd, -⟩
        · right; right; left; right; rw [hmu] at c; exact ⟨i, ei, vi, hi', hvi, c.symm⟩
        · rw [hb] at hbd; cases hbd
      · exfalso; apply hold; right; right; exact ⟨i, ei, vi, m, em, hi', hvi, hm', hc⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem preView_encard {w : W} {T : Tb} (hb : Bounded S w) (M : ℕ) (hsz : (Seen w T).encard ≤ M) :
    (PreView w T).encard ≤ (M + S.cap : ℕ) := by
  have h1 : {b | ∃ x vx, view w T x = some vx ∧ b = take 64 vx} ⊆
      (fun x => ((view w T x).map (take 64)).getD []) '' Seen w T := by
    rintro b ⟨x, vx, hx, rfl⟩
    refine ⟨x, ?_, by simp [hx]⟩
    unfold view at hx
    rcases ht : w.table x with _ | tv
    · rw [ht] at hx; simp only at hx
      split at hx
      · exact .inr (.inl (by rw [hx]; simp))
      · exact .inl (by rw [hx]; simp)
    · exact .inr (.inr (by rw [ht]; simp))
  have h2 : {b | ∃ j ej vj, w.slots j = some ej ∧ ej.v = some vj ∧ b = take 64 vj} ⊆
      (fun k => (((w.slots k).bind WSlot.v).map (take 64)).getD []) '' (↑(range S.cap) : Set ℕ) := by
    rintro b ⟨j, ej, vj, hj, hv, rfl⟩
    exact ⟨j, by simpa using hb j (by simp [hj]), by simp [hj, hv]⟩
  have c1 := (Set.encard_le_encard h1).trans ((Set.encard_image_le _ _).trans hsz)
  have c2 := (Set.encard_le_encard h2).trans (Set.encard_image_le _ _)
  rw [Set.encard_coe_eq_coe_finsetCard, card_range] at c2
  refine (Set.encard_union_le _ _).trans ((add_le_add c1 c2).trans (le_of_eq ?_))
  push_cast; ring

theorem seen_update {w : W} {T : Tb} (z : Bytes) (o : Out) : Seen w (update T z (some o)) ⊆ insert z (Seen w T) := by
  rintro x (hx | hx | hx)
  · by_cases c : x = z
    · exact .inl c
    · exact .inr (.inl (by rwa [update_of_ne c] at hx))
  · exact .inr (.inr (.inl hx))
  · exact .inr (.inr (.inr hx))

/-- What game B keeps along its run, for the potential of all bad states but the budget's. -/
def ShapeB (a : Rho × Mat) (w : W) (T : Tb) : Prop :=
  Bounded S w ∧ LenOK w ∧ (∀ x, w.table x ≠ none → x.length = 832) ∧ (∀ z, w.own z ≠ none → w.Hides z) ∧
  PkSeen a w T ∧ (∀ j ej p, w.slots j = some ej → ej.bound.isSome → ej.salted = some p → w.table p ≠ none) ∧
  (w.t = none → ∀ k, w.slots k = none)
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The chance per showing. -/
def dS13 (S : Signer) (M : ℕ) : ℝ≥0∞ :=
  2 * (((M + 2 * S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512) + ((M + 1 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 +
    2 * (((2 * S.cap + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512) + ((2 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512

/-- **A showing raises the potential of all bad states but the budget's by nothing in the mean.** -/
theorem psi13_show (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} (k : ℕ) (g : ZMod 512) (hsh : ShapeB (S := S) a w T)
    (M : ℕ) (hsz : (Seen w T).encard ≤ M) {δs δb : ℝ≥0∞} (hδ : dS13 S M ≤ δs) :
    mean (lawWith roH (host S a o₀ true true false none (.show k g) w) T) (fun r => Psi13 S a δs δb r.1.2 r.2) ≤
      Psi13 S a δs δb w T := by
  obtain ⟨hbd, hL, htabL, hown, hPk, -, -⟩ := hsh
  rcases ht : w.t with _ | t
  · simp only [host, showing, ht, lawWith_pure, mean_pure]; exact le_rfl
  rcases hs : w.slots k with _ | e0
  swap
  · simp only [host, showing, ht, hs, lawWith_pure, mean_pure]; exact le_rfl
  by_cases hk : k < S.cap
  swap
  · simp only [host, showing, ht, hs, if_neg hk, lawWith_pure, mean_pure]; exact le_rfl
  rw [show_lawB a o₀ g ht hs hk]
  simp only [mean_bind, mean_map]
  set pk := (PK.of a t).encode with hpkdef
  have lpk : pk.length = 1952 := PK.length_encode _
  have ne_len : ∀ {x z : Bytes}, x.length ≠ z.length → x ≠ z := fun h c => h (by rw [c])
  have hn := nShown_lt hs hk
  have hidL : ∀ z, w.Hides z → z.length = 129 ∨ z.length = 832 := fun z ⟨j, ej, hj, hz⟩ => by
    obtain ⟨li, lp, -⟩ := hL j ej hj; rcases hz with rfl | rfl
    · exact .inl li
    · exact .inr lp
  -- the pointwise bound
  have pw : ∀ d y, ∀ r ∈ (roH pk T).support, ∀ hD v, ∀ r2 ∈ (roH (take 48 v) r.2).support,
      Psi13 S a δs δb { w with slots := update w.slots k (some (slotB a o₀ g d y r.1 hD v)) } r2.2 ≤
        ind (Bad13 a w T) + (ind ((slotB a o₀ g d y r.1 hD v).inp ∈ Tab.dom T ∪ PrivPts w) +
          ind ((slotB a o₀ g d y r.1 hD v).pt ∈ Tab.dom T ∪ PrivPts w) + ind (take 64 hD ++ [] ∈ PreView w r.2) +
          ind (take 64 v ++ [] ∈ insert (take 64 hD) (Avoid w [])) +
          ind (r.2 (take 48 v) = none ∧ take 64 r2.1 ++ [] ∈ insert (take 64 hD) (Avoid w (take 48 v))) +
          ind (T pk = none ∧ take 64 r.1 ++ [] ∈ Avoid w pk)) +
          ((S.cap - nShown S w - 1 : ℕ) : ℝ≥0∞) * δs + ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb := by
    intro d y r hr hD v r2 hr2
    have hT1 : r.2 = update T pk (some r.1) := mem_roH hr
    have hT2 : r2.2 = update r.2 (take 48 v) (some r2.1) := mem_roH hr2
    have hpkT : T pk = none ∨ T pk = some r.1 := by
      rcases h : T pk with _ | o
      · exact .inl rfl
      · right; rw [roH_some h, PMF.mem_support_pure_iff] at hr; rw [hr]
    have hctT : r.2 (take 48 v) = none ∨ r.2 (take 48 v) = some r2.1 := by
      rcases h : r.2 (take 48 v) with _ | o
      · exact .inl rfl
      · right; rw [roH_some h, PMF.mem_support_pure_iff] at hr2; rw [hr2]
    have lct : (take 48 v).length = 48 := length_take48 _
    have li : (slotB a o₀ g d y r.1 hD v).inp.length = 129 := length_inp _ _
    have lp : (slotB a o₀ g d y r.1 hD v).pt.length = 832 := length_pt _ _
    unfold Psi13
    rw [nShown_add hs hk, nBound_same hs _ rfl, show S.cap - (nShown S w + 1) = S.cap - nShown S w - 1 by omega]
    gcongr
    by_cases hnew : Bad13 a { w with slots := update w.slots k (some (slotB a o₀ g d y r.1 hD v)) } r2.2
    swap
    · rw [ind_neg hnew]; exact bot_le
    rw [ind_pos hnew]
    by_cases hold : Bad13 a w T
    · rw [ind_pos hold]; exact le_self_add
    rw [hT2, hT1] at hnew
    have key := bad13_show (a := a) hs (slotB a o₀ g d y r.1 hD v) v hD rfl rfl rfl pk (take 48 v) r.1 r2.1 hown hpkT
      (by rw [← hT1]; exact hctT)
      ⟨by by_contra c; have := htabL _ c; rw [lpk] at this; omega,
        fun c => by rcases hidL _ c with l | l <;> rw [lpk] at l <;> omega,
        ne_len (by rw [lpk, li]; omega), ne_len (by rw [lpk, lp]; omega)⟩
      ⟨by by_contra c; have := htabL _ c; rw [lct] at this; omega,
        fun c => by rcases hidL _ c with l | l <;> rw [lct] at l <;> omega,
        ne_len (by rw [lct, li]; omega), ne_len (by rw [lct, lp]; omega)⟩
      (ne_len (by rw [lpk, lct]; omega))
      (fun j ej hj p hp => by
        obtain ⟨lj1, lj2, lj3⟩ := hL j ej hj
        have lp' : p.length = 129 ∨ p.length = 832 := by
          rcases hp with rfl | rfl | hp
          · exact .inl lj1
          · exact .inr lj2
          · exact .inr (lj3 p hp)
        refine ⟨ne_len ?_, ne_len ?_⟩ <;> rcases lp' with l | l <;> rw [l] <;> simp [lpk, lct])
      hPk (by simp [pkOf]) (by simp [pkOf, ht, hpkdef]) hold hnew
    rw [← hT1] at key
    simp only [List.append_nil] at key ⊢
    refine le_add_left ?_
    rcases key with c | c | c | c | c | c
    · exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_right (le_of_eq (ind_pos c).symm)))))
    · exact le_add_right (le_add_right (le_add_right (le_add_right (le_add_left (le_of_eq (ind_pos c).symm)))))
    · exact le_add_right (le_add_right (le_add_right (le_add_left (le_of_eq (ind_pos c).symm))))
    · exact le_add_right (le_add_right (le_add_left (le_of_eq (ind_pos c).symm)))
    · exact le_add_right (le_add_left (le_of_eq (ind_pos c).symm))
    · exact le_add_left (le_of_eq (ind_pos c).symm)
  have hseenT1 : ∀ r ∈ (roH pk T).support, (Seen w r.2).encard ≤ (M + 1 : ℕ) := fun r hr => by
    rw [mem_roH hr]
    refine (Set.encard_le_encard (seen_update _ _)).trans ((Set.encard_insert_le _ _).trans ?_)
    push_cast; gcongr
  have hD1 : (Tab.dom T ∪ PrivPts w).encard ≤ (M + 2 * S.cap : ℕ) := by
    refine (Set.encard_union_le _ _).trans ((add_le_add ((Set.encard_le_encard (dom_sub_seen w T)).trans hsz)
      (privPts_encard hbd)).trans (le_of_eq ?_))
    push_cast; ring
  refine (mean_mono _ fun d _ => mean_mono _ fun y _ => mean_mono _ fun r hr => mean_mono _ fun hD _ =>
    mean_mono _ fun v _ => mean_mono _ fun r2 hr2 => pw d y r hr hD v r2 hr2).trans ?_
  simp only [mean_add, mean_const]
  have e1 : (mean (unif (Fin 64 → Fin 256)) fun d => mean S.nonce fun y => mean (roH pk T) fun r =>
      mean (unif Out) fun hD => mean (unif Out) fun v => mean (roH (take 48 v) r.2) fun r2 =>
        ind ((slotB a o₀ g d y r.1 hD v).inp ∈ Tab.dom T ∪ PrivPts w)) ≤ ((M + 2 * S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    simp only [slotB, mean_const]
    rw [mean_comm (unif _) (roH pk T)]
    exact mean_le _ fun r _ => mean_dig_place _ [1] _ _ hD1
  have e2 : (mean (unif (Fin 64 → Fin 256)) fun d => mean S.nonce fun y => mean (roH pk T) fun r =>
      mean (unif Out) fun hD => mean (unif Out) fun v => mean (roH (take 48 v) r.2) fun r2 =>
        ind ((slotB a o₀ g d y r.1 hD v).pt ∈ Tab.dom T ∪ PrivPts w)) ≤ ((M + 2 * S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    simp only [slotB, mean_const]
    exact mean_le _ fun y _ => mean_take_place _ _ _ hD1
  have e3 : (mean (unif (Fin 64 → Fin 256)) fun d => mean S.nonce fun y => mean (roH pk T) fun r =>
      mean (unif Out) fun hD => mean (unif Out) fun v => mean (roH (take 48 v) r.2) fun r2 =>
        ind (take 64 hD ++ [] ∈ PreView w r.2)) ≤ ((M + 1 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    simp only [mean_const]
    exact mean_le _ fun r hr => mean_take_place _ _ _ (preView_encard hbd (M + 1) (hseenT1 r hr))
  have e4 : (mean (unif (Fin 64 → Fin 256)) fun d => mean S.nonce fun y => mean (roH pk T) fun r =>
      mean (unif Out) fun hD => mean (unif Out) fun v => mean (roH (take 48 v) r.2) fun r2 =>
        ind (take 64 v ++ [] ∈ insert (take 64 hD) (Avoid w []))) ≤ ((2 * S.cap + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    simp only [mean_const]
    refine mean_le _ fun hD _ => mean_take_place _ _ _ ?_
    refine (Set.encard_insert_le _ _).trans (le_trans (add_le_add (avoid_encard hbd []) le_rfl) (le_of_eq ?_))
    push_cast; ring
  have e5 : (mean (unif (Fin 64 → Fin 256)) fun d => mean S.nonce fun y => mean (roH pk T) fun r =>
      mean (unif Out) fun hD => mean (unif Out) fun v => mean (roH (take 48 v) r.2) fun r2 =>
        ind (r.2 (take 48 v) = none ∧ take 64 r2.1 ++ [] ∈ insert (take 64 hD) (Avoid w (take 48 v)))) ≤
      ((2 * S.cap + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    simp only [mean_const]
    refine mean_le _ fun r _ => mean_le _ fun hD _ => mean_le _ fun v _ => ?_
    by_cases hc : r.2 (take 48 v) = none
    · simp only [hc, true_and]
      rw [roH_none hc, mean_map]
      refine mean_take_place _ _ _ ?_
      refine (Set.encard_insert_le _ _).trans (le_trans (add_le_add (avoid_encard hbd _) le_rfl) (le_of_eq ?_))
      push_cast; ring
    · simp only [hc, false_and, ind_false, mean_const]; exact bot_le
  have e6 : (mean (unif (Fin 64 → Fin 256)) fun d => mean S.nonce fun y => mean (roH pk T) fun r =>
      mean (unif Out) fun hD => mean (unif Out) fun v => mean (roH (take 48 v) r.2) fun r2 =>
        ind (T pk = none ∧ take 64 r.1 ++ [] ∈ Avoid w pk)) ≤ ((2 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    simp only [mean_const]
    by_cases hc : T pk = none
    · simp only [hc, true_and]
      rw [roH_none hc, mean_map]
      exact mean_take_place _ _ _ (avoid_encard hbd _)
    · simp only [hc, false_and, ind_false, mean_const]; exact bot_le
  simp only [mean_const] at e1 e2 e3 e4 e5 e6
  calc _ ≤ ind (Bad13 a w T) + (((M + 2 * S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((M + 2 * S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 +
        ((M + 1 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((2 * S.cap + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
        ((2 * S.cap + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((2 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
        ((S.cap - nShown S w - 1 : ℕ) : ℝ≥0∞) * δs + ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb := by
        gcongr
    _ ≤ Psi13 S a δs δb w T := by
      unfold Psi13
      obtain ⟨m, hm1, hm⟩ : ∃ m, S.cap - nShown S w - 1 = m ∧ S.cap - nShown S w = m + 1 := ⟨_, rfl, by omega⟩
      rw [hm1, hm]
      unfold dS13 at hδ
      calc ind (Bad13 a w T) + (((M + 2 * S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((M + 2 * S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 +
            ((M + 1 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((2 * S.cap + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
            ((2 * S.cap + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((2 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
            (m : ℝ≥0∞) * δs + ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb
          = ind (Bad13 a w T) + ((m : ℝ≥0∞) * δs + (2 * (((M + 2 * S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512) +
              ((M + 1 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 + 2 * (((2 * S.cap + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
              ((2 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512)) + ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb := by ring
        _ ≤ ind (Bad13 a w T) + ((m : ℝ≥0∞) * δs + δs) + ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb := by gcongr
        _ = ind (Bad13 a w T) + ((m + 1 : ℕ) : ℝ≥0∞) * δs + ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb := by
          push_cast; ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem hostB_bind_eq (a : Rho × Mat) (o₀ : S.Off) (k : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (w : W) :
    host S a o₀ true true false none (.bind k msg w1) w = host S a o₀ false false false none (.bind k msg w1) w := rfl

/-- The view's lookup at a point it holds changes nothing. -/
theorem look_present {w : W} {T : Tb} {x : Bytes} {v : Out} (hv : view w T x = some v) :
    lawWith roH (look w x) T = PMF.pure ((v, w), T) := by
  unfold look
  unfold view at hv
  rcases ht : w.table x with _ | tv
  · rw [ht] at hv; simp only at hv ⊢
    by_cases hh : w.Hides x
    · rw [if_pos hh] at hv ⊢; rw [hv]; rfl
    · rw [if_neg hh] at hv ⊢
      rw [lawWith_map, lawWith_call, roH_some hv, PMF.pure_map]
  · rw [ht] at hv; simp only at hv ⊢; cases hv; rfl

/-- The first 64 bytes a binding's fresh value at the digest input must avoid. -/
def PreHX (w : W) (T : Tb) (X : Bytes) : Set Bytes := PreView w T ∪ Avoid w X
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **A binding makes a bad state only through a digest input seen before, or its fresh value.** -/
theorem bad13_bind {a : Rho × Mat} {w w2 : W} {T T2 : Tb} {k : ℕ} {e : WSlot} (hs : w.slots k = some e)
    (hb : e.bound = none) (v : Out) (hvv : e.v = some v) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (salt : Salt)
    (h0 hX u : Out) (X : Bytes) (hXdef : X = take 64 h0 ++ formatted salt msg)
    (hsal : ∀ j ej p, w.slots j = some ej → ej.bound.isSome → ej.salted = some p → w.table p ≠ none)
    (hpkv : view w T (pkOf a w) = some h0) (hpkX : pkOf a w ≠ X)
    (hpkpt : pkOf a w ≠ take 64 hX ++ w1Encode w1)
    (hXs : X ∉ Seen w T) (hvX : view w2 T2 X = some hX)
    (hx : ∀ x, x ≠ X → view w2 T2 x = view w T x) (hs2 : w2.slots = w.slots) (htab2 : w2.table = w.table)
    (ht2 : w2.t = w.t) (hown2 : ∀ z, w2.own z ≠ none → w.own z ≠ none ∨ z = X)
    (hT2 : ∀ z, T2 z ≠ none → T z ≠ none ∨ z = X) (hTh : T2 ≠ T → ¬ w.Hides X)
    (hold : ¬ Bad13 a w T) (hnew : Bad13 a (boundD w2 k e msg w1 salt hX v u) T2) :
    take 64 hX ++ w1Encode w1 ∈ insert X (Seen w T ∪ SaltedSet w) ∨ take 64 hX ∈ PreHX w T X := by
  set pt := take 64 hX ++ w1Encode w1 with hpt
  have hXT : T X = none := Classical.not_not.1 fun c => hXs (.inl c)
  have hXown : w.own X = none := Classical.not_not.1 fun c => hXs (.inr (.inl c))
  have hXtab : w.table X = none := Classical.not_not.1 fun c => hXs (.inr (.inr c))
  -- the slots after the binding
  have hsl : ∀ j ej, (boundD w2 k e msg w1 salt hX v u).slots j = some ej →
      (j = k ∧ ej = ⟨e.y, e.g, e.inp, e.pt, e.muD, e.hD, some v, some u, some (msg, salt), some pt, e.answered⟩) ∨
      (j ≠ k ∧ w.slots j = some ej) := fun j ej hj => by
    simp only [boundD] at hj
    by_cases c : j = k
    · subst c; simp at hj; exact .inl ⟨rfl, hj.symm⟩
    · simp only [update_of_ne c, hs2] at hj; exact .inr ⟨c, hj⟩
  -- T2 agrees with T at hidden points
  have hT2h : ∀ z, w.Hides z → T2 z ≠ none → T z ≠ none := fun z hz c => by
    rcases hT2 z c with c' | c'
    · exact c'
    · subst c'
      by_cases hTT : T2 = T
      · rw [hTT] at c; exact c
      · exact absurd hz (hTh hTT)
  -- the view after the binding
  have hvf : ∀ x, x ≠ pt → view (boundD w2 k e msg w1 salt hX v u) T2 x = view w2 T2 x := fun x xp => by
    have hHb : (boundD w2 k e msg w1 salt hX v u).Hides x ↔ w2.Hides x := by
      unfold W.Hides
      constructor
      · rintro ⟨j, ej, hj, hx2⟩
        rcases hsl j ej hj with ⟨rfl, rfl⟩ | ⟨-, hj'⟩
        · exact ⟨j, e, by rw [hs2]; exact hs, hx2⟩
        · exact ⟨j, ej, by rw [hs2]; exact hj', hx2⟩
      · rintro ⟨j, ej, hj, hx2⟩
        rw [hs2] at hj
        by_cases c : j = k
        · subst c; rw [hs] at hj; cases hj
          exact ⟨j, ⟨e.y, e.g, e.inp, e.pt, e.muD, e.hD, some v, some u, some (msg, salt), some pt, e.answered⟩,
            by simp [boundD, hpt], hx2⟩
        · exact ⟨j, ej, by simp [boundD, update_of_ne c, hs2, hj], hx2⟩
    unfold view
    have htb : (boundD w2 k e msg w1 salt hX v u).table x = w2.table x := by
      simp only [boundD]; rw [update_of_ne xp]
    rw [htb]
    by_cases hh : w2.Hides x
    · rw [if_pos (hHb.2 hh), if_pos hh]; rfl
    · rw [if_neg (fun c => hh (hHb.1 c)), if_neg hh]
  have hvpt : view (boundD w2 k e msg w1 salt hX v u) T2 pt = some v := by simp [view, boundD, hpt]
  have hview : ∀ x vx, view (boundD w2 k e msg w1 salt hX v u) T2 x = some vx →
      (x = pt ∧ vx = v) ∨ (x ≠ pt ∧ x = X ∧ vx = hX) ∨ (x ≠ pt ∧ x ≠ X ∧ view w T x = some vx) := fun x vx hx' => by
    by_cases xp : x = pt
    · subst xp; rw [hvpt] at hx'; cases hx'; exact .inl ⟨rfl, rfl⟩
    · rw [hvf x xp] at hx'
      by_cases xX : x = X
      · subst xX; rw [hvX] at hx'; cases hx'; exact .inr (.inl ⟨xp, rfl, rfl⟩)
      · rw [hx x xX] at hx'; exact .inr (.inr ⟨xp, xX, hx'⟩)
  have hpkOf : pkOf a (boundD w2 k e msg w1 salt hX v u) = pkOf a w := by simp [pkOf, boundD, ht2]
  have hpkf : view (boundD w2 k e msg w1 salt hX v u) T2 (pkOf a w) = some h0 := by
    rw [hvf _ hpkpt, hx _ hpkX, hpkv]
  -- the new slot's fields
  have hnk : ∀ ej, ej = (⟨e.y, e.g, e.inp, e.pt, e.muD, e.hD, some v, some u, some (msg, salt), some pt, e.answered⟩ :
      WSlot) → ej.inp = e.inp ∧ ej.pt = e.pt ∧ ej.muD = e.muD ∧ ej.v = some v ∧ ej.bound = some (msg, salt) ∧
        ej.salted = some pt := fun ej h => by subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpt_take : List.take 64 pt = take 64 hX := by rw [hpt, List.take_left' (length_take64 hX)]
  by_cases hptS : pt ∈ insert X (Seen w T ∪ SaltedSet w)
  · exact .inl hptS
  right
  have hptX : pt ≠ X := fun c => hptS (.inl c)
  have hptT : T pt = none := Classical.not_not.1 fun c => hptS (.inr (.inl (.inl c)))
  have hptO : w.own pt = none := Classical.not_not.1 fun c => hptS (.inr (.inl (.inr (.inl c))))
  rcases hnew with hB | hC | hP
  · -- bad states other than clashes
    exfalso
    rcases hB with ⟨j, ej, hj, hc⟩ | ⟨j, i, ej, ei, hji, hj, hi, hc⟩ | ⟨j, ej, p, hj, hbd, hsa, hc⟩
    · apply hold; left; left
      rcases hsl j ej hj with ⟨rfl, hej⟩ | ⟨-, hj'⟩
      · obtain ⟨i1, i2, -⟩ := hnk ej hej
        refine ⟨j, e, hs, ?_⟩
        rw [i1, i2] at hc
        rcases hc with c | c
        · exact .inl (hT2h _ ⟨j, e, hs, .inl rfl⟩ c)
        · exact .inr (hT2h _ ⟨j, e, hs, .inr rfl⟩ c)
      · refine ⟨j, ej, hj', ?_⟩
        rcases hc with c | c
        · exact .inl (hT2h _ ⟨j, ej, hj', .inl rfl⟩ c)
        · exact .inr (hT2h _ ⟨j, ej, hj', .inr rfl⟩ c)
    · apply hold; left; right; left
      rcases hsl j ej hj with ⟨rfl, hej⟩ | ⟨-, hj'⟩ <;> rcases hsl i ei hi with ⟨rfl, hei⟩ | ⟨-, hi'⟩
      · exact absurd rfl hji
      · obtain ⟨i1, i2, -⟩ := hnk ej hej; rw [i1, i2] at hc; exact ⟨j, i, e, ei, hji, hs, hi', hc⟩
      · obtain ⟨i1, i2, -⟩ := hnk ei hei; rw [i1, i2] at hc; exact ⟨j, i, ej, e, hji, hj', hs, hc⟩
      · exact ⟨j, i, ej, ei, hji, hj', hi', hc⟩
    · rcases hsl j ej hj with ⟨rfl, hej⟩ | ⟨hjk, hj'⟩
      · obtain ⟨-, -, -, -, -, i6⟩ := hnk ej hej
        rw [i6] at hsa; cases hsa
        rcases hc with c | c | ⟨i, ei, hij, hi, hbi, hsi⟩
        · rcases hT2 _ c with c' | c'
          · exact hptS (.inr (.inl (.inl c')))
          · exact hptX c'
        · rcases hown2 _ (by simpa [boundD] using c) with c' | c'
          · exact hptS (.inr (.inl (.inr (.inl c'))))
          · exact hptX c'
        · rcases hsl i ei hi with ⟨rfl, -⟩ | ⟨-, hi'⟩
          · exact hij rfl
          · exact hptS (.inr (.inr ⟨i, ei, hi', hbi, hsi⟩))
      · apply hold; left; right; right
        have htp := hsal j ej p hj' hbd hsa
        refine ⟨j, ej, p, hj', hbd, hsa, ?_⟩
        rcases hc with c | c | ⟨i, ei, hij, hi, hbi, hsi⟩
        · rcases hT2 _ c with c' | c'
          · exact .inl c'
          · subst c'; exact absurd hXtab htp
        · rcases hown2 _ (by simpa [boundD] using c) with c' | c'
          · exact .inr (.inl c')
          · subst c'; exact absurd hXtab htp
        · rcases hsl i ei hi with ⟨rfl, hei⟩ | ⟨-, hi'⟩
          · obtain ⟨-, -, -, -, -, i6⟩ := hnk ei hei
            rw [i6] at hsi; cases hsi
            exact absurd (.inr (.inr ⟨j, ej, hj', hbd, hsa⟩)) hptS
          · exact .inr (.inr ⟨i, ei, hij, hi', hbi, hsi⟩)
  · -- clashes of the view
    obtain ⟨x, vx, hvx, hc⟩ := hC
    rcases hview x vx hvx with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨xp, xX, hold'⟩
    · -- at the salted point: the slot's value
      rcases hc with ⟨m, em, hm, c⟩ | ⟨m, em, msg', salt', p, h0', hm, hbd, hsa, c, -, -⟩ | c
      · exfalso; apply hold; right; right
        rcases hsl m em hm with ⟨rfl, hem⟩ | ⟨-, hm'⟩
        · obtain ⟨-, -, i3, -⟩ := hnk em hem; rw [i3] at c; exact ⟨m, e, vx, m, e, hs, hvv, hs, .inl c⟩
        · exact ⟨k, e, vx, m, em, hs, hvv, hm', .inl c⟩
      · rcases hsl m em hm with ⟨rfl, hem⟩ | ⟨hmk, hm'⟩
        · obtain ⟨-, -, -, -, -, i6⟩ := hnk em hem
          rw [i6] at hsa; cases hsa
          rw [hpt_take] at c
          exact .inl (.inr ⟨m, e, vx, hs, hvv, c.symm⟩)
        · exfalso; apply hold; right; right
          exact ⟨k, e, vx, m, em, hs, hvv, hm', .inr ⟨hmk, p, by rw [hbd]; rfl, hsa, c⟩⟩
      · rw [hpt_take] at c; exact .inl (.inr ⟨k, e, vx, hs, hvv, c.symm⟩)
    · -- at the digest input: its fresh value
      rcases hc with ⟨m, em, hm, c⟩ | ⟨m, em, msg', salt', p, h0', hm, hbd, hsa, c, hv0, hne⟩ | c
      · rcases hsl m em hm with ⟨rfl, hem⟩ | ⟨-, hm'⟩
        · obtain ⟨-, -, i3, -⟩ := hnk em hem; rw [i3] at c
          exact .inr (.inr (.inl ⟨m, e, hs, c⟩))
        · exact .inr (.inr (.inl ⟨m, em, hm', c⟩))
      · rcases hsl m em hm with ⟨rfl, hem⟩ | ⟨-, hm'⟩
        · obtain ⟨-, -, -, -, i5, -⟩ := hnk em hem
          rw [i5] at hbd; cases hbd
          rw [hpkOf, hpkf] at hv0; cases hv0
          exact absurd hXdef hne
        · exact .inr (.inr (.inr ⟨m, em, p, hm', by rw [hbd]; rfl, hsa, c⟩))
      · exact .inr (.inl c)
    · -- at an old point
      rcases hc with ⟨m, em, hm, c⟩ | ⟨m, em, msg', salt', p, h0', hm, hbd, hsa, c, hv0, hne⟩ | c
      · exfalso; apply hold; right; left
        rcases hsl m em hm with ⟨rfl, hem⟩ | ⟨-, hm'⟩
        · obtain ⟨-, -, i3, -⟩ := hnk em hem; rw [i3] at c; exact ⟨x, vx, hold', .inl ⟨m, e, hs, c⟩⟩
        · exact ⟨x, vx, hold', .inl ⟨m, em, hm', c⟩⟩
      · rcases hsl m em hm with ⟨rfl, hem⟩ | ⟨-, hm'⟩
        · obtain ⟨-, -, -, -, -, i6⟩ := hnk em hem
          rw [i6] at hsa; cases hsa
          rw [hpt_take] at c
          exact .inl (.inl ⟨x, vx, hold', c.symm⟩)
        · exfalso; apply hold; right; left
          rw [hpkOf, hpkf] at hv0
          exact ⟨x, vx, hold', .inr (.inl ⟨m, em, msg', salt', p, h0', hm', hbd, hsa, c, by rw [hpkv, hv0], hne⟩)⟩
      · exfalso; apply hold; right; left; exact ⟨x, vx, hold', .inr (.inr c)⟩
  · -- clashes of the slots' values
    obtain ⟨i, ei, vi, m, em, hi, hvi, hm, hc⟩ := hP
    rcases hsl i ei hi with ⟨rfl, hei⟩ | ⟨hik, hi'⟩ <;> rcases hsl m em hm with ⟨rfl, hem⟩ | ⟨hmk, hm'⟩
    · obtain ⟨-, -, i3, i4, -⟩ := hnk ei hei
      rw [i4] at hvi; cases hvi
      rcases hc with c | ⟨c, -⟩
      · exfalso; apply hold; right; right
        obtain ⟨-, -, i3', -⟩ := hnk em hem
        rw [i3'] at c; exact ⟨_, e, _, _, e, hs, hvv, hs, .inl c⟩
      · exact absurd rfl c
    · obtain ⟨-, -, -, i4, -⟩ := hnk ei hei
      rw [i4] at hvi; cases hvi
      exfalso; apply hold; right; right; exact ⟨_, e, _, m, em, hs, hvv, hm', hc⟩
    · rcases hc with c | ⟨-, p, -, hsa, c⟩
      · exfalso; apply hold; right; right
        obtain ⟨-, -, i3, -⟩ := hnk em hem
        rw [i3] at c; exact ⟨i, ei, vi, m, e, hi', hvi, hs, .inl c⟩
      · obtain ⟨-, -, -, -, -, i6⟩ := hnk em hem
        rw [i6] at hsa; cases hsa
        rw [hpt_take] at c
        exact .inl (.inr ⟨i, ei, vi, hi', hvi, c.symm⟩)
    · exfalso; apply hold; right; right; exact ⟨i, ei, vi, m, em, hi', hvi, hm', hc⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The view's lookup at an unseen point draws afresh. -/
theorem look_fresh {w : W} {T : Tb} {X : Bytes} (hX : X ∉ Seen w T) {r : (Out × W) × Tb}
    (hr : r ∈ (lawWith roH (look w X) T).support) :
    view w T X = none ∧ view r.1.2 r.2 X = some r.1.1 ∧ (∀ x, x ≠ X → view r.1.2 r.2 x = view w T x) ∧
      r.1.2.slots = w.slots ∧ r.1.2.table = w.table ∧ r.1.2.t = w.t ∧
      (∀ z, r.1.2.own z ≠ none → w.own z ≠ none ∨ z = X) ∧ (∀ z, r.2 z ≠ none → T z ≠ none ∨ z = X) ∧
      (r.2 ≠ T → ¬ w.Hides X) ∧ (∀ z, T z ≠ none → r.2 z = T z) := by
  have hXT : T X = none := Classical.not_not.1 fun c => hX (.inl c)
  have hXown : w.own X = none := Classical.not_not.1 fun c => hX (.inr (.inl c))
  have hXtab : w.table X = none := Classical.not_not.1 fun c => hX (.inr (.inr c))
  obtain ⟨-, -, ht1, -, -, hkeep, -⟩ := look_support' hr
  rcases look_view hr with ⟨h1, h2⟩ | ⟨hy0, hy1, hx, hs, htab, hown, hT, -, -, -, hTne, -⟩
  · exfalso
    unfold look at hr
    rw [hXtab] at hr
    by_cases hh : w.Hides X
    · rw [if_pos hh, hXown, lawWith_sample_seq] at hr
      simp only [lawWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨v, -, rfl⟩ := hr
      have := congrArg (fun w : W => w.own X) h1
      simp [hXown] at this
    · rw [if_neg hh, lawWith_map, lawWith_call, roH_none hXT, PMF.map_comp, PMF.mem_support_map_iff] at hr
      obtain ⟨v, -, rfl⟩ := hr
      have := congrFun h2 X
      simp [hXT] at this
  · exact ⟨hy0, hy1, hx, hs, htab, ht1, hown, hT, hTne, hkeep⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The chance per binding. -/
def dB13 (S : Signer) (M : ℕ) : ℝ≥0∞ :=
  (M : ℝ≥0∞) / 2 ^ 384 + ((M + 1 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((M + 3 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512

/-- What game B keeps besides its shape: shown slots hold a value, `H` at the key's encoding and at the first 48 bytes
of each slot's value. -/
def ShownB (a : Rho × Mat) (w : W) (T : Tb) : Prop :=
  ∀ k e, w.slots k = some e → (∃ v, e.v = some v ∧ T (take 48 v) ≠ none) ∧ T (pkOf a w) ≠ none

/-- **A binding does not raise the potential of all bad states but the budget's in the mean.** -/
theorem psi13_bind (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} (k : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16))
    (hsh : ShapeB (S := S) a w T) (hsb : ShownB a w T) (M : ℕ) (hsz : (Seen w T).encard ≤ M) {δs δb : ℝ≥0∞}
    (hδ : dB13 S M ≤ δb) :
    mean (lawWith roH (host S a o₀ true true false none (.bind k msg w1) w) T) (fun r => Psi13 S a δs δb r.1.2 r.2) ≤
      Psi13 S a δs δb w T := by
  obtain ⟨hbd, hL, htabL, hown, hPk, hsal, -⟩ := hsh
  rw [hostB_bind_eq]
  rcases ht : w.t with _ | t
  · simp only [host, common, ht, lawWith_pure, mean_pure]; exact le_rfl
  rcases hs : w.slots k with _ | e
  · simp only [host, common, ht, hs, lawWith_pure, mean_pure]; exact le_rfl
  rcases hb : e.bound with _ | bb
  swap
  · simp only [host, common, ht, hs, hb, lawWith_pure, mean_pure]; exact le_rfl
  have hk : k < S.cap := hbd k (by simp [hs])
  obtain ⟨⟨v, hvv, hct⟩, hpkT⟩ := hsb k e hs
  have hpkOfw : pkOf a w = (PK.of a t).encode := by simp [pkOf, ht]
  rw [hpkOfw] at hpkT
  obtain ⟨h0, hh0⟩ := Option.ne_none_iff_exists'.1 hpkT
  have lpk : (PK.of a t).encode.length = 1952 := PK.length_encode _
  have hidL : ∀ z, w.Hides z → z.length = 129 ∨ z.length = 832 := fun z ⟨j, ej, hj, hz⟩ => by
    obtain ⟨li, lp, -⟩ := hL j ej hj; rcases hz with rfl | rfl
    · exact .inl li
    · exact .inr lp
  have hpkview : view w T (PK.of a t).encode = some h0 := by
    have htab : w.table (PK.of a t).encode = none := by
      by_contra c; have := htabL _ c; rw [lpk] at this; omega
    have hnh : ¬ w.Hides (PK.of a t).encode := fun c => by rcases hidL _ c with l | l <;> rw [lpk] at l <;> omega
    simp [view, htab, hnh, hh0]
  rw [bind_law a o₀ msg w1 ht hs hb, look_present hpkview]
  simp only [PMF.pure_bind, mean_bind, mean_map]
  unfold vdist
  rw [hvv]
  simp only [mean_pure]
  set pk := (PK.of a t).encode with hpkdef
  obtain ⟨u0, hu0⟩ := Option.ne_none_iff_exists'.1 hct
  have hn := nBound_lt hs hb hk
  have pw : ∀ salt, ∀ r2 ∈ (lawWith roH (look w (take 64 h0 ++ formatted salt msg)) T).support,
      ∀ r3 ∈ (roH (take 48 v) r2.2).support,
      Psi13 S a δs δb (boundD r2.1.2 k e msg w1 salt r2.1.1 v r3.1) r3.2 ≤
        ind (Bad13 a w T) + ind (take 64 h0 ++ formatted salt msg ∈ Seen w T) +
          ind (take 64 h0 ++ formatted salt msg ∉ Seen w T ∧ take 64 r2.1.1 ++ w1Encode w1 ∈
            insert (take 64 h0 ++ formatted salt msg) (Seen w T ∪ SaltedSet w)) +
          ind (take 64 h0 ++ formatted salt msg ∉ Seen w T ∧ take 64 r2.1.1 ++ [] ∈
            PreHX w T (take 64 h0 ++ formatted salt msg)) +
          ((S.cap - nShown S w : ℕ) : ℝ≥0∞) * δs + ((S.cap - nBound S w - 1 : ℕ) : ℝ≥0∞) * δb := by
    intro salt r2 hr2 r3 hr3
    set X := take 64 h0 ++ formatted salt msg with hXdef
    obtain ⟨hs2, -, -, -, -, -, -⟩ := look_support' hr2
    have hkeep : ∀ z, T z ≠ none → r2.2 z = T z := (look_support' hr2).2.2.2.2.2.1
    have hr3' : r3 = (u0, r2.2) := by
      rw [roH_some (by rw [hkeep _ (by rw [hu0]; simp), hu0]), PMF.mem_support_pure_iff] at hr3; exact hr3
    subst hr3'
    unfold Psi13
    rw [nShown_boundD hs hs2, nBound_boundD hs hb hk hs2, show S.cap - (nBound S w + 1) = S.cap - nBound S w - 1 by omega]
    gcongr
    by_cases hnew : Bad13 a (boundD r2.1.2 k e msg w1 salt r2.1.1 v u0) r2.2
    swap
    · rw [ind_neg hnew]; exact bot_le
    rw [ind_pos hnew]
    by_cases hold : Bad13 a w T
    · rw [ind_pos hold, add_assoc, add_assoc]; exact le_self_add
    by_cases hXs : X ∈ Seen w T
    · rw [ind_pos hXs, add_assoc, add_assoc]; exact le_add_left le_self_add
    obtain ⟨-, hvX, hx, hs2', htab2, ht2, hown2, hT2, hTh, -⟩ := look_fresh hXs hr2
    have hpkX : pkOf a w ≠ X := fun c => hXs (.inl (by rw [← c, hpkOfw]; rw [hh0]; simp))
    have hpkpt : pkOf a w ≠ take 64 r2.1.1 ++ w1Encode w1 := by
      intro c; have := congrArg List.length c; rw [hpkOfw, lpk, length_pt] at this; omega
    rcases bad13_bind hs hb v hvv msg w1 salt h0 r2.1.1 u0 X hXdef hsal (by rw [hpkOfw]; exact hpkview) hpkX hpkpt hXs
      hvX hx hs2' htab2 ht2 hown2 hT2 hTh hold hnew with c | c
    · exact le_trans (le_of_eq (ind_pos (p := X ∉ Seen w T ∧ take 64 r2.1.1 ++ w1Encode w1 ∈
        insert X (Seen w T ∪ SaltedSet w)) ⟨hXs, c⟩).symm) (le_add_right le_add_self)
    · exact le_trans (le_of_eq (ind_pos (p := X ∉ Seen w T ∧ take 64 r2.1.1 ++ [] ∈ PreHX w T X)
        ⟨hXs, by rwa [List.append_nil]⟩).symm) le_add_self
  refine (mean_mono _ fun salt _ => mean_mono _ fun r2 hr2 => mean_mono _ fun r3 hr3 => pw salt r2 hr2 r3 hr3).trans ?_
  simp only [mean_add, mean_const]
  have hsalted := saltedSet_encard (S := S) hbd
  have f1 : (mean (unif Salt) fun salt => ind (take 64 h0 ++ formatted salt msg ∈ Seen w T)) ≤ (M : ℝ≥0∞) / 2 ^ 384 := by
    simp only [formatted]
    exact mean_salt_place (take 64 h0) [0, 0] msg _ M hsz
  have fresh3 : ∀ salt, take 64 h0 ++ formatted salt msg ∉ Seen w T →
      w.table (take 64 h0 ++ formatted salt msg) = none ∧ w.own (take 64 h0 ++ formatted salt msg) = none ∧
        T (take 64 h0 ++ formatted salt msg) = none := fun salt hX =>
    ⟨Classical.not_not.1 fun c => hX (.inr (.inr c)), Classical.not_not.1 fun c => hX (.inr (.inl c)),
      Classical.not_not.1 fun c => hX (.inl c)⟩
  have f2 : (mean (unif Salt) fun salt => mean (lawWith roH (look w (take 64 h0 ++ formatted salt msg)) T) fun r2 =>
      ind (take 64 h0 ++ formatted salt msg ∉ Seen w T ∧ take 64 r2.1.1 ++ w1Encode w1 ∈
        insert (take 64 h0 ++ formatted salt msg) (Seen w T ∪ SaltedSet w))) ≤ ((M + 1 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    refine mean_le _ fun salt _ => ?_
    by_cases hX : take 64 h0 ++ formatted salt msg ∈ Seen w T
    · simp only [hX, not_true_eq_false, false_and, ind_false, mean_const]; exact bot_le
    · simp only [hX, not_false_eq_true, true_and]
      obtain ⟨a1, a2, a3⟩ := fresh3 salt hX
      refine look_mean_fresh a1 a2 a3 _ _ _ ?_
      refine (Set.encard_insert_le _ _).trans (le_trans (add_le_add ((Set.encard_union_le _ _).trans
        (add_le_add hsz hsalted)) le_rfl) (le_of_eq ?_))
      push_cast; ring
  have f3 : (mean (unif Salt) fun salt => mean (lawWith roH (look w (take 64 h0 ++ formatted salt msg)) T) fun r2 =>
      ind (take 64 h0 ++ formatted salt msg ∉ Seen w T ∧ take 64 r2.1.1 ++ [] ∈
        PreHX w T (take 64 h0 ++ formatted salt msg))) ≤ ((M + 3 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    refine mean_le _ fun salt _ => ?_
    by_cases hX : take 64 h0 ++ formatted salt msg ∈ Seen w T
    · simp only [hX, not_true_eq_false, false_and, ind_false, mean_const]; exact bot_le
    · simp only [hX, not_false_eq_true, true_and]
      obtain ⟨a1, a2, a3⟩ := fresh3 salt hX
      refine look_mean_fresh a1 a2 a3 _ _ _ ?_
      refine (Set.encard_union_le _ _).trans (le_trans (add_le_add (preView_encard hbd M hsz)
        (avoid_encard hbd _)) (le_of_eq ?_))
      push_cast; ring
  calc _ ≤ ind (Bad13 a w T) + (M : ℝ≥0∞) / 2 ^ 384 + ((M + 1 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 +
        ((M + 3 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
        ((S.cap - nShown S w : ℕ) : ℝ≥0∞) * δs + ((S.cap - nBound S w - 1 : ℕ) : ℝ≥0∞) * δb := by
        gcongr
    _ ≤ Psi13 S a δs δb w T := by
      unfold Psi13
      obtain ⟨m, hm1, hm⟩ : ∃ m, S.cap - nBound S w - 1 = m ∧ S.cap - nBound S w = m + 1 := ⟨_, rfl, by omega⟩
      rw [hm1, hm]
      unfold dB13 at hδ
      calc ind (Bad13 a w T) + (M : ℝ≥0∞) / 2 ^ 384 + ((M + 1 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 +
            ((M + 3 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((S.cap - nShown S w : ℕ) : ℝ≥0∞) * δs + (m : ℝ≥0∞) * δb
          = ind (Bad13 a w T) + ((S.cap - nShown S w : ℕ) : ℝ≥0∞) * δs + ((m : ℝ≥0∞) * δb +
              ((M : ℝ≥0∞) / 2 ^ 384 + ((M + 1 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 +
                ((M + 3 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512)) := by ring
        _ ≤ ind (Bad13 a w T) + ((S.cap - nShown S w : ℕ) : ℝ≥0∞) * δs + ((m : ℝ≥0∞) * δb + δb) := by gcongr
        _ = ind (Bad13 a w T) + ((S.cap - nShown S w : ℕ) : ℝ≥0∞) * δs + ((m + 1 : ℕ) : ℝ≥0∞) * δb := by
          push_cast; ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem each_unif' {α : Type} [Fintype α] [Nonempty α] (n : ℕ) : (each n fun _ => unif α) = unif (Fin n → α) := by
  ext v; simp [each_apply, PMF.uniformOfFintype_apply, ENNReal.inv_pow]

/-- One coordinate of a uniform function may be drawn anew. -/
theorem mean_unif_update {α : Type} [Fintype α] [Nonempty α] {n : ℕ} (i : Fin n) (g : (Fin n → α) → ℝ≥0∞) :
    mean (unif (Fin n → α)) g = mean (unif α) fun a => mean (unif (Fin n → α)) fun c => g (update c i a) := by
  rw [← each_unif', mean_each_update (fun _ => unif α) i g]

/-- What `H` has answered at the first 48 bytes of a shown slot's value. -/
def knownU (w : W) (T : Tb) (i : ℕ) : Option Out := (w.slots i).bind fun e => e.v.bind fun v => T (take 48 v)

/-- The challenges of all slots: known ones, and the others from `c`. -/
def chalList (S : Signer) (w : W) (T : Tb) (c : Fin S.cap → Out) : List (Fin 256 → ℤ) :=
  List.ofFn fun i : Fin S.cap => sampleInBall ((knownU w T i).getD (c i))

/-- **The budget's potential**: the chance that the challenges, known ones and fresh ones, exceed the budget. -/
def Lam (S : Signer) (w : W) (T : Tb) : ℝ≥0∞ :=
  mean (unif (Fin S.cap → Out)) fun c => ind (¬ Fits S.B (chalList S w T c))

theorem lam_congr {w w' : W} {T T' : Tb} (h : ∀ i, knownU w' T' i = knownU w T i) : Lam S w' T' = Lam S w T := by
  unfold Lam chalList; simp only [h]

theorem lam_le_one (w : W) (T : Tb) : Lam S w T ≤ 1 := mean_ind_le_one _ _

/-- **At the start the budget's potential is the chance that fresh challenges exceed the budget.** -/
theorem lam_start (s : Pair) : Lam S (W.start s) (fun _ => none) = ENNReal.ofReal (overBudget S) := by
  have hk : ∀ i, knownU (W.start s) (fun _ => none) i = none := fun i => by simp [knownU, W.start]
  unfold Lam chalList overBudget
  simp only [hk, Option.getD_none]
  rw [pr_eq, ENNReal.ofReal_toReal (oddsAt_ne_top _ _), oddsAt_sample]
  refine congrArg _ (funext fun c => ?_)
  simp [oddsAt, lawWith_pure, mean_pure]

/-- **The budget's bad state lies below its potential.** -/
theorem ind_B3_le {w : W} {T : Tb} (hb : Bounded S w) : ind (B3 (S := S) w T) ≤ Lam S w T := by
  by_cases h : B3 (S := S) w T
  swap
  · rw [ind_neg h]; exact bot_le
  rw [ind_pos h]
  obtain ⟨k, hall, hload⟩ := h
  have hk : k < S.cap := by obtain ⟨e, -, -, he, -⟩ := hall k le_rfl; exact hb k (by simp [he])
  refine le_of_eq ?_
  unfold Lam
  symm
  rw [← mean_const (unif (Fin S.cap → Out)) 1]
  refine mean_congr _ fun c _ => ?_
  rw [ind_pos]
  intro hfit
  apply hload
  intro j
  refine le_trans ?_ (hfit j)
  unfold load chalList
  rw [List.map_ofFn, List.sum_ofFn]
  set f : ℕ → ℕ := fun i => charge (sampleInBall ((knownU w T i).getD (if h : i < S.cap then c ⟨i, h⟩ else 0))) j
    with hf
  have hsum : (∑ i : Fin S.cap, ((fun x => charge x j) ∘ fun i : Fin S.cap =>
      sampleInBall ((knownU w T i).getD (c i))) i) = ∑ i ∈ range S.cap, f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hf, i.2]
  rw [hsum]
  calc (∑ i ∈ range (k + 1), (sessOf w T i).elim worst fun e => charge e.c j) = ∑ i ∈ range (k + 1), f i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨e, v, u, he, hv, hu⟩ := hall i (by simpa [Nat.lt_succ_iff] using hi)
        unfold sessOf
        rw [he]
        simp only [Option.map_some, Option.elim_some]
        rw [hv, Option.getD_some, hu, Option.getD_some]
        simp only [hf, knownU, he, Option.bind_some, hv, hu, Option.getD_some]
    _ ≤ ∑ i ∈ range S.cap, f i := Finset.sum_le_sum_of_subset (Finset.range_subset.2 fun x hx => mem_range.2 (by omega))
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function

theorem roH_keep {x : Bytes} {T : Tb} {r : Out × Tb} (hr : r ∈ (roH x T).support) : ∀ z, T z ≠ none → r.2 z = T z := by
  rcases h : T x with _ | v
  · rw [roH_none h, PMF.mem_support_map_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr
    intro z hz; show update T x (some v) z = T z; rw [update_of_ne (fun c : z = x => hz (by rw [c]; exact h))]
  · rw [roH_some h, PMF.mem_support_pure_iff] at hr
    subst hr; intro z _; rfl
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common Classical Function
open scoped ENNReal

/-- The first `m` bytes of a uniform answer, followed by a fixed string, land in a set of at most `k` strings with chance
at most `k / 2^(8 m)`. -/
theorem mean_take_place' (m : ℕ) (hm : m ≤ 256) (post : Bytes) (D : Set Bytes) (k : ℕ) (hD : D.encard ≤ k) :
    mean (unif Out) (fun o => ind (take m o ++ post ∈ D)) ≤ k / 2 ^ (8 * m) := by
  have inj : Injective fun s : Bytes => s ++ post := fun s s' h => List.append_cancel_right h
  have hS : ((fun s : Bytes => s ++ post) ⁻¹' D).encard ≤ k := by
    rw [← inj.encard_image]
    exact (Set.encard_le_encard (Set.image_preimage_subset _ _)).trans hD
  simpa using mean_take_set m hm _ k hS
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The budget's potential with its allowance per showing. -/
def PsiL (S : Signer) (δL : ℝ≥0∞) (w : W) (T : Tb) : ℝ≥0∞ := Lam S w T + (S.cap - nShown S w : ℕ) * δL

theorem knownU_keep {w w' : W} {T T' : Tb} (hs : ∀ i, w'.slots i = w.slots i)
    (hT : ∀ z, T z ≠ none → T' z = T z) (hsb : ∀ k e, w.slots k = some e → ∃ v, e.v = some v ∧ T (take 48 v) ≠ none) :
    ∀ i, knownU w' T' i = knownU w T i := fun i => by
  unfold knownU; rw [hs]
  rcases h : w.slots i with _ | e
  · rfl
  · obtain ⟨v, hv, hT'⟩ := hsb i e h
    simp only [Option.bind_some, hv]
    exact hT _ hT'

/-- **A showing raises the budget's potential by at most the chance that its seed was read before.** -/
theorem lam_show (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} (k : ℕ) (g : ZMod 512)
    (hsb : ∀ k e, w.slots k = some e → ∃ v, e.v = some v ∧ T (take 48 v) ≠ none) (M : ℕ)
    (hsz : (Tab.dom T).encard ≤ M) {δL : ℝ≥0∞} (hδ : ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 ≤ δL) :
    mean (lawWith roH (host S a o₀ true true false none (.show k g) w) T) (fun r => PsiL S δL r.1.2 r.2) ≤
      PsiL S δL w T := by
  rcases ht : w.t with _ | t
  · simp only [host, showing, ht, lawWith_pure, mean_pure]; exact le_rfl
  rcases hs : w.slots k with _ | e0
  swap
  · simp only [host, showing, ht, hs, lawWith_pure, mean_pure]; exact le_rfl
  by_cases hk : k < S.cap
  swap
  · simp only [host, showing, ht, hs, if_neg hk, lawWith_pure, mean_pure]; exact le_rfl
  rw [show_lawB a o₀ g ht hs hk]
  simp only [mean_bind, mean_map]
  set pk := (PK.of a t).encode with hpkdef
  have hn := nShown_lt hs hk
  -- the potential after the showing
  have keep : ∀ r ∈ (roH pk T).support, ∀ v, ∀ r2 ∈ (roH (take 48 v) r.2).support, ∀ z, T z ≠ none → r2.2 z = T z :=
    fun r hr v r2 hr2 z hz => by
      rw [roH_keep hr2 z (by rw [roH_keep hr z hz]; exact hz), roH_keep hr z hz]
  have hT1sz : ∀ r ∈ (roH pk T).support, (Tab.dom r.2).encard ≤ (M + 1 : ℕ) := fun r hr => by
    have hsub : Tab.dom r.2 ⊆ insert pk (Tab.dom T) := fun z hz => by
      rw [mem_roH hr] at hz
      by_cases c : z = pk
      · exact .inl c
      · right; show T z ≠ none; have := hz; simp only [Tab.dom, Set.mem_setOf_eq] at this
        rwa [update_of_ne c] at this
    refine (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans ?_)
    push_cast; gcongr
  -- the budget's potential after the showing
  have hlam : ∀ d y, ∀ r ∈ (roH pk T).support, ∀ hD v,
      mean (roH (take 48 v) r.2) (fun r2 => Lam S { w with slots := update w.slots k (some (slotB a o₀ g d y r.1 hD v)) }
        r2.2) ≤ Lam S w T + ind (take 48 v ++ [] ∈ Tab.dom r.2) := by
    intro d y r hr hD v
    by_cases hc : r.2 (take 48 v) = none
    · have hnot : take 48 v ++ [] ∉ Tab.dom r.2 := by rw [List.append_nil]; exact fun c => c hc
      rw [ind_neg hnot, add_zero, roH_none hc, mean_map]
      refine le_of_eq ?_
      have hchal : ∀ u c, chalList S { w with slots := update w.slots k (some (slotB a o₀ g d y r.1 hD v)) }
          (update r.2 (take 48 v) (some u)) c = chalList S w T (update c ⟨k, hk⟩ u) := fun u c => by
        unfold chalList
        refine congrArg List.ofFn (funext fun i => ?_)
        by_cases ci : (i : ℕ) = k
        · have ci' : i = ⟨k, hk⟩ := Fin.ext ci
          subst ci'
          simp [knownU, slotB, hs]
        · have ci' : i ≠ ⟨k, hk⟩ := fun c => ci (by rw [c])
          rw [update_of_ne ci']
          congr 2
          unfold knownU
          simp only [update_of_ne ci]
          rcases hw : w.slots i with _ | e
          · rfl
          · obtain ⟨vi, hvi, hTi⟩ := hsb i e hw
            simp only [Option.bind_some, hvi]
            have hne : take 48 vi ≠ take 48 v := fun c => by
              have h1 := roH_keep hr _ hTi; rw [c] at h1 hTi; rw [h1] at hc; exact hTi hc
            rw [update_of_ne hne, roH_keep hr _ hTi]
      simp only [Lam, hchal]
      exact (mean_unif_update ⟨k, hk⟩ (fun c => ind (¬ Fits S.B (chalList S w T c)))).symm
    · have hin : take 48 v ++ [] ∈ Tab.dom r.2 := by rw [List.append_nil]; exact hc
      rw [ind_pos hin]
      exact (mean_le_one _ fun _ => lam_le_one _ _).trans le_add_self
  have hstep : ∀ d y, ∀ r ∈ (roH pk T).support, ∀ hD v,
      mean (roH (take 48 v) r.2) (fun r2 =>
        PsiL S δL { w with slots := update w.slots k (some (slotB a o₀ g d y r.1 hD v)) } r2.2) ≤
      Lam S w T + ind (take 48 v ++ [] ∈ Tab.dom r.2) + ((S.cap - nShown S w - 1 : ℕ) : ℝ≥0∞) * δL := by
    intro d y r hr hD v
    unfold PsiL
    rw [nShown_add hs hk, show S.cap - (nShown S w + 1) = S.cap - nShown S w - 1 by omega, mean_add_const]
    gcongr
    exact hlam d y r hr hD v
  refine (mean_mono _ fun d _ => mean_mono _ fun y _ => mean_mono _ fun r hr => mean_mono _ fun hD _ =>
    mean_mono _ fun v _ => hstep d y r hr hD v).trans ?_
  simp only [mean_add, mean_const]
  have ev : (mean (unif (Fin 64 → Fin 256)) fun d => mean S.nonce fun y => mean (roH pk T) fun r =>
      mean (unif Out) fun hD => mean (unif Out) fun v => ind (take 48 v ++ [] ∈ Tab.dom r.2)) ≤
      ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 := by
    simp only [mean_const]
    refine mean_le _ fun r hr => ?_
    have := mean_take_place' 48 (by norm_num) [] (Tab.dom r.2) (M + 1) (hT1sz r hr)
    simpa using this
  simp only [mean_const] at ev
  calc _ ≤ Lam S w T + ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 + ((S.cap - nShown S w - 1 : ℕ) : ℝ≥0∞) * δL := by gcongr
    _ ≤ PsiL S δL w T := by
      unfold PsiL
      obtain ⟨m, hm1, hm⟩ : ∃ m, S.cap - nShown S w - 1 = m ∧ S.cap - nShown S w = m + 1 := ⟨_, rfl, by omega⟩
      rw [hm1, hm]
      calc Lam S w T + ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 + (m : ℝ≥0∞) * δL
          ≤ Lam S w T + (δL + (m : ℝ≥0∞) * δL) := by rw [add_assoc]; gcongr
        _ = Lam S w T + ((m + 1 : ℕ) : ℝ≥0∞) * δL := by push_cast; ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem knownU_keep' {w w' : W} {T T' : Tb} (hs : ∀ i, (w'.slots i).bind WSlot.v = (w.slots i).bind WSlot.v)
    (hT : ∀ z, T z ≠ none → T' z = T z) (hsb : ∀ k e, w.slots k = some e → ∃ v, e.v = some v ∧ T (take 48 v) ≠ none) :
    ∀ i, knownU w' T' i = knownU w T i := fun i => by
  have e1 : knownU w' T' i = ((w'.slots i).bind WSlot.v).bind fun v => T' (take 48 v) := by
    unfold knownU; cases w'.slots i <;> rfl
  have e2 : knownU w T i = ((w.slots i).bind WSlot.v).bind fun v => T (take 48 v) := by
    unfold knownU; cases w.slots i <;> rfl
  rw [e1, e2, hs]
  rcases h : w.slots i with _ | e
  · rfl
  · obtain ⟨v, hv, hT'⟩ := hsb i e h
    simp only [Option.bind_some, hv]
    exact hT _ hT'

/-- **Steps other than showings keep the budget's potential.** -/
theorem psiL_other (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} (x : Move S.X S.Off) (hx : ∀ k g, x ≠ .show k g)
    (hsb : ∀ k e, w.slots k = some e → ∃ v, e.v = some v ∧ T (take 48 v) ≠ none) (δL : ℝ≥0∞) :
    mean (lawWith roH (host S a o₀ true true false none x w) T) (fun r => PsiL S δL r.1.2 r.2) ≤ PsiL S δL w T := by
  refine mean_le _ fun r hr => le_of_eq ?_
  have key : (∀ i, (r.1.2.slots i).bind WSlot.v = (w.slots i).bind WSlot.v) ∧ (∀ z, T z ≠ none → r.2 z = T z) ∧
      (∀ i, (r.1.2.slots i).isSome = (w.slots i).isSome) := by
    cases x with
    | hash y =>
      obtain ⟨s2, -, -, -, -, hk, -⟩ := look_support' hr
      exact ⟨fun i => by rw [s2], hk, fun i => by rw [s2]⟩
    | key r0 o =>
      change r ∈ (lawWith roH (pure _) T).support at hr
      rw [lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr
      cases w.t <;> exact ⟨fun _ => by simp, fun _ _ => by simp, fun _ => by simp⟩
    | answer k =>
      change r ∈ (lawWith roH (pure _) T).support at hr
      rw [lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr
      rcases hs : w.slots k with _ | e
      · simp only [hs]; exact ⟨fun _ => by simp, fun _ _ => by simp, fun _ => by simp⟩
      · simp only [hs]
        split
        · refine ⟨fun i => ?_, fun _ _ => by simp, fun i => ?_⟩ <;> by_cases c : i = k
          · subst c; simp [hs]
          · simp [update_of_ne c]
          · subst c; simp [hs]
          · simp [update_of_ne c]
        · exact ⟨fun _ => by simp, fun _ _ => by simp, fun _ => by simp⟩
    | «show» k g => exact absurd rfl (hx k g)
    | bind k msg w1 =>
      rw [hostB_bind_eq] at hr
      rcases ht : w.t with _ | t
      · simp only [host, common, ht, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr
        exact ⟨fun _ => by simp, fun _ _ => by simp, fun _ => by simp⟩
      rcases hs : w.slots k with _ | e
      · simp only [host, common, ht, hs, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr
        exact ⟨fun _ => by simp, fun _ _ => by simp, fun _ => by simp⟩
      rcases hb : e.bound with _ | bb
      swap
      · simp only [host, common, ht, hs, hb, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr
        exact ⟨fun _ => by simp, fun _ _ => by simp, fun _ => by simp⟩
      obtain ⟨v, hvv, -⟩ := hsb k e hs
      rw [bind_law a o₀ msg w1 ht hs hb] at hr
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
      obtain ⟨salt, -, r1, hr1, r2, hr2, v', hv', r3, hr3, rfl⟩ := hr
      have hvv' : v' = v := by unfold vdist at hv'; rw [hvv, PMF.mem_support_pure_iff] at hv'; exact hv'
      subst hvv'
      obtain ⟨s1, -, -, -, -, k1, -⟩ := look_support' hr1
      obtain ⟨s2, -, -, -, -, k2, -⟩ := look_support' hr2
      refine ⟨fun i => ?_, fun z hz => ?_, fun i => ?_⟩
      · simp only [boundD]
        by_cases c : i = k
        · subst c; simp [hs, hvv]
        · simp only [update_of_ne c, s2, s1]
      · dsimp only
        rw [roH_keep hr3 z (by rw [k2 z (by rw [k1 z hz]; exact hz), k1 z hz]; exact hz), k2 z (by rw [k1 z hz]; exact hz),
          k1 z hz]
      · simp only [boundD]
        by_cases c : i = k
        · subst c; simp [hs]
        · simp only [update_of_ne c, s2, s1]
  obtain ⟨k1, k2, k3⟩ := key
  unfold PsiL
  rw [lam_congr (knownU_keep' k1 k2 hsb)]
  have : nShown S r.1.2 = nShown S w := by unfold nShown; simp only [k3]
  rw [this]
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- What game B keeps along its run, with room for the calls of `H` still allowed (`n`) and the slots still to show and
bind. -/
def InvB2 (S : Signer) (a : Rho × Mat) (q n : ℕ) (w : W) (T : Tb) : Prop :=
  ShapeB (S := S) a w T ∧ ShownB a w T ∧
  (Seen w T).encard + n + 2 * (S.cap - nShown S w : ℕ) + 4 * (S.cap - nBound S w : ℕ) ≤ (q + 6 * S.cap : ℕ)

theorem InvB2.seen {a : Rho × Mat} {q n : ℕ} {w : W} {T : Tb} (h : InvB2 S a q n w T) :
    (Seen w T).encard ≤ (q + 6 * S.cap : ℕ) :=
  le_trans (by
    calc (Seen w T).encard ≤ (Seen w T).encard + n := le_self_add
      _ ≤ (Seen w T).encard + n + 2 * (S.cap - nShown S w : ℕ) := le_self_add
      _ ≤ _ := le_self_add) h.2.2

theorem invB2_start (a : Rho × Mat) (q : ℕ) (s : Pair) : InvB2 S a q q (W.start s) (fun _ => none) := by
  refine ⟨⟨fun k h => by simp [W.start] at h, fun k e h => by simp [W.start] at h, fun x h => by simp [W.start] at h,
    fun z h => by simp [W.start] at h, fun ⟨k, e, h, _⟩ => by simp [W.start] at h,
    fun j ej p h => by simp [W.start] at h, fun _ k => by simp [W.start]⟩, fun k e h => by simp [W.start] at h, ?_⟩
  rw [seen_start]
  have h1 : nShown S (W.start s) = 0 := by simp [nShown, W.start]
  have h2 : nBound S (W.start s) = 0 := by simp [nBound, W.start]
  rw [h1, h2]; push_cast; simp
  ring_nf; exact le_rfl
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem view_keep_look {w : W} {T : Tb} {y : Bytes} {r : (Out × W) × Tb} (hr : r ∈ (lawWith roH (look w y) T).support)
    (x : Bytes) (hx : view w T x ≠ none) : view r.1.2 r.2 x = view w T x := by
  rcases look_view hr with ⟨h1, h2⟩ | ⟨hy0, -, hxx, -⟩
  · rw [h1, h2]
  · exact hxx x (fun c => hx (c ▸ hy0))

theorem own_look {w : W} {T : Tb} {y : Bytes} {r : (Out × W) × Tb} (hr : r ∈ (lawWith roH (look w y) T).support)
    (hown : ∀ z, w.own z ≠ none → w.Hides z) : ∀ z, r.1.2.own z ≠ none → r.1.2.Hides z := by
  obtain ⟨s2, -, -, -, -, -, -⟩ := look_support' hr
  have hh : ∀ z, r.1.2.Hides z ↔ w.Hides z := hides_of_slots s2
  rcases look_support hr with ⟨h1, -⟩ | ⟨-, hhy, -, h1, -⟩ | ⟨-, -, -, h1, -⟩
  · rw [h1]; exact hown
  · intro z hz; rw [hh]
    rw [h1] at hz
    by_cases c : z = y
    · subst c; exact hhy
    · exact hown z (by simpa [update_of_ne c] using hz)
  · rw [h1]; exact hown

/-- **Calls of `H` keep the invariant of game B.** -/
theorem invB2_hash (a : Rho × Mat) {q n : ℕ} {w : W} {T : Tb} (y : Bytes) (hc : 1 ≤ n) (hI : InvB2 S a q n w T) :
    ∀ r ∈ (lawWith roH (look w y) T).support, InvB2 S a q (n - 1) r.1.2 r.2 := by
  intro r hr
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩ := hI
  obtain ⟨s2, t2, tt2, -, -, k2, -⟩ := look_support' hr
  have hh : ∀ z, r.1.2.Hides z ↔ w.Hides z := hides_of_slots s2
  have hpk : pkOf a r.1.2 = pkOf a w := by simp [pkOf, tt2]
  refine ⟨⟨fun k hk => h1 k (s2 ▸ hk), fun k e hk => h2 k e (s2 ▸ hk), fun x hx => h3 x (t2 ▸ hx),
    own_look hr h4, fun hb => ?_, fun j ej p hj hbd hsa => t2 ▸ h6 j ej p (s2 ▸ hj) hbd hsa,
    fun ht k => by rw [s2]; exact h7 (tt2 ▸ ht) k⟩, fun k e hk => ?_, ?_⟩
  · rw [s2] at hb; rw [hpk, view_keep_look hr _ (h5 hb)]; exact h5 hb
  · rw [s2] at hk
    obtain ⟨⟨v, hv, hT⟩, hP⟩ := h8 k e hk
    exact ⟨⟨v, hv, by rw [k2 _ hT]; exact hT⟩, by rw [hpk, k2 _ hP]; exact hP⟩
  · have hsh : nShown S r.1.2 = nShown S w := by unfold nShown; rw [s2]
    have hbd : nBound S r.1.2 = nBound S w := by unfold nBound; rw [s2]
    rw [hsh, hbd]
    refine le_trans ?_ h9
    have e1 : (Seen r.1.2 r.2).encard ≤ (Seen w T).encard + 1 :=
      (Set.encard_le_encard (seen_look hr)).trans (Set.encard_insert_le _ _)
    calc (Seen r.1.2 r.2).encard + ((n - 1 : ℕ) : ℕ∞) + 2 * ((S.cap - nShown S w : ℕ) : ℕ∞) +
          4 * ((S.cap - nBound S w : ℕ) : ℕ∞)
        ≤ ((Seen w T).encard + 1) + ((n - 1 : ℕ) : ℕ∞) + 2 * ((S.cap - nShown S w : ℕ) : ℕ∞) +
          4 * ((S.cap - nBound S w : ℕ) : ℕ∞) := by gcongr
      _ = (Seen w T).encard + ((n - 1 + 1 : ℕ) : ℕ∞) + 2 * ((S.cap - nShown S w : ℕ) : ℕ∞) +
          4 * ((S.cap - nBound S w : ℕ) : ℕ∞) := by push_cast; ring
      _ = _ := by rw [Nat.sub_add_cancel hc]
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **The key and answers keep the invariant of game B.** -/
theorem invB2_key (a : Rho × Mat) (o₀ : S.Off) {q n : ℕ} {w : W} {T : Tb} (r0 : ZMod 512) (o : Vec 6 Fq)
    (hI : InvB2 S a q n w T) :
    ∀ r ∈ (lawWith roH (host S a o₀ true true false none (.key r0 o) w) T).support, InvB2 S a q n r.1.2 r.2 := by
  intro r hr
  change r ∈ (lawWith roH (pure _) T).support at hr
  rw [lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr
  rcases ht : w.t with _ | t
  · simp only [ht]
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩ := hI
    have hs := h7 ht
    refine ⟨⟨fun k hk => by simp [hs] at hk, fun k e hk => by simp [hs] at hk, h3, h4,
      fun ⟨k, e, hk, _⟩ => by simp [hs] at hk, fun j ej p hj => by simp [hs] at hj, fun h => by simp at h⟩,
      fun k e hk => by simp [hs] at hk, ?_⟩
    exact h9
  · simp only [ht]; exact hI

theorem invB2_answer (a : Rho × Mat) (o₀ : S.Off) {q n : ℕ} {w : W} {T : Tb} (k : ℕ) (hI : InvB2 S a q n w T) :
    ∀ r ∈ (lawWith roH (host S a o₀ true true false none (.answer k) w) T).support, InvB2 S a q n r.1.2 r.2 := by
  intro r hr
  change r ∈ (lawWith roH (pure _) T).support at hr
  rw [lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr
  rcases hs : w.slots k with _ | e
  · simp only [hs]; exact hI
  · simp only [hs]
    split
    · obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩ := hI
      set w' : W := { w with slots := update w.slots k (some { e with answered := true }) } with hw'
      have hsl : ∀ j ej, w'.slots j = some ej → ∃ ej', w.slots j = some ej' ∧ ej.inp = ej'.inp ∧ ej.pt = ej'.pt ∧
          ej.v = ej'.v ∧ ej.bound = ej'.bound ∧ ej.salted = ej'.salted := fun j ej hj => by
        by_cases c : j = k
        · subst c; simp [hw'] at hj; subst hj; exact ⟨e, hs, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [hw', update_of_ne c] at hj; exact ⟨ej, hj, rfl, rfl, rfl, rfl, rfl⟩
      have hH : ∀ x, w'.Hides x ↔ w.Hides x := fun x => hides_update_same (we' := { e with answered := true }) hs rfl rfl x
      have hv : ∀ x, view w' T x = view w T x := fun x => by
        unfold view; simp only [hw']
        by_cases hh : w.Hides x
        · rw [if_pos ((hH x).2 hh), if_pos hh]
        · rw [if_neg (fun c => hh ((hH x).1 c)), if_neg hh]
      have hpk : pkOf a w' = pkOf a w := by simp [pkOf, hw']
      have hsh : nShown S w' = nShown S w := by
        unfold nShown; congr 1; ext j; by_cases c : j = k
        · subst c; simp [hw', hs]
        · simp [hw', update_of_ne c]
      have hbd : nBound S w' = nBound S w := by
        unfold nBound; congr 1; ext j; by_cases c : j = k
        · subst c; simp [hw', hs]
        · simp [hw', update_of_ne c]
      have hseen : Seen w' T = Seen w T := rfl
      refine ⟨⟨fun j hj => ?_, fun j ej hj => ?_, h3, fun z hz => (hH z).2 (h4 z hz), fun ⟨j, ej, hj, hb⟩ => ?_,
        fun j ej p hj hbd' hsa => ?_, fun h => by exfalso; have := h7 h k; rw [hs] at this; cases this⟩,
        fun j ej hj => ?_, ?_⟩
      · by_cases c : j = k
        · subst c; exact h1 j (by simp [hs])
        · exact h1 j (by simpa [hw', update_of_ne c] using hj)
      · obtain ⟨ej', hj', i1, i2, -, -, i5⟩ := hsl j ej hj
        obtain ⟨l1, l2, l3⟩ := h2 j ej' hj'
        exact ⟨by rw [i1]; exact l1, by rw [i2]; exact l2, fun p hp => l3 p (by rw [← i5]; exact hp)⟩
      · obtain ⟨ej', hj', -, -, -, i4, -⟩ := hsl j ej hj
        rw [hpk, hv]; exact h5 ⟨j, ej', hj', by rw [← i4]; exact hb⟩
      · obtain ⟨ej', hj', -, -, -, i4, i5⟩ := hsl j ej hj
        exact h6 j ej' p hj' (by rw [← i4]; exact hbd') (by rw [← i5]; exact hsa)
      · obtain ⟨ej', hj', -, -, i3, -, -⟩ := hsl j ej hj
        obtain ⟨⟨v, hvv, hT⟩, hP⟩ := h8 j ej' hj'
        exact ⟨⟨v, by rw [i3]; exact hvv, hT⟩, by rw [hpk]; exact hP⟩
      · rw [hsh, hbd]; exact h9
    · exact hI
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **Showings keep the invariant of game B.** -/
theorem invB2_show (a : Rho × Mat) (o₀ : S.Off) {q n : ℕ} {w : W} {T : Tb} (k : ℕ) (g : ZMod 512)
    (hI : InvB2 S a q n w T) :
    ∀ r ∈ (lawWith roH (host S a o₀ true true false none (.show k g) w) T).support, InvB2 S a q n r.1.2 r.2 := by
  intro r hr
  rcases ht : w.t with _ | t
  · simp only [host, showing, ht, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hI
  rcases hs : w.slots k with _ | e0
  swap
  · simp only [host, showing, ht, hs, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hI
  by_cases hk : k < S.cap
  swap
  · simp only [host, showing, ht, hs, if_neg hk, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hI
  rw [show_lawB a o₀ g ht hs hk] at hr
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨d, -, y, -, r1, hr1, hD, -, v, -, r2, hr2, rfl⟩ := hr
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩ := hI
  set pk := (PK.of a t).encode with hpkdef
  set e := slotB a o₀ g d y r1.1 hD v with hedef
  have lpk : pk.length = 1952 := PK.length_encode _
  have hpkOf : pkOf a w = pk := by simp [pkOf, ht, hpkdef]
  have hpkOf' : pkOf a { w with slots := update w.slots k (some e) } = pk := by simp [pkOf, ht, hpkdef]
  have hT1 : r1.2 = update T pk (some r1.1) := mem_roH hr1
  have hT2 : r2.2 = update r1.2 (take 48 v) (some r2.1) := mem_roH hr2
  have keep : ∀ z, T z ≠ none → r2.2 z = T z := fun z hz => by
    rw [roH_keep hr2 z (by rw [roH_keep hr1 z hz]; exact hz), roH_keep hr1 z hz]
  have hpk2 : r2.2 pk ≠ none := by
    rw [roH_keep hr2 pk (by rw [hT1, update_self]; simp), hT1, update_self]; simp
  have hct2 : r2.2 (take 48 v) = some r2.1 := by rw [hT2, update_self]
  have hH := hides_newslot hs e
  have hsl : ∀ j ej, (update w.slots k (some e)) j = some ej → (j = k ∧ ej = e) ∨ (j ≠ k ∧ w.slots j = some ej) :=
    fun j ej hj => by
      by_cases c : j = k
      · subst c; simp at hj; exact .inl ⟨rfl, hj.symm⟩
      · simp only [update_of_ne c] at hj; exact .inr ⟨c, hj⟩
  have hidL : ∀ z, ({ w with slots := update w.slots k (some e) } : W).Hides z → z.length = 129 ∨ z.length = 832 :=
    fun z hz => by
      rcases (hH z).1 hz with ⟨j, ej, hj, hz'⟩ | hz' | hz'
      · obtain ⟨l1, l2, -⟩ := h2 j ej hj; rcases hz' with rfl | rfl
        · exact .inl l1
        · exact .inr l2
      · rw [hz']; exact .inl (length_inp _ _)
      · rw [hz']; exact .inr (length_pt _ _)
  refine ⟨⟨fun j hj => ?_, fun j ej hj => ?_, h3, fun z hz => (hH z).2 (.inl (h4 z hz)), fun hb => ?_,
    fun j ej p hj hbd hsa => ?_, fun h => by simp [ht] at h⟩, fun j ej hj => ?_, ?_⟩
  · by_cases c : j = k
    · subst c; exact hk
    · exact h1 j (by simpa [update_of_ne c] using hj)
  · rcases hsl j ej hj with ⟨rfl, rfl⟩ | ⟨-, hj'⟩
    · exact ⟨length_inp _ _, length_pt _ _, fun p hp => by simp [hedef, slotB] at hp⟩
    · exact h2 j ej hj'
  · rw [hpkOf']
    have htab : w.table pk = none := by by_contra c; have := h3 _ c; rw [lpk] at this; omega
    have hnh : ¬ ({ w with slots := update w.slots k (some e) } : W).Hides pk := fun c => by
      rcases hidL _ c with l | l <;> rw [lpk] at l <;> omega
    simp only [view, htab, if_neg hnh]; exact hpk2
  · rcases hsl j ej hj with ⟨rfl, rfl⟩ | ⟨-, hj'⟩
    · simp [hedef, slotB] at hbd
    · exact h6 j ej p hj' hbd hsa
  · rcases hsl j ej hj with ⟨rfl, rfl⟩ | ⟨-, hj'⟩
    · exact ⟨⟨v, rfl, by rw [hct2]; simp⟩, by rw [hpkOf']; exact hpk2⟩
    · obtain ⟨⟨vj, hvj, hTj⟩, hP⟩ := h8 j ej hj'
      exact ⟨⟨vj, hvj, by rw [keep _ hTj]; exact hTj⟩, by rw [hpkOf']; exact hpk2⟩
  · rw [nShown_add hs hk, nBound_same hs _ rfl]
    have hsub : Seen { w with slots := update w.slots k (some e) } r2.2 ⊆ insert (take 48 v) (insert pk (Seen w T)) := by
      rintro z (hz | hz | hz)
      · rw [hT2, hT1] at hz
        by_cases c1 : z = take 48 v
        · exact .inl c1
        · rw [update_of_ne c1] at hz
          by_cases c2 : z = pk
          · exact .inr (.inl c2)
          · rw [update_of_ne c2] at hz; exact .inr (.inr (.inl hz))
      · exact .inr (.inr (.inr (.inl hz)))
      · exact .inr (.inr (.inr (.inr hz)))
    have hn := nShown_lt hs hk
    refine le_trans ?_ h9
    obtain ⟨m, hm1, hm⟩ : ∃ m, S.cap - (nShown S w + 1) = m ∧ S.cap - nShown S w = m + 1 := ⟨_, rfl, by omega⟩
    rw [hm1, hm]
    have e2 : (Seen { w with slots := update w.slots k (some e) } r2.2).encard ≤ (Seen w T).encard + 2 := by
      refine (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans ?_)
      calc (insert pk (Seen w T)).encard + 1 ≤ ((Seen w T).encard + 1) + 1 := by
            gcongr; exact Set.encard_insert_le _ _
        _ = (Seen w T).encard + 2 := by ring
    calc _ ≤ ((Seen w T).encard + 2) + n + 2 * (m : ℕ∞) + 4 * ((S.cap - nBound S w : ℕ) : ℕ∞) := by gcongr
      _ = (Seen w T).encard + n + 2 * ((m + 1 : ℕ) : ℕ∞) + 4 * ((S.cap - nBound S w : ℕ) : ℕ∞) := by push_cast; ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **Bindings keep the invariant of game B.** -/
theorem invB2_bind (a : Rho × Mat) (o₀ : S.Off) {q n : ℕ} {w : W} {T : Tb} (k : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16))
    (hI : InvB2 S a q n w T) :
    ∀ r ∈ (lawWith roH (host S a o₀ true true false none (.bind k msg w1) w) T).support, InvB2 S a q n r.1.2 r.2 := by
  intro r hr
  rw [hostB_bind_eq] at hr
  rcases ht : w.t with _ | t
  · simp only [host, common, ht, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hI
  rcases hs : w.slots k with _ | e
  · simp only [host, common, ht, hs, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hI
  rcases hb : e.bound with _ | bb
  swap
  · simp only [host, common, ht, hs, hb, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hI
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩ := hI
  have hk : k < S.cap := h1 k (by simp [hs])
  obtain ⟨⟨v, hvv, hct⟩, hpkT⟩ := h8 k e hs
  rw [bind_law a o₀ msg w1 ht hs hb] at hr
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨salt, -, r1, hr1, r2, hr2, v', hv', r3, hr3, rfl⟩ := hr
  have hvv' : v = v' := by unfold vdist at hv'; rw [hvv, PMF.mem_support_pure_iff] at hv'; exact hv'.symm
  subst hvv'
  set pk := (PK.of a t).encode with hpkdef
  set pt := take 64 r2.1.1 ++ w1Encode w1 with hpt
  have lpk : pk.length = 1952 := PK.length_encode _
  have lpt : pt.length = 832 := length_pt _ _
  have hpkOf : pkOf a w = pk := by simp [pkOf, ht, hpkdef]
  rw [hpkOf] at hpkT
  obtain ⟨s1, t1, tt1, -, -, k1, -⟩ := look_support' hr1
  obtain ⟨s2, t2, tt2, -, -, k2, -⟩ := look_support' hr2
  have hs2 : r2.1.2.slots = w.slots := s2.trans s1
  have ht2 : r2.1.2.table = w.table := t2.trans t1
  have htt : r2.1.2.t = w.t := tt2.trans tt1
  have keep2 : ∀ z, T z ≠ none → r2.2 z = T z := fun z hz => by rw [k2 z (by rw [k1 z hz]; exact hz), k1 z hz]
  have keep3 : ∀ z, T z ≠ none → r3.2 z = T z := fun z hz => by
    rw [roH_keep hr3 z (by rw [keep2 z hz]; exact hz), keep2 z hz]
  have hr3' : r3.2 = r2.2 := by
    rw [mem_roH hr3]
    obtain ⟨u0, hu0⟩ := Option.ne_none_iff_exists'.1 hct
    have hu2 : r2.2 (take 48 v) = some u0 := by rw [keep2 _ hct, hu0]
    rw [roH_some hu2, PMF.mem_support_pure_iff] at hr3; rw [hr3]; exact update_eq_self_iff.2 hu2.symm
  have hown2 : ∀ z, r2.1.2.own z ≠ none → r2.1.2.Hides z := own_look hr2 (own_look hr1 h4)
  have hH2 : ∀ z, r2.1.2.Hides z ↔ w.Hides z := hides_of_slots hs2
  -- the slots after the binding
  have hsl : ∀ j ej, (boundD r2.1.2 k e msg w1 salt r2.1.1 v r3.1).slots j = some ej →
      (j = k ∧ ej = ⟨e.y, e.g, e.inp, e.pt, e.muD, e.hD, some v, some r3.1, some (msg, salt), some pt, e.answered⟩) ∨
      (j ≠ k ∧ w.slots j = some ej) := fun j ej hj => by
    simp only [boundD] at hj
    by_cases c : j = k
    · subst c; simp at hj; exact .inl ⟨rfl, hj.symm⟩
    · simp only [update_of_ne c, hs2] at hj; exact .inr ⟨c, hj⟩
  have hHf : ∀ z, (boundD r2.1.2 k e msg w1 salt r2.1.1 v r3.1).Hides z ↔ w.Hides z := by
    intro z
    have := hides_update_same (w := ⟨r2.1.2.s, r2.1.2.t, r2.1.2.r, update r2.1.2.table pt (some v), r2.1.2.own,
      r2.1.2.slots⟩) (we := e)
      (we' := ⟨e.y, e.g, e.inp, e.pt, e.muD, e.hD, some v, some r3.1, some (msg, salt), some pt, e.answered⟩)
      (k := k) (by show r2.1.2.slots k = some e; rw [hs2]; exact hs) rfl rfl z
    exact this.trans (hH2 z)
  have hidL : ∀ z, w.Hides z → z.length = 129 ∨ z.length = 832 := fun z ⟨j, ej, hj, hz⟩ => by
    obtain ⟨l1, l2, -⟩ := h2 j ej hj; rcases hz with rfl | rfl
    · exact .inl l1
    · exact .inr l2
  have hpkf : pkOf a (boundD r2.1.2 k e msg w1 salt r2.1.1 v r3.1) = pk := by simp [pkOf, boundD, htt, ht, hpkdef]
  refine ⟨⟨fun j hj => ?_, fun j ej hj => ?_, fun x hx => ?_, fun z hz => ?_, fun hbd' => ?_,
    fun j ej p hj hbd' hsa => ?_, fun h => by simp [boundD, htt, ht] at h⟩, fun j ej hj => ?_, ?_⟩
  · by_cases c : j = k
    · subst c; exact hk
    · exact h1 j (by simpa [boundD, update_of_ne c, hs2] using hj)
  · rcases hsl j ej hj with ⟨rfl, rfl⟩ | ⟨-, hj'⟩
    · obtain ⟨l1, l2, -⟩ := h2 j e hs
      exact ⟨l1, l2, fun p hp => by simp at hp; rw [← hp]; exact lpt⟩
    · exact h2 j ej hj'
  · simp only [boundD] at hx
    by_cases c : x = pt
    · rw [c]; exact lpt
    · rw [update_of_ne c, ht2] at hx; exact h3 x hx
  · exact (hHf z).2 ((hH2 z).1 (hown2 z (by simpa [boundD] using hz)))
  · rw [hpkf]
    have htab : (boundD r2.1.2 k e msg w1 salt r2.1.1 v r3.1).table pk = none := by
      simp only [boundD]
      have : pk ≠ pt := fun c => by have := congrArg List.length c; rw [lpk, lpt] at this; omega
      rw [update_of_ne this, ht2]
      by_contra c; have := h3 _ c; rw [lpk] at this; omega
    have hnh : ¬ (boundD r2.1.2 k e msg w1 salt r2.1.1 v r3.1).Hides pk := fun c => by
      rcases hidL _ ((hHf pk).1 c) with l | l <;> rw [lpk] at l <;> omega
    have key : ∀ (b : W) (U : Tb) (x : Bytes), b.table x = none → ¬ b.Hides x → view b U x = U x :=
      fun b U x h h' => by simp only [view, h, if_neg h']
    rw [key _ _ _ htab hnh, keep3 _ hpkT]; exact hpkT
  · simp only [boundD]
    rcases hsl j ej hj with ⟨rfl, rfl⟩ | ⟨-, hj'⟩
    · simp at hsa; rw [← hsa, hpt]; simp
    · by_cases c : p = pt
      · rw [c, hpt]; simp
      · rw [update_of_ne c, ht2]; exact h6 j ej p hj' hbd' hsa
  · rw [hpkf]
    rcases hsl j ej hj with ⟨rfl, rfl⟩ | ⟨-, hj'⟩
    · exact ⟨⟨v, rfl, by rw [keep3 _ hct]; exact hct⟩, by rw [keep3 _ hpkT]; exact hpkT⟩
    · obtain ⟨⟨vj, hvj, hTj⟩, -⟩ := h8 j ej hj'
      exact ⟨⟨vj, hvj, by rw [keep3 _ hTj]; exact hTj⟩, by rw [keep3 _ hpkT]; exact hpkT⟩
  · rw [nShown_boundD hs hs2, nBound_boundD hs hb hk hs2]
    have hn := nBound_lt hs hb hk
    have hsub : Seen (boundD r2.1.2 k e msg w1 salt r2.1.1 v r3.1) r3.2 ⊆
        insert pt (insert (take 64 r1.1.1 ++ formatted salt msg) (insert pk (insert pk (Seen w T)))) := by
      rw [hr3']
      rintro z (hz | hz | hz)
      · rcases (look_support' hr2).2.2.2.1 z hz with c | c
        · rcases (look_support' hr1).2.2.2.1 z c with c' | c'
          · exact .inr (.inr (.inr (.inr (.inl c'))))
          · exact .inr (.inr (.inl c'))
        · exact .inr (.inl c)
      · simp only [boundD] at hz
        rcases (look_support' hr2).2.2.2.2.1 z hz with c | c
        · rcases (look_support' hr1).2.2.2.2.1 z c with c' | c'
          · exact .inr (.inr (.inr (.inr (.inr (.inl c')))))
          · exact .inr (.inr (.inl c'))
        · exact .inr (.inl c)
      · simp only [boundD] at hz
        by_cases c : z = pt
        · exact .inl c
        · rw [update_of_ne c, ht2] at hz; exact .inr (.inr (.inr (.inr (.inr (.inr hz)))))
    refine le_trans ?_ h9
    obtain ⟨m, hm1, hm⟩ : ∃ m, S.cap - (nBound S w + 1) = m ∧ S.cap - nBound S w = m + 1 := ⟨_, rfl, by omega⟩
    rw [hm1, hm]
    have e4 := (Set.encard_le_encard hsub).trans (encard_insert4 _ _ _ _ _)
    calc _ ≤ ((Seen w T).encard + 4) + n + 2 * ((S.cap - nShown S w : ℕ) : ℕ∞) + 4 * (m : ℕ∞) := by gcongr
      _ = (Seen w T).encard + n + 2 * ((S.cap - nShown S w : ℕ) : ℕ∞) + 4 * ((m + 1 : ℕ) : ℕ∞) := by push_cast; ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem bad13_start (a : Rho × Mat) (s : Pair) : ¬ Bad13 a (W.start s) (fun _ => none) := by
  rintro (hB | ⟨x, vx, hv, -⟩ | ⟨k, ek, vk, m, em, hk, -⟩)
  · rcases hB with ⟨k, e, h, -⟩ | ⟨j, k, ej, ek, -, h, -⟩ | ⟨k, e, pt, h, -⟩ <;> simp [W.start] at h
  · simp [view, W.start, W.Hides] at hv
  · simp [W.start] at hk

/-- The potential of game B: all bad states but the budget's, and the budget's. -/
def PsiB (S : Signer) (a : Rho × Mat) (δs δb δL : ℝ≥0∞) (u : W × Tb) : ℝ≥0∞ :=
  Psi13 S a δs δb u.1 u.2 + PsiL S δL u.1 u.2

theorem psiB_step (a : Rho × Mat) (o₀ : S.Off) {q n : ℕ} (x : Move S.X S.Off) {w : W} {T : Tb}
    (hI : InvB2 S a q n w T) {δs δb δL : ℝ≥0∞} (hs : dS13 S (q + 6 * S.cap) ≤ δs) (hb : dB13 S (q + 6 * S.cap) ≤ δb)
    (hL : ((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 ≤ δL) :
    mean (under roH (host S a o₀ true true false none) x (w, T)) (fun r => PsiB S a δs δb δL r.2) ≤
      PsiB S a δs δb δL (w, T) + (Move.isHash x).toNat * (((2 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) := by
  have hseen := hI.seen
  obtain ⟨hsh, hsb, -⟩ := hI
  have hsb' : ∀ k e, w.slots k = some e → ∃ v, e.v = some v ∧ T (take 48 v) ≠ none := fun k e h => (hsb k e h).1
  have hdom : (Tab.dom T).encard ≤ (q + 6 * S.cap : ℕ) := (Set.encard_le_encard (dom_sub_seen w T)).trans hseen
  unfold under PsiB
  rw [mean_map]
  simp only [mean_add]
  cases x with
  | hash y =>
    simp only [Move.isHash, Bool.toNat_true, Nat.cast_one, one_mul]
    have h1 := psi13_hash a y hsh.1 hsh.2.2.2.2.2.1 hsh.2.2.2.2.1 δs δb (T := T)
    have h2 := psiL_other a o₀ (.hash y) (fun k g => by simp) hsb' δL (T := T)
    calc _ ≤ (Psi13 S a δs δb w T + ((2 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) + PsiL S δL w T := add_le_add h1 h2
      _ = _ := by ring
  | key r o =>
    simp only [Move.isHash, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
    exact add_le_add (psi13_key a o₀ r o hsh.2.2.2.2.2.2 δs δb) (psiL_other a o₀ (.key r o) (fun k g => by simp) hsb' δL)
  | answer k =>
    simp only [Move.isHash, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
    exact add_le_add (psi13_answer a o₀ k δs δb) (psiL_other a o₀ (.answer k) (fun k g => by simp) hsb' δL)
  | «show» k g =>
    simp only [Move.isHash, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
    exact add_le_add (psi13_show a o₀ k g hsh _ hseen hs) (lam_show a o₀ k g hsb' _ hdom hL)
  | bind k msg w1 =>
    simp only [Move.isHash, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
    exact add_le_add (psi13_bind a o₀ k msg w1 hsh hsb _ hseen hb)
      (psiL_other a o₀ (.bind k msg w1) (fun k g => by simp) hsb' δL)
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **The chance that game B ends in a bad state or a clash**, with `M = q + 6 cap`: at most the chance that fresh
challenges exceed the budget, `cap` times the chances per showing and binding, and `q` times the chance per call. -/
theorem badB_le (o₀ : S.Off) (𝒜 : Adversary S) (q : ℕ) (hq : ∀ a, (𝒜 a).Calls Move.isHash q) :
    badB o₀ 𝒜 ≤ ENNReal.ofReal (overBudget S) + S.cap * (dS13 S (q + 6 * S.cap) + dB13 S (q + 6 * S.cap) +
      ((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384) + q * (((2 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) := by
  set δs := dS13 S (q + 6 * S.cap)
  set δb := dB13 S (q + 6 * S.cap)
  set δL : ℝ≥0∞ := ((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384
  unfold badB
  refine mean_le _ fun a _ => mean_le _ fun s _ => ?_
  have key := mean_lawWith_le_calls (h := under roH (host S a o₀ true true false none))
    (Ψ := PsiB S a δs δb δL) (δ := ((2 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) (Inv := fun n u => InvB2 S a q n u.1 u.2)
    (c := Move.isHash) (o := Move.isHash) ?hi ?hh (hq a).law (hq a).law (s := (W.start s, fun _ => none))
    (invB2_start a q s)
  case hi =>
    intro x u n hc hI r hr
    rw [under, PMF.mem_support_map_iff] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    obtain ⟨w, T⟩ := u
    cases x with
    | hash y =>
      simp only [Move.isHash, Bool.toNat_true] at hc ⊢
      exact invB2_hash a y hc hI r0 hr0
    | key r1 o => exact invB2_key a o₀ r1 o hI r0 hr0
    | answer k => exact invB2_answer a o₀ k hI r0 hr0
    | «show» k g => exact invB2_show a o₀ k g hI r0 hr0
    | bind k msg w1 => exact invB2_bind a o₀ k msg w1 hI r0 hr0
  case hh =>
    intro x u n _ hI
    obtain ⟨w, T⟩ := u
    exact psiB_step a o₀ x hI le_rfl le_rfl le_rfl
  have hend := lawWith_inv_calls (h := under roH (host S a o₀ true true false none)) (o := Move.isHash)
    (Inv := fun n u => InvB2 S a q n u.1 u.2) ?hi2 (hq a).law (s := (W.start s, fun _ => none)) (invB2_start a q s)
  case hi2 =>
    intro x u n hc hI r hr
    rw [under, PMF.mem_support_map_iff] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    obtain ⟨w, T⟩ := u
    cases x with
    | hash y =>
      simp only [Move.isHash, Bool.toNat_true] at hc ⊢
      exact invB2_hash a y hc hI r0 hr0
    | key r1 o => exact invB2_key a o₀ r1 o hI r0 hr0
    | answer k => exact invB2_answer a o₀ k hI r0 hr0
    | «show» k g => exact invB2_show a o₀ k g hI r0 hr0
    | bind k msg w1 => exact invB2_bind a o₀ k msg w1 hI r0 hr0
  refine le_trans (mean_mono _ fun r hr => ?_) (key.trans ?_)
  · obtain ⟨m, hm⟩ := hend r hr
    show ind (BadB (S := S) r.2.1 r.2.2 ∨ ClashB a r.2.1 r.2.2) ≤ PsiB S a δs δb δL r.2
    unfold PsiB Psi13 PsiL
    calc ind (BadB (S := S) r.2.1 r.2.2 ∨ ClashB a r.2.1 r.2.2) ≤ ind (Bad13 a r.2.1 r.2.2) + ind (B3 (S := S) r.2.1 r.2.2) := by
          refine (ind_mono fun h => ?_).trans (ind_or_le _ _)
          rcases h with h | h
          · rcases badB_split h with h' | h'
            · exact .inl (.inl h')
            · exact .inr h'
          · exact .inl (.inr (.inl h))
      _ ≤ ind (Bad13 a r.2.1 r.2.2) + Lam S r.2.1 r.2.2 := by gcongr; exact ind_B3_le hm.1.1
      _ ≤ _ := by
          calc ind (Bad13 a r.2.1 r.2.2) + Lam S r.2.1 r.2.2
              ≤ (ind (Bad13 a r.2.1 r.2.2) + ((S.cap - nShown S r.2.1 : ℕ) : ℝ≥0∞) * δs +
                  ((S.cap - nBound S r.2.1 : ℕ) : ℝ≥0∞) * δb) +
                (Lam S r.2.1 r.2.2 + ((S.cap - nShown S r.2.1 : ℕ) : ℝ≥0∞) * δL) := by
                gcongr <;> [exact le_add_right le_self_add; exact le_self_add]
            _ = _ := rfl
  · unfold PsiB Psi13 PsiL
    simp only
    rw [ind_neg (bad13_start a s), lam_start]
    have h1 : nShown S (W.start s) = 0 := by simp [nShown, W.start]
    have h2 : nBound S (W.start s) = 0 := by simp [nBound, W.start]
    rw [h1, h2]
    simp only [Nat.sub_zero, zero_add]
    exact le_of_eq (by ring)
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem k_div_512_le (k N : ℕ) (hk : k ≤ 2 ^ 128) : (k : ℝ≥0∞) * ((N : ℝ≥0∞) / 2 ^ 512) ≤ (N : ℝ≥0∞) / 2 ^ 384 := by
  rw [show (2 : ℝ≥0∞) ^ 512 = 2 ^ 384 * 2 ^ 128 by rw [← pow_add], ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (by simp) (by simp)]
  have h3 : (k : ℝ≥0∞) * (2 ^ 128)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]; exact_mod_cast hk
  calc (k : ℝ≥0∞) * ((2 ^ 384)⁻¹ * (2 ^ 128)⁻¹ * (N : ℝ≥0∞)) = (2 ^ 384)⁻¹ * (N : ℝ≥0∞) * ((k : ℝ≥0∞) * (2 ^ 128)⁻¹) := by
        ring
    _ ≤ (2 ^ 384)⁻¹ * (N : ℝ≥0∞) * 1 := by gcongr
    _ = (2 ^ 384)⁻¹ * (N : ℝ≥0∞) := mul_one _

/-- **(2b).** The chance that game B ends in a bad state or a clash, in the units of the core statement: at most
`overBudget + 3 cap N / 2^384 + N^2 / 2^512` with `N = q + 9 cap + 16`. -/
theorem badB_le_small3 (o₀ : S.Off) (𝒜 : Adversary S) (q : ℕ) (hq : ∀ a, (𝒜 a).Calls Move.isHash q) :
    badB o₀ 𝒜 ≤ ENNReal.ofReal (overBudget S + 3 * S.cap * (q + 9 * S.cap + 16) / 2 ^ 384 +
      (q + 9 * S.cap + 16) ^ 2 / 2 ^ 512) := by
  refine (badB_le o₀ 𝒜 q hq).trans ?_
  set N : ℕ := q + 9 * S.cap + 16 with hN
  have hN' : ((q : ℝ) + 9 * S.cap + 16) = (N : ℝ) := by rw [hN]; push_cast; ring
  have hob : 0 ≤ overBudget S := by unfold overBudget; exact ENNReal.toReal_nonneg
  rw [show (3 : ℝ) * S.cap * (q + 9 * S.cap + 16) / 2 ^ 384 = ((3 * S.cap * N : ℕ) : ℝ) / 2 ^ 384 by
      push_cast; rw [← hN'],
    show ((q : ℝ) + 9 * S.cap + 16) ^ 2 / 2 ^ 512 = ((N * N : ℕ) : ℝ) / 2 ^ 512 by push_cast; rw [← hN']; ring]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hob (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [add_assoc (ENNReal.ofReal (overBudget S)), add_assoc (ENNReal.ofReal (overBudget S))]
  apply add_le_add le_rfl
  have le1 : ∀ k : ℕ, k ≤ N → ((k : ℕ) : ℝ≥0∞) / 2 ^ 512 ≤ (N : ℝ≥0∞) / 2 ^ 512 := fun k hk => by gcongr
  have le2 : ∀ k : ℕ, k ≤ N → ((k : ℕ) : ℝ≥0∞) / 2 ^ 384 ≤ (N : ℝ≥0∞) / 2 ^ 384 := fun k hk => by gcongr
  have hdS : dS13 S (q + 6 * S.cap) ≤ 6 * ((N : ℝ≥0∞) / 2 ^ 512) := by
    unfold dS13
    calc _ ≤ 2 * ((N : ℝ≥0∞) / 2 ^ 512) + (N : ℝ≥0∞) / 2 ^ 512 + 2 * ((N : ℝ≥0∞) / 2 ^ 512) +
          (N : ℝ≥0∞) / 2 ^ 512 := by
          gcongr
          · rw [hN]; omega
          · rw [hN]; omega
          · rw [hN]; omega
          · rw [hN]; omega
      _ = 6 * ((N : ℝ≥0∞) / 2 ^ 512) := by ring
  have hdB : dB13 S (q + 6 * S.cap) ≤ (N : ℝ≥0∞) / 2 ^ 384 + 2 * ((N : ℝ≥0∞) / 2 ^ 512) := by
    unfold dB13
    calc _ ≤ (N : ℝ≥0∞) / 2 ^ 384 + (N : ℝ≥0∞) / 2 ^ 512 + (N : ℝ≥0∞) / 2 ^ 512 := by
          gcongr
          · rw [hN]; omega
          · rw [hN]; omega
          · rw [hN]; omega
      _ = _ := by ring
  have hL : ((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 ≤ (N : ℝ≥0∞) / 2 ^ 384 := le2 _ (by rw [hN]; omega)
  have h8 := k_div_512_le 8 N (by norm_num)
  calc (S.cap : ℝ≥0∞) * (dS13 S (q + 6 * S.cap) + dB13 S (q + 6 * S.cap) +
          ((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384) + (q : ℝ≥0∞) * (((2 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512)
      ≤ (S.cap : ℝ≥0∞) * (6 * ((N : ℝ≥0∞) / 2 ^ 512) + ((N : ℝ≥0∞) / 2 ^ 384 + 2 * ((N : ℝ≥0∞) / 2 ^ 512)) +
          (N : ℝ≥0∞) / 2 ^ 384) + (N : ℝ≥0∞) * ((N : ℝ≥0∞) / 2 ^ 512) := by
        gcongr
        · exact_mod_cast (by omega : q ≤ N)
        · rw [hN]; omega
    _ = (S.cap : ℝ≥0∞) * (2 * ((N : ℝ≥0∞) / 2 ^ 384) + (8 : ℕ) * ((N : ℝ≥0∞) / 2 ^ 512)) +
          (N : ℝ≥0∞) * ((N : ℝ≥0∞) / 2 ^ 512) := by push_cast; ring
    _ ≤ (S.cap : ℝ≥0∞) * (2 * ((N : ℝ≥0∞) / 2 ^ 384) + (N : ℝ≥0∞) / 2 ^ 384) +
          (N : ℝ≥0∞) * ((N : ℝ≥0∞) / 2 ^ 512) := by gcongr
    _ = ((3 * S.cap * N : ℕ) : ℝ≥0∞) / 2 ^ 384 + ((N * N : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
        push_cast; simp only [ENNReal.div_eq_inv_mul]; ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **(2b)**, with a looser constant: at most `overBudget + 11 cap N / 2^384 + N^2 / 2^512`. -/
theorem badB_le_small (o₀ : S.Off) (𝒜 : Adversary S) (q : ℕ) (hq : ∀ a, (𝒜 a).Calls Move.isHash q) :
    badB o₀ 𝒜 ≤ ENNReal.ofReal (overBudget S + 11 * S.cap * (q + 9 * S.cap + 16) / 2 ^ 384 +
      (q + 9 * S.cap + 16) ^ 2 / 2 ^ 512) := by
  refine (badB_le_small3 o₀ 𝒜 q hq).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  norm_num
end Freshet.Core.Games
