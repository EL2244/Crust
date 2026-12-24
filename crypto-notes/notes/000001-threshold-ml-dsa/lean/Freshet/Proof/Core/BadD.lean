import Freshet.Proof.Core.HopE
/-! # The chance that the game that draws `v` at binding meets a bad state

A bad state appears only when a slot is shown or bound: a new hidden point that `H` had answered, or a new salted point
that `H`, the reductions' own answers or another binding had. A shown slot's hidden points carry 64 fresh bytes; a binding's
salted point carries the first 64 bytes of a fresh value unless the fresh salt makes the digest input one already seen.
A potential that adds, for each slot not yet shown or bound, the chance of that step, does not rise in the mean, so the
chance of a bad end is at most its value at the start. -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The number of shown slots. -/
def nShown (S : Signer) (w : W) : ℕ := ((range S.cap).filter fun k => (w.slots k).isSome).card
/-- The number of bound slots. -/
def nBound (S : Signer) (w : W) : ℕ := ((range S.cap).filter fun k => ∃ e, w.slots k = some e ∧ e.bound.isSome).card

/-- The potential: a bad state, and for each slot not yet shown or bound the chance that its step turns bad. -/
def PsiD (S : Signer) (δs δb : ℝ≥0∞) (w : W) (T : Tb) : ℝ≥0∞ :=
  ind (BadD w T) + (S.cap - nShown S w : ℕ) * δs + (S.cap - nBound S w : ℕ) * δb

theorem nShown_le (w : W) : nShown S w ≤ S.cap := (card_filter_le _ _).trans (by simp)
theorem nBound_le (w : W) : nBound S w ≤ S.cap := (card_filter_le _ _).trans (by simp)

/-- The view's lookup: what it returns and how the state and the table change. -/
theorem look_support {w : W} {T : Tb} {y : Bytes} {r : (Out × W) × Tb} (hr : r ∈ (lawWith roH (look w y) T).support) :
    (r.1.2 = w ∧ r.2 = T) ∨
    (w.table y = none ∧ w.Hides y ∧ w.own y = none ∧ r.1.2 = { w with own := update w.own y (some r.1.1) } ∧ r.2 = T) ∨
    (w.table y = none ∧ ¬ w.Hides y ∧ T y = none ∧ r.1.2 = w ∧ r.2 = update T y (some r.1.1)) := by
  unfold look at hr
  rcases htab : w.table y with _ | v
  · rw [htab] at hr
    by_cases hh : w.Hides y
    · rw [if_pos hh] at hr
      rcases hown : w.own y with _ | v
      · rw [hown] at hr
        rw [lawWith_sample_seq] at hr
        simp only [lawWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
        obtain ⟨v, -, rfl⟩ := hr
        exact .inr (.inl ⟨rfl, hh, rfl, rfl, rfl⟩)
      · rw [hown] at hr
        simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr
        subst hr; exact .inl ⟨rfl, rfl⟩
    · rw [if_neg hh] at hr
      rw [lawWith_map, lawWith_call, PMF.mem_support_map_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      rcases hT : T y with _ | v
      · rw [roH_none hT, PMF.mem_support_map_iff] at hr0
        obtain ⟨v, -, rfl⟩ := hr0
        exact .inr (.inr ⟨rfl, hh, rfl, rfl, rfl⟩)
      · rw [roH_some hT, PMF.mem_support_pure_iff] at hr0
        subst hr0; exact .inl ⟨rfl, rfl⟩
  · rw [htab] at hr
    simp only [lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr; exact .inl ⟨rfl, rfl⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The new slot that game D shows. -/
def slotD (a : Rho × Mat) (o₀ : S.Off) (g : ZMod 512) (d : Fin 64 → Fin 256) (y : Pair) (h0 hD : Out) : WSlot :=
  ⟨y, g, take 64 h0 ++ ([1] ++ List.ofFn d), take 64 hD ++ w1Encode (S.point o₀ (S.form (image a.2 (rotP g y)))),
    take 64 hD, hD, none, none, none, none, false⟩

theorem show_law (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} {t : Vec 6 Fq} {k : ℕ} (g : ZMod 512)
    (ht : w.t = some t) (hs : w.slots k = none) (hk : k < S.cap) :
    lawWith roH (host S a o₀ false false false none (.show k g) w) T =
      (unif (Fin 64 → Fin 256)).bind fun d => S.nonce.bind fun y => (roH (PK.of a t).encode T).bind fun r =>
        (unif Out).map fun hD => ((some (S.form (image a.2 (rotP g y))),
          { w with slots := update w.slots k (some (slotD a o₀ g d y r.1 hD)) }), r.2) := by
  simp only [host, showing, ht, hs, if_pos hk, showPre, showPost, Bool.false_eq_true, if_false, LawfulMonad.bind_assoc,
    pure_bind, lawWith_pure, lawWith_seq, lawWith_sample, lawWith_call, PMF.bind_map, Function.comp_def]
  rfl
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- A uniform value of 64 bytes, put in a fixed place, lands in a set of at most `k` strings with chance at most
`k / 2^512`. -/
theorem mean_dig_place (pre post : Bytes) (D : Set Bytes) (k : ℕ) (hD : D.encard ≤ k) :
    mean (unif (Fin 64 → Fin 256)) (fun d => ind (pre ++ (post ++ List.ofFn d) ∈ D)) ≤ k / 2 ^ 512 := by
  have inj : Injective fun d : Fin 64 → Fin 256 => pre ++ (post ++ List.ofFn d) := fun d d' h => by
    simpa using List.ofFn_injective (List.append_cancel_left (List.append_cancel_left h))
  have hS : ((fun d : Fin 64 → Fin 256 => pre ++ (post ++ List.ofFn d)) ⁻¹' D).encard ≤ k := by
    rw [← inj.encard_image]
    exact (Set.encard_le_encard (Set.image_preimage_subset _ _)).trans hD
  have := mean_unif_set _ k hS
  rw [card_Dig] at this
  simpa using this

/-- The first 64 bytes of a uniform value, followed by a fixed string, land in a set of at most `k` strings with chance at
most `k / 2^512`. -/
theorem mean_take_place (post : Bytes) (D : Set Bytes) (k : ℕ) (hD : D.encard ≤ k) :
    mean (unif Out) (fun o => ind (take 64 o ++ post ∈ D)) ≤ k / 2 ^ 512 := by
  have inj : Injective fun s : Bytes => s ++ post := fun s s' h => List.append_cancel_right h
  have hS : ((fun s : Bytes => s ++ post) ⁻¹' D).encard ≤ k := by
    rw [← inj.encard_image]
    exact (Set.encard_le_encard (Set.image_preimage_subset _ _)).trans hD
  have := mean_take_set 64 (by norm_num) _ k hS
  simpa using this
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem nShown_add {w : W} {k : ℕ} (hs : w.slots k = none) (hk : k < S.cap) (e : WSlot) :
    nShown S { w with slots := update w.slots k (some e) } = nShown S w + 1 := by
  unfold nShown
  have : ((range S.cap).filter fun j => (update w.slots k (some e) j).isSome) =
      insert k ((range S.cap).filter fun j => (w.slots j).isSome) := by
    ext j; by_cases c : j = k
    · subst c; simp [hk]
    · simp [update_of_ne c, c]
  rw [this, card_insert_of_notMem (by simp [hs])]

theorem nBound_same {w : W} {k : ℕ} (hs : w.slots k = none) (e : WSlot) (he : e.bound = none) :
    nBound S { w with slots := update w.slots k (some e) } = nBound S w := by
  unfold nBound
  congr 1; ext j; by_cases c : j = k
  · subst c; simp [hs, he]
  · simp [update_of_ne c]

/-- A showing makes a bad state only at its new slot's hidden points. -/
theorem badD_show {w : W} {T T1 : Tb} {k : ℕ} (hs : w.slots k = none) (e : WSlot) (he : e.bound = none) (pk : Bytes)
    (hT1 : ∀ z, z ≠ pk → T1 z = T z)
    (hpk : ∀ j ej, w.slots j = some ej → ej.inp ≠ pk ∧ ej.pt ≠ pk ∧ ∀ p, ej.salted = some p → p ≠ pk)
    (hb : BadD { w with slots := update w.slots k (some e) } T1) : BadD w T ∨ T1 e.inp ≠ none ∨ T1 e.pt ≠ none := by
  obtain ⟨j, ej, hj, hc⟩ := hb
  by_cases c : j = k
  · subst c; simp at hj; subst hj
    rcases hc with c1 | c1 | ⟨p, hbd, -⟩
    · exact .inr (.inl c1)
    · exact .inr (.inr c1)
    · rw [he] at hbd; cases hbd
  · simp only [update_of_ne c] at hj
    obtain ⟨pi, pp, ps⟩ := hpk j ej hj
    refine .inl ⟨j, ej, hj, ?_⟩
    rcases hc with c1 | c1 | ⟨p, hbd, hsa, c1⟩
    · exact .inl (by rwa [hT1 _ pi] at c1)
    · exact .inr (.inl (by rwa [hT1 _ pp] at c1))
    · refine .inr (.inr ⟨p, hbd, hsa, ?_⟩)
      rcases c1 with c2 | c2 | ⟨i, ei, hi, hik, hbi, hsi⟩
      · exact .inl (by rwa [hT1 _ (ps p hsa)] at c2)
      · exact .inr (.inl c2)
      · by_cases ci : i = k
        · subst ci; simp at hik; subst hik; rw [he] at hbi; cases hbi
        · simp only [update_of_ne ci] at hik
          exact .inr (.inr ⟨i, ei, hi, hik, hbi, hsi⟩)
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal

theorem mem_roH {x : Bytes} {T : Tb} {r : Out × Tb} (hr : r ∈ (roH x T).support) : r.2 = update T x (some r.1) := by
  rcases h : T x with _ | v
  · rw [roH_none h, PMF.mem_support_map_iff] at hr
    obtain ⟨v, -, rfl⟩ := hr; rfl
  · rw [roH_some h, PMF.mem_support_pure_iff] at hr
    subst hr; exact (update_eq_self_iff.2 h.symm).symm
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem nShown_lt {w : W} {k : ℕ} (hs : w.slots k = none) (hk : k < S.cap) : nShown S w < S.cap := by
  unfold nShown
  calc ((range S.cap).filter fun j => (w.slots j).isSome).card < (range S.cap).card :=
        card_lt_card (filter_ssubset.2 ⟨k, by simp [hk], by simp [hs]⟩)
    _ = S.cap := card_range _

/-- **A showing does not raise the potential in the mean.** -/
theorem psiD_show (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} (k : ℕ) (g : ZMod 512)
    (hpk : ∀ t, w.t = some t → ∀ j ej, w.slots j = some ej →
      ej.inp ≠ (PK.of a t).encode ∧ ej.pt ≠ (PK.of a t).encode ∧ ∀ p, ej.salted = some p → p ≠ (PK.of a t).encode)
    (M : ℕ) (hsz : (Tab.dom T).encard ≤ M) {δs δb : ℝ≥0∞} (hδ : 2 * (((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) ≤ δs) :
    mean (lawWith roH (host S a o₀ false false false none (.show k g) w) T) (fun r => PsiD S δs δb r.1.2 r.2) ≤
      PsiD S δs δb w T := by
  rcases ht : w.t with _ | t
  · simp only [host, showing, ht, lawWith_pure, mean_pure]; exact le_rfl
  rcases hs : w.slots k with _ | e0
  swap
  · simp only [host, showing, ht, hs, lawWith_pure, mean_pure]; exact le_rfl
  by_cases hk : k < S.cap
  swap
  · simp only [host, showing, ht, hs, if_neg hk, lawWith_pure, mean_pure]; exact le_rfl
  rw [show_law a o₀ g ht hs hk]
  simp only [mean_bind, mean_map]
  set pk := (PK.of a t).encode with hpkdef
  set D1 : Set Bytes := insert pk (Tab.dom T) with hD1
  have hD1 : D1.encard ≤ (M + 1 : ℕ) := by
    rw [hD1]; refine (Set.encard_insert_le _ _).trans ?_; push_cast; gcongr
  have hn := nShown_lt hs hk
  -- the pointwise bound
  have pw : ∀ d y r, r ∈ (roH pk T).support → ∀ hD,
      PsiD S δs δb { w with slots := update w.slots k (some (slotD a o₀ g d y r.1 hD)) } r.2 ≤
        ind (BadD w T) + ind ((slotD a o₀ g d y r.1 hD).inp ∈ D1) + ind ((slotD a o₀ g d y r.1 hD).pt ∈ D1) +
          ((S.cap - nShown S w - 1 : ℕ) : ℝ≥0∞) * δs + ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb := by
    intro d y r hr hD
    have hT1 : r.2 = update T pk (some r.1) := mem_roH hr
    unfold PsiD
    rw [nShown_add hs hk, nBound_same hs _ rfl, show S.cap - (nShown S w + 1) = S.cap - nShown S w - 1 by omega]
    gcongr
    by_cases hb : BadD { w with slots := update w.slots k (some (slotD a o₀ g d y r.1 hD)) } r.2
    · rw [ind_pos hb]
      have mem : ∀ z, r.2 z ≠ none → z ∈ D1 := fun z hz => by
        rw [hT1] at hz
        by_cases c : z = pk
        · exact .inl c
        · exact .inr (by rwa [update_of_ne c] at hz)
      rcases badD_show hs _ rfl pk (fun z hz => by rw [hT1, update_of_ne hz]) (hpk t ht) hb with c | c | c
      · rw [ind_pos c, add_assoc]; exact le_self_add
      · rw [ind_pos (mem _ c)]; exact le_add_right (le_add_self)
      · rw [ind_pos (mem _ c)]; exact le_add_self
    · rw [ind_neg hb]; exact bot_le
  have step1 : ∀ d y, mean (roH pk T) (fun r => mean (unif Out) fun hD =>
      PsiD S δs δb { w with slots := update w.slots k (some (slotD a o₀ g d y r.1 hD)) } r.2) ≤
      mean (roH pk T) (fun r => mean (unif Out) fun hD =>
        ind (BadD w T) + ind ((slotD a o₀ g d y r.1 hD).inp ∈ D1) + ind ((slotD a o₀ g d y r.1 hD).pt ∈ D1) +
          ((S.cap - nShown S w - 1 : ℕ) : ℝ≥0∞) * δs + ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb) :=
    fun d y => mean_mono _ fun r hr => mean_mono _ fun hD _ => pw d y r hr hD
  refine (mean_mono _ fun d _ => mean_mono _ fun y _ => step1 d y).trans ?_
  simp only [mean_add, mean_const]
  have eInp : (mean (unif (Fin 64 → Fin 256)) fun d => mean S.nonce fun y => mean (roH pk T) fun r =>
      mean (unif Out) fun hD => ind ((slotD a o₀ g d y r.1 hD).inp ∈ D1)) ≤ ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    simp only [slotD, mean_const]
    rw [mean_comm (unif _) (roH pk T)]
    exact mean_le _ fun r _ => mean_dig_place _ [1] D1 (M + 1) hD1
  have ePt : (mean (unif (Fin 64 → Fin 256)) fun d => mean S.nonce fun y => mean (roH pk T) fun r =>
      mean (unif Out) fun hD => ind ((slotD a o₀ g d y r.1 hD).pt ∈ D1)) ≤ ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    simp only [slotD]
    exact mean_le _ fun d _ => mean_le _ fun y _ => mean_le _ fun r _ => mean_take_place _ D1 (M + 1) hD1
  calc _ ≤ ind (BadD w T) + ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
        ((S.cap - nShown S w - 1 : ℕ) : ℝ≥0∞) * δs + ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb := by gcongr
    _ ≤ PsiD S δs δb w T := by
      unfold PsiD
      obtain ⟨m, hm1, hm⟩ : ∃ m, S.cap - nShown S w - 1 = m ∧ S.cap - nShown S w = m + 1 := ⟨_, rfl, by omega⟩
      rw [hm1, hm]
      calc ind (BadD w T) + ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
            (m : ℝ≥0∞) * δs + ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb
          = ind (BadD w T) + ((m : ℝ≥0∞) * δs + 2 * (((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512)) +
              ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb := by ring
        _ ≤ ind (BadD w T) + ((m : ℝ≥0∞) * δs + δs) + ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb := by gcongr
        _ = ind (BadD w T) + ((m + 1 : ℕ) : ℝ≥0∞) * δs + ((S.cap - nBound S w : ℕ) : ℝ≥0∞) * δb := by
          push_cast; ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The state after a binding in game D. -/
def boundD (st2 : W) (k : ℕ) (e : WSlot) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (salt : Salt) (hX v u : Out) : W :=
  ⟨st2.s, st2.t, st2.r, update st2.table (take 64 hX ++ w1Encode w1) (some v), st2.own,
    update st2.slots k (some ⟨e.y, e.g, e.inp, e.pt, e.muD, e.hD, some v, some u, some (msg, salt),
      some (take 64 hX ++ w1Encode w1), e.answered⟩)⟩

/-- The value that a binding in game D uses: the slot's own, or a fresh one. -/
def vdist (e : WSlot) : PMF Out := match e.v with
  | some v => PMF.pure v
  | none => unif Out

theorem bind_law (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} {t : Vec 6 Fq} {k : ℕ} {e : WSlot} (msg : Bytes)
    (w1 : Vec 6 (ZMod 16)) (ht : w.t = some t) (hs : w.slots k = some e) (hb : e.bound = none) :
    lawWith roH (host S a o₀ false false false none (.bind k msg w1) w) T =
      (unif Salt).bind fun salt => (lawWith roH (look w (PK.of a t).encode) T).bind fun r1 =>
        (lawWith roH (look r1.1.2 (take 64 r1.1.1 ++ formatted salt msg)) r1.2).bind fun r2 =>
          (vdist e).bind fun v =>
            (roH (take 48 v) r2.2).map fun r3 =>
              ((some salt, boundD r2.1.2 k e msg w1 salt r2.1.1 v r3.1), r3.2) := by
  rcases hv : e.v with _ | v0
  · simp only [host, common, ht, hs, hb, hv, vdist, fresh, Bool.and_false, Bool.not_false, bindPre, bindPost, if_true,
      LawfulMonad.bind_assoc, pure_bind, lawWith_seq, lawWith_sample, lawWith_call, lawWith_pure, PMF.bind_map,
      Function.comp_def, lawWith_map]
    rfl
  · simp only [host, common, ht, hs, hb, hv, vdist, Bool.and_false, Bool.not_false, bindPre, bindPost, if_true,
      LawfulMonad.bind_assoc, pure_bind, lawWith_seq, lawWith_sample, lawWith_call, lawWith_pure, PMF.bind_map,
      Function.comp_def, lawWith_map, PMF.pure_bind]
    rfl
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The lengths of a slot's points. -/
def LenOK (w : W) : Prop :=
  ∀ k e, w.slots k = some e → e.inp.length = 129 ∧ e.pt.length = 832 ∧ ∀ p, e.salted = some p → p.length = 832

/-- What the lookups of a binding do to the state and table: the same slots and written values, own answers added only at
hidden points that are not written, and `H` answered only at points that are neither written nor hidden. -/
def LookStep (w w' : W) (T T' : Tb) : Prop :=
  w'.slots = w.slots ∧ w'.table = w.table ∧ w'.t = w.t ∧
  (∀ z, w'.own z ≠ none → w.own z ≠ none ∨ (w.table z = none ∧ w.Hides z)) ∧ (∀ z, w.own z ≠ none → w'.own z = w.own z) ∧
  (∀ z, T' z ≠ none → T z ≠ none ∨ (w.table z = none ∧ ¬ w.Hides z)) ∧ (∀ z, T z ≠ none → T' z = T z)

theorem lookStep_refl (w : W) (T : Tb) : LookStep w w T T :=
  ⟨rfl, rfl, rfl, fun z h => .inl h, fun _ _ => rfl, fun z h => .inl h, fun _ _ => rfl⟩

theorem lookStep_of_support {w : W} {T : Tb} {y : Bytes} {r : (Out × W) × Tb}
    (hr : r ∈ (lawWith roH (look w y) T).support) : LookStep w r.1.2 T r.2 := by
  rcases look_support hr with ⟨h1, h2⟩ | ⟨htab, hh, hown, h1, h2⟩ | ⟨htab, hh, hT, h1, h2⟩
  · rw [h1, h2]; exact lookStep_refl w T
  · rw [h1, h2]
    refine ⟨rfl, rfl, rfl, fun z hz => ?_, fun z hz => ?_, fun z h => .inl h, fun _ _ => rfl⟩
    · by_cases c : z = y
      · subst c; exact .inr ⟨htab, hh⟩
      · left; simpa [update_of_ne c] using hz
    · by_cases c : z = y
      · subst c; exact absurd hown hz
      · simp [update_of_ne c]
  · rw [h1, h2]
    refine ⟨rfl, rfl, rfl, fun z h => .inl h, fun _ _ => rfl, fun z hz => ?_, fun z hz => ?_⟩
    · by_cases c : z = y
      · subst c; exact .inr ⟨htab, hh⟩
      · left; simpa [update_of_ne c] using hz
    · by_cases c : z = y
      · subst c; exact absurd hT hz
      · simp [update_of_ne c]

theorem lookStep_trans {w1 w2 w3 : W} {T1 T2 T3 : Tb} (h1 : LookStep w1 w2 T1 T2) (h2 : LookStep w2 w3 T2 T3) :
    LookStep w1 w3 T1 T3 := by
  obtain ⟨s1, t1, tt1, o1, oo1, T1a, T1b⟩ := h1
  obtain ⟨s2, t2, tt2, o2, oo2, T2a, T2b⟩ := h2
  have hh : ∀ z, w2.Hides z ↔ w1.Hides z := hides_of_slots s1
  refine ⟨s2.trans s1, t2.trans t1, tt2.trans tt1, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rcases o2 z hz with c | ⟨c1, c2⟩
    · exact o1 z c
    · by_cases c3 : w1.own z ≠ none
      · exact .inl c3
      · exact .inr ⟨t1 ▸ c1, (hh z).1 c2⟩
  · rw [oo2 z (by rw [oo1 z hz]; exact hz), oo1 z hz]
  · rcases T2a z hz with c | ⟨c1, c2⟩
    · exact T1a z c
    · by_cases c3 : T1 z ≠ none
      · exact .inl c3
      · exact .inr ⟨t1 ▸ c1, fun c4 => c2 ((hh z).2 c4)⟩
  · rw [T2b z (by rw [T1b z hz]; exact hz), T1b z hz]

/-- A binding makes a bad state only at its new salted point. -/
theorem badD_bind_new {w st2 : W} {T T2 : Tb} {k : ℕ} {e : WSlot} (hs : w.slots k = some e) (hb : e.bound = none)
    (hL : LenOK w) (hsal : ∀ j ej p, w.slots j = some ej → ej.bound.isSome → ej.salted = some p → w.table p ≠ none)
    (hst : LookStep w st2 T T2) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (salt : Salt) (hX v u : Out)
    (hbad : BadD (boundD st2 k e msg w1 salt hX v u) (update T2 (take 48 v) (some u))) :
    BadD w T ∨ T2 (take 64 hX ++ w1Encode w1) ≠ none ∨ st2.own (take 64 hX ++ w1Encode w1) ≠ none ∨
      ∃ j ej, j ≠ k ∧ w.slots j = some ej ∧ ej.bound.isSome ∧ ej.salted = some (take 64 hX ++ w1Encode w1) := by
  obtain ⟨s2, t2, -, o2a, o2b, T2a, T2b⟩ := hst
  set pt := take 64 hX ++ w1Encode w1 with hpt
  set ct := take 48 v with hct
  have lct : ct.length = 48 := length_take48 _
  have ne_len : ∀ {x z : Bytes}, x.length ≠ z.length → x ≠ z := fun h c => h (by rw [c])
  have hTf : ∀ z, z.length ≠ 48 → update T2 ct (some u) z = T2 z := fun z hz => by
    rw [update_of_ne (ne_len (by rw [lct]; exact hz))]
  have hidT : ∀ z, w.Hides z → T2 z ≠ none → T z ≠ none := fun z hh hz => by
    rcases T2a z hz with c | ⟨-, c⟩
    · exact c
    · exact absurd hh c
  obtain ⟨j, ej, hj, hc⟩ := hbad
  simp only [boundD] at hj
  by_cases cj : j = k
  · subst cj; simp at hj; subst hj
    obtain ⟨li, lp, -⟩ := hL j e hs
    have hhi : w.Hides e.inp := ⟨j, e, hs, .inl rfl⟩
    have hhp : w.Hides e.pt := ⟨j, e, hs, .inr rfl⟩
    rcases hc with c | c | ⟨p, -, hsa, c⟩
    · exact .inl ⟨j, e, hs, .inl (hidT _ hhi (by rwa [hTf _ (by rw [li]; omega)] at c))⟩
    · exact .inl ⟨j, e, hs, .inr (.inl (hidT _ hhp (by rwa [hTf _ (by rw [lp]; omega)] at c)))⟩
    · simp only [Option.some.injEq] at hsa; subst hsa
      have lpt : pt.length = 832 := length_pt _ _
      rcases c with c | c | ⟨i, ei, hij, hi, hbi, hsi⟩
      · exact .inr (.inl (by rwa [hTf _ (by rw [lpt]; omega)] at c))
      · exact .inr (.inr (.inl (by simpa [boundD] using c)))
      · simp only [boundD, update_of_ne hij] at hi
        rw [s2] at hi
        exact .inr (.inr (.inr ⟨i, ei, hij, hi, hbi, hsi⟩))
  · simp only [update_of_ne cj] at hj
    rw [s2] at hj
    obtain ⟨li, lp, ls⟩ := hL j ej hj
    have hhi : w.Hides ej.inp := ⟨j, ej, hj, .inl rfl⟩
    have hhp : w.Hides ej.pt := ⟨j, ej, hj, .inr rfl⟩
    rcases hc with c | c | ⟨p, hbd, hsa, c⟩
    · exact .inl ⟨j, ej, hj, .inl (hidT _ hhi (by rwa [hTf _ (by rw [li]; omega)] at c))⟩
    · exact .inl ⟨j, ej, hj, .inr (.inl (hidT _ hhp (by rwa [hTf _ (by rw [lp]; omega)] at c)))⟩
    · have lp' := ls p hsa
      have htab := hsal j ej p hj hbd hsa
      rcases c with c | c | ⟨i, ei, hij, hi, hbi, hsi⟩
      · rw [hTf _ (by rw [lp']; omega)] at c
        rcases T2a p c with c' | ⟨c', -⟩
        · exact .inl ⟨j, ej, hj, .inr (.inr ⟨p, hbd, hsa, .inl c'⟩)⟩
        · exact absurd c' htab
      · simp only [boundD] at c
        rcases o2a p c with c' | ⟨c', -⟩
        · exact .inl ⟨j, ej, hj, .inr (.inr ⟨p, hbd, hsa, .inr (.inl c')⟩)⟩
        · exact absurd c' htab
      · simp only [boundD] at hi
        by_cases ci : i = k
        · subst ci; simp at hi; subst hi
          simp only [Option.some.injEq] at hsi
          exact .inr (.inr (.inr ⟨j, ej, cj, hj, hbd, by rw [hsa, ← hsi]⟩))
        · simp only [update_of_ne ci] at hi
          rw [s2] at hi
          exact .inl ⟨j, ej, hj, .inr (.inr ⟨p, hbd, hsa, .inr (.inr ⟨i, ei, hij, hi, hbi, hsi⟩)⟩)⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- A fresh salt, put in a fixed place, lands in a set of at most `k` strings with chance at most `k / 2^384`. -/
theorem mean_salt_place (pre mid post : Bytes) (D : Set Bytes) (k : ℕ) (hD : D.encard ≤ k) :
    mean (unif Salt) (fun s => ind (pre ++ (mid ++ List.ofFn s ++ post) ∈ D)) ≤ k / 2 ^ 384 := by
  have inj : Injective fun s : Salt => pre ++ (mid ++ List.ofFn s ++ post) := fun s s' h => by
    have h1 := List.append_cancel_left h
    rw [List.append_assoc, List.append_assoc] at h1
    have h2 := List.append_cancel_left h1
    have h3 : List.ofFn s = List.ofFn s' := by
      have := congrArg (List.take 48) h2
      simpa [List.take_append_of_le_length] using this
    exact List.ofFn_injective h3
  have hS : ((fun s : Salt => pre ++ (mid ++ List.ofFn s ++ post)) ⁻¹' D).encard ≤ k := by
    rw [← inj.encard_image]
    exact (Set.encard_le_encard (Set.image_preimage_subset _ _)).trans hD
  have := mean_unif_set _ k hS
  rw [show (Fintype.card Salt : ℝ≥0∞) = 2 ^ 384 from card_Seed] at this
  simpa using this

/-- Where the view answers afresh, the first 64 bytes of its answer, followed by a fixed string, land in a set of at
most `k` strings with chance at most `k / 2^512`. -/
theorem look_mean_fresh {w : W} {T : Tb} {x : Bytes} (htab : w.table x = none) (hown : w.own x = none)
    (hT : T x = none) (c : Bytes) (D : Set Bytes) (k : ℕ) (hD : D.encard ≤ k) :
    mean (lawWith roH (look w x) T) (fun r => ind (take 64 r.1.1 ++ c ∈ D)) ≤ k / 2 ^ 512 := by
  unfold look
  rw [htab]
  by_cases hh : w.Hides x
  · rw [if_pos hh, hown, lawWith_sample_seq]
    simp only [lawWith_pure, mean_bind, mean_pure]
    exact mean_take_place c D k hD
  · rw [if_neg hh, lawWith_map, lawWith_call, roH_none hT]
    simp only [mean_map]
    exact mean_take_place c D k hD
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The points that `H`, the reductions' own answers or the written values hold. -/
def Seen (w : W) (T : Tb) : Set Bytes := {z | T z ≠ none ∨ w.own z ≠ none ∨ w.table z ≠ none}
/-- The salted points of bound slots. -/
def SaltedSet (w : W) : Set Bytes := {p | ∃ j ej, w.slots j = some ej ∧ ej.bound.isSome ∧ ej.salted = some p}

theorem saltedSet_encard {w : W} (hb : Bounded S w) : (SaltedSet w).encard ≤ S.cap := by
  have : SaltedSet w ⊆ (fun j => ((w.slots j).bind WSlot.salted).getD []) '' (↑(range S.cap) : Set ℕ) := by
    rintro p ⟨j, ej, hj, -, hs⟩
    refine ⟨j, by simpa using hb j (by simp [hj]), by simp [hj, hs]⟩
  refine (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard, card_range]

theorem look_support' {w : W} {T : Tb} {y : Bytes} {r : (Out × W) × Tb} (hr : r ∈ (lawWith roH (look w y) T).support) :
    r.1.2.slots = w.slots ∧ r.1.2.table = w.table ∧ r.1.2.t = w.t ∧
    (∀ z, r.2 z ≠ none → T z ≠ none ∨ z = y) ∧ (∀ z, r.1.2.own z ≠ none → w.own z ≠ none ∨ z = y) ∧
    (∀ z, T z ≠ none → r.2 z = T z) ∧ (∀ z, w.own z ≠ none → r.1.2.own z = w.own z) := by
  rcases look_support hr with ⟨h1, h2⟩ | ⟨-, -, hown, h1, h2⟩ | ⟨-, -, hT, h1, h2⟩
  · rw [h1, h2]; exact ⟨rfl, rfl, rfl, fun z h => .inl h, fun z h => .inl h, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [h1, h2]
    refine ⟨rfl, rfl, rfl, fun z h => .inl h, fun z hz => ?_, fun _ _ => rfl, fun z hz => ?_⟩
    · by_cases c : z = y
      · exact .inr c
      · left; simpa [update_of_ne c] using hz
    · by_cases c : z = y
      · subst c; exact absurd hown hz
      · simp [update_of_ne c]
  · rw [h1, h2]
    refine ⟨rfl, rfl, rfl, fun z hz => ?_, fun z h => .inl h, fun z hz => ?_, fun _ _ => rfl⟩
    · by_cases c : z = y
      · exact .inr c
      · left; simpa [update_of_ne c] using hz
    · by_cases c : z = y
      · subst c; exact absurd hT hz
      · simp [update_of_ne c]

theorem seen_look {w : W} {T : Tb} {y : Bytes} {r : (Out × W) × Tb} (hr : r ∈ (lawWith roH (look w y) T).support) :
    Seen r.1.2 r.2 ⊆ insert y (Seen w T) := by
  obtain ⟨-, htab, -, hT, hown, -, -⟩ := look_support' hr
  rintro z (hz | hz | hz)
  · rcases hT z hz with c | c
    · exact .inr (.inl c)
    · exact .inl c
  · rcases hown z hz with c | c
    · exact .inr (.inr (.inl c))
    · exact .inl c
  · rw [htab] at hz; exact .inr (.inr (.inr hz))
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem nShown_boundD {w st2 : W} {k : ℕ} {e : WSlot} (hs : w.slots k = some e) (h2 : st2.slots = w.slots) (msg : Bytes)
    (w1 : Vec 6 (ZMod 16)) (salt : Salt) (hX v u : Out) : nShown S (boundD st2 k e msg w1 salt hX v u) = nShown S w := by
  unfold nShown boundD
  congr 1; ext j; by_cases c : j = k
  · subst c; simp [hs]
  · simp [update_of_ne c, h2]

theorem nBound_boundD {w st2 : W} {k : ℕ} {e : WSlot} (hs : w.slots k = some e) (hb : e.bound = none)
    (hk : k < S.cap) (h2 : st2.slots = w.slots) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (salt : Salt) (hX v u : Out) :
    nBound S (boundD st2 k e msg w1 salt hX v u) = nBound S w + 1 := by
  unfold nBound boundD
  have : ((range S.cap).filter fun j => ∃ e', (update st2.slots k (some ⟨e.y, e.g, e.inp, e.pt, e.muD, e.hD, some v,
      some u, some (msg, salt), some (take 64 hX ++ w1Encode w1), e.answered⟩) j) = some e' ∧ e'.bound.isSome) =
      insert k ((range S.cap).filter fun j => ∃ e', w.slots j = some e' ∧ e'.bound.isSome) := by
    ext j; by_cases c : j = k
    · subst c; simp [hk]
    · simp [update_of_ne c, h2, c]
  simp only at this ⊢
  rw [this, card_insert_of_notMem (by simp [hs, hb])]

theorem nBound_lt {w : W} {k : ℕ} {e : WSlot} (hs : w.slots k = some e) (hb : e.bound = none) (hk : k < S.cap) :
    nBound S w < S.cap := by
  unfold nBound
  calc ((range S.cap).filter fun j => ∃ e', w.slots j = some e' ∧ e'.bound.isSome).card < (range S.cap).card :=
        card_lt_card (filter_ssubset.2 ⟨k, by simp [hk], by simp [hs, hb]⟩)
    _ = S.cap := card_range _
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **A binding does not raise the potential in the mean.** -/
theorem psiD_bind (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} (k : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16))
    (hL : LenOK w) (hsal : ∀ j ej p, w.slots j = some ej → ej.bound.isSome → ej.salted = some p → w.table p ≠ none)
    (hbd : Bounded S w) (M : ℕ) (hsz : (Seen w T).encard ≤ M) {δs δb : ℝ≥0∞}
    (hδ : ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 + ((M + 2 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 ≤ δb) :
    mean (lawWith roH (host S a o₀ false false false none (.bind k msg w1) w) T) (fun r => PsiD S δs δb r.1.2 r.2) ≤
      PsiD S δs δb w T := by
  rcases ht : w.t with _ | t
  · simp only [host, common, ht, lawWith_pure, mean_pure]; exact le_rfl
  rcases hs : w.slots k with _ | e
  · simp only [host, common, ht, hs, lawWith_pure, mean_pure]; exact le_rfl
  rcases hb : e.bound with _ | bb
  swap
  · simp only [host, common, ht, hs, hb, lawWith_pure, mean_pure]; exact le_rfl
  have hk : k < S.cap := hbd k (by simp [hs])
  rw [bind_law a o₀ msg w1 ht hs hb]
  simp only [mean_bind, mean_map]
  set pk := (PK.of a t).encode with hpkdef
  -- the pointwise bound
  have pw : ∀ salt, ∀ r1 ∈ (lawWith roH (look w pk) T).support,
      ∀ r2 ∈ (lawWith roH (look r1.1.2 (take 64 r1.1.1 ++ formatted salt msg)) r1.2).support, ∀ v,
      ∀ r3 ∈ (roH (take 48 v) r2.2).support,
      PsiD S δs δb (boundD r2.1.2 k e msg w1 salt r2.1.1 v r3.1) r3.2 ≤
        ind (BadD w T) + ind (take 64 r1.1.1 ++ formatted salt msg ∈ Seen r1.1.2 r1.2) +
          ind (take 64 r1.1.1 ++ formatted salt msg ∉ Seen r1.1.2 r1.2 ∧ take 64 r2.1.1 ++ w1Encode w1 ∈
            insert (take 64 r1.1.1 ++ formatted salt msg) (Seen r1.1.2 r1.2 ∪ SaltedSet w)) +
          ((S.cap - nShown S w : ℕ) : ℝ≥0∞) * δs + ((S.cap - nBound S w - 1 : ℕ) : ℝ≥0∞) * δb := by
    intro salt r1 hr1 r2 hr2 v r3 hr3
    set X := take 64 r1.1.1 ++ formatted salt msg with hX
    set pt := take 64 r2.1.1 ++ w1Encode w1 with hpt
    have h1 := lookStep_of_support hr1
    have h2 := lookStep_of_support hr2
    have h12 := lookStep_trans h1 h2
    have hT3 : r3.2 = update r2.2 (take 48 v) (some r3.1) := mem_roH hr3
    obtain ⟨s2, -, -, T2new, own2new, -, -⟩ := look_support' hr2
    unfold PsiD
    rw [nShown_boundD hs (h12.1) msg w1 salt r2.1.1 v r3.1,
      nBound_boundD hs hb hk h12.1 msg w1 salt r2.1.1 v r3.1,
      show S.cap - (nBound S w + 1) = S.cap - nBound S w - 1 by omega]
    gcongr
    by_cases hbad : BadD (boundD r2.1.2 k e msg w1 salt r2.1.1 v r3.1) r3.2
    · rw [ind_pos hbad]
      rw [hT3] at hbad
      by_cases hXs : X ∈ Seen r1.1.2 r1.2
      · rw [ind_pos hXs]; exact le_add_right le_add_self
      · have inD : pt ∈ insert X (Seen r1.1.2 r1.2 ∪ SaltedSet w) → ind (X ∉ Seen r1.1.2 r1.2 ∧ pt ∈
            insert X (Seen r1.1.2 r1.2 ∪ SaltedSet w)) = 1 := fun h => ind_pos ⟨hXs, h⟩
        rcases badD_bind_new hs hb hL hsal h12 msg w1 salt r2.1.1 v r3.1 hbad with c | c | c | ⟨j, ej, hjk, hj, hbj, hsj⟩
        · rw [ind_pos c, add_assoc]; exact le_self_add
        · rw [inD ?_]; exact le_add_self
          rcases T2new _ c with c' | c'
          · exact .inr (.inl (.inl c'))
          · exact .inl c'
        · rw [inD ?_]; exact le_add_self
          rcases own2new _ c with c' | c'
          · exact .inr (.inl (.inr (.inl c')))
          · exact .inl c'
        · rw [inD (.inr (.inr ⟨j, ej, hj, hbj, hsj⟩))]; exact le_add_self
    · rw [ind_neg hbad]; exact bot_le
  have hn := nBound_lt hs hb hk
  refine (mean_mono _ fun salt _ => mean_mono _ fun r1 hr1 => mean_mono _ fun r2 hr2 => mean_mono _ fun v _ =>
    mean_mono _ fun r3 hr3 => pw salt r1 hr1 r2 hr2 v r3 hr3).trans ?_
  simp only [mean_const, mean_add]
  have hseen1 : ∀ r1 ∈ (lawWith roH (look w pk) T).support, (Seen r1.1.2 r1.2).encard ≤ (M + 1 : ℕ) := fun r1 hr1 => by
    refine (Set.encard_le_encard (seen_look hr1)).trans ((Set.encard_insert_le _ _).trans ?_)
    push_cast; gcongr
  have E1 : (mean (unif Salt) fun salt => mean (lawWith roH (look w pk) T) fun r1 =>
      ind (take 64 r1.1.1 ++ formatted salt msg ∈ Seen r1.1.2 r1.2)) ≤ ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 := by
    rw [mean_comm (unif Salt) (lawWith roH (look w pk) T)]
    refine mean_le _ fun r1 hr1 => ?_
    simp only [formatted]
    exact mean_salt_place (take 64 r1.1.1) [0, 0] msg _ (M + 1) (hseen1 r1 hr1)
  have E2 : (mean (unif Salt) fun salt => mean (lawWith roH (look w pk) T) fun r1 =>
      mean (lawWith roH (look r1.1.2 (take 64 r1.1.1 ++ formatted salt msg)) r1.2) fun r2 =>
        ind (take 64 r1.1.1 ++ formatted salt msg ∉ Seen r1.1.2 r1.2 ∧ take 64 r2.1.1 ++ w1Encode w1 ∈
          insert (take 64 r1.1.1 ++ formatted salt msg) (Seen r1.1.2 r1.2 ∪ SaltedSet w))) ≤
      ((M + 2 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    refine mean_le _ fun salt _ => mean_le _ fun r1 hr1 => ?_
    by_cases hXs : take 64 r1.1.1 ++ formatted salt msg ∈ Seen r1.1.2 r1.2
    · simp only [hXs, not_true_eq_false, false_and, ind_false, mean_const]; exact bot_le
    · simp only [hXs, not_false_eq_true, true_and]
      have hn1 : ¬ (r1.2 (take 64 r1.1.1 ++ formatted salt msg) ≠ none ∨
          r1.1.2.own (take 64 r1.1.1 ++ formatted salt msg) ≠ none ∨
          r1.1.2.table (take 64 r1.1.1 ++ formatted salt msg) ≠ none) := hXs
      push Not at hn1
      refine look_mean_fresh hn1.2.2 hn1.2.1 hn1.1 _ _ (M + 2 + S.cap) ?_
      refine (Set.encard_insert_le _ _).trans ?_
      refine le_trans (add_le_add ((Set.encard_union_le _ _).trans (add_le_add (hseen1 r1 hr1) (saltedSet_encard hbd)))
        le_rfl) (le_of_eq ?_)
      push_cast; ring
  calc _ ≤ ind (BadD w T) + ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 + ((M + 2 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 +
        ((S.cap - nShown S w : ℕ) : ℝ≥0∞) * δs + ((S.cap - nBound S w - 1 : ℕ) : ℝ≥0∞) * δb := by
        gcongr
    _ ≤ PsiD S δs δb w T := by
      unfold PsiD
      obtain ⟨m, hm1, hm⟩ : ∃ m, S.cap - nBound S w - 1 = m ∧ S.cap - nBound S w = m + 1 := ⟨_, rfl, by omega⟩
      rw [hm1, hm]
      calc ind (BadD w T) + ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 + ((M + 2 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 +
            ((S.cap - nShown S w : ℕ) : ℝ≥0∞) * δs + (m : ℝ≥0∞) * δb
          = ind (BadD w T) + ((S.cap - nShown S w : ℕ) : ℝ≥0∞) * δs + ((m : ℝ≥0∞) * δb +
              (((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 + ((M + 2 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512)) := by ring
        _ ≤ ind (BadD w T) + ((S.cap - nShown S w : ℕ) : ℝ≥0∞) * δs + ((m : ℝ≥0∞) * δb + δb) := by gcongr
        _ = ind (BadD w T) + ((S.cap - nShown S w : ℕ) : ℝ≥0∞) * δs + ((m + 1 : ℕ) : ℝ≥0∞) * δb := by
          push_cast; ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **A call of `H` makes no bad state in game D.** -/
theorem psiD_hash {w : W} {T : Tb} (y : Bytes)
    (hsal : ∀ j ej p, w.slots j = some ej → ej.bound.isSome → ej.salted = some p → w.table p ≠ none) (δs δb : ℝ≥0∞) :
    mean (lawWith roH (look w y) T) (fun r => PsiD S δs δb r.1.2 r.2) ≤ PsiD S δs δb w T := by
  refine mean_le _ fun r hr => ?_
  obtain ⟨s2, t2, -, hT, hown, -, -⟩ := look_support' hr
  have h12 := lookStep_of_support hr
  unfold PsiD nShown nBound
  rw [s2]
  gcongr
  refine ind_mono fun hb => ?_
  obtain ⟨j, ej, hj, hc⟩ := hb
  rw [s2] at hj
  have hhi : w.Hides ej.inp := ⟨j, ej, hj, .inl rfl⟩
  have hhp : w.Hides ej.pt := ⟨j, ej, hj, .inr rfl⟩
  obtain ⟨-, -, -, o2a, -, T2a, -⟩ := h12
  refine ⟨j, ej, hj, ?_⟩
  rcases hc with c | c | ⟨p, hbd, hsa, c⟩
  · rcases T2a _ c with c' | ⟨-, c'⟩
    · exact .inl c'
    · exact absurd hhi c'
  · rcases T2a _ c with c' | ⟨-, c'⟩
    · exact .inr (.inl c')
    · exact absurd hhp c'
  · have htab := hsal j ej p hj hbd hsa
    refine .inr (.inr ⟨p, hbd, hsa, ?_⟩)
    rcases c with c | c | ⟨i, ei, hij, hi, hbi, hsi⟩
    · rcases T2a _ c with c' | ⟨c', -⟩
      · exact .inl c'
      · exact absurd c' htab
    · rcases o2a _ c with c' | ⟨c', -⟩
      · exact .inr (.inl c')
      · exact absurd c' htab
    · rw [s2] at hi; exact .inr (.inr ⟨i, ei, hij, hi, hbi, hsi⟩)

/-- Fixing the key changes no slot. -/
theorem psiD_key (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} (r : ZMod 512) (o : Vec 6 Fq) (δs δb : ℝ≥0∞) :
    mean (lawWith roH (host S a o₀ false false false none (.key r o) w) T) (fun r => PsiD S δs δb r.1.2 r.2) ≤
      PsiD S δs δb w T := by
  show mean (lawWith roH (pure _) T) _ ≤ _
  rw [lawWith_pure, mean_pure]
  cases w.t <;> exact le_rfl

/-- An answer changes only the slot's flag. -/
theorem psiD_answer (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} (k : ℕ) (δs δb : ℝ≥0∞) :
    mean (lawWith roH (host S a o₀ false false false none (.answer k) w) T) (fun r => PsiD S δs δb r.1.2 r.2) ≤
      PsiD S δs δb w T := by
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
      unfold PsiD nShown nBound
      simp only [hsl, hbl]
      gcongr
      refine ind_mono fun hb => ?_
      obtain ⟨j, ej, hj, hc⟩ := hb
      by_cases c : j = k
      · subst c; simp at hj; subst hj
        refine ⟨j, e, hs, ?_⟩
        rcases hc with c1 | c1 | ⟨p, hbd, hsa, c1⟩
        · exact .inl c1
        · exact .inr (.inl c1)
        · refine .inr (.inr ⟨p, hbd, hsa, ?_⟩)
          rcases c1 with c2 | c2 | ⟨i, ei, hij, hi, hbi, hsi⟩
          · exact .inl c2
          · exact .inr (.inl c2)
          · simp only [update_of_ne hij] at hi; exact .inr (.inr ⟨i, ei, hij, hi, hbi, hsi⟩)
      · simp only [update_of_ne c] at hj
        refine ⟨j, ej, hj, ?_⟩
        rcases hc with c1 | c1 | ⟨p, hbd, hsa, c1⟩
        · exact .inl c1
        · exact .inr (.inl c1)
        · refine .inr (.inr ⟨p, hbd, hsa, ?_⟩)
          rcases c1 with c2 | c2 | ⟨i, ei, hij, hi, hbi, hsi⟩
          · exact .inl c2
          · exact .inr (.inl c2)
          · by_cases ci : i = k
            · subst ci; simp at hi; subst hi; exact .inr (.inr ⟨i, e, hij, hs, hbi, hsi⟩)
            · simp only [update_of_ne ci] at hi; exact .inr (.inr ⟨i, ei, hij, hi, hbi, hsi⟩)
    · exact le_rfl
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- What game D keeps along its run: slots below `cap`, a bound slot's salted point written, the lengths of slots' points,
and room in the points seen for the calls of `H` still allowed (`n`) and the slots still to show and bind. -/
def InvD2 (S : Signer) (q : ℕ) (n : ℕ) (w : W) (T : Tb) : Prop :=
  Bounded S w ∧ (∀ j ej p, w.slots j = some ej → ej.bound.isSome → ej.salted = some p → w.table p ≠ none) ∧ LenOK w ∧
  (Seen w T).encard + n + 2 * (S.cap - nShown S w : ℕ) + 4 * (S.cap - nBound S w : ℕ) ≤ (q + 6 * S.cap : ℕ)

theorem InvD2.seen {q n : ℕ} {w : W} {T : Tb} (h : InvD2 S q n w T) : (Seen w T).encard ≤ (q + 6 * S.cap : ℕ) :=
  le_trans (by
    calc (Seen w T).encard ≤ (Seen w T).encard + n := le_self_add
      _ ≤ (Seen w T).encard + n + 2 * (S.cap - nShown S w : ℕ) := le_self_add
      _ ≤ _ := le_self_add) h.2.2.2

theorem dom_sub_seen (w : W) (T : Tb) : Tab.dom T ⊆ Seen w T := fun z hz => .inl hz

theorem seen_start (s : Pair) : Seen (W.start s) (fun _ => none) = ∅ := by
  ext z; simp [Seen, W.start]

theorem invD2_start (q : ℕ) (s : Pair) : InvD2 S q q (W.start s) (fun _ => none) := by
  refine ⟨fun k h => by simp [W.start] at h, fun j ej p h => by simp [W.start] at h, fun k e h => by simp [W.start] at h, ?_⟩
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

/-- The invariant after a change that keeps the slots, the written values and, up to one new point, what is seen. -/
theorem invD2_keep {q n n' : ℕ} {w w' : W} {T T' : Tb} (hI : InvD2 S q n w T) (hs : w'.slots = w.slots)
    (htab : w'.table = w.table) (y : Bytes) (hseen : Seen w' T' ⊆ insert y (Seen w T)) (hn : n' + 1 ≤ n ∨ (n' ≤ n ∧
      Seen w' T' ⊆ Seen w T)) : InvD2 S q n' w' T' := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  have hsh : nShown S w' = nShown S w := by unfold nShown; rw [hs]
  have hbd : nBound S w' = nBound S w := by unfold nBound; rw [hs]
  refine ⟨fun k hk => h1 k (hs ▸ hk), fun j ej p hj hb hsa => htab ▸ h2 j ej p (hs ▸ hj) hb hsa,
    fun k e hk => h3 k e (hs ▸ hk), ?_⟩
  rw [hsh, hbd]
  refine le_trans ?_ h4
  rcases hn with hn | ⟨hn, hsub⟩
  · have e1 : (Seen w' T').encard ≤ (Seen w T).encard + 1 :=
      (Set.encard_le_encard hseen).trans (Set.encard_insert_le _ _)
    calc (Seen w' T').encard + n' + 2 * ((S.cap - nShown S w : ℕ) : ℕ∞) + 4 * ((S.cap - nBound S w : ℕ) : ℕ∞)
        ≤ ((Seen w T).encard + 1) + n' + 2 * ((S.cap - nShown S w : ℕ) : ℕ∞) + 4 * ((S.cap - nBound S w : ℕ) : ℕ∞) := by
          gcongr
      _ = (Seen w T).encard + ((n' + 1 : ℕ) : ℕ∞) + 2 * ((S.cap - nShown S w : ℕ) : ℕ∞) +
          4 * ((S.cap - nBound S w : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ _ := by gcongr
  · gcongr
end Freshet.Core.Games

namespace Freshet.Core.Games
theorem encard_insert4 {α : Type} (a b c d : α) (s : Set α) :
    (insert a (insert b (insert c (insert d s)))).encard ≤ s.encard + 4 := by
  calc _ ≤ (insert b (insert c (insert d s))).encard + 1 := Set.encard_insert_le _ _
    _ ≤ ((insert c (insert d s)).encard + 1) + 1 := by gcongr; exact Set.encard_insert_le _ _
    _ ≤ (((insert d s).encard + 1) + 1) + 1 := by gcongr; exact Set.encard_insert_le _ _
    _ ≤ (((s.encard + 1) + 1) + 1) + 1 := by gcongr; exact Set.encard_insert_le _ _
    _ = s.encard + 4 := by ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **Game D keeps the invariant at each step, with one call of `H` fewer left after a call.** -/
theorem invD2_step (a : Rho × Mat) (o₀ : S.Off) {q n : ℕ} (x : Move S.X S.Off) {w : W} {T : Tb}
    (hc : (Move.isHash x).toNat ≤ n) (hI : InvD2 S q n w T) :
    ∀ r ∈ (lawWith roH (host S a o₀ false false false none x w) T).support,
      InvD2 S q (n - (Move.isHash x).toNat) r.1.2 r.2 := by
  intro r hr
  cases x with
  | hash y =>
    simp only [Move.isHash, Bool.toNat_true] at hc ⊢
    obtain ⟨s2, t2, -, -, -, -, -⟩ := look_support' hr
    exact invD2_keep hI s2 t2 y (seen_look hr) (.inl (by omega))
  | key r0 o =>
    simp only [Move.isHash, Bool.toNat_false, Nat.sub_zero]
    change r ∈ (lawWith roH (pure _) T).support at hr
    rw [lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    cases w.t with
    | none => exact invD2_keep hI rfl rfl [] (fun z hz => .inr hz) (.inr ⟨le_rfl, fun z hz => hz⟩)
    | some _ => exact invD2_keep hI rfl rfl [] (fun z hz => .inr hz) (.inr ⟨le_rfl, fun z hz => hz⟩)
  | answer k =>
    simp only [Move.isHash, Bool.toNat_false, Nat.sub_zero]
    change r ∈ (lawWith roH (pure _) T).support at hr
    rw [lawWith_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    rcases hs : w.slots k with _ | e
    · simp only [hs]; exact hI
    · simp only [hs]
      split
      · obtain ⟨h1, h2, h3, h4⟩ := hI
        have hsl : ∀ j, ((update w.slots k (some { e with answered := true })) j).isSome = (w.slots j).isSome := fun j => by
          by_cases c : j = k
          · subst c; simp [hs]
          · simp [update_of_ne c]
        have hbl : ∀ j, (∃ e', update w.slots k (some { e with answered := true }) j = some e' ∧ e'.bound.isSome) ↔
            ∃ e', w.slots j = some e' ∧ e'.bound.isSome := fun j => by
          by_cases c : j = k
          · subst c; simp [hs]
          · simp [update_of_ne c]
        refine ⟨fun j hj => h1 j (by rwa [hsl] at hj), fun j ej p hj hb hsa => ?_, fun j ej hj => ?_, ?_⟩
        · by_cases c : j = k
          · subst c; simp at hj; subst hj; exact h2 j e p hs hb hsa
          · simp only [update_of_ne c] at hj; exact h2 j ej p hj hb hsa
        · by_cases c : j = k
          · subst c; simp at hj; subst hj; exact h3 j e hs
          · simp only [update_of_ne c] at hj; exact h3 j ej hj
        · have e1 : nShown S { w with slots := update w.slots k (some { e with answered := true }) } = nShown S w := by
            unfold nShown; simp only [hsl]
          have e2 : nBound S { w with slots := update w.slots k (some { e with answered := true }) } = nBound S w := by
            unfold nBound; simp only [hbl]
          rw [e1, e2]; exact h4
      · exact hI
  | «show» k g =>
    simp only [Move.isHash, Bool.toNat_false, Nat.sub_zero]
    rcases ht : w.t with _ | t
    · simp only [host, showing, ht, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hI
    rcases hs : w.slots k with _ | e0
    swap
    · simp only [host, showing, ht, hs, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hI
    by_cases hk : k < S.cap
    swap
    · simp only [host, showing, ht, hs, if_neg hk, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hI
    rw [show_law a o₀ g ht hs hk] at hr
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨d, -, y, -, r0, hr0, hD, -, rfl⟩ := hr
    have hT1 : r0.2 = update T (PK.of a t).encode (some r0.1) := mem_roH hr0
    obtain ⟨h1, h2, h3, h4⟩ := hI
    have hn := nShown_lt hs hk
    refine ⟨fun j hj => ?_, fun j ej p hj hb hsa => ?_, fun j ej hj => ?_, ?_⟩
    · by_cases c : j = k
      · subst c; exact hk
      · exact h1 j (by simpa [update_of_ne c] using hj)
    · by_cases c : j = k
      · subst c; simp at hj; subst hj; simp [slotD] at hb
      · simp only [update_of_ne c] at hj; exact h2 j ej p hj hb hsa
    · by_cases c : j = k
      · subst c; simp at hj; subst hj
        exact ⟨length_inp _ _, length_pt _ _, fun p hp => by simp [slotD] at hp⟩
      · simp only [update_of_ne c] at hj; exact h3 j ej hj
    · rw [nShown_add hs hk, nBound_same hs _ rfl]
      have hsub : Seen { w with slots := update w.slots k (some (slotD a o₀ g d y r0.1 hD)) } r0.2 ⊆
          insert (PK.of a t).encode (Seen w T) := by
        rintro z (hz | hz | hz)
        · rw [hT1] at hz
          by_cases c : z = (PK.of a t).encode
          · exact .inl c
          · exact .inr (.inl (by rwa [update_of_ne c] at hz))
        · exact .inr (.inr (.inl hz))
        · exact .inr (.inr (.inr hz))
      refine le_trans ?_ h4
      obtain ⟨m, hm1, hm⟩ : ∃ m, S.cap - (nShown S w + 1) = m ∧ S.cap - nShown S w = m + 1 := ⟨_, rfl, by omega⟩
      rw [hm1, hm]
      calc _ ≤ ((Seen w T).encard + 1) + n + 2 * (m : ℕ∞) + 4 * ((S.cap - nBound S w : ℕ) : ℕ∞) := by
            gcongr; exact (Set.encard_le_encard hsub).trans (Set.encard_insert_le _ _)
        _ ≤ (Seen w T).encard + n + 2 * ((m + 1 : ℕ) : ℕ∞) + 4 * ((S.cap - nBound S w : ℕ) : ℕ∞) := by
            push_cast; ring_nf; gcongr; norm_num
  | bind k msg w1 =>
    simp only [Move.isHash, Bool.toNat_false, Nat.sub_zero]
    rcases ht : w.t with _ | t
    · simp only [host, common, ht, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hI
    rcases hs : w.slots k with _ | e
    · simp only [host, common, ht, hs, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hI
    rcases hb : e.bound with _ | bb
    swap
    · simp only [host, common, ht, hs, hb, lawWith_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact hI
    obtain ⟨h1, h2, h3, h4⟩ := hI
    have hk : k < S.cap := h1 k (by simp [hs])
    rw [bind_law a o₀ msg w1 ht hs hb] at hr
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨salt, -, r1, hr1, r2, hr2, v, -, r3, hr3, rfl⟩ := hr
    have hT3 : r3.2 = update r2.2 (take 48 v) (some r3.1) := mem_roH hr3
    obtain ⟨s1, t1, -, -, -, -, -⟩ := look_support' hr1
    obtain ⟨s2, t2, -, -, -, -, -⟩ := look_support' hr2
    have hs2 : r2.1.2.slots = w.slots := s2.trans s1
    have ht2 : r2.1.2.table = w.table := t2.trans t1
    set pt := take 64 r2.1.1 ++ w1Encode w1 with hpt
    refine ⟨fun j hj => ?_, fun j ej p hj hbj hsa => ?_, fun j ej hj => ?_, ?_⟩
    · by_cases c : j = k
      · subst c; exact hk
      · exact h1 j (by simpa [boundD, update_of_ne c, hs2] using hj)
    · simp only [boundD] at hj ⊢
      by_cases c : j = k
      · subst c; simp at hj; subst hj
        simp only [Option.some.injEq] at hsa; subst hsa; simp
      · simp only [update_of_ne c, hs2] at hj
        have := h2 j ej p hj hbj hsa
        by_cases cp : p = pt
        · subst cp; rw [hpt]; simp
        · rw [update_of_ne cp, ht2]; exact this
    · simp only [boundD] at hj
      by_cases c : j = k
      · subst c; simp at hj; subst hj
        obtain ⟨li, lp, -⟩ := h3 j e hs
        exact ⟨li, lp, fun p hp => by simp at hp; subst hp; exact length_pt _ _⟩
      · simp only [update_of_ne c, hs2] at hj; exact h3 j ej hj
    · rw [nShown_boundD hs hs2, nBound_boundD hs hb hk hs2]
      have hn := nBound_lt hs hb hk
      have hsub : Seen (boundD r2.1.2 k e msg w1 salt r2.1.1 v r3.1) r3.2 ⊆
          insert (take 48 v) (insert pt (insert (take 64 r1.1.1 ++ formatted salt msg)
            (insert (PK.of a t).encode (Seen w T)))) := by
        rintro z (hz | hz | hz)
        · rw [hT3] at hz
          by_cases c : z = take 48 v
          · exact .inl c
          · rw [update_of_ne c] at hz
            exact .inr (.inr (seen_look hr2 (Set.mem_of_mem_of_subset (.inl hz) (fun _ h => h)) |>.elim (fun c => .inl c)
              (fun c => .inr (seen_look hr1 c))))
        · simp only [boundD] at hz
          exact .inr (.inr (seen_look hr2 (.inr (.inl hz)) |>.elim (fun c => .inl c) (fun c => .inr (seen_look hr1 c))))
        · simp only [boundD] at hz
          by_cases c : z = pt
          · exact .inr (.inl c)
          · rw [update_of_ne c, ht2] at hz
            exact .inr (.inr (.inr (.inr (.inr (.inr hz)))))
      refine le_trans ?_ h4
      obtain ⟨m, hm1, hm⟩ : ∃ m, S.cap - (nBound S w + 1) = m ∧ S.cap - nBound S w = m + 1 := ⟨_, rfl, by omega⟩
      rw [hm1, hm]
      have e4 : (Seen (boundD r2.1.2 k e msg w1 salt r2.1.1 v r3.1) r3.2).encard ≤ (Seen w T).encard + 4 :=
        (Set.encard_le_encard hsub).trans (encard_insert4 _ _ _ _ _)
      calc _ ≤ ((Seen w T).encard + 4) + n + 2 * ((S.cap - nShown S w : ℕ) : ℕ∞) + 4 * (m : ℕ∞) := by gcongr
        _ = (Seen w T).encard + n + 2 * ((S.cap - nShown S w : ℕ) : ℕ∞) + 4 * ((m + 1 : ℕ) : ℕ∞) := by push_cast; ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem calls_none {Q α : Type} {R : Q → Type} (p : Prog Q R α) (m : ℕ) : Law.Calls (fun _ => false) p m := by
  induction p generalizing m with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b m
  | ask x k ih => exact ⟨by simp, fun r => ih r _⟩

theorem badD_start (s : Pair) (T : Tb) : ¬ BadD (W.start s) T := by
  rintro ⟨k, e, h, -⟩; simp [W.start] at h

/-- **The chance that game D ends in a bad state.** With `M = q + 6 cap`, it is at most `cap` times the chance that a
showing or a binding turns bad. -/
theorem badD_le (o₀ : S.Off) (𝒜 : Adversary S) (q : ℕ) (hq : ∀ a, (𝒜 a).Calls Move.isHash q) :
    badD o₀ 𝒜 ≤ S.cap * (2 * (((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
      (((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 + ((q + 6 * S.cap + 2 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512)) := by
  set M := q + 6 * S.cap with hM
  set δs : ℝ≥0∞ := 2 * (((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) with hδs
  set δb : ℝ≥0∞ := ((M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 + ((M + 2 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512 with hδb
  unfold badD
  refine mean_le _ fun a _ => mean_le _ fun s _ => ?_
  have key := mean_lawWith_le_calls (h := under roH (host S a o₀ false false false none))
    (Ψ := fun u => PsiD S δs δb u.1 u.2) (δ := 0) (Inv := fun n u => InvD2 S q n u.1 u.2) (c := Move.isHash)
    (o := fun _ => false) ?hi ?hh (calls_none (𝒜 a) 0) (hq a).law (s := (W.start s, fun _ => none)) (invD2_start q s)
  case hi =>
    intro x u n hc hI r hr
    rw [under, PMF.mem_support_map_iff] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    exact invD2_step a o₀ x hc hI r0 hr0
  case hh =>
    intro x u n hc hI
    simp only [Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
    obtain ⟨w, T⟩ := u
    unfold under
    rw [mean_map]
    have hseen := hI.seen
    cases x with
    | hash y => exact psiD_hash y hI.2.1 δs δb
    | key r o => exact psiD_key a o₀ r o δs δb
    | answer k => exact psiD_answer a o₀ k δs δb
    | «show» k g =>
      refine psiD_show a o₀ k g (fun t _ j ej hj => ?_) M ((Set.encard_le_encard (dom_sub_seen w T)).trans hseen) le_rfl
      obtain ⟨li, lp, ls⟩ := hI.2.2.1 j ej hj
      have lpk := PK.length_encode (PK.of a t)
      refine ⟨fun c => by rw [c, lpk] at li; omega, fun c => by rw [c, lpk] at lp; omega,
        fun p hp c => by have := ls p hp; rw [c, lpk] at this; omega⟩
    | bind k msg w1 => exact psiD_bind a o₀ k msg w1 hI.2.2.1 hI.2.1 hI.1 M hseen le_rfl
  refine le_trans (mean_mono _ fun r _ => ?_) (key.trans ?_)
  · show ind (BadD r.2.1 r.2.2) ≤ PsiD S δs δb r.2.1 r.2.2
    unfold PsiD; rw [add_assoc]; exact le_self_add
  · simp only [mul_zero, add_zero, Nat.cast_zero]
    unfold PsiD
    rw [ind_neg (badD_start s _)]
    have h1 : nShown S (W.start s) = 0 := by simp [nShown, W.start]
    have h2 : nBound S (W.start s) = 0 := by simp [nBound, W.start]
    rw [h1, h2]; simp only [Nat.sub_zero, zero_add]
    exact le_of_eq (by rw [hδb]; ring)
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- A looser form of (2a) below. The chance that game D ends in a bad state, in the units of the core statement: at most
`4 cap N / 2^384` with `N = q + 9 cap + 16`. -/
theorem badD_le_small (o₀ : S.Off) (𝒜 : Adversary S) (q : ℕ) (hq : ∀ a, (𝒜 a).Calls Move.isHash q) :
    badD o₀ 𝒜 ≤ ENNReal.ofReal (4 * S.cap * (q + 9 * S.cap + 16) / 2 ^ 384) := by
  refine (badD_le o₀ 𝒜 q hq).trans ?_
  set N : ℕ := q + 9 * S.cap + 16 with hN
  have hN' : ((q : ℝ) + 9 * S.cap + 16) = (N : ℝ) := by rw [hN]; push_cast; ring
  rw [show (4 : ℝ) * S.cap * (q + 9 * S.cap + 16) / 2 ^ 384 = ((4 * S.cap * N : ℕ) : ℝ) / 2 ^ 384 by
    push_cast; rw [← hN']]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]
  have h1 : ((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) ≤ N := by rw [hN]; exact_mod_cast (by omega)
  have h2 : ((q + 6 * S.cap + 2 + S.cap : ℕ) : ℝ≥0∞) ≤ N := by rw [hN]; exact_mod_cast (by omega)
  have p512 : (2 : ℝ≥0∞) ^ 512 = 2 ^ 384 * 2 ^ 128 := by rw [← pow_add]
  calc (S.cap : ℝ≥0∞) * (2 * (((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
        (((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 + ((q + 6 * S.cap + 2 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512))
      ≤ (S.cap : ℝ≥0∞) * (2 * ((N : ℝ≥0∞) / 2 ^ 512) + ((N : ℝ≥0∞) / 2 ^ 384 + (N : ℝ≥0∞) / 2 ^ 512)) := by gcongr
    _ ≤ (S.cap : ℝ≥0∞) * (2 * ((N : ℝ≥0∞) / 2 ^ 384) + ((N : ℝ≥0∞) / 2 ^ 384 + (N : ℝ≥0∞) / 2 ^ 384)) := by
        have hp : (2 : ℝ≥0∞) ^ 384 ≤ 2 ^ 512 := pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num)
        gcongr <;> exact ENNReal.div_le_div_left hp _
    _ = ((4 * S.cap * N : ℕ) : ℝ≥0∞) / 2 ^ 384 := by
        push_cast; rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem three_div_512_le (N : ℕ) : 3 * ((N : ℝ≥0∞) / 2 ^ 512) ≤ (N : ℝ≥0∞) / 2 ^ 384 := by
  rw [show (2 : ℝ≥0∞) ^ 512 = 2 ^ 384 * 2 ^ 128 by rw [← pow_add], ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (by simp) (by simp)]
  have h3 : (3 : ℝ≥0∞) * (2 ^ 128)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    calc (3 : ℝ≥0∞) ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ 128 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  calc 3 * ((2 ^ 384)⁻¹ * (2 ^ 128)⁻¹ * (N : ℝ≥0∞)) = (2 ^ 384)⁻¹ * (N : ℝ≥0∞) * (3 * (2 ^ 128)⁻¹) := by ring
    _ ≤ (2 ^ 384)⁻¹ * (N : ℝ≥0∞) * 1 := by gcongr
    _ = (2 ^ 384)⁻¹ * (N : ℝ≥0∞) := mul_one _

/-- **(2a).** The chance that game D ends in a bad state, in the units of the core statement: at most
`3 cap N / 2^384` with `N = q + 9 cap + 16`. -/
theorem badD_le_small3 (o₀ : S.Off) (𝒜 : Adversary S) (q : ℕ) (hq : ∀ a, (𝒜 a).Calls Move.isHash q) :
    badD o₀ 𝒜 ≤ ENNReal.ofReal (3 * S.cap * (q + 9 * S.cap + 16) / 2 ^ 384) := by
  refine (badD_le o₀ 𝒜 q hq).trans ?_
  set N : ℕ := q + 9 * S.cap + 16 with hN
  have hN' : ((q : ℝ) + 9 * S.cap + 16) = (N : ℝ) := by rw [hN]; push_cast; ring
  rw [show (3 : ℝ) * S.cap * (q + 9 * S.cap + 16) / 2 ^ 384 = ((3 * S.cap * N : ℕ) : ℝ) / 2 ^ 384 by
    push_cast; rw [← hN']]
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]
  have h1 : ((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) ≤ N := by rw [hN]; exact_mod_cast (by omega)
  have h2 : ((q + 6 * S.cap + 2 + S.cap : ℕ) : ℝ≥0∞) ≤ N := by rw [hN]; exact_mod_cast (by omega)
  calc (S.cap : ℝ≥0∞) * (2 * (((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
        (((q + 6 * S.cap + 1 : ℕ) : ℝ≥0∞) / 2 ^ 384 + ((q + 6 * S.cap + 2 + S.cap : ℕ) : ℝ≥0∞) / 2 ^ 512))
      ≤ (S.cap : ℝ≥0∞) * (2 * ((N : ℝ≥0∞) / 2 ^ 512) + ((N : ℝ≥0∞) / 2 ^ 384 + (N : ℝ≥0∞) / 2 ^ 512)) := by gcongr
    _ = (S.cap : ℝ≥0∞) * ((N : ℝ≥0∞) / 2 ^ 384 + 3 * ((N : ℝ≥0∞) / 2 ^ 512)) := by ring
    _ ≤ (S.cap : ℝ≥0∞) * ((N : ℝ≥0∞) / 2 ^ 384 + (N : ℝ≥0∞) / 2 ^ 384) := by gcongr; exact three_div_512_le N
    _ ≤ ((3 * S.cap * N : ℕ) : ℝ≥0∞) / 2 ^ 384 := by
        push_cast; rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        calc (S.cap : ℝ≥0∞) * ((2 ^ 384)⁻¹ * N + (2 ^ 384)⁻¹ * N) = 2 * (S.cap * N * (2 ^ 384)⁻¹) := by ring
          _ ≤ 3 * (S.cap * N * (2 ^ 384)⁻¹) := by gcongr; norm_num
          _ = (2 ^ 384)⁻¹ * (3 * S.cap * N) := by ring
end Freshet.Core.Games
