import ExactSeeds.SlotRuns.Proof.Sched
import ExactSeeds.SlotRuns.Proof.Parts
/-! What the forms, rows and checks of one attempt read of the hands: the masks, and each wire of a place in one slot. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine

namespace Congr
variable {Γ : Profile} {G : Engine Γ} {A : Mat} {s : G.Seen} {v v' : G.Hand} {p p' : G.Hands} {one : Bool} {c : Rg}

/-! ## One hand -/

/-- A coefficient of `c v` reads its own polynomial of `v` only. -/
theorem scale_congr {n : ℕ} {S : Type} [CommRing S] (e : Fin 256 → ℤ) {y y' : Vec n S} (k : Fin (n * 256))
    (h : ∀ k', k'.divNat = k.divNat → y k' = y' k') : scale e y k = scale e y' k := by
  unfold scale ringMul
  exact sum_congr rfl fun i _ => congrArg _ (h _ (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (k.divNat, i))))
theorem shifts_congr (P : Part) (h : ∀ w : ShortWire, (if P = .low then ∃ k, w = .key₂ k else ∃ i, w = .key₁ i) →
    v.wire .short w = v'.wire .short w) : s.shifts v P = s.shifts v' P := by
  cases P
  · rw [Seen.shifts, Seen.shifts, funext fun k => h (.key₂ k) (by simp)]
  · rw [Seen.shifts, Seen.shifts, funext fun k => h (.key₁ k) (by simp)]
  · rw [Seen.shifts, Seen.shifts, funext fun k => h (.key₁ k) (by simp)]
theorem inner_congr {x : Seat Γ.σ} (h : ∀ w, s.Fetches x w → v.wire .short w = v'.wire .short w) (n) :
    s.inner v x n = s.inner v' x n := by
  rw [Seen.inner, shifts_congr x.1 fun w r => h w (.inr r)]
  exact sum_congr rfl fun i hi => by rw [h _ (.inl ⟨i, mem_range.1 hi, rfl⟩)]
theorem fetched_congr (m : v.mask = v'.mask) (x n) : s.fetched v x n = s.fetched v' x n := by simp only [Seen.fetched, m]
theorem markPair_congr {x : Seat Γ.σ} (h : ∀ w, s.Touches .two (.mark x) w → s.apart .two w = none → v.wire .two w = v'.wire .two w)
    (i) : s.markPair v x i = s.markPair v' x i := by
  simp only [Seen.markPair]
  rcases e : (mixed (s.got (.plain .short (.shift x))))[i.val]? with _ | n
  · rfl
  · have l : n < 34 := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? e)).1
    simp only [Option.map_some, Option.getD_some]
    rw [h _ (.inr (.inl ⟨n, l, rfl⟩)) rfl]
    exact congrArg _ (sum_congr rfl fun j hj => h _ (.inr (.inr ⟨j, mem_range.1 (mem_filter.1 hj).1, rfl⟩)) rfl)
theorem fetches_home {x : Seat Γ.σ} {w} (r : s.Fetches x w) : s.apart .short w = none := by
  rcases r with ⟨i, -, rfl⟩ | r
  · rfl
  · split_ifs at r <;> obtain ⟨k, rfl⟩ := r <;> rfl
/-- The products of a form read the mask and wires that stand at home. -/
theorem cross_congr (m : v.mask = v'.mask) (e : Bool) : ∀ c x,
    (∀ w, s.Touches c x w → s.apart c w = none → v.wire c w = v'.wire c w) → s.cross v e c x = s.cross v' e c x
  | .two, .top .., _ => rfl
  | .two, .mark x, h => by simp only [Seen.cross, markPair_congr h]
  | .short, .fetch .., h => inner_congr (fun w r => h w r (fetches_home r)) _
  | .short, .shift x, h => sum_congr rfl fun n _ => by
      rw [h _ (.inr (.inl ⟨n, n.2, rfl⟩)) rfl, inner_congr fun w r => h w (.inr (.inr r)) (fetches_home r), fetched_congr m]
  | .long, _, _ => rfl
theorem masked_congr (m : v.mask = v'.mask) : ∀ c x, v.masked c x = v'.masked c x
  | .two, _ => rfl
  | .short, .fetch .. => by simp only [Hand.masked, m]
  | .short, .shift _ => rfl
  | .long, _ => rfl
theorem line_congr : ∀ c x, (∀ w, s.Touches c x w → v.wire c w = v'.wire c w) → s.line A v c x = s.line A v' c x
  | .two, .top .., h => h _ rfl
  | .two, .mark x, h => congrArg₂ (· + ·) (h _ (.inl rfl))
      (sum_congr rfl fun n hn => h _ (.inr (.inl ⟨n, mem_range.1 (mem_filter.1 hn).1, rfl⟩)))
  | .short, .fetch .., _ => rfl
  | .short, .shift x, h => h _ (.inl rfl)
  | .long, .low k, h => by
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· * _) ?_) ?_) (h _ (.inr (.inl rfl)))
    · split_ifs with d
      · exact h _ (.inl (by rw [if_pos d]))
      · rw [show s.nonce v = s.nonce v' from funext fun i => h _ (.inl (by rw [if_neg d]; exact ⟨i, rfl⟩))]
    · exact scale_congr _ k fun k' r => h _ (.inr (.inr ⟨k', r, rfl⟩))
  | .long, .band k, h => if_congr Iff.rfl (h _ rfl) rfl
  | .long, .release i, h => congrArg₂ (· + ·) (h _ (.inl rfl)) (scale_congr _ i fun i' r => h _ (.inr ⟨i', r, rfl⟩))

/-! ## A hand for each slot -/

/-- The hands agree on all masks, and on each wire of the place in the slot in which the place reads it. -/
structure At (s : G.Seen) (p p' : G.Hands) (c : Rg) (x : Place Γ.σ c) : Prop where
  mask : ∀ t, (p t).mask = (p' t).mask
  wire : ∀ w, s.Touches c x w → (p (s.slot c x c w)).wire c w = (p' (s.slot c x c w)).wire c w

namespace At
variable {x : Place Γ.σ c} (h : At s p p' c x)
include h
theorem home (w) (r : s.Touches c x w) (n : s.apart c w = none) : (p (s.home c x)).wire c w = (p' (s.home c x)).wire c w := by
  have e : s.slot c x c w = s.home c x := by rw [Seen.slot, n]; exact ite_self _
  exact e ▸ h.wire w r
theorem less (e t) : s.less A p c x e t = s.less A p' c x e t := by
  rw [Seen.less, Seen.less, masked_congr (h.mask t), line_congr (v' := s.only p' c x t) c x fun w r => ?_]
  simp only [Seen.only]
  split_ifs with o
  · exact o ▸ h.wire w r
  · rfl
theorem crossAt (e t) : s.crossAt p e c x t = s.crossAt p' e c x t := by
  unfold Seen.crossAt
  split_ifs with o
  · exact o ▸ cross_congr (h.mask _) e c x h.home
  · rfl
theorem part (t) : s.part A p c x t = s.part A p' c x t := by rw [Seen.part, Seen.part, h.less, h.crossAt]
theorem rest (t) : s.rest A p c x t = s.rest A p' c x t := h.less ..
theorem row (t) : s.row A p c x t = s.row A p' c x t := by rw [Seen.row, Seen.row, h.rest, h.crossAt]
end At

/-- A product reads wires of places whose home is its slot. -/
theorem factors_congr {t : G.Sl} : ∀ c y, (∀ x, At s p p' c x) → s.lay.1.Has c y t → s.factors p t c y = s.factors p' t c y
  | .two, (x, i), h, o => by
    obtain rfl : s.home .two (.mark x) = t := o
    simp only [Seen.factors, markPair_congr (h (.mark x)).home]
  | .short, .inl ⟨pt, i⟩, h, ⟨j, o⟩ => by
    obtain rfl : s.home .short (.shift ⟨pt, j⟩) = t := o
    have k (w) (r) : s.Fetches ⟨pt, j⟩ w := .inr r
    simp only [Seen.factors, shifts_congr pt fun w r => (h (.shift ⟨pt, j⟩)).home w (.inr (.inr (k w r))) (fetches_home (k w r))]
    refine congrArg (·, _) (sum_congr rfl fun l hl => ?_)
    have e : s.home .short (.shift ⟨pt, l⟩) = s.home .short (.shift ⟨pt, j⟩) := (mem_filter.1 hl).2
    rw [← e, (h (.shift ⟨pt, l⟩)).home _ (.inr (.inr (.inl ⟨i, i.2, rfl⟩))) rfl]
  | .short, .inr ⟨x, n⟩, h, o => by
    obtain rfl : s.home .short (.shift x) = t := o
    simp only [Seen.factors, (h (.shift x)).home _ (.inr (.inl ⟨n, n.2, rfl⟩)) rfl, fetched_congr ((h (.shift x)).mask _)]

section Ring
variable (m : ∀ t, (p t).mask = (p' t).mask) (h : ∀ x, At s p p' c x)
include m h
theorem batch_congr : s.batch A p one c = s.batch A p' one c := by
  simp only [Seen.batch, fun x => (h x).rest (A := A), SeedEngine.Triple.mk.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> funext t n <;> refine sum_congr rfl fun y hy => ?_ <;> rcases y with _ | y
  · exact congrFun (m t) _
  · exact congrArg Prod.fst (factors_congr c y h (mem_filter.1 hy).2.1)
  · rfl
  · exact congrArg Prod.snd (factors_congr c y h (mem_filter.1 hy).2.1)
theorem folded_congr : ∀ t, s.folded A p one c t = s.folded A p' one c t
  | 0 => batch_congr m h
  | t + 1 => by
    have e : s.levelWire p c t = s.levelWire p' c t := by funext i; simp only [Seen.levelWire, m]
    simp only [Seen.folded, folded_congr t, e]
theorem term_level (t i) : s.term A p one (.level c t i) = s.term A p' one (.level c t i) := by
  funext n; simp only [Seen.term, folded_congr m h, m]
theorem term_opened (t) : s.term A p one (.opened c t) = s.term A p' one (.opened c t) := by
  funext n; simp only [Seen.term, folded_congr m h]
end Ring
/-- The tested wires read all places of the ring after folds, and else the rows under the check. -/
theorem tested_congr {k : Check} (m : ∀ t, (p t).mask = (p' t).mask)
    (h : ∀ x : Place Γ.σ c, c ≠ .long ∨ Covers (Γ.fast && one) k c x → At s p p' c x) (w i) :
    s.tested A p one k w c i = s.tested A p' one k w c i := by
  funext n
  unfold Seen.tested
  by_cases f : Folds Γ k c
  · rw [if_pos f, if_pos f, folded_congr m fun x => h x (.inl f.2.2)]
  · rw [if_neg f, if_neg f]
    exact if_congr Iff.rfl (sum_congr rfl fun x hx => by rw [(h x (.inr (mem_filter.1 hx).2)).row]) rfl

/-! ## The gate -/

/-- The form of the place reads the gate. -/
def Gated : (c : Rg) → Place Γ.σ c → Prop
  | .long, .low _ | .long, .band _ => True
  | _, _ => False
theorem not_gated (n : c ≠ .long) (x : Place Γ.σ c) : ¬ Gated c x := by
  cases c with
  | two => exact id
  | short => exact id
  | long => exact absurd rfl n
/-- Only the checks after Low and after Band cover a place that reads the gate. -/
theorem gated_check {short : Bool} {k : Check} : ∀ {c : Rg} {x : Place Γ.σ c}, Covers short k c x → Gated c x → k = .second ∨ k = .third
  | .two, _, _, g => g.elim
  | .short, _, _, g => g.elim
  | .long, .release _, _, g => g.elim
  | .long, .low _, w, _ => by cases k <;> simp_all [Covers]
  | .long, .band _, w, _ => by cases k <;> simp_all [Covers]
end Congr
end ExactSeeds.SlotRuns.Proof.Setup
