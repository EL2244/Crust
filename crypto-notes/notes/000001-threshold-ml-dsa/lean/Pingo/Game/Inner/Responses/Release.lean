import Pingo.Game.Inner.Responses.Forms

/-! # Pingo: other calls, guesses at a key and parts, under the masks and locks of `dress` -/
noncomputable section
namespace Pingo.Game.Resp
open Classical Finset Function
open Common Pads
open Coin (rows)
open scoped ENNReal
variable {Γ : Family}

/-- The state of stage 9 for a uniform table `m`. -/
def suit (C : Finset (Party Γ)) (l : Ledger Γ) (s : St Γ) (m : Pairs Γ) : St Γ := lay (wear C l (extra s) (fitted C l (extra s) m)) s
/-- Stage 9 on the dressed state answers `x` as stage 10 does. -/
def Fits (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Parts Γ) (l : Ledger Γ) (s : St Γ) (x : Inner Γ) : Prop :=
  ∀ (t : Fips) (φ : (x.Ans × St Γ) × Fips → ℝ≥0∞),
    mean (unif (Pairs Γ)) (fun m => mean (lawWith fipsRo (stage C key part 9 l x (suit C l s m)) t) φ) =
      mean (lawWith fipsRo (stage C key part 10 l x s) t) fun r =>
        mean (unif (Pairs Γ)) fun m => φ ((r.1.1, suit C (⟨x, r.1.1⟩ :: l) r.1.2 m), r.2)

variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {s : St Γ} {vw : Dig} {y : Site Γ} {j : Place Γ}
  {p : Slot Γ} {x : Inner Γ} {a : x.Ans} {T : Tapes Γ} {pick : Dig → Serial → Serial → Option Challenge}
theorem suit_skip (n : ∀ w j, .respond w j ≠ x) (g : l.Legal C) (h : l.Allows C T pick x) (s : St Γ) :
    suit C (⟨x, a⟩ :: l) s = suit C l s := by funext m; rw [suit, suit, wear_skip n g h, fitted_skip n g h]
theorem fits_other (g : Good C l s) (h : l.Allows C T pick x) (o : Other x) : Fits C key part l s x := fun t φ => by
  simp only [suit_skip (other_ne o) g.legal h]
  simp only [suit, fun m => stage_lay (C := C) (key := key) (part := part) (l := l)
    (e := wear C l (extra s) (fitted C l (extra s) m)) (s := s) rfl (.inl rfl) o fipsRo t, mean_lawWith_map]
  rw [mean_comm]
  exact mean_congr _ fun r hr => by rw [stage_keeps o r hr]

/-- Once the locks are set, the lock of an honest keeper is the one that was set. -/
theorem lock_set (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (g : Good C l s) (e : site l vw = some y) {u} (f : s.locks vw = some u)
    (hj : j ∈ kep C y) (m) : lockAt C l s.tapes vw (s.value vw) (maskAt C l s.tapes vw (s.value vw) (some u) m) j = some (u j) := by
  obtain ⟨y', e', b, c⟩ := g.locks vw u f
  cases e.symm.trans e'
  obtain ⟨k, hk, lead⟩ := exists_lead r few y
  have all : tied C l vw (some u) y = hon C y := filter_true_of_mem fun q hq => ⟨b q hq, fun _ => Option.some_ne_none _⟩
  have kj := (mem_filter.1 hj).1
  simp only [lockAt, maskAt, e, Option.bind_some, Option.elim_some, if_pos (b j (kep_subset hj)), if_pos kj, lead, all]
  by_cases n : k = j
  · subst n
    have : ∑ q ∈ (hon C y).erase k, (if q ∈ Γ.keepers y.2.2.1 then u q else 0) = ∑ q ∈ (kep C y).erase k, u q := by
      rw [← sum_filter]
      refine sum_congr (Finset.ext fun q => ?_) fun _ _ => rfl
      simp only [hon, kep, mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h => ⟨⟨h.1, keepers_subset _ h.2.1, h.2.2⟩, h.2.1⟩⟩
    rw [pads_fix_self (kep_subset hk) (erase_subset ..), c k lead, ← add_sum_erase _ _ (kep_subset hk)]
    simp only [goal, Option.elim_some, sum_sub_distrib, this]
    congr 1; abel
  · rw [pads_fix (kep_subset hk) n, if_pos (kep_subset hj), goal, if_pos kj, Option.elim_some, sub_sub_cancel]
theorem fits_try (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (g : Good C l s) {i ξ} (h : l.Allows C T pick (.tryKey vw i ξ)) :
    Fits C key part l s (.tryKey vw i ξ) := fun t φ => by
  have k (m) : tried l (suit C l s m) vw i ξ = tried l s vw i ξ := by
    refine if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl
    obtain ⟨y, e, q, hq, rfl⟩ := g.key vw i ξ c
    have e' := site_some.1 e
    simp only [e'.1, e'.2, Option.bind_some, suit, lay, wear, extra, fitted]
    rcases f : s.locks vw with _ | u
    · rfl
    · have ex : ∃ p, y.2.2.2.S p = y.2.2.2.S q := ⟨q, rfl⟩
      simp only [Option.map_some, Option.bind_some, dif_pos ex, y.2.2.2.S.injective ex.choose_spec, lock_set r few g e f hq, Option.getD_some]
  simp only [try_eq (show ¬ 9 < 9 by decide), try_eq (show ¬ 10 < 9 by decide), mean_pure, k, suit_skip (by simp) g.legal h]

theorem freed_wear (M : Pairs Γ) (ξ : F) (u) :
    freed C (lay (wear C l (extra s) M) s) vw y j p ξ (fun q => ((lay (wear C l (extra s) M) s).lock vw q).getD 0) =
      lay (wear C l (extra (freed C s vw y j p ξ u)) M) (freed C s vw y j p ξ u) := by
  simp only [freed, lay, wear, extra]
  congr 1
  funext w
  by_cases n : w = vw
  · subst n; simp
  · simp [update_of_ne n]
theorem fitted_freed (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (e : site l vw = some y) (f : s.locks vw = none)
    (b : ∀ q ∈ hon C y, l.Has (.respond vw q)) (ξ : F) (u) (m : Pairs Γ) :
    fitted C l (extra (freed C s vw y j p ξ (settle C l s vw y u))) m = fitted C l (extra s) (m + Pi.single vw (toward (kep C y).min
      fun q => if q ∈ kep C y then gap C l s.tapes vw (s.value vw) y q - Seeds.pads (hon C y) (m vw) q - u q else 0)) := by
  funext w
  by_cases n : w = vw
  · subst n
    obtain ⟨k, hk, lead⟩ := exists_lead r few y
    simp only [fitted, extra, freed, update_self, f, maskAt, e, Option.elim_some, lead, Pi.add_apply, Pi.single_eq_same]
    refine (fix_more (kep_subset hk) (fun q hq => ?_) (fun q hq => ?_) _ fun q ne => ?_).symm
    · exact mem_filter.2 ⟨(mem_filter.1 hq).1, (mem_filter.1 hq).2.1, fun _ => Option.some_ne_none _⟩
    · rw [goal, goal, if_neg fun c => (mem_filter.1 hq).2.2 c rfl, if_neg fun c => (mem_filter.1 hq).2.2 c rfl]
    · refine if_ctx_congr ?_ (fun c => ?_) fun _ => rfl
      · simp only [tied, mem_sdiff, mem_filter]
        exact ⟨fun c => ⟨⟨kep_subset c, b q (kep_subset c), fun _ => Option.some_ne_none _⟩, fun d => d.2.2 (mem_filter.1 c).1 rfl⟩,
          fun c => by_contra fun d => c.2 ⟨c.1.1, c.1.2.1, fun k => (d (mem_filter.2 ⟨k, (mem_filter.1 c.1.1).2⟩)).elim⟩⟩
      · have kq : q ∈ Γ.keepers y.2.2.1 := by_contra fun d => (mem_sdiff.1 c).2
          (mem_filter.2 ⟨(mem_filter.1 (mem_sdiff.1 c).1).1, (mem_filter.1 (mem_sdiff.1 c).1).2.1, fun k => (d k).elim⟩)
        rw [goal, if_pos kq, Option.elim_some, settle, if_neg fun d => ne (WithTop.coe_injective (lead.symm.trans d)), sub_right_comm]
  · simp only [fitted, extra, freed, update_of_ne n, Pi.add_apply, Pi.single_eq_of_ne n, add_zero]
theorem fits_part (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (g : Good C l s) (h : l.Allows C T pick (.part vw j p)) :
    Fits C key part l s (.part vw j p) := fun t φ => by
  obtain ⟨y, e⟩ := site_of_part h
  have tp (m) : (suit C l s m).tapes = s.tapes := rfl
  simp only [part_early e, part_late e, tp, suit_skip (by simp) g.legal h]
  split_ifs with c
  swap
  · simp only [mean_map]; exact mean_comm ..
  simp only [mean_map, mean_bind]
  rw [mean_comm]
  refine mean_congr _ fun ξ _ => ?_
  rcases f : s.locks vw with _ | u
  · rw [Option.elim_none, mean_map, ← mean_move (M := Pairs Γ) (Z := Place Γ → Vec 5 Fq)
      (fun δ => Pi.single vw (toward (kep C y).min fun q => if q ∈ kep C y then δ q else 0))
      (fun m => Equiv.subLeft fun q => gap C l s.tapes vw (s.value vw) y q - Seeds.pads (hon C y) (m vw) q)]
    refine mean_congr _ fun u _ => mean_congr _ fun m _ => ?_
    simp only [suit, fitted_freed r few e f (of_closes g.legal h e c.1), ← freed_wear, Equiv.subLeft_apply, Pi.sub_apply]
  · have : extra (freed C s vw y j p ξ u) = { extra s with key := (freed C s vw y j p ξ u).key } := by
      simp only [extra, freed, ← f, update_eq_self]
    simp only [Option.elim_some, mean_pure, suit, ← freed_wear]
    rw [this]; rfl
end Pingo.Game.Resp
