import Rime.Estimates.Proof.Guarded.Mask
import Rime.Estimates.Repair.Proof.Guarded.MaskBase
noncomputable section
set_option exponentiation.threshold 1600
namespace Rime.Estimates.Repair.Strict.Masked
open Rime.Estimates.Strict Rime.Estimates.Strict.Masked
open Classical Function Shared.Games Common Rime.Estimates.Recorded
open Rime.Estimates.Masked
open Rime.Estimates.Repair.Masked
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

export Rime.Estimates.Strict.Masked (mass_le card_B mass_B map_fst map_part card_wrap mass_pad mass_draw)

variable (τ : Asks (Repair.Masked.signer ρ W)) (g : Group (setting ρ W)) (a : Share (setting ρ W))
theorem draw_of {m r} (h : fireOf τ m r = some .draw) : r = 0 ∨ m = some r := by
  unfold fireOf at h; split_ifs at h with e; exacts [e, nomatch h]
theorem seldom : (watch ρ W).Seldom (2 / 2 ^ 384) := fun τ g a room x s (m : Option Seed) => by
  have no {p : Z ρ W (Result (Repair.Masked.signer ρ W) x × Option Seed × Option (Fire (Repair.Masked.signer ρ W)))}
      (h : Ends τ p (·.2.2 = none)) : (fixed τ p).toOuterMeasure {r | r.2.2 = some .draw} ≤ .ofReal (2 / 2 ^ 384) :=
    ((PMF.toOuterMeasure_apply_eq_zero_iff _ {r | r.2.2 = some .draw}).2
      (Set.disjoint_left.2 fun r hr (e : r.2.2 = some .draw) => nomatch (h r hr).symm.trans e)).le.trans zero_le
  show (fixed τ (watchStep g a room x s m)).toOuterMeasure _ ≤ _
  cases x with
  | offer =>
    rw [watchStep]; split_ifs
    · rw [fx_watch]; exact mass_draw m fun r e => draw_of τ e
    · exact no (ends_pure rfl)
  | commit u salt =>
    rw [watchStep]; split_ifs
    · rw [fx_values]
      by_cases n : ∀ k, ((vals τ g a u salt).nonce k).isSome
      · rw [if_pos n, fx_labels, fx_watch]
        refine mass_draw m fun r e => draw_of τ ?_
        by_cases d : Hidden g.toGroup (vals τ g a u salt)
        · exact (if_neg (not_not.2 d)).symm.trans e
        · exact nomatch (if_pos d).symm.trans e
      · rw [if_neg n]; exact no (ends_pure rfl)
    · exact no (ends_pure rfl)
  | _ => exact no (ends_map (ends_any _) fun _ _ => rfl)
def spots (v : Values ρ) : List (Spot (Repair.Masked.signer ρ W)) := .inr (.sd v.token) :: .inl (.commit g.gid a.i v.sd) ::
  List.ofFn (fun k => .inl (.nonce v.token k)) ++ List.ofFn fun k => .inr (.nonce (label τ v.token k))
theorem fires (room) (x : Req ρ W) (s : Link ρ W) (m : Option Seed) : Ends τ (watchStep g a room x s m) fun r => r.2.2 = none ∨
    (∃ y, r.2.2 = fireOf τ m y) ∨ ∃ u salt, let v := vals τ g a u salt
      (∀ k, (v.nonce k).isSome) ∧ ¬ Hidden g.toGroup v ∧ r.2.2 = some (.points (spots τ g a v)) := by
  cases x with
  | offer =>
    rw [watchStep]; refine ends_ite (fun r hr => ?_) (ends_pure (.inl rfl))
    rw [fx_watch] at hr
    obtain ⟨y, -, e⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 e; exact .inr (.inl ⟨y, rfl⟩)
  | commit u salt =>
    rw [watchStep]; refine ends_ite (fun r hr => ?_) (ends_pure (.inl rfl))
    rw [fx_values] at hr
    by_cases n : ∀ k, ((vals τ g a u salt).nonce k).isSome
    · rw [if_pos n, fx_labels, fx_watch] at hr
      obtain ⟨y, -, e⟩ := (PMF.mem_support_bind_iff ..).1 hr
      cases (PMF.mem_support_pure_iff ..).1 e
      by_cases d : Hidden g.toGroup (vals τ g a u salt)
      · exact .inr (.inl ⟨y, if_neg (not_not.2 d)⟩)
      · exact .inr (.inr ⟨u, salt, n, d, if_pos d⟩)
    · rw [if_neg n] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact .inl rfl
  | _ => exact ends_map (ends_any _) fun _ _ => .inl rfl
def mark (A : Mat) : (y : Spot (Repair.Masked.signer ρ W)) → y.Ans → Option (Dig ⊕ High)
  | .inl (.handle _), v | .inl (.nonce ..), v => some (.inl v)
  | .inr (.nonce _), X => (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X).map fun x => .inr (encodeHigh (image A x))
  | _, _ => none
def rare : (y : Spot (Repair.Masked.signer ρ W)) → Set y.Ans
  | .inl (.handle _) => {v | v = 0} | .inl (.commit ..) => {v | ∃ k, v.2 k = 0} | .inr (.sd _) => {v | v = 0} | _ => ∅
theorem spread (light : Light ρ.V) (A) (y : Spot (Repair.Masked.signer ρ W)) (d) :
    y.law.toOuterMeasure {v | mark A y v = some d} ≤ .ofReal (1 / 2 ^ 512) := by
  have dig : (unif Dig).toOuterMeasure {v | (some (.inl v) : Option (Dig ⊕ High)) = some d} ≤ .ofReal (1 / 2 ^ 512) :=
    (MeasureTheory.measure_mono fun v hv => by cases hv; rfl).trans (mass_B (d.elim id 0))
  have no {γ : Type} (p : PMF γ) : p.toOuterMeasure {_v | (none : Option (Dig ⊕ High)) = some d} ≤ .ofReal (1 / 2 ^ 512) := by simp
  rcases y with x | u
  · cases x with
    | handle => exact dig
    | nonce => exact dig
    | _ => exact no _
  · cases u with
    | nonce lab =>
      refine le_trans (MeasureTheory.measure_mono fun X hX => ?_) ((light A (d.elim 0 id)).trans (ENNReal.ofReal_le_ofReal (by norm_num)))
      simp only [mark, Set.mem_ofPred_eq] at hX
      obtain ⟨x, e, k⟩ := Option.map_eq_some_iff.1 hX
      exact ⟨x, e, by rw [← k]; rfl⟩
    | _ => exact no _
theorem scarce (hK : ρ.K ≤ 1000) (y : Spot (Repair.Masked.signer ρ W)) : y.law.toOuterMeasure (rare y) ≤ .ofReal (1 / 2 ^ 384) := by
  have no {γ : Type} (p : PMF γ) : p.toOuterMeasure ∅ ≤ .ofReal (1 / 2 ^ 384) := by simp
  rcases y with x | u
  · cases x with
    | handle r => exact (mass_B (n := 64) 0).trans (ENNReal.ofReal_le_ofReal (by norm_num))
    | commit => exact mass_pad hK
    | _ => exact no _
  · cases u with
    | sd => exact mass_B (n := 48) 0
    | _ => exact no _
theorem shown (room) (x : Req ρ W) (s : Link ρ W) (m : Option Seed) (r) (hr : r ∈ (fixed τ (watchStep g a room x s m)).support) (l)
    (e : r.2.2 = some (.points l)) : l.length ≤ 2 * Rest.Share.work ρ ∧ ((∃ y ∈ l, y.value τ ∈ rare y) ∨
      ∃ y ∈ l, ∃ y' ∈ l, y ≠ y' ∧ ∃ d, mark g.A y (y.value τ) = some d ∧ mark g.A y' (y'.value τ) = some d) := by
  have w : ρ.K * 2 + 24 ≤ Rest.Share.work ρ := by unfold Rest.Share.work; nlinarith
  rcases fires τ g a room x s m r hr with z | ⟨y, z⟩ | ⟨u, salt, n, d, z⟩
  · cases z.symm.trans e
  · have := z.symm.trans e
    unfold fireOf at this
    split_ifs at this with h₁ h₂
    · cases this
    cases this
    refine ⟨by cases m <;> simp <;> omega, ?_⟩
    have zero (h : handle τ y = 0) : ∃ x ∈ (y :: m.toList).map fun x => (.inl (.handle x) : Spot (Repair.Masked.signer ρ W)),
        Spot.value τ x ∈ rare x := ⟨.inl (.handle y), by simp, h⟩
    rcases m with _ | y'
    · exact .inl (zero (h₂.elim id id))
    · refine h₂.elim (fun h => .inr ⟨.inl (.handle y), by simp, .inl (.handle y'), by simp, fun k => ?_, .inl (handle τ y), rfl,
        congrArg (some ∘ Sum.inl) h.symm⟩) fun h => .inl (zero h)
      cases k; exact h₁ (.inr rfl)
  · cases z.symm.trans e
    generalize hv : vals τ g a u salt = v at n d
    have nonce (k) : v.nonce k = gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (τ (.own (.nonce (label τ v.token k)))) := by
      subst hv; simp only [vals]
    have sd : v.sd = τ (.own (.sd v.token)) := hv ▸ rfl
    have pad : v.pad = (τ (.h (.commit g.gid a.i v.sd))).2 := hv ▸ rfl
    refine ⟨by simp [spots]; omega, ?_⟩
    by_cases i : Injective (high g.toGroup v)
    · refine .inl (if z : v.sd = 0 then ⟨.inr (.sd v.token), by simp [spots], sd.symm.trans z⟩ else ?_)
      obtain ⟨k, hk⟩ : ∃ k, (high g.toGroup v k).wrap + v.pad k = (high g.toGroup v k).wrap := by
        by_contra c; exact d ⟨i, z, fun k hk => c ⟨k, hk⟩⟩
      exact ⟨.inl (.commit g.gid a.i v.sd), by simp [spots], k, (congrFun pad k).symm.trans (add_eq_left.1 hk)⟩
    · obtain ⟨k, k', same, ne⟩ : ∃ k k', high g.toGroup v k = high g.toGroup v k' ∧ k ≠ k' := by
        by_contra c; exact i fun k k' h => by_contra fun ne => c ⟨k, k', h, ne⟩
      refine .inr (if z : label τ v.token k = label τ v.token k' then ⟨.inl (.nonce v.token k), by simp [spots], .inl (.nonce v.token k'),
        by simp [spots], fun h => by cases h; exact ne rfl, .inl (label τ v.token k), rfl, congrArg (some ∘ Sum.inl) z.symm⟩ else ?_)
      have mk (k) : mark (W := W) g.A (.inr (.nonce (label τ v.token k))) (τ (.own (.nonce (label τ v.token k)))) = some (.inr (high g.toGroup v k)) := by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (n k)
        simp only [mark, ← nonce k, high, hx, Option.map_some, Option.getD_some]
      exact ⟨.inr (.nonce (label τ v.token k)), by simp [spots], .inr (.nonce (label τ v.token k')), by simp [spots],
        fun h => z (Use.nonce.inj (Sum.inr.inj h)), .inr (high g.toGroup v k), by simp only [Spot.value, mk],
        by simp only [Spot.value, mk, same]⟩
end Rime.Estimates.Repair.Strict.Masked
