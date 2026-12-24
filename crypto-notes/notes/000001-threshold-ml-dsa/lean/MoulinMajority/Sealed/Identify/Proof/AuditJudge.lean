import MoulinMajority.Sealed.Identify.Proof.AuditPlan
import MoulinMajority.Sealed.Identify.Proof.FindRowJudge
import MoulinMajority.Proof.Findings.Clean
import MoulinMajority.Proof.Redraw.Slide
/-! # A batch that passes the audit has small sums of errors on its rows -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure.Audit
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sealed.Identify.Row (Top chosen)
open MoulinMajority.Find (rowDraw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {t : Task G} {h : Record G} {e : Seat G} {j : Party G}
open MoulinMajority.Find (audL audit_told audited_at)
open MoulinMajority.Packed (heardOf)

open MoulinMajority.Packed in
/-- The masks depend on the streams and on the reply to round 2 alone. -/
theorem mask_deal (hG : G.Ok) (hb : t.Batch) {o o' : PartyState G} (hk : o.streams = o'.streams) (hh : t.receives 1 0 o.received = t.receives 1 0 o'.received) {n}
    (hn : n < 2816 * t.candidates) : t.plan.nonceMask t j o n = t.plan.nonceMask t j o' n := by
  by_cases h0 : t.slots = 0
  · simp only [Task.hands_plain h0, if_true] at hh
    obtain ⟨s, r, d⟩ := o; obtain ⟨s', r', d'⟩ := o'
    dsimp only at hk hh
    subst hk hh
    rw [Plan.cx_plain h0, Plan.cx_plain h0]; rfl
  · have ok : Ok t := ⟨hG, hb.1, h0⟩
    have at' {x} (lt : x < (count t true).1) : points t j o true x = points t j o' true x := by
      have e2 := congrFun (congrFun (congrFun hh true) j) x
      rw [Find.hands_one h0 _ _ _ _ lt, Find.hands_one h0 _ _ _ _ lt] at e2
      exact points_congr hk e2
    have a := (Redraw.cx_lt (sizes G _ ok) hn).2
    have b := ok.facts.counts.2.2.1
    rw [Plan.cx_packed h0, Plan.cx_packed h0]
    simp only [nonceMask]
    have e₁ := at' (x := Redraw.cxAt t n) (lt_of_lt_of_le a (by simp only [count, if_true]; omega))
    rw [at' (x := n) (lt_of_lt_of_le (by simp only [count, if_true]; omega) b)]
    exact congrArg (fun v : Twin => (v.1, (points t j o' true n).2)) e₁
theorem mask_own (hG : G.Ok) (k : Kept w t h e) {n} (hn : n < 2816 * t.candidates) : t.plan.nonceMask t j (own w t h e j) n = t.plan.nonceMask t j (dealtTo w h j) n := by
  have big := lock_le t; have len := k.len
  obtain ⟨y, hy⟩ : ∃ y, h.log.rounds[1]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have a : (own w t h e j).streams = (dealtTo w h j).streams := by rw [own, dealtTo]
  have b : (dealtTo w h j).received = (y.2.priv j).received := by rw [dealtTo, hy]; rfl
  have c : (own w t h e j).received = h.log.rounds.dropLast.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0 := by rw [own]
  exact mask_deal hG k.batch a (by rw [b, c]; exact Find.fold_deal j _ (by rw [List.getElem?_dropLast, if_pos (by omega), hy])) hn
theorem maskAt_congr {o o' : Party G → PartyState G} {n} (u : ∀ j ∈ t.signers \ G.corrupt, t.plan.nonceMask t j (o j) n = t.plan.nonceMask t j (o' j) n) :
    maskAt t o n = maskAt t o' n := by
  simp only [maskAt, total_eq, through, Finset.sum_apply, Pi.smul_apply]
  exact sum_congr rfl fun j hj => by rw [u j (coreOf_subset _ _ hj)]
open MoulinMajority.Packed in
/-- In round 4 an honest party sends the points of the audit. -/
theorem fourth (hG : G.Ok) (k : Kept w t h e) {y₂ y₃} (h₂ : h.log.rounds[2]? = some y₂) (h₃ : h.log.rounds[3]? = some y₃) (hj : j ∈ t.parties \ G.corrupt) :
    (y₃.1 j).toCoordinator = audL t y₂.2.broadcast (t.plan.nonceMask t j (own w t h e j)) := by
  have big := lock_le t; have len := k.len; have hb := k.batch
  have drawn := (k.formed 2 y₂ (by omega) h₂).2.2.2.2.2 (by rw [List.length_take_of_le (by omega)])
  by_cases hk : t.slots = 0
  · obtain ⟨i, -, κ, done⟩ := k.done
    have st := (member_done hk).1 done
    obtain ⟨g₁, g₂, γ, eg⟩ : ∃ g₁ g₂ γ, h.log.gots = g₁ :: g₂ :: (y₂.2.broadcast, y₂.2.broadcast.list) :: γ := by
      unfold RoundLog.gots
      rcases hf : h.log.rounds with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> rw [hf] at h₂ <;> simp at h₂
      subst h₂; exact ⟨_, _, _, rfl⟩
    rw [eg] at st
    have sq : t.plan.Squared t y₂.2.broadcast := by
      by_contra n
      simp only [Plan.stage, if_pos hb.new, Plan.engineStage, if_neg n] at st
      cases st
    have K0 := Find.batch_tries hb
    obtain ⟨c, f, ec⟩ : ∃ c f, t.plan.program (signsOf y₂.2.broadcast.sum) (candidateOf t y₂.2.broadcast) = .step c f := by
      obtain ⟨S, key, K, v, rfl⟩ := Find.batch_plain hb hk
      have := Find.starts_batching (S := Affine) (Task.batch S key ⟨K, 0, v⟩ : Task G).row (MoulinMajority.cell true) (signsOf y₂.2.broadcast.sum) K hb.1.2.2.2.1
        (candidateOf (.batch S key ⟨K, 0, v⟩) y₂.2.broadcast)
      rw [show (Task.batch S key ⟨K, 0, v⟩ : Task G).plan.program (signsOf y₂.2.broadcast.sum) (candidateOf (.batch S key ⟨K, 0, v⟩) y₂.2.broadcast) = batchProgram (Task.batch S key ⟨K, 0, v⟩ : Task G).row
        (MoulinMajority.cell true) (signsOf y₂.2.broadcast.sum) K (candidateOf (.batch S key ⟨K, 0, v⟩) y₂.2.broadcast) by simp only [Task.plan]]
      revert this
      cases batchProgram (Task.batch S key ⟨K, 0, v⟩ : Task G).row (MoulinMajority.cell true) (signsOf y₂.2.broadcast.sum) K (candidateOf (.batch S key ⟨K, 0, v⟩) y₂.2.broadcast) with
      | step c k => exact fun _ => ⟨c, k, rfl⟩
      | _ => exact fun u => u.elim
    obtain ⟨f', v⟩ := (member_fly (P := t.plan) (i := j) (γ := h.log.gots.take 3) hk).2 ⟨.shows y₂.2.broadcast true c t.plan.start, by
      rw [eg]; simp [Plan.stage, hb.new, Plan.engineStage, sq, ec, reach], rfl⟩
    rw [k.sent j hj 3 y₃ _ f' (by omega) h₃ v]
    simp only [Plan.sentAt, true_and, if_pos K0.ne']
    rfl
  · have three : h.log.gots.take 3 = heardOf ((h.log.rounds.take 3).map (·.2.broadcast)) := by simp [RoundLog.gots, heardOf, List.map_take]; rfl
    have l3 : ((h.log.rounds.take 3).map (·.2.broadcast)).length = 3 := by rw [List.length_map, List.length_take]; omega
    have r3 : Call.replyOf ((h.log.rounds.take 3).map (·.2.broadcast)) 3 = y₂.2.broadcast := by
      simp only [Call.replyOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt (show 2 < 3 by omega), h₂]; rfl
    rcases Call.stage_cases stages ⟨hG, hb.1, hk⟩ t.plan j ((h.log.rounds.take 3).map (·.2.broadcast)) with ⟨-, -, f, v⟩ | ⟨b, -⟩ | ⟨b, -⟩
    · rw [k.sent j hj 3 y₃ _ f (by omega) h₃ (three ▸ v), l3, ← r3]; rfl
    · omega
    · refine (b fun n hn => ?_).elim
      by_cases e3 : n = 3
      · subst e3; rw [test_three, r3]; exact drawn
      · exact test_other (by rw [l3] at hn; omega)
/-- The value at 0 of the lists of the audit. -/
theorem audit_zero (hG : G.Ok) (hb : t.Batch) {r} {l : Party G → Vals} {c} {o : Party G → PartyState G} (hf : fit G.point t.signers t.f l = some c)
    (u : ∀ j ∈ t.signers \ G.corrupt, l j = audL t r (t.plan.nonceMask t j (o j))) : c 0 = audL t r (maskAt t o) := by
  have sub := coreOf_subset t.signers t.f
  have card : #(coreOf t.signers t.f) = t.f + 1 := coreOf_card (by have := honest_more hG (hb.1.after hG); rwa [Task.after_old, Task.after_f] at this)
  have thr := through_curve (x := G.point) (s := coreOf t.signers t.f) ((old_injOn hG hb.1).mono fun j hj => signers_sub (mem_sdiff.1 (sub hj)).1) (fun a _ => (point_le hG a).2)
    card.ge c 0
  have em : maskAt t o = ∑ a ∈ coreOf t.signers t.f, weight G.point (coreOf t.signers t.f) a 0 • t.plan.nonceMask t a (o a) := by
    funext n; simp only [maskAt, total_eq, through, Finset.sum_apply, Pi.smul_apply]
  rw [em, map_sum, ← up_curve_zero t.f c, ← thr, through]
  exact sum_congr rfl fun a ha => by rw [map_smul, ← u a (sub ha), fit_spec hf a (mem_sdiff.1 (sub ha)).1]
theorem crt {X S : ℤ} (h1 : (X : ZMod Moulin.P) = (S : ZMod Moulin.P)) (h2 : (X : ZMod q) = (S : ZMod q)) : (X : ZMod (Moulin.P * q)) = (S : ZMod (Moulin.P * q)) := by
  have cop : IsCoprime (Moulin.P : ℤ) (q : ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; decide
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at *
  push_cast
  exact cop.mul_dvd h1 h2
/-- The left side of the audit is the sum of the errors. -/
theorem left_sum (F : Finset ℕ) (R y : ℕ → Fq) (x : ℕ → Moulin.Fp) (d : ℕ → ℤ) :
    (((Moulin.P : ℤ) * (∑ n ∈ F, ((R n).val : ℤ) + (∑ n ∈ F, y n).val) - q * (∑ n ∈ F, x n).val - ∑ n ∈ F, d n : ℤ) : ZMod (Moulin.P * q)) =
      ∑ n ∈ F, (((Moulin.P : ℤ) * ((R n).val + (y n).val) - q * (x n).val - d n : ℤ) : ZMod (Moulin.P * q)) := by
  rw [← Int.cast_sum]
  refine crt ?_ ?_
  · simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, Int.cast_sum, ZMod.natCast_zmod_val, sum_sub_distrib, sum_const_zero, mul_sum]
  · simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_mul, Int.cast_sum, ZMod.natCast_zmod_val, sum_sub_distrib,
      ← mul_sum, sum_add_distrib, sub_zero]
theorem ofNat_val (c : Fin 64) : Fin.ofNat 64 c.1 = c := Fin.ext (Nat.mod_eq_of_lt c.2)
/-- Under binding, seeds that meet their hashes are the chosen ones. -/
theorem seed_eq (b : Binds w t h) {i} (hi : i ∈ t.rounders) {c : Fin 64} (lt : c.1 < t.candidates) {u} (m : (h.seeds i)[(places t i).idxOf c]? = some (tableOf w h i c u).1) :
    seedAt w t h c i = u := by
  rw [seedAt, List.getD_eq_getElem?_getD, m]
  exact Row.chosen_eq (b i hi c (by simp [places, hi, lt])) u
theorem err_at {c : Fin 64} {k} (hk : k < 2816) : errAt w t h (2816 * c + k) =
    (slip t h (dealtTo w h) (∑ i ∈ t.rounders, (tableOf w h i c (seedAt w t h c i)).2) c k : ℤ) := by
  rw [errAt, show (2816 * c.1 + k) / 2816 = c by omega, show (2816 * c.1 + k) % 2816 = k by omega, ofNat_val]
theorem judges : Judges := fun G V D w t h e o p s hG k b ho share far => by
  have big := lock_le t; have len := k.len; have hb := k.batch
  obtain ⟨y₂, h₂⟩ : ∃ y, h.log.rounds[2]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨y₃, h₃⟩ : ∃ y, h.log.rounds[3]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have drawn := (k.formed 2 y₂ (by omega) h₂).2.2.2.2.2 (by rw [List.length_take_of_le (by omega)])
  obtain ⟨⟨c, hc, small⟩, seeds⟩ := k.checked y₂ h₂ y₃ h₃
  have cap := Row.cands_le hb
  have seen (a) (ha : a ∈ y₂.2.broadcast.audited) : ∃ x : Fin 64, x.1 = a ∧ x.1 < t.candidates ∧ ∀ i ∈ t.rounders,
      (h.seeds i)[(places t i).idxOf x]? = some (tableOf w h i x (seedAt w t h x i)).1 ∧ (y₃.1 i).seeds a = some (tableOf w h i x (seedAt w t h x i)).2 := by
    have lt := mem_range.1 (drawn.2 ha)
    refine ⟨⟨a, by omega⟩, rfl, lt, fun i hi => ?_⟩
    obtain ⟨u, m, d⟩ := seeds i hi ⟨a, by omega⟩ ha
    rw [seed_eq b hi lt m]; exact ⟨m, d⟩
  refine ⟨y₂, h₂, hb, share, far.trans (card_le_card fun x hx => ?_), fun a ha => ?_, fun g hg => ?_⟩
  · obtain ⟨lt, fx⟩ := (mem_filter.1 hx).2
    refine mem_filter.2 ⟨mem_univ _, lt, or_iff_not_imp_left.2 fun met => ?_⟩
    rw [not_not, metAt, ofNat_val] at met
    obtain ⟨n, hn, large⟩ := fx _ met
    refine ⟨n, hn, ?_⟩
    have same : maskAt t o (2816 * x + n) = maskAt t (dealtTo w h) (2816 * x + n) := maskAt_congr fun j hj => by rw [ho j hj]; exact mask_own hG k (by omega)
    rw [err_at hn, slip, ZMod.coe_valMinAbs, ← same]
    exact large
  · obtain ⟨x, rfl, -, u⟩ := seen a ha
    rw [metAt, ofNat_val]; exact fun i hi => (u i hi).1
  · have zero := audit_zero hG hb hc fun j hj => fourth hG k h₂ h₃ (sdiff_subset_sdiff signers_sub (Subset.refl _) hj)
    refine le_of_eq_of_le (congrArg (fun v : ZMod (Moulin.P * q) => 500 * v.valMinAbs ^ 2) ?_) (small g hg)
    rw [zero]
    simp only [audL, LinearMap.coe_mk, AddHom.coe_mk, cut, if_pos hg, Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul, one_mul]
    rw [left_sum]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨ma, lt⟩ := audited_at drawn.1 drawn.2 (mem_range.1 (mem_filter.1 hn).1)
    obtain ⟨x, ex, -, u⟩ := seen _ ma
    have md : n % 2816 < 2816 := Nat.mod_lt _ (by norm_num)
    have same : maskAt t (dealtTo w h) (2816 * x + n % 2816) = maskAt t (own w t h e) (2816 * x + n % 2816) := maskAt_congr fun j _ => (mask_own hG k (by omega)).symm
    rw [pos, ← ex, err_at md, slip, ZMod.coe_valMinAbs, same, show (2816 * x.1 + n % 2816) / 2816 = x by omega, show (2816 * x.1 + n % 2816) % 2816 = n % 2816 by omega]
    congr 2
    exact (map_sum (flatL ℤ (n % 2816)) ..).trans (sum_congr rfl fun i hi => by rw [ex, (u i hi).2]; rfl)
end MoulinMajority.Sealed.Identify.Sure.Audit
