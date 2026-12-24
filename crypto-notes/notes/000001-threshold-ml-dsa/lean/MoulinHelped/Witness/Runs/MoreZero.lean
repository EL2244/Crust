import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.WitLive
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Witness.Runs.ReqLate
import MoulinHelped.Witness.Runs.RestFitsShare
open Common Moulin.Proof MoulinMajority MoulinHelped.Fast.Witness
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)

theorem tz_zero_late (hG : G.Ok) (ht : t.Ok) (hS : S.Nonempty) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0)
    (hz : ZeroKeep t own) (hnew : t.receivers = ∅ := by first | rfl | assumption) :
    ∃ c3 : ℕ → Vals, (∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 3 i).2 = some c3) ∧
      ∀ c < 1536, (c3 (c % (t.f + 1)) (c / (t.f + 1))).1 = 0 := by
  obtain ⟨K, hK, hK0⟩ := hz.key
  obtain ⟨Qc, hQ, hQ0⟩ := hz.qm
  obtain ⟨Bc, hB, hB0⟩ := hz.bits
  obtain ⟨Om, hOm, -⟩ := hz.om
  obtain ⟨Mb, hMb, -⟩ := hz.mb
  beta_reduce at hK hQ hB hOm hMb
  obtain ⟨i₀, -⟩ := ht.2.1
  have hinj : Set.InjOn G.point (t.parties : Set (Party G)) := ((hG.2 t.committee).1.injOn).mono fun a ha => ht.1 ha
  have h128 : ∀ a ∈ t.parties, G.point a ≤ 128 := fun a _ => (hG.1 a).2
  have hcard : t.f + 1 ≤ #t.parties := by
    have := card_le_card (dealers_subset t)
    rw [List.toFinset_card_of_nodup (dealers_nodup t)] at this; have := dealers_gt hG ht; omega
  obtain ⟨c1, hc1⟩ := fit_one_curve g t S own D₀ ⟨Om, hOm⟩ i₀
  have h1 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 i).2 = some c1 := fun i => by
    rw [heard_same g t S own _ 1 (not_spread_key g t S own D₀ 1 rfl) i i₀]; exact hc1
  obtain ⟨X, hX, hX0⟩ := tz_curve_zero t own _ (hA (rhoOf fun l => (c1 0 l).1)) hK hQ hK0 hQ0
  have h2 : ∀ j, ∀ i ∈ t.parties, (heardAt g t S own (keyQ t D₀) 2 j).2 i =
      curve t.f (fun m => codeword t.f (cut (1536, 0) (X m)) (G.point j)) (G.point i) := fun j i hi => by
    rw [heard_two_of g t S own D₀ hS h1 j i, hX i hi, symbols_curve]
  choose oa hoa using fun j => fit_of_curve (h2 j)
  have hY : ∀ i, oa i 0 = codeword t.f (cut (1536, 0) (X 0)) (G.point i) := fun i =>
    fit_unique hinj h128 hcard (hoa i) (h2 i) 0 (Nat.zero_le _)
  have hM : ∀ i ∈ t.parties, movedValues (own i) = curve t.f (fun m => movedL (K m, Mb m)) (G.point i) := fun i hi => by
    rw [moved_eq, hK i hi, hMb i hi, curve_pair, map_curve movedL]
  obtain ⟨c3, hc3⟩ := fit_three_curve g t D₀ S own h1 hoa (fun i _ => (hY i).trans (symbols_eq _ _ _)) hB hK hMb i₀
  have h3 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 3 i).2 = some c3 := fun i => by
    rw [heard_same g t S own _ 3 (not_spread_key g t S own D₀ 3 rfl) i i₀]; exact hc3
  obtain ⟨hTz, -⟩ := spread_list hinj h128 hc3 subset_rfl hcard (1536, 0) (cut (1536, 0) (X 0))
    (fun m => cat (2, 0) (Bc m) (rowsOn (g (Ora.tie (D₀.reply 1).sid fun l => (c1 0 l).1)) (movedL (K m, Mb m))))
    fun i hi => by
      rw [heard_three g t D₀ S own h1 hoa i₀ i hi, hY i, hB i hi, hM i hi, rowsOn_eq, map_curve (rowsRawL _),
        map_curve (cutL _), cat_curve]
      rfl
  refine ⟨c3, h3, fun c hc => ?_⟩
  have hTz' : (cut (1536, 0) fun k => c3 (k % (t.f + 1)) (k / (t.f + 1))) = cut (1536, 0) (cut (1536, 0) (X 0)) := hTz
  simpa [cut, hc, hX0] using congrArg (fun v => (v c).1) hTz'

theorem store_T (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hS : S.Nonempty) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0)
    (hz : ZeroKeep t own) (hk : t.slots = 0 := by first | rfl | assumption) : ∃ key : KeyInfo, key.committee = t.committee ∧ key.runNo = 0 ∧ key.t = 0 ∧
      (∀ j, Ask.store key (shareOf (firstLate g t S own D₀)) ∈ (lateAt g t S own (keyQ t D₀) 8 j).1) ∧
      ∀ j, Ask.report key ∈ (lateAt g t S own (keyQ t D₀) 9 j).1 := by
  obtain ⟨c1, c3', c4, c5, c6, c7, hgo⟩ := late_goes G g t S own D₀ hG ht hn hk hS hA hz
  obtain ⟨c3, h3, hc3⟩ := tz_zero_late g t S own D₀ hG ht hS hA hz
  obtain ⟨i₀, -⟩ := hS
  obtain rfl : c3' = c3 := Option.some.inj (((hgo i₀).2.2.1).symm.trans (h3 i₀))
  refine ⟨keyMade t c1 c3', rfl, rfl, ?_, fun j => ?_, fun j => ?_⟩
  · show reduced _ = 0
    rw [← Chain.reduced_zero]
    congr 1; funext c
    have hc : c.val < 1536 := c.2
    simp only [cut, if_pos hc, hc3 c hc, Pi.zero_apply]
  all_goals
    obtain ⟨h1, ⟨oa, ha⟩, h3, hreq, h4, h5, h6, h7, hz⟩ := hgo j
    have hw := walk_eight g t D₀ j _ _ _ _ _ _ _ _ h1 ha h3 hreq h4 h5 h6 h7 hz
    rw [lateAt_walk]; simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append, List.cons_append]
  · rw [hw.1]; exact List.mem_singleton_self _
  · rw [hw.2.2]; exact List.mem_singleton_self _

theorem share_zero (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hz : ZeroKeep t own) (hk : t.slots = 0 := by first | rfl | assumption) :
    ∃ c : ℕ → Vals, cut (2944, 1280) (c 0) = 0 ∧ TrueTags (c 0) ∧
    ∀ j ∈ t.parties, shareOf (firstLate g t S own D₀) (own j) = curve t.f c (G.point j) := by
  obtain ⟨K, hK, hK0⟩ := hz.key
  obtain ⟨Mb, hMb, -⟩ := hz.mb
  obtain ⟨Gd, hGd, -⟩ := hz.guard
  obtain ⟨Ts, hTs, -⟩ := hz.test
  beta_reduce at hK hMb hGd hTs
  obtain ⟨i₀, -⟩ := ht.2.1
  set C := tagCurve K Mb Gd Ts
  have hC : ∀ i ∈ t.parties, Same (own i) (curve t.f C (G.point i)) := fun i hi =>
    same_curve (hK i hi) (hMb i hi) (hGd i hi) (hTs i hi)
  have hM : ∀ i ∈ t.parties, movedValues (own i) = curve t.f (fun m => movedL (K m, Mb m)) (G.point i) := fun i hi => by
    rw [moved_eq, hK i hi, hMb i hi, curve_pair, map_curve movedL]
  have hsum := sum_moved g t S own D₀ hG ht hM hz.pad hz.wide i₀
  have htag := tag_sum g t S own D₀ hG ht hn hk hC hz.pad i₀
  change cut (1301, 1301) (firstLate g t S own D₀).sum = _ at hsum
  change skip (1301, 1301) (firstLate g t S own D₀).sum = _ at htag
  generalize firstLate g t S own D₀ = r at hsum htag
  refine ⟨fun k => if k = 0 then keyTagged r.sum (C 0) else keyTaggedLin r.sum (C k), ?_, ?_, fun j hj => ?_⟩
  · simp only [if_true]
    rw [cut_keyTagged]
    funext k
    by_cases hk : k < 1280
    · have h2 : k < 1301 := by omega
      have e : r.sum k = ((movedL (K 0, Mb 0) k).1, -(movedL (K 0, Mb 0) k).2) := by
        have := congrFun hsum k; simpa [cut, h2] using this
      simp [cut, hk, e, movedL, cat, C, tagCurve, hK0]
    · simp [cut, hk, C, tagCurve, hK0]
  · simp only [if_true]
    have := (keyTagged_parts r.sum (C 0)).2.2
    rw [htag, sub_self, show cut (2952, 1296) (0 : Vals) = 0 from map_zero (cutL _), neg_zero] at this
    exact this
  · rw [shareOf, keyTagged_same (hC j hj), (aff_keyTagged r.sum).curve]

theorem plain_zero' (r : Row) : keyAndGram r 0 = 0 := by
  funext k
  simp [keyAndGram, cut, flat, Moulin.Engine.nth, Moulin.Proof.gram, Chain.paired_zero]

theorem whole_tag {s : State G} (A : Mat) {key : KeyInfo} (hT : key.t = 0) {c : ℕ → Vals} (hc : cut (2944, 1280) (c 0) = 0)
    (htt : TrueTags (c 0)) (h : ∀ j ∈ G.members key.committee \ G.corrupt, (j, key, curve (G.f key.committee) c (G.point j)) ∈ s.stored) :
    s.Consistent A key 0 := by
  refine ⟨by simp [InRange, size], by simp [Passes, gram', Moulin.Proof.gram, Chain.paired_zero, sides], ?_, c,
    by rw [hc, plain_zero'], htt, h⟩
  have h5 : modq (0 : Vec 5 ℤ) = 0 := funext fun _ => Int.cast_zero
  have h6 : modq (0 : Vec 6 ℤ) = 0 := funext fun _ => Int.cast_zero
  rw [hT]; funext c
  simp [Common.image, Mat.app, h5, h6, Chain.ring_right]

end MoulinHelped.Witness.More
