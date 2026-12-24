import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import MoulinMajority.Witness.Runs.ReqGen
import MoulinMajority.Witness.Runs.RestFitsShare
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)

theorem tz_zero_late (hG : G.Ok) (ht : t.Ok) (hS : S.Nonempty) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0)
    (hz : ZeroKeep t own) : ∃ c3 : ℕ → Vals, (∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 3 i).2 = some c3) ∧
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
    rw [List.toFinset_card_of_nodup (dealers_nodup t)] at this; have := dealers_ge hG ht; omega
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

theorem walk_four_rec (i : Party G) (γ0 γ1 a γ3 : Broadcast G × (Party G → Vals)) {c1 oa c3 : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (ha : fit G.point t.parties t.f a.2 = some oa)
    (h3 : fit G.point t.parties t.f γ3.2 = some c3) {key : KeyInfo} {sh : OutputShares → Vals}
    (hs : (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3]).1 = [.store key sh])
    (hnf : (walkLog g (keyQ t D₀ i) [γ0, γ1, a, γ3]).2 ≠ .fail) :
    key.runNo = 0 ∧ key.t = reduced fun c => (cut (1536, 0) (fun k => c3 (k % (t.f + 1)) (k / (t.f + 1))) c).1 := by
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, ha, h3, Option.elim, keyLate_pure] at hnf hs
  simp only [require] at hnf hs
  split_ifs at hnf hs
  · simp only [PartySteps.bind_eq, PartySteps.bind, storing, ask, exchange, servedLog, List.cons.injEq, Ask.store.injEq,
      and_true] at hs
    obtain ⟨rfl, -⟩ := hs
    exact ⟨rfl, rfl⟩
  all_goals simp [PartySteps.bind, servedLog] at hnf

theorem store_T (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hS : S.Nonempty) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0)
    (hz : ZeroKeep t own) (hk : t.slots = 0 := by first | rfl | assumption) : ∃ key : KeyInfo, key.committee = t.committee ∧ key.runNo = 0 ∧ key.t = 0 ∧
      (∀ j, Ask.store key (shareOf (firstLate g t S own D₀)) ∈ (lateAt g t S own (keyQ t D₀) 4 j).1) ∧
      ∀ j, Ask.report key ∈ (lateAt g t S own (keyQ t D₀) 5 j).1 := by
  have hgo := late_goes G g t S own D₀ hG ht hn hk hS hA hz
  have hnofail := hgo.nofail
  obtain ⟨c1, c3', hgo⟩ := hgo
  obtain ⟨c3, h3, hc3⟩ := tz_zero_late g t S own D₀ hG ht hS hA hz
  obtain ⟨i₀, -⟩ := hS
  have hw : ∀ n j, lateAt g t S own (keyQ t D₀) n j =
      walkLog g (keyQ t D₀ j) ((List.range n).map fun m => heardAt g t S own (keyQ t D₀) m j) :=
    fun n j => lateAt_walk g t S _ _ j n
  set γ := fun m j => heardAt g t S own (keyQ t D₀) m j with hγ
  have e0 : ∀ i j, γ 0 i = γ 0 j := heard_same g t S own (keyQ t D₀) 0 (not_spread_key g t S own D₀ 0 rfl)
  have e1 : ∀ i j, γ 1 i = γ 1 j := heard_same g t S own (keyQ t D₀) 1 (not_spread_key g t S own D₀ 1 rfl)
  have e3 : ∀ i j, γ 3 i = γ 3 j := heard_same g t S own (keyQ t D₀) 3 (not_spread_key g t S own D₀ 3 rfl)
  have hnf4 : ∀ j, (walkLog g (keyQ t D₀ j) [γ 0 j, γ 1 j, γ 2 j, γ 3 j]).2 ≠ .fail := fun j => by
    have := hnofail 4 (by norm_num) j
    rw [lq, hw] at this
    simpa [List.range_succ] using this
  obtain ⟨oa, ha⟩ := (hgo i₀).2.1
  obtain ⟨key, sh, hlog, hhome⟩ := walk_four_store g t _ i₀ (γ 0 i₀) (γ 1 i₀) (γ 2 i₀) (γ 3 i₀) (hgo i₀).1 ha (hnf4 i₀)
  have hsame : ∀ j, (walkLog g (keyQ t D₀ j) [γ 0 j, γ 1 j, γ 2 j, γ 3 j]).1 = [.store key sh] := fun j => by
    obtain ⟨ob, hb⟩ := (hgo j).2.1
    rw [e0 j i₀, e1 j i₀, e3 j i₀, ← hlog]
    exact congrArg Prod.fst (walk_four_eq g t _ i₀ j (γ 0 i₀) (γ 1 i₀) (γ 2 i₀) (γ 2 j) (γ 3 i₀) (hgo i₀).1 ha hb).symm
  have hst : ∀ j, Ask.store key sh ∈ (lateAt g t S own (keyQ t D₀) 4 j).1 := fun j => by
    rw [hw]; simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append, List.cons_append]
    rw [hsame j]; exact List.mem_singleton_self _
  have hrec := walk_four_rec g t D₀ i₀ _ _ _ _ (hgo i₀).1 ha (h3 i₀) hlog (hnf4 i₀)
  refine ⟨key, hhome, hrec.1, ?_, fun j => by rw [← store_share g t S own D₀ (hst j)]; exact hst j, fun j => ?_⟩
  · rw [hrec.2, ← Chain.reduced_zero]
    congr 1; funext c
    have hc : c.val < 1536 := c.2
    simp only [cut, if_pos hc, hc3 c hc, Pi.zero_apply]
  · rw [hw]; simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append, List.cons_append]
    obtain ⟨ob, hb⟩ := (hgo j).2.1
    rw [walk_five_report g t _ j (γ 0 j) (γ 1 j) (γ 2 j) (γ 3 j) (γ 4 j) (hgo j).1 hb (hsame j) (hnf4 j)]
    exact List.mem_singleton_self _

theorem share_zero (hG : G.Ok) (ht : t.Ok) (hz : ZeroKeep t own) (hk : t.slots = 0 := by first | rfl | assumption) :
    ∃ c : ℕ → Vals, c 0 = 0 ∧
    ∀ j ∈ t.parties, shareOf (firstLate g t S own D₀) (own j) = curve t.f c (G.point j) := by
  obtain ⟨K, hK, hK0⟩ := hz.key
  obtain ⟨Mb, hMb, -⟩ := hz.mb
  beta_reduce at hK hMb
  obtain ⟨i₀, -⟩ := ht.2.1
  have hM : ∀ i ∈ t.parties, movedValues (own i) = curve t.f (fun m => movedL (K m, Mb m)) (G.point i) := fun i hi => by
    rw [moved_eq, hK i hi, hMb i hi, curve_pair, map_curve movedL]
  have hsum : (firstLate g t S own D₀).sum = _ := sum_moved g t S own D₀ hG ht hM hz.pad hz.wide i₀
  generalize firstLate g t S own D₀ = r at hsum
  refine ⟨fun m => cut (2944, 1280) fun k => ((K m k).1, (Mb m k).2 +
    if m = 0 then (((r.sum k).1.valMinAbs : ℤ) : Fq) + (r.sum k).2 else 0), ?_, fun j hj => ?_⟩
  · funext k
    by_cases hk : k < 1280
    · have h2 : k < 1301 := by omega
      simp [cut, hsum, hK0, hk, h2, movedL, cat]
    · simp [cut, hK0, hk]
  · funext k
    simp only [shareOf, hK j hj, hMb j hj]
    apply Prod.ext
    · simp only [cut, curve_fst]; split_ifs <;> simp
    · simp only [cut, curve_snd]
      split_ifs
      · simp [mul_add, sum_add_distrib, add_assoc]
      · simp

theorem plain_zero' (r : Row) : keyAndGram r 0 = 0 := by
  funext k
  simp [keyAndGram, cut, flat, Moulin.Engine.nth, Moulin.Proof.gram, Chain.paired_zero]

theorem whole_zero {s : State G} (A : Mat) {key : KeyInfo} (hT : key.t = 0) {c : ℕ → Vals} (hc : c 0 = 0)
    (h : ∀ j ∈ G.members key.committee \ G.corrupt, (j, key, curve (G.f key.committee) c (G.point j)) ∈ s.stored) : s.Consistent A key 0 := by
  refine ⟨by simp [InRange, size], by simp [Passes, gram', Moulin.Proof.gram, Chain.paired_zero, sides], ?_, c,
    by rw [hc, plain_zero'], h⟩
  have h5 : modq (0 : Vec 5 ℤ) = 0 := funext fun _ => Int.cast_zero
  have h6 : modq (0 : Vec 6 ℤ) = 0 := funext fun _ => Int.cast_zero
  rw [hT]; funext c
  simp [Common.image, Mat.app, h5, h6, Chain.ring_right]
end MoulinMajority.Witness.More
