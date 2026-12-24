import Refine.SeedEngineFirm.Proof.SearchOwner.TieSums
import Refine.SeedEngineFirm.Proof.HonestSearch.Plain
/-! # The messages of a true sender at sum places -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Owner
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Fit (mem_listed' sum_listed)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len : ℕ} {o : Own R} {log : ℕ → ℕ → Bytes}

theorem pair_and {U j l : ℕ} (ne : l ≠ j) : U &&& (2 ^ j + 2 ^ l) = 2 ^ j + 2 ^ l ↔ U.testBit j ∧ U.testBit l := by
  rw [← or_two_pow_pair ne.symm]
  refine ⟨fun e => ⟨by simpa using congrArg (·.testBit j) e, by simpa using congrArg (·.testBit l) e⟩, fun e => ?_⟩
  rw [Nat.and_comm]; exact pair_in e.1 e.2
/-- The sign of the pad with l. -/
def sign (j l : ℕ) : R := if j < l then 1 else -1
variable (h : Honestly C I v len o log) (hF : C.whole = .F)
include h hF
theorem small_cast (a : ℕ) : Small C (a : R) := by
  have kn := h.laws.known
  have s := small_small h (a := a % SeedEngine.q)
  clear h
  cases kn <;> try cases hF
  have := s (Nat.mod_lt _ (by norm_num [SeedEngine.q]))
  rwa [show small deadF (a % SeedEngine.q) = ((a % SeedEngine.q : ℕ) : F) from rfl, ← map_natCast toF, ZMod.natCast_mod, map_natCast] at this
theorem small_weight (U j s : ℕ) : Small C (C.weight v.P.terms U j s) := by
  have kn := h.laws.known
  have s' := small_cast h hF
  clear h
  cases kn <;> try cases hF
  have := s' (weightQ U j s).val
  rwa [← map_natCast toF, ZMod.natCast_zmod_val] at this
theorem small_lane (u : Vec) (i : ℕ) : Small C (C.lane .Residue u i) := by
  have kn := h.laws.known
  have s' := small_cast h hF
  clear h
  cases kn <;> try cases hF
  exact (tieF.lane u i).symm ▸ s' _
theorem agree_eq {a b : R} (ha : Small C a) (hb : Small C b) {n} (e : C.Agree n a b) : a = b := by
  obtain ⟨l, hl⟩ := ha.sub h hb
  have nw : ¬ C.Wide := by rw [Dead.Wide, Dead.cls, hF]; decide
  rw [Dead.Agree, h.laws.coords _ _ hl] at e
  rw [← sub_eq_zero, ← hl.2.2, ← h.laws.zero.1.2.2]
  exact congrArg _ (List.eq_replicate_iff.2 ⟨hl.1, fun c m => by simpa [nw] using e c m⟩)
theorem small_sum {α : Type} {l : List α} {f : α → R} (k : ∀ a ∈ l, Small C (f a)) : Small C (l.map f).sum := by
  induction l with
  | nil => exact small_zero h
  | cons a l ih => exact (k a (.head _)).add h (ih fun b m => k b (.tail _ m))
theorem small_sign (j l : ℕ) : Small C (sign j l : R) := by
  have one : Small C (1 : R) := by simpa using small_cast h hF 1
  unfold sign; split
  exacts [one, by simpa using (small_zero h).sub h one]
/-- The message at a sum place is the term with the pads. -/
theorem sum_message {a} (ha : a ∈ (summed v.P).zipIdx) (sd : Sends (step v.P a.1.place.val) o.me) {t : ℕ → R} (st : ∀ n, Small C (t n))
    (sent : ∀ n < (step v.P a.1.place.val).count.val, Sent C v o log a.1.place.val n (t n)) :
    ∃ m, ((carrier v.P a.1.place.val).bind fun u => vectorOf log v.P a.1.place.val u o.me) = some m ∧ ∀ n < (step v.P a.1.place.val).count.val,
      C.lane .Residue m n = t n + ∑ l ∈ (members (step v.P a.1.place.val).senders.val).erase o.me, sign o.me l * pad C v o l (a.2, n) := by
  obtain ⟨lt, ea⟩ := List.mem_zipIdx' (x := a.1) (i := a.2) ha
  have ma : a.1 ∈ summed v.P := ea ▸ List.getElem_mem lt
  have eb : (summed v.P)[a.2]! = a.1 := by rw [getElem!_pos (summed v.P) _ lt, ea]
  obtain ⟨c, hc, np, ring⟩ := sum_carrier h.facts ma
  have pl := (h.facts.sums.2 _ ma).2.1
  obtain ⟨-, -, er, es, -⟩ := carrier_facts h.facts pl hc
  have one {n} (hn : n < (step v.P a.1.place.val).count.val) : ∃ m ∈ vectorOf log v.P a.1.place.val c o.me,
      C.lane .Residue m n = t n + ∑ l ∈ (members (step v.P a.1.place.val).senders.val).erase o.me, sign o.me l * pad C v o l (a.2, n) := by
    obtain ⟨-, c', hc', k⟩ := sent n hn
    obtain rfl := Option.some.inj (hc.symm.trans hc')
    obtain ⟨m, hm, -, k⟩ := k (es ▸ sd)
    refine ⟨m, hm, ?_⟩
    have each : ∀ l ∈ (listed (step v.P a.1.place.val).senders.val).erase o.me, Small C (pad C v o l (a.2, n)) ∧
        keyWeight C v c.load o.me (2 ^ o.me + 2 ^ l) * (keyValue C .Residue (siteOf v.P v.rid v.views a.1.place.val c n (2 ^ o.me + 2 ^ l))
          (spotValue o.setup (o.pairs l) (siteOf v.P v.rid v.views a.1.place.val c n (2 ^ o.me + 2 ^ l)))).getD 0 =
          sign o.me l * pad C v o l (a.2, n) := fun l hl => by
      obtain ⟨ne, ml⟩ := (listed_nodup _).mem_erase_iff.1 hl
      obtain ⟨s1, s2⟩ := pad_facts h hF (B := 2 ^ o.me + 2 ^ l) (l := l) (a := (a.2, n)) (List.mem_flatMap.2 ⟨a, ha, by
        rw [if_pos ((pair_and ne).2 ⟨sd, (mem_listed.1 ml).2⟩)]; exact List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩⟩)
      refine ⟨s1, ?_⟩
      obtain ⟨z, hz⟩ := s1
      have cls : C.cls = 1 := by rw [Dead.cls, hF]; rfl
      have top : C.top = SeedEngine.q := by rw [h.laws.sizes.2.1, cls]; rfl
      have p1 : C.parts = 1 := by rw [h.laws.sizes.2.2.1, if_neg (by rw [Dead.Wide, cls]; omega)]
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (hz.1.trans p1)
      have s3 := s2 c (by rw [eb]; exact hc)
      simp only [eb, h.laws.coords _ _ hz] at s3
      have cnt : (siteOf v.P v.rid v.views a.1.place.val c n (2 ^ o.me + 2 ^ l)).count = 1 := by simp [siteOf, offsets, er, ring, np]
      have up := Codes.unpackQ_pack (l := [b]) (top ▸ hz.2.1)
      rw [← s3, keyWeight, if_neg np, sign, ← hz.2.2]
      simp only [pair_low ne, keyValue, show classOf .Residue = 1 from rfl, if_true, cnt, show unpackQ 1 _ = _ from up]
      split <;> simp [*, small]
    simp only [ring, IsWhole, if_false, if_neg np, padKeys, es, List.map_map, Function.comp_def] at k
    rw [List.map_congr_left fun l hl => (each l hl).2] at k
    rw [agree_eq h hF (small_lane h hF _ _) ((small_sum h hF fun l hl => (small_sign h hF _ _).mul h (each l hl).1).add h (st n)) k, add_comm,
      ← listed_toFinset, ← List.sum_toFinset _ ((listed_nodup _).erase _)]
    congr 2
    ext l; simp [(listed_nodup _).mem_erase_iff]
  obtain ⟨m, hm, -⟩ := one (h.facts.plan.1.steps _ pl).2.1
  refine ⟨m, by rw [hc]; exact hm, fun n hn => ?_⟩
  obtain ⟨m', hm', e⟩ := one hn
  rwa [Option.some.inj (hm.symm.trans hm')]
omit hF in
/-- The pads in all sum places are the pads with all others. -/
theorem pads_total : ((((summed v.P).zipIdx.filter fun a => Sends (step v.P a.1.place.val) o.me)).map fun a =>
      ∑ n ∈ range (step v.P a.1.place.val).count.val, laneWeight C v (a.2, n) *
        ∑ l ∈ (members (step v.P a.1.place.val).senders.val).erase o.me, sign o.me l * pad C v o l (a.2, n)).sum =
    ∑ l ∈ (members (preparers v.P)).erase o.me, sign o.me l * weighedPads C v o l (0, (shared v.P (2 ^ o.me + 2 ^ l)).length) := by
  simp only [weighedPads, range', List.drop_zero, Nat.sub_zero, List.take_length]
  simp only [shared, flat_total, ← List.sum_map_mul_left, swap_list, filter_sum]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  have sub : members (step v.P a.1.place.val).senders.val ⊆ members (preparers v.P) := by
    rw [← (h.facts.plan.1.steps _ (h.facts.sums.2 _ (List.fst_mem_of_mem_zipIdx ha)).2.1).2.2.2.2.2.2.1, SeedEngineFirm.Proof.Fit.members_and]
    exact inter_subset_right
  rw [sum_congr (s₁ := (members (preparers v.P)).erase o.me) rfl (g := fun l => if Sends (step v.P a.1.place.val) o.me ∧ l ∈ members (step v.P a.1.place.val).senders.val then
    ∑ n ∈ range (step v.P a.1.place.val).count.val, laneWeight C v (a.2, n) * (sign o.me l * pad C v o l (a.2, n)) else 0) fun l hl => ?_]
  · by_cases s : Sends (step v.P a.1.place.val) o.me
    swap
    · simp [s]
    simp only [s, decide_true, if_true, true_and, mul_sum]
    rw [sum_comm, ← sum_filter]
    refine sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
    simp only [mem_erase, mem_filter]
    exact ⟨fun k => ⟨⟨k.1, sub k.2⟩, k.2⟩, fun k => ⟨k.1.1, k.2⟩⟩
  obtain ⟨ne, ml⟩ := mem_erase.1 hl
  simp only [pair_and ne, mem_members, (mem_members.1 ml).1, true_and, Sends]
  split
  · simp only [List.map_map, Function.comp_def, range_total]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  · rfl

end Refine.SeedEngineFirm.Dispute.Owner
