import Aggregate.Built.Witness.Playable
import Aggregate.Flat.Proof.Fill.Top
import Aggregate.Flat.Witness.Accepts
open Aggregate.Iop Aggregate.Iop.Fields

/-! # Valid signatures give a proof that can pass: the join with the opening -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Circuit.Rounds.Prot Aggregate.Reader Aggregate.Flat.Live
open Aggregate.Iop.Fields (K E2)
open Fips204 (real ml65 expandA pkDecode verifyInternal)

theorem Proof.fills : Fills := Full.fills

theorem nonces : ∀ x ∈ systems, (6 ≤ x.2.1 ∧ (x.2.2.2.head?.map Lv.k = some 6)) ∧ ∀ l ∈ x.2.2.2, (1 / 2 ^ 25 : ℚ) < Iop.pass l.gq := by
  decide +kernel

theorem Proof.complete : Complete := by
  refine ⟨?_, fun x sig hx hs => ?_⟩
  · obtain ⟨pk, M, sig, hv⟩ := Built.some_signature
    refine ⟨⟨[pk], {0}, fun _ => M, true⟩, fun _ => sig, ⟨by simp, singleton_nonempty 0, by simp, fun k h => ?_⟩, fun i hi => ?_⟩
    · obtain rfl := List.mem_singleton.1 h
      simp only [verifyInternal, Fips204.verifyMu, Bind.bind, pure] at hv
      split_ifs at hv with hl
      · cases hv
      refine ⟨(not_not.1 (not_or.1 hl).1).trans (by decide +kernel), .least, ?_⟩
      split at hv
      · obtain ⟨A, a, -⟩ := Option.bind_eq_some_iff.1 hv
        exact Option.isSome_iff_exists.2 ⟨A, a⟩
      · cases hv
    · obtain rfl := mem_singleton.1 hi
      exact ⟨.least, by decide, hv⟩
  obtain ⟨y, hy⟩ := byte_known x
  obtain ⟨l, hl⟩ : ∃ l, y.2.2.head? = some l := Option.isSome_iff_exists.1 (by
    have := (plain_numbers.2 _ (mem_of_lookup hy)).2.1.2.1
    cases h : y.2.2 <;> simp_all)
  refine ⟨y, hy, l, hl, ?_⟩
  have hm := mem_of_lookup hy
  obtain ⟨⟨n6, k6⟩, gq⟩ := nonces _ hm
  replace n6 : 6 ≤ y.1 := n6
  have k6 : l.k = 6 := by simpa [Option.mem_def.1 hl] using k6
  have ok := (pub_ok hx hy).1
  have one : ∀ j, ∃ z, j < #x.signers → circuit.check z ∧ (x.data y).Mu j z ∧ (x.data y).Ring j z ∧
      (∀ i, 8184 ≤ i → z i = 0) ∧ signatureOf real (x.key (x.index j)) (x.message (x.index j))
        (.of fun c g => .of fun u => Decode.digit (Decode.blk z) (g + 6 * c) u) = sig (x.index j) := fun j => by
    by_cases hj : j < #x.signers
    · obtain ⟨b, hb, hv⟩ := hs _ (index_nth hj).2
      obtain ⟨z, a, b, c, d, e⟩ := fills y _ (fun j => x.key (x.index j)) (fun j i => (x.mu (x.index j)).getD i 0) j _ _ b
        hj hb hv fun _ => rfl
      exact ⟨z, fun _ => ⟨a, b, c, d, e⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose z hz using one
  let T := Live.tableOf y.1 fun j => if j < #x.signers then z j else 0
  have e : ∀ j < #x.signers, slotOf y.1 T j = z j := fun j hj => funext fun i => by
    rw [slot_tableOf n6, if_pos hj]
    split_ifs with h
    exacts [rfl, ((hz j hj).2.2.2.1 i (by omega)).symm]
  have holds : (x.data y).Holds T := fun j hj => by
    show circuit.check (slotOf y.1 T j) ∧ (x.data y).Mu j (slotOf y.1 T j) ∧ (x.data y).Ring j (slotOf y.1 T j)
    rw [e j hj]; exact ⟨(hz j hj).1, (hz j hj).2.1, (hz j hj).2.2.1⟩
  have zero : ∀ i, #x.signers ≤ 2 ^ (y.1 - 6) * (i / 2 ^ (y.1 + 7)) → T i = 0 := fun i hi => by
    simp only [T, Live.tableOf, if_neg (show ¬ i % 2 ^ (y.1 - 6) + 2 ^ (y.1 - 6) * (i / 2 ^ (y.1 + 7)) < #x.signers by omega)]
    simp [Fields.word]
  have p : 0 < 2 ^ (y.1 - 6) := by positivity
  have n7 : y.1 + 13 - l.k = y.1 + 7 := by omega
  have honest : Honest Fields.cm (y.1 + 13) l T fun r t =>
      enc (y.1 + 7) (fun j => T (t * 2 ^ (y.1 + 7) + j)) (Fields.cm r) := by
    refine ⟨fun i hi => zero i (ok.2.2.trans ?_), fun _ _ _ _ => by rw [n7]⟩
    calc (2 : ℕ) ^ y.1 = 2 ^ (y.1 - 6) * 2 ^ 6 := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [← pow_add, add_comm, add_assoc]))
  refine ⟨T, _, fun j hj => by rw [e j hj]; exact (hz j hj).2.2.2.2, holds, honest, fun r t ht => sum_eq_zero fun j hj => ?_, ?_⟩
  · beta_reduce
    rw [zero _ ?_, zero_mul]
    rw [mul_comm t, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (mem_range.1 hj), add_zero]
    have := Nat.lt_mul_div_succ (#x.signers + 2 ^ (y.1 - 6) - 1) p
    have := Nat.mul_le_mul_left (2 ^ (y.1 - 6)) ht
    rw [Nat.mul_succ] at *
    omega
  · obtain ⟨rest, hr⟩ : ∃ rest, y.2.2 = l :: rest := List.head?_eq_some_iff.1 hl
    refine opening_complete K E2 5 (1 / 2 ^ 142) _ Fields.cm (kind y) l rest _ T _ hr
      (by rw [fintypeCard_E2]; exact (plain_numbers.2 _ hm).2.2.2) honest (by norm_num)
      (by rw [fintypeCard_E2, Levels.pow4]; norm_num [Iop.pass, eighths, Nat.choose]) gq fun h => ?_
    exact frontLive.1 (x.data y) T ok ⟨holds, fun j hj i => by
        show slotOf y.1 T j i = 0
        rw [slot_tableOf n6, if_neg (show ¬ j < #x.signers from not_lt.2 hj)]; simp,
      fun j hj i _ => by show slotOf y.1 T j _ = 0; rw [e j hj]; exact (hz j hj).2.2.2.1 _ (by omega)⟩
      (h.mono (ENNReal.ofReal_le_ofReal (by norm_num)) fun _ a => a)

end Aggregate.Flat
