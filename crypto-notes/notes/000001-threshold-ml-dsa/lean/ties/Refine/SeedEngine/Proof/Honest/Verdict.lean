import Refine.SeedEngine.Proof.Honest.VerdictSent
/-! # Verdict passes if the blinded sums add up to zero -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
namespace Verdict
variable {aes : Cipher} {P : Plan} {k : ℕ → keys.Keys} {g : Bytes} {x x' : ℕ → Party} {m : ℕ → Bytes}

def senders (P : Plan) : List ℕ := (ranks P).filter fun j => (preparers P).testBit (holder P j)
theorem message_at (m : ℕ → Bytes) {a} (ha : a ∈ ranks P) : ((allTargets P).map m)[a]! = m (holder P a) := by
  have := mem_ranks.1 ha
  simp [holder, this]
theorem pad_symm (A : Matched P k) {a b} (ha : a ∈ allTargets P) (hb : b ∈ allTargets P) (ne : a ≠ b) (rings u i) :
    pad (k a) rings u g b i = pad (k b) rings u g a i := by
  rw [pad, pad, A.tape ha hb ne.symm]
theorem members_with (h : OnFields P) {v} (hv : v ∈ ranks P) :
    members (preparers P ||| 2 ^ holder P v) = insert (holder P v) (members (preparers P)) := by
  have := h.target_lt (holder_mem hv)
  have := h.n_le
  ext j
  simp only [members, Finset.mem_filter, Finset.mem_range, Nat.testBit_or, Nat.testBit_two_pow, Finset.mem_insert, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, b | b⟩
    exacts [.inr ⟨a, b⟩, .inl b.symm]
  · rintro (rfl | ⟨a, b⟩)
    exacts [⟨by omega, .inr rfl⟩, ⟨a, .inl b⟩]
theorem sum_senders {A : Type} [AddCommMonoid A] {v} (hv : v ∈ ranks P) (f : ℕ → A) :
    (((senders P).filter (· ≠ v)).map fun a => f (holder P a)).sum = ∑ j ∈ (members (preparers P)).erase (holder P v), f j := by
  have nd : (((senders P).filter (· ≠ v)).map (holder P)).Nodup :=
    (((List.nodup_range.filter _).filter _).map_on fun a ha b hb e =>
      holder_inj (List.mem_filter.1 (List.mem_filter.1 ha).1).1 (List.mem_filter.1 (List.mem_filter.1 hb).1).1 e)
  have := List.sum_toFinset f nd
  rw [List.map_map] at this
  refine this.symm.trans (Finset.sum_congr ?_ fun _ _ => rfl)
  ext j
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, senders, Finset.mem_erase, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    have := (mem_listed.1 (holder_mem h1)).1
    exact ⟨fun e => h3 (holder_inj h1 hv e), by simp [members, this, h2]⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := exists_rank (prepares_target h2)
    exact ⟨a, ⟨⟨ha, (Finset.mem_filter.1 h2).2⟩, fun e => h1 (e ▸ rfl)⟩, rfl⟩

variable (h : Outgoing aes P k (rounds P + 1) g x x' m)
include h
theorem text_length {j} (hj : j ∈ allTargets P) {v} (e : (padded? P aes k g x j v).isSome) :
    (text' P aes k g x j v).length = 32 * (checkRings P).length :=
  bytesOf_length (whole h.plain) fun _ hi => (elems_ok h hj e hi).1
theorem message_eq {a} (ha : a ∈ senders P) : m (holder P a) =
    ((List.range ((ranks P).length - 1)).map fun i => text' P aes k g x (holder P a) (if i < a then i else i + 1)).flatten ∧
    ∀ b ∈ (List.range ((ranks P).length - 1)).map fun i => text' P aes k g x (holder P a) (if i < a then i else i + 1),
      b.length = 32 * (checkRings P).length := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
  obtain ⟨-, -, -, -, -, s1, s2⟩ := sent h h1
  have lt := mem_ranks.1 h1
  have len : (ranks P).length = (allTargets P).length := by simp [ranks]
  refine ⟨?_, fun b hb => ?_⟩
  · rw [s2, if_pos h2, len, ranks, filter_ne, if_pos lt, List.map_map]; rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    have := List.mem_range.1 hi
    exact text_length h (holder_mem h1) (s1 h2 _ (mem_ranks.2 (by split <;> omega)))
theorem lengths : ∀ a ∈ ranks P, ((allTargets P).map m)[a]!.length =
    if a ∈ senders P then eachBytes (checkRings P) * ((ranks P).length - 1) else 0 := fun a ha => by
  rw [message_at m ha, h.plain.each]
  split
  · rename_i c
    obtain ⟨e, l⟩ := message_eq h c
    rw [e, flatten_length l]; simp
  · rename_i c
    have : ¬ (preparers P).testBit (holder P a) := fun b => c (List.mem_filter.2 ⟨ha, b⟩)
    rw [(sent h ha).2.2.2.2.2.2, if_neg this]; rfl
theorem piece_eq {a v i} (ha : a ∈ senders P) (hv : v ∈ ranks P) (ne : a ≠ v) (hi : i < (checkRings P).length) :
    piece ((allTargets P).map m)[a]! (32 * ((checkRings P).length * (if a < v then v - 1 else v) + i)) 32 =
      encode (deg P) (checkRings P)[i]! (elems P aes k g x (holder P a) v i) := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
  obtain ⟨e, l⟩ := message_eq h ha
  have len : (ranks P).length = (allTargets P).length := by simp [ranks]
  have := mem_ranks.1 h1
  have := mem_ranks.1 hv
  rw [message_at m h1, e, Nat.mul_add, ← Nat.mul_assoc, ← piece_piece _ (n := 32 * (checkRings P).length) (by omega)]
  conv_lhs => enter [1]; rw [piece, chunk_flatten l (by simp only [List.length_map, List.length_range]; split <;> omega)]
  simp only [List.getElem_map, List.getElem_range]
  have : (if (if a < v then v - 1 else v) < a then (if a < v then v - 1 else v) else (if a < v then v - 1 else v) + 1) = v := by
    split_ifs <;> omega
  rw [this]
  exact bytesOf_piece (whole h.plain) (fun _ hi => (elems_ok h (holder_mem h1) ((sent h h1).2.2.2.2.2.1 h2 v hv) hi).1) hi

/-- The elements toward a target add up to zero. -/
theorem total_zero (hs : Silent aes P k x) {v i} (hv : v ∈ ranks P) (hi : i < (checkRings P).length) :
    ∑ j ∈ (members (preparers P)).erase (holder P v), val (elems P aes k g x j v i) + val (elems P aes k g x (holder P v) v i) = 0 := by
  have T := members_with h.plain hv
  have tgt : ∀ j ∈ members (preparers P ||| 2 ^ holder P v), j ∈ allTargets P := fun j hj => by
    rcases Finset.mem_insert.1 (T ▸ hj) with rfl | c
    exacts [holder_mem hv, prepares_target c]
  have ok : ∀ j ∈ members (preparers P ||| 2 ^ holder P v), (padded? P aes k g x j v).isSome := fun j hj => by
    rcases Finset.mem_insert.1 (T ▸ hj) with rfl | c
    · exact (sent h hv).1
    · obtain ⟨a, ha, rfl⟩ := exists_rank (prepares_target c)
      exact (sent h ha).2.2.2.2.2.1 (Finset.mem_filter.1 c).2 v hv
  rw [← Finset.erase_insert_eq_erase, Finset.sum_erase_add _ _ (Finset.mem_insert_self _ _), ← T,
    Finset.sum_congr rfl fun j hj => (elems_ok h (tgt j hj) (ok j hj) hi).2, Finset.sum_add_distrib,
    pairs_cancel _ (fun a b => pad (k a) (checkRings P) (holder P v) g b i) fun a ha b hb ne =>
      pad_symm h.keys (tgt a ha) (tgt b hb) ne _ _ _, add_zero,
    ← Finset.sum_subset (s₁ := members (preparers P)) (T ▸ Finset.subset_insert _ _)]
  · obtain ⟨a, b⟩ := hs v hv i (by simpa [checkRings] using hi)
    have e : ∀ j ∈ members (preparers P), val (base (ready aes (k j) (x j)) v)[i]! = val (((x j).withBlinds aes (k j)).blindedIn v i) :=
      fun j hj => by
        have c := (prepares h (prepares_target hj)).2 (Finset.mem_filter.1 hj).2
        rw [ready, if_pos c, base, if_pos (show ((x j).withBlinds aes (k j)).Prepares from c)]; rfl
    rw [Finset.sum_congr rfl e]
    exact Prod.ext (by rw [Prod.fst_sum]; exact a) (by rw [Prod.snd_sum]; exact b)
  · intro j hj hn
    have c : ¬ (x j).Prepares := fun c => hn (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).1, (prepares h (tgt j hj)).1 c⟩)
    rw [ready, if_neg c, base, if_neg c, (h.state j (tgt j hj)).1, getElem!_pos (_ : List Vec) i (by simpa using hi), List.getElem_map, val_zero]

/-- The reply to rank v is minus what the target kept. -/
theorem toward_ok (hs : Silent aes P k x) {v} (hv : v ∈ ranks P) : ∃ b, toward P (checkRings P) (senders P) ((allTargets P).map m) v = some b ∧
    b.length = 32 * (checkRings P).length ∧ negated (checkRings P) b = some (text' P aes k g x (holder P v) v) := by
  have w := whole h.plain
  have all : ∀ i, ∃ s : Vec, i < (checkRings P).length → sumOf (checkRings P)[i]! 1 (((senders P).filter (· ≠ v)).map fun j =>
      piece ((allTargets P).map m)[j]! (32 * ((checkRings P).length * (if j < v then v - 1 else v) + i)) 32) = some s ∧
      s.Fills (deg P) 1 (checkRings P)[i]! 1 ∧ s.neg = elems P aes k g x (holder P v) v i := fun i => by
    by_cases hi : i < (checkRings P).length
    · obtain ⟨s, s1, s2, s3⟩ := sumOf_ok (L := (senders P).filter (· ≠ v)) (f := fun a => elems P aes k g x (holder P a) v i)
        h.plain.degree (plain_of (w i hi)) fun a ha => by
          obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_filter.1 ha).1
          exact (elems_ok h (holder_mem h1) ((sent h h1).2.2.2.2.2.1 h2 v hv) hi).1
      refine ⟨s, fun _ => ⟨?_, s2, val_inj (w i hi) s2.neg (elems_ok h (holder_mem hv) (sent h hv).1 hi).1 ?_⟩⟩
      · rw [← s1]
        congr 1
        exact List.map_congr_left fun a ha => piece_eq h (List.mem_filter.1 ha).1 hv (by simpa using (List.mem_filter.1 ha).2) hi
      · rw [val_neg, s3, sum_senders hv fun j => val (elems P aes k g x j v i)]
        exact neg_eq_of_add_eq_zero_right (total_zero h hs hv hi)
    · exact ⟨.none, fun c => (hi c).elim⟩
  choose S hS using all
  refine ⟨bytesOf (deg P) (checkRings P) S, ?_, bytesOf_length w fun i hi => (hS i hi).2.1, ?_⟩
  · unfold toward
    rw [Option.map_eq_some_iff]
    refine ⟨_, mapM_some.2 ?_, rfl⟩
    rw [List.map_map]
    exact List.map_congr_left fun i hi => by
      have hi := List.mem_range.1 hi
      have := (hS i hi).1
      simp only [Nat.mul_add, ← Nat.mul_assoc] at this
      rw [h.plain.each, w.each hi.le, w.bytes hi, this]; rfl
  · rw [negated_bytes w (fun i hi => (hS i hi).2.1) h.plain.degree, text', bytesOf, bytesOf]
    congr 2
    exact List.map_congr_left fun i hi => by rw [(hS i (List.mem_range.1 hi)).2.2]
end Verdict
open Verdict

theorem verdict_passes {aes P k g x x' m} (u) (h : Outgoing aes P k (rounds P + 1) g x x' m) (hs : Silent aes P k x) :
    ∃ reply : ℕ → Bytes, coordinate P ⟨g, some (rounds P + 1), u⟩ ((allTargets P).map m) =
      (.ok ((allTargets P).map reply), ⟨g, some (rounds P + 2), u⟩) ∧
    ∀ j ∈ allTargets P, ((x' j).finish (reply j)).1 = .ok g ∧ ((x' j).finish (reply j)).2.stage = .Passed := by
  let R (v : ℕ) : Bytes := (toward P (checkRings P) (senders P) ((allTargets P).map m) v).getD []
  have ex : exchange P (checkRings P) (senders P) ((allTargets P).map m) = some ((ranks P).map R) := by
    rw [exchange, if_pos (lengths h), mapM_some, List.map_map]
    exact List.map_congr_left fun v hv => by
      obtain ⟨b, e, -⟩ := toward_ok h hs hv
      simp only [R, e, Function.comp, Option.getD_some]
  refine ⟨fun j => R ((allTargets P).idxOf j), ?_, fun j hj => ?_⟩
  · have e : (allTargets P).map (fun j => R ((allTargets P).idxOf j)) = (ranks P).map R := by
      conv_lhs => enter [2]; rw [← map_holder P]
      rw [List.map_map]
      exact List.map_congr_left fun v hv => by simp only [Function.comp, rank_holder hv]
    rw [senders] at ex
    have len : ((allTargets P).map m).length = (ranks P).length := by simp [ranks]
    simp only [coordinate, len, ne_eq, not_true, lt_irrefl, or_self, if_false, Nat.add_one_le_iff, and_false, Nat.add_one_ne_zero, ex, e,
      orElse, Option.map_some, h.plain.simple.batch, Bool.false_eq_true, false_and]
  · obtain ⟨v, hv, rfl⟩ := exists_rank hj
    obtain ⟨b, e, l, n⟩ := toward_ok h hs hv
    obtain ⟨s0, s1, s2, s3, s4, -⟩ := Verdict.sent h hv
    have lk := text_length h hj s0
    simp only [rank_holder hv, R, e, Option.getD_some, Party.finish, s1, s2, s3, s4, l, lk, n, ne_eq, not_true, if_false, if_true,
      Party.ends, and_self]
theorem verdictPasses_holds : VerdictPasses := fun _ _ _ _ _ _ _ u h => verdict_passes u h.outgoing

end Refine.SeedEngine.Batch.Proof
