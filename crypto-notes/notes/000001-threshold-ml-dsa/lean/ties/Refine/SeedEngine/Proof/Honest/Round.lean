import Refine.SeedEngine.Proof.Honest.Reads
/-! # A round passes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Honest
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Relay Refine.SeedEngine.Batch.Proof.Codes
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)
variable {P : Plan}

theorem fold_nil {y : Party} {t a} (hc : y.claims = []) (e : y.fold t = .ok a) : a.1 = true := by
  unfold Party.fold at e
  obtain ⟨-, e⟩ := need_bind.1 e
  simp only [hc, List.zip_nil_right, List.foldlM_nil, draws_ok] at e
  cases e; rfl

/-- A target that can read all places takes the reply. -/
theorem take_ok {aes k} {y : Party} {all reply : Bytes} (on : y.On k) (hs : y.stage = .Sent)
    (hu : y.untagged (repliedTo y.plan (y.done + 1) y.me) all = .ok reply)
    (ho : ∀ i < (places y.plan (y.done + 1)).length, y.openedAt reply i ≠ none) {a} (e : y.take aes k all = .ok a) :
    a.2.g = digest "seed-engine/chain" (le 2 (y.done + 1) ++ y.g ++ rebuilt y.plan (y.done + 1) y.me reply y.lists) ∧
      a.2.done = y.done + 1 ∧ (a.1 = .ok () ∨ a.1 = .error .Test ∧ y.claims ≠ []) := by
  obtain ⟨b, e1, e0⟩ := halts_map.1 e
  subst e0
  rw [if_neg (by rw [hs]; simp), if_pos ⟨on, hs⟩, Party.takenTagged, hu] at e1
  dsimp only at e1
  rw [Party.taken, if_neg (not_not.2 (Party.untagged_length hu)), if_neg fun ⟨i, hi, c⟩ => ho i hi c] at e1
  obtain ⟨link, -, e2⟩ := halts_bind.1 e1
  obtain ⟨c, ec, e3⟩ := halts_bind.1 e2
  obtain rfl := halts_pure.1 e3
  clear e e1 e2 e3
  by_cases d : c.1 = true
  · simp [Party.ends, d, digest]
  · refine ⟨by simp [Party.ends, d, digest, Party.stop], by simp [Party.ends, d, Party.stop], .inr ⟨by simp [Party.ends, d], fun n => d ?_⟩⟩
    exact fold_nil (by exact n) ec

theorem holder_idx {j : ℕ} (hj : j ∈ allTargets P) : (allTargets P).idxOf j ∈ ranks P ∧ holder P ((allTargets P).idxOf j) = j := by
  have := List.idxOf_lt_length_of_mem hj
  exact ⟨mem_ranks.2 this, by rw [holder, getElem!_pos (allTargets P) _ this, List.getElem_idxOf]⟩
theorem idx_holder {v : ℕ} (hv : v ∈ ranks P) : (allTargets P).idxOf (holder P v) = v :=
  holder_inj (holder_idx (holder_mem hv)).1 hv (holder_idx (holder_mem hv)).2
theorem message_at (m : ℕ → Bytes) {v : ℕ} (hv : v ∈ ranks P) : ((allTargets P).map m)[v]! = m (holder P v) := by
  have := mem_ranks.1 hv
  rw [getElem!_pos _ _ (by simpa using this), List.getElem_map, holder, getElem!_pos (allTargets P) _ this]

/-- The state of a target after its message. -/
theorem sent_state {aes k r g x x' m} (S : Outgoing aes P k r g x x' m) (h2 : r ≤ rounds P) {j} (hj : j ∈ allTargets P) :
    (x' j).On (k j) ∧ (x' j).stage = .Sent ∧ (x' j).plan = P ∧ (x' j).me = j ∧ (x' j).done + 1 = r ∧
      (x' j).g = g ∧ (x' j).lists = ownLists P r j (m j) ∧ (x' j).claims = (x j).claims := by
  obtain ⟨y, e1, e2⟩ := S.round hj h2
  obtain ⟨s1, s2, s3, -⟩ := S.state j hj
  obtain ⟨-, -, -, parts, -, -, e3⟩ := Party.round_ok (s1 ▸ S.plain) (by rw [s1]; omega) e1
  rw [e2, e3]
  exact ⟨S.on hj, rfl, s1, S.me hj, s2, s3, by rw [← S.me hj, ← s1, ← s2]; simp [S.me hj], rfl⟩

/-- The reply of the coordinator to holder j, before a sum of tags. -/
def replyOf (P : Plan) (r : ℕ) (M : List Bytes) (j : ℕ) : Bytes := replyTo P (answers P r M) ((allTargets P).idxOf j)
/-- What all targets read from the replies. -/
theorem round_reads (pads : PadsCancel) {aes k r g x x' m} (S : Sending aes P k r g x x' m) (h2 : r ≤ rounds P) :
    let M := (allTargets P).map m
    1 ≤ r ∧ Passes P r M ∧ ∃ e : ℕ → Vec × Vec, (∀ i < (places P r).length, let s := step P (places P r)[i]!
      ((∀ c, s.kind ≠ .Cut c) → e i = (if s.packed.isSome then unpacked P r M i else partSum P x (places P r)[i]!, .none)) ∧
      ∀ j ∈ allTargets P, (IsLoose s → Gets s j) → (x' j).openedAt (replyOf P r M j) i = some (e i)) ∧
    ∀ j ∈ allTargets P, (replyOf P r M j).length = repliedTo P r j ∧
      rebuilt P r j (replyOf P r M j) (x' j).lists = chained (answers P r M) ∧
      ∀ i < (places P r).length, (x' j).openedAt (replyOf P r M j) i ≠ none := by
  intro M
  have h := S.plain
  obtain ⟨pass, sums⟩ := pads aes P k r g x x' m S h2
  obtain ⟨A, hA, eA⟩ := answers_of_passes pass
  by_cases h1 : 1 ≤ r
  swap
  · have : allTargets P ≠ [] := fun c => by
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h.preparers_card)
      have : j ∈ allTargets P := by
        rw [← listed_toFinset, List.mem_toFinset, mem_listed] at hj
        exact mem_listed.2 ⟨hj.1, by simp [Nat.testBit_or, hj.2]⟩
      simp [c] at this
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ this
    have := (S.state j hj).2.1
    omega
  have each : ∀ i, ∃ e : Vec × Vec, i < (places P r).length → let s := step P (places P r)[i]!
      ((∀ c, s.kind ≠ .Cut c) → e = (if s.packed.isSome then unpacked P r M i else partSum P x (places P r)[i]!, .none)) ∧
      ∀ j, (IsLoose s → Gets s j) → Party.opened s j (view (A i)) = some e := fun i => by
    by_cases hi : i < (places P r).length
    swap
    · exact ⟨default, fun c => absurd c hi⟩
    by_cases c : ∃ c, (step P (places P r)[i]!).kind = .Cut c
    · obtain ⟨c, hc⟩ := c
      obtain ⟨v, hv⟩ := opens_cut h h1 h2 pass.1 hi (hA i hi) hc
      exact ⟨v, fun _ => ⟨fun n => absurd hc (n c), fun j _ => hv j⟩⟩
    · have c : ∀ c, (step P (places P r)[i]!).kind ≠ .Cut c := fun d hd => c ⟨d, hd⟩
      obtain ⟨v, e1, e2⟩ := opens_whole h h1 h2 hi (hA i hi) c
      refine ⟨(v, .none), fun _ => ⟨fun _ => ?_, e2⟩⟩
      split at e1
      · rename_i d; rw [if_pos d, Option.some.inj e1]
      · rename_i d
        rw [if_neg d, sums i hi (by simpa using d) c] at *
        rw [Option.some.inj e1]
  choose e he using each
  have state := fun j => sent_state S.outgoing h2 (j := j)
  have reads : ∀ j ∈ allTargets P, ∀ i < (places P r).length, (IsLoose (step P (places P r)[i]!) → Gets (step P (places P r)[i]!) j) →
      (x' j).openedAt (replyOf P r M j) i = some (e i) := fun j hj i hi g => by
    obtain ⟨-, -, s1, s2, s3, -, s4, -⟩ := state j hj
    obtain ⟨v1, v2⟩ := holder_idx hj
    rw [Party.openedAt, replyOf, eA, entry_eq h h1 h2 pass.1 hA v1 s1 (by rw [v2, s2]) s3 (by rw [message_at m v1, v2, s4]) hi (by rwa [v2]),
      s1, s2, s3]
    exact (he i hi).2 j g
  refine ⟨h1, pass, e, fun i hi => ⟨(he i hi).1, fun j hj => reads j hj i hi⟩, fun j hj => ?_⟩
  obtain ⟨-, -, s1, s2, s3, -, s4, -⟩ := state j hj
  obtain ⟨v1, v2⟩ := holder_idx hj
  have one := oneChain_holds P h r M h1 h2 pass _ v1
  rw [message_at m v1, v2] at one
  simp only [verdictTo_batch h h.simple.batch, Option.getD_some, List.append_nil, h.tail_batch h.simple.batch, Nat.add_zero] at one
  refine ⟨one.1, s4 ▸ one.2, fun i hi => ?_⟩
  by_cases g : IsLoose (step P (places P r)[i]!) → Gets (step P (places P r)[i]!) j
  · rw [reads j hj i hi g]; nofun
  · rw [Party.openedAt, s1, s2, s3, Party.opened]
    rw [Classical.not_imp] at g
    obtain ⟨t, ht⟩ := g.1
    simp only [ht]
    rw [if_pos g]; nofun

/-- The coordinator answers a round of a batch whose messages pass once their seals are off. -/
theorem answers_round (h : Regular P) (hb : P.run = false) {r g u} {m : ℕ → Bytes} {B} (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
    (e : unsealed P r g ((allTargets P).map m) = B) (pass : Passes P r B) :
    coordinate P ⟨g, some r, u⟩ ((allTargets P).map m) =
      (.ok ((allTargets P).map fun j => replyOf P r B j ++ sumTo P r ((allTargets P).map m) ((allTargets P).idxOf j)),
        ⟨digest "seed-engine/chain" (le 2 r ++ g ++ chained (answers P r B)), some (r + 1), (answers P r B).foldl (fun y a => a.keep y) u⟩) := by
  unfold coordinate
  dsimp only
  rw [if_neg (by simp [ranks, hb]; omega), if_pos ⟨h1, h2⟩, e, if_pos pass]
  congr 2
  conv_rhs => rw [← map_holder P, List.map_map]
  exact List.map_congr_left fun v hv => by
    simp only [Function.comp, map_holder, replyOf, idx_holder hv, verdictTo_batch h hb, Option.getD_some, List.append_nil]

theorem roundPasses_of (pads : PadsCancel) : RoundPasses := by
  intro aes P k r g x x' m u S h2 M
  have h := S.plain
  obtain ⟨h1, pass, e, he, rd⟩ := round_reads pads S h2
  have co := answers_round h h.simple.batch (g := g) (u := u) h1 h2 (unsealed_plain h.unguarded ..) pass
  simp only [sumTo_plain h.unguarded, List.append_nil] at co
  refine ⟨_, _, e, co, rfl, he, fun j hj a ea => ?_⟩
  obtain ⟨s0, s0', s1, s2, s3, s5, -, s6⟩ := sent_state S.outgoing h2 hj
  obtain ⟨r1, r2, r3⟩ := rd j hj
  have := take_ok s0 s0' (Party.untagged_plain (s1 ▸ h.unguarded) (by rw [s1, s2, s3]; exact r1)) (by rw [s1, s3]; exact r3) ea
  rwa [s1, s2, s3, s5, s6, r2] at this

end Refine.SeedEngine.Batch.Proof.Honest
