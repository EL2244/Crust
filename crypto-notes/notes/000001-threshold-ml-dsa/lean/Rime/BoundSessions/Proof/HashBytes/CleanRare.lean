import Rime.BoundSessions.Proof.HashBytes.Plan
import Rime.BoundSessions.Proof.Recorded.Zero
import Rime.Proof.HashBytes.CleanRare
open Common.Hop Rime.BoundSessions.Recorded Rime.Recorded
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (padded)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Recorded
export Rime.Recorded (askF calls_lower calls_pointOf heads no_each no_then points)
end Rime.BoundSessions.Recorded
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (calls width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Whole
export Rime.Whole (Few calls_all calls_heads leaves_after leaves_fmap leaves_if leaves_of leaves_through spends_left)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Function Shared.Games Common Rime.Tool Rime.BoundSessions.Encoding
variable {G : Setting} {T : Signer G} {Q Q' α β : Type} {c : Q → Bool}

def kept (s : State T) : ℕ := (points (s.log.map (·.2))).length
theorem kept_under (s : State T) (gid : Dig) : (points (under s.log gid)).length ≤ kept s :=
  ((List.filter_sublist.map _).flatMap _).length_le
theorem kept_answer {w : ℕ} (h : Few T w) (x : Call T) (s : State T) : Leaves (fun r => kept r.2 ≤ kept s + w) (BoundSessions.answer x s) := by
  have k : kept s ≤ kept s + w := Nat.le_add_right ..
  cases x with
  | request n l x =>
    rw [BoundSessions.answer]; split
    · refine leaves_fmap (leaves_through (h ..) _) fun r hr => ?_
      simp only [kept, points, List.map_append, List.map_map, List.flatMap_append, List.length_append] at hr ⊢
      exact (add_comm ..).trans_le (Nat.add_le_add_left hr _)
    · exact k
  | name p => rw [BoundSessions.answer]; show kept _ ≤ _; split <;> exact k
  | ora z => exact leaves_map _ fun _ => k
  | _ => rw [BoundSessions.answer]; repeat' first | exact k | exact leaves_map _ fun _ => k | exact leaves_after fun _ => leaves_map _ fun _ => k | apply leaves_if | split
theorem calls_last {l : Last T} (e : Ending l) (f : Forgery G) (s : State T) : Law.Calls (onSide Recorded.isF) (l f s) (kept s + 14) := by
  have one (y) : Law.Calls Recorded.isF (call (Ora.f y) : X T Out) 1 := calls_one _
  rcases e with ⟨c, rfl⟩ | ⟨E, rfl⟩ <;> refine calls_lower ?_ <;> cases s.description <;>
    first | exact calls_pure _ | refine no_then (Recorded.dry_check ..) fun | none => calls_pure _ | some g => ?_
  · exact calls_le (calls_pointOf one ..) (fun _ => calls_add (m := 0) (calls_pointOf one ..) fun _ => trivial) (by omega)
  · exact calls_le (calls_pointOf one ..) (fun _ => calls_add (m := 0) (calls_heads one _) fun _ => trivial)
      (by have := kept_under s g.gid; omega)
theorem rare_le (z : Ora T) (h : fips z) : z.law.toOuterMeasure {o | Rare z o} ≤ .ofReal (72 / 2 ^ 512) := by
  cases z <;> try cases h
  have := mean_take_set 64 (by norm_num) ((tags.map padded).toFinset : Set Bytes) 72 (by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (List.toFinset_card_le _).trans (by simp [tags, Encoding.heads]))
  rw [PMF.toOuterMeasure_apply, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  refine le_trans (le_of_eq (tsum_congr fun o => ?_)) (this.trans (by simp))
  have e : Headed (B.bytes o) ↔ take 64 o ∈ ((tags.map padded).toFinset : Set Bytes) := by
    simp only [Headed, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨s, a, b⟩ => ⟨s, a, b.symm⟩, fun ⟨s, a, b⟩ => ⟨s, a, b.symm⟩⟩
  by_cases y : Headed (B.bytes o) <;> simp only [Set.indicator, Set.mem_ofPred_eq, Rare, ← e, y, Ora.law] <;> simp
theorem rares (tl : Tools) : Rares := fun G T C' ld w l B v N fit few e b m => by
  have same : (fips : Ora T → Bool) = Recorded.isF := funext fun z => by cases z <;> rfl
  have steps (g a room x s) : Law.Calls askF (T.step g a room x s) w := calls_all (fit.work g a room x s).1
  have own : (typed l).Own Call.isOra (onSide fips) B (2 * Keygen.calls G w N) := by
    rw [same]
    refine (tl.owns _ _ _ _ _ _ _ _ _ _ _ B N m).2.1 (fun s k => 2 * w * k + kept s + 14) _ ⟨fun _ => ?_, fun x s k hx => ?_, fun f s k => ?_⟩
    · refine spends_left (k := 0) (calls_lower (no_then (calls_sample _) fun _ => no_then
        (no_each fun _ => calls_ite (Recorded.dry_H _) (calls_pure _)) fun _ => calls_pure _))
        (leaves_through (leaves_after fun _ => leaves_after fun _ m hm => ?_) _) (Nat.zero_le _)
      show 2 * w * N + 0 + 14 ≤ m
      simp only [Keygen.calls, Keygen.work] at hm; nlinarith [Nat.zero_le (G.width * N), sq_nonneg (G.width), Nat.one_le_pow 2 (G.width + 1) (by omega)]
    · refine spends_left (calls_lower (Recorded.calls_answer steps x s hx))
        (leaves_through (leaves_of (kept_answer few x s) fun r hr m hm => ?_) _) (by nlinarith)
      show 2 * w * k + kept r.2 + 14 ≤ m
      nlinarith
    · exact Law.calls_mono (calls_last e f s) (by omega)
  have pro : (typed l).Profile Call.isOra (fun _ => false) fun _ => 1 := by
    intro x s hx
    cases x <;> try cases hx
    exact ⟨lower (call _), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  exact ((tl.collides _ _ _ _ (typed l) Call.isOra fips B).2 v 1 _ pro b).2 (fun z => {o | Rare z o}) _ (by positivity) rare_le own
end Rime.BoundSessions.Whole
