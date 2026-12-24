import MoulinMajority.Witness.OnBytes.Core
import MoulinMajority.Witness.OnBytes.Ctl
import MoulinMajority.Witness.OnBytes.SecRing
import MoulinMajority.Witness.OnBytes.Start
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Ctl
open Common (Layer Game Nothing)

theorem make_ok : (Task.keygen 0 : Task (small 1)).Ok := by
  refine ⟨subset_rfl, ⟨j2, by simp [Task.parties, small_on_zero]⟩, ?_, trivial⟩
  show (small 1).threshold 0 ≤ #((small 1).members 0)
  rw [small_on_zero, small_card_univ]
  simp [small]

theorem j2_mem : j2 ∈ ((Task.keygen 0 : Task (small 1)).parties ∪ (Task.keygen 0).receivers) \ (small 1).corrupt := by
  simp [Task.parties, Task.receivers, small_on_zero, mem_small_C, j2, seat3]

theorem j2_not_lead : ¬ (Task.keygen 0 : Task (small 1)).IsLeader j2 := by
  intro h
  have hm : seat3 1 (by norm_num) ∈ (Task.keygen 0 : Task (small 1)).parties \ (small 1).corrupt := by
    simp [Task.parties, small_on_zero, mem_small_C, seat3]
  have hle := Finset.min_le hm
  rw [show ((Task.keygen 0 : Task (small 1)).parties \ (small 1).corrupt).min = some j2 from h] at hle
  have := WithTop.coe_le_coe.1 hle
  simp [j2, seat3, Fin.le_iff_val_le_val] at this

def m1 : (Mid (small 1)).σ := ((), GameState.init)
def lo1 : (Lows plainKit).σ := (({ pk := pkOf } : Safe (small 1)), (seedOf, []))

def srcOf (lo : (Lows plainKit).σ) : (Lows plainKit).σ :=
  (sourced lo.1 (fairTab plainKit (funAt plainKit (Fun.g (label "source") (encode [List.ofFn (0 : Fin 64 → Fin 256), lo.1.hedge.1,
    le 8 lo.1.hedge.2])))), lo.2)
def encInr (lo : (Lows plainKit).σ) : (Lows plainKit).σ := (encked lo.1 (encAt plainKit lo.1 (flat 255)), lo.2)
def encInl (lo : (Lows plainKit).σ) : (Lows plainKit).σ :=
  (encked lo.1 (encAt plainKit lo.1 (lo.1.pk (seat3 1 (by norm_num)))), ringed1 plainKit lo.2 (seat3 1 (by norm_num)) (fun _ => 0, fun _ => 0))

theorem reached_s1' : Reached plainKit (fairTab plainKit) pkOf s1 :=
  ⟨s0, [⟨.committee 0 data0, some []⟩], first_mem plainKit (fairTab plainKit) seedOf, .cons _ _ _ _ _ _ answers_s1 (.nil _)⟩

theorem starts : Starts := by
  obtain ⟨K, hK⟩ := core_member (Task.keygen 0 : Task (small 1)) j2
  have hcount := core_count_point plainKit (fairTab plainKit) m1 lo1
  have hstart := core_start_point (Task.keygen 0) j2 K hK make_ok j2_mem plainKit (fairTab plainKit) m1 lo1
    (by show 0 < 1; norm_num) rfl (fun h => absurd h j2_not_lead)
  have hsrc := sec_source plainKit (fairTab plainKit) rfl ((), coreSent m1.2.1 (Task.keygen 0) j2 K, m1.2.2) lo1 0
  have henc0 := sec_enc_inr plainKit (fairTab plainKit) (flat 255) rfl ((), coreSent m1.2.1 (Task.keygen 0) j2 K, m1.2.2) (srcOf lo1)
    (by simp [srcOf, sourced])
  have henc1 := sec_enc_inl plainKit (fairTab plainKit) (seat3 1 (by norm_num)) rfl ((), coreSent m1.2.1 (Task.keygen 0) j2 K, m1.2.2)
    (encInr (srcOf lo1)) (by simp [encInr, srcOf, sourced, encked]) ⟨by simp [encInr, srcOf, lo1, plainKit], rfl⟩ (fun _ => 0, fun _ => 0)
  have hsrc2 := sec_source plainKit (fairTab plainKit) rfl ((), coreSent m1.2.1 (Task.keygen 0) j2 K, m1.2.2) (encInl (encInr (srcOf lo1))) 0
  have hnonce := sec_nonce plainKit (fairTab plainKit) rfl ((), coreSent m1.2.1 (Task.keygen 0) j2 K, m1.2.2)
    (srcOf (encInl (encInr (srcOf lo1)))) (by simp [srcOf, sourced])
  obtain ⟨w2, hw⟩ := walk_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcount hstart hsrc henc0 henc1 hsrc2 hnonce
  refine ⟨small 1, plainKit, fairTab plainKit, pkOf, s1, _, 0, data0, j2, _, plain_ok, fair_tab _, reached_s1',
    List.mem_singleton_self _, ?_, answers_of_walk plainKit (fairTab plainKit) s1 _ _ w2 _ hw, ?_⟩
  · simp [small_on_zero, mem_small_C, j2, seat3]
  · rw [small_on_zero, small_card_univ]
    simp only [List.length_append, Stream.read, List.length_map, List.length_range, encAt]
    rw [plain_ok.2.2.2, plain_ok.2.2.2]
end MoulinMajority.ByteMove.Wit
