import Refine.FrazilRobust.Proof.Story.View
import Refine.SeedEngine.Proof.Large
/-! The case of a dispute as written. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Shelf (index_eq)
open Refine.SeedEngine.Large (P)
open Refine.SeedEngineFirm (birthBytes)
open frazil_robust.story (Story)
open Common (Bytes)

theorem le_two (k : ℕ) : le 2 k = le 1 k ++ le 1 (k / 256) := by simp [le, List.range_succ]
theorem birth_length (b) : (birthBytes b).length = 132 + b.body.val.length := by simp [birthBytes]; omega
theorem story_encode (W : Words64) (s : Story) (x : story.Quarrel) (h1 : (tale s).hashes.length ≤ (tale s).seats.length)
    (h2 : ∀ v ∈ (tale s).numbers, v < P) (h3 : ((tale s).bytes (feud x)).length < 2 ^ 50) :
    Story.encode s x ⦃ r => bytes r.val = (tale s).bytes (feud x) ⦄ := by
  have := size_max W
  obtain ⟨S, src, ⟨c1, c2⟩, pos, first, shown, steps, hashes, numbers⟩ := s
  simp only [Tale.bytes, tale_eq, feud, List.length_append, List.length_map, pairIn, le_length, bytes_length, Large.pack_length', nats_length] at h1 h2 h3 ⊢
  unfold Story.encode Story.encode_loop0 Story.encode_loop1 Story.encode_loop2 Story.encode_loop3
  simp only [lift, bind_tc_ok, uncurry_apply_pair]
  step as ⟨o0, e0⟩
  refine spec_bind (extend_spec _ _ (by simp [e0]; omega)) fun o1 e1 => spec_bind (extend_spec _ _ (by simp [e1, e0]; omega)) fun o2 e2 => ?_
  have l2 : o2.val.length = 132 := by simp [e2, e1, e0]
  refine spec_bind (put_loop [x.height, src.len, steps.len, c1, c2] (le 1 ·.val) _ (by simp) _ _ (fun i it it' o hi e l => ?_)
    fun it it' o e => by simp [Story.encode_loop0.body, e]) fun o3 e3 => ?_
  · simp only [Story.encode_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    step as ⟨w, hw⟩
    · simp at l; omega
    exact ⟨_, rfl, by rw [hw, low8, ha]; simp⟩
  have l3 : o3.val.length = 137 := by simpa [l2] using congrArg List.length e3
  refine spec_bind (put_loop src.val (birthBytes ·.birth) _ (by simp) _ _ (fun i it it' o hi e l => ?_)
    fun it it' o e => by simp [Story.encode_loop1.body, e]) fun o4 e4 => ?_
  · simp only [Story.encode_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    refine spec_bind ((SeedEngineFirm.Proof.births_holds W).2.1 _ (by have := birth_length src.val[i.val].birth; omega)).1 fun v hv => ?_
    have lv := congrArg List.length hv
    rw [bytes_length] at lv
    exact spec_bind (extend_spec _ _ (by simp; omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, by simp [hw, hv]⟩
  have l4 := congrArg List.length e4
  refine spec_bind (put_loop (steps.val.map strideOf) (fun s => le 1 s.masked ++ le 1 s.released) _ (by simp) _ _ (fun i it it' o hi e l => ?_)
    fun it it' o e => by simp [Story.encode_loop2.body, e]) fun o5 e5 => ?_
  · have hi : i.val < steps.val.length := by simpa using hi
    simp only [Story.encode_loop2.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi, lift]
    refine spec_bind (extend_spec _ _ ?_) fun w hw => (spec_ok _).2 ⟨_, rfl, by simp [hw, strideOf, low8]⟩
    simp only [List.length_append, bytes_length, le_length] at l l4
    simp; omega
  have l5 := congrArg List.length e5
  refine spec_bind (put_loop ((pos.val.map seatOf).zip (hashes.val.map (bytes ·.val)))
    (fun s => le 1 s.1.attempt.1 ++ le 1 s.1.attempt.2 ++ le 1 s.1.kit.1 ++ le 2 s.1.kit.2 ++ s.2) _ (by simp; omega) _ _ (fun i it it' o hi e l => ?_)
    fun it it' o e => by simp [Story.encode_loop3.body, e]) fun o6 e6 => ?_
  · have hi1 : i.val < hashes.val.length := by simp at hi; omega
    have hi2 : i.val < pos.val.length := by omega
    simp only [List.length_append, bytes_length, le_length, List.getElem_zip, List.getElem_map] at l l4 l5 ⊢
    simp only [Story.encode_loop3.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi1, index_eq _ _ hi2, lift]
    rcases pos.val[i.val] with ⟨⟨a, b⟩, ⟨c, d⟩, sh, td⟩
    simp only [uncurry_apply_pair, seatOf, pairIn]
    step as ⟨u, hu⟩
    · rw [W]; decide
    have l48 : hashes.val[i.val].val.length = 48 := hashes.val[i.val].property
    step with extend_spec as ⟨v, hv⟩
    have lv : v.val.length = o.val.length + 5 := by simp [hv]
    step with extend_spec as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, hv, le_two, show d.val / 256 = u.val by rw [hu, Nat.shiftRight_eq_div_pow]]
    simp [low8]
  have l6 := congrArg List.length e6
  simp only [List.length_append, bytes_length] at l4 l5 l6
  refine spec_mono (Large.putP_spec W o6 _ (by omega) (by simp; omega) fun v hv => h2 _ (List.mem_map.2 ⟨v, by simpa using hv, rfl⟩)) fun r hr => ?_
  rw [hr, e6, e5, e4, e3, e2, e1, e0]
  simp [u32_to_le]

theorem tales : Tales := fun W => ⟨tale_inj, story_new, fun s => ⟨story_d s, fun x => story_source W s x, fun h i =>
  ⟨sent_under W s (by omega) i, story_bunches W s h i⟩, story_encode W s⟩⟩

end Refine.FrazilRobust.Proof
