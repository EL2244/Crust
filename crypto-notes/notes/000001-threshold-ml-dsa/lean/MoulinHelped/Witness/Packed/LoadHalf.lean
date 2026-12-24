import MoulinHelped.Witness.Packed.LoadBase
import MoulinHelped.Witness.Runs.BatchNfRun
open MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {g : Oracles} {z : Play five} {key : KeyInfo} {T : Table five} {δ : Row → ℕ → Pair}

theorem three_list {j : Party five} (h : j ∈ three) : [s0, s1, s2][j.val]? = some j := by
  obtain ⟨v, hv⟩ := j
  have : v < 3 := by simpa [three] using h
  interval_cases v <;> rfl
theorem mem_three_list {j : Party five} (h : j ∈ three) : j ∈ [s0, s1, s2] :=
  List.mem_of_getElem? (three_list h)

theorem loadQ_fly (j : Party five) : ∃ F k, loadQ z key T δ j = .send F k ∧ F.spread = true ∧
    (∀ o, F.body o = { toCoordinator := cut (2816, 0) (o Output.key - o Output.keyMask), entry := (fun j' => if j' ∈ (ta key).parties then codeword (ta key).f (cut (2816, 0) (o Output.key - o Output.keyMask)) (five.point j') else 0) }) ∧
    ∀ r l, k r l = some <$> ((fitted (ta key).parties (ta key).f l >>= spreadRest (ta key) j (2816, 0) 0) >>=
      loadTail (ta key) key ((loadD₀ z key T δ).reply 4).word (κK key z.1.runs.length T δ).revealed) :=
  batchQ_shape _ _ _ _ j

theorem lq_zero (j : Party five) :
    lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 0 j = loadQ z key T δ j := by
  obtain ⟨F, k, h, -⟩ := loadQ_fly (z := z) (key := key) (T := T) (δ := δ) j
  rw [lq_zero_of_fly g _ _ _ _ h, h]

theorem loadRun_eq (j : Party five) : loadRun z key T δ j =
    lrun g (ta key) three (loadOwn z key T δ) (loadNo z key T δ) (loadD₀ z key T δ) (loadQ z key T δ) 0 j := by
  simp only [lrun, lq_zero]; rfl

theorem loadHalf0 {y₀ y z' : Play five} {x : Move five} (ha : AtLock g key z T δ y₀ y z' x) :
    LHalf g (ta key) three (loadOwn z key T δ) (loadNo z key T δ) (loadD₀ z key T δ) (loadQ z key T δ)
      (loadIdx z) 0 ∅ z'.2.1 := by
  obtain ⟨h1, -, -, -, -, h6⟩ := enterAllK_facts z key T δ [s0, s1, s2] z.2.1 rfl
  have hst : z'.2.1 = enterAllK (tk key) T δ (vK key z.1.runs.length T δ) key three (loadP z key T δ) 17
      (fun _ => κK key z.1.runs.length T δ) [s0, s1, s2] z.2.1 := by rw [ha.state]; rfl
  rw [hst]
  refine ⟨fun j hj => ?_, fun i hi m hm f k hf hie => ?_, fun i hi m hm key' sh hmem => ?_, fun i hi m hm key' hmem => ?_⟩
  · rw [h1, if_neg (notMem_empty j), loadIdx, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_map, three_list hj]
    simp only [Option.map_some, loadRun_eq (g := g)]
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    rw [lq_zero] at hf
    apply h6 i (mem_three_list hi)
    show _ ∈ batchTags (ta key) key (loadD₀ z key T δ) (κK key z.1.runs.length T δ).revealed (loadOwn z key T δ i) i []
    unfold batchTags
    rw [show batchQ (ta key) key (loadD₀ z key T δ) (κK key z.1.runs.length T δ).revealed i = .send f k from hf]
    simp only [if_pos hie]
    exact List.mem_singleton_self _
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨F, k, h, -⟩ := loadQ_fly (z := z) (key := key) (T := T) (δ := δ) i
    simp [lateAt, h, servedLog] at hmem
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨F, k, h, -⟩ := loadQ_fly (z := z) (key := key) (T := T) (δ := δ) i
    simp [lateAt, h, servedLog] at hmem
end MoulinHelped.Packed.Wit
