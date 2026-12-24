import KeyMoves.Bytes.Witness.Costs
import KeyMoves.Bytes.Witness.Figures

/-! # The premises hold together on the small frame

* `small_met`: each short environment of at most `2 ^ 20` moves meets all premises of `Realizes`, and all terms that are no advantages sum to less than `2 ^ -24`.
* `small_met_lost`: the same for `NotLost`, with a sum under `2 ^ -170`.
* `small_seats`: under distinct keys, three honest places can take a committee of four lines beside one line of the adversary.

The suites are toys, and nothing is said of the advantages. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Finset Function Common
open KeyMoves.Witness (T₀ rings_ok error_small)
variable {T : Sorts}

/-- The errors of the small rings. -/
abbrev tiny : ℝ := 1 / 2305843009213693951
def SmallMet : Prop := ∀ n ≤ 2 ^ 10, ∀ cap ≤ 2 ^ 19, ∀ bare lax, ∀ m ≤ 2 ^ 20, ∀ A : @Network T₀ Prop, (∀ P, Short 7 (A P) m) →
  let F := small n cap (toy bare lax); let e : ℝ := 2 / 2305843009213693951
  Premises F (picks F) A e e tiny (1 / 2 ^ 256) (m * 7695) (m * 15) (m * 2 ^ 19) m m m ∧
    rest F (1 / 2 ^ 256) (m * 7695) (m * 15) (m * 2 ^ 19) + (m * 128 ^ 2 * e + m * e + m * tiny) < 1 / 2 ^ 24
def SmallMetLost : Prop := ∀ n ≤ 2 ^ 10, ∀ cap ≤ 2 ^ 19, ∀ bare lax, ∀ m ≤ 2 ^ 20, ∀ A : @Network T₀ Unit, (∀ P, Short 7 (A P) m) →
  let F := small n cap (toy bare lax)
  F.suite.Spread (1 / 2 ^ 256) ∧ Counted (lostCode (F := F) (picks F) A) (m * 7695) (m * 15) ∧ (∀ P, Weighs Move.weight (A P) (m * 2 ^ 19)) ∧
    rest F (1 / 2 ^ 256) (m * 7695) (m * 15) (m * 2 ^ 19) < 1 / 2 ^ 170
/-- Under distinct KEM keys there is an admissible list of `N` lines with `f` lines of the adversary, and honest places of this epoch can take all other lines. -/
def Seats (F : Frame T) (N epoch : ℕ) : Prop := ∀ P : Public, (∀ p < F.n, ∀ q < F.n, P.ek p = P.ek q → p = q) → ∃ K : Com (On T),
  K.N = N ∧ K.f = (N - 1) / 3 ∧ K.epoch = epoch ∧ Admissible P F K ∧ #(bad P F K) = K.f ∧
    ∀ j ∈ K.all \ bad P F K, ∃ p < F.n, K.line j = some (P.ek p, P.vk p) ∧ (K.setting, K.epoch) = F.home p

theorem toy_rest {F : Frame T} {b l γ calls made held} (h : F.suite = toy b l) (hn : F.n ≤ 2 ^ 10) {c Q x : ℕ} (hc : F.cap ≤ c) (hγ : 0 ≤ γ)
    (hQ : calls + held ≤ Q) (hx : made + 2 ^ 21 * c ≤ x) : rest F γ calls made held ≤ 1 / 2 ^ 235 + guesses F.bits γ Q x := by
  have n : F.n ^ 2 ≤ (2 ^ 10) ^ 2 := Nat.pow_le_pow_left hn 2
  refine (rest_le hγ hQ (le_trans ?_ hx)).trans (add_le_add_left ((toy_faults h).trans ?_) _)
  · rw [card_slot]; gcongr; omega
  · have : (F.n : ℝ) ^ 2 ≤ (2 ^ 10) ^ 2 := by exact_mod_cast n
    linarith
theorem small_rest {n cap m} (hn : n ≤ 2 ^ 10) (hc : cap ≤ 2 ^ 19) (b l) (hm : m ≤ 2 ^ 20) :
    rest (small n cap (toy b l)) (1 / 2 ^ 256) (m * 7695) (m * 15) (m * 2 ^ 19) < 1 / 2 ^ 170 :=
  (toy_rest rfl hn hc (by positivity) (Q := 2 ^ 40) (x := 2 ^ 41) (by omega) (by omega)).trans_lt (by norm_num [guesses, strings, small])
theorem small_met : SmallMet := fun n hn cap hc b l m hm A h =>
  ⟨premises (small_within ..) (toy_spread b l) (fun _ => let r := rings_ok; ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8, r.9⟩) h, by
    have := small_rest hn hc b l hm; have := error_small hm hm hm
    linarith⟩
theorem small_met_lost : SmallMetLost := fun _ hn _ hc b l _ hm _ h =>
  ⟨toy_spread b l, counted_lost (small_within ..) h, fun P => (h P).weighs, small_rest hn hc b l hm⟩

theorem seats_of (F : Frame T) (σ : Setting (On T)) {N e base : ℕ} (h4 : 4 ≤ N) (h3 : N % 3 ≠ 0) (hN : N ≤ 128) (room : N ≤ (F.rings σ.profile).room)
    (seeds : F.large σ.profile = false → N % 3 = 1 ∧ N ≤ 25) (hn : base + (N - (N - 1) / 3) ≤ F.n)
    (home : ∀ i < N - (N - 1) / 3, F.home (base + i) = (σ, e)) : Seats F N e := fun P inj => by
  obtain ⟨B, hB⟩ : ∃ B, ∀ p < F.n, P.ek p < B := ⟨(range F.n).sup P.ek + 1, fun p hp => Nat.lt_succ_of_le (le_sup (f := P.ek) (mem_range.2 hp))⟩
  obtain ⟨g, hg⟩ : ∃ g, g = N - (N - 1) / 3 := ⟨_, rfl⟩
  rw [← hg] at hn home
  let keys (i : ℕ) : ℕ × ℕ := if i < g then (P.ek (base + i), P.vk (base + i)) else (B + i, 0)
  let K : Com (On T) := ⟨σ, e, (List.range N).map fun i => some (keys i)⟩
  have eN : K.N = N := by simp [K, Com.N]
  have ef : K.f = (N - 1) / 3 := by
    rw [Com.f, Com.threshold, eN]
    obtain ⟨a, rfl | rfl⟩ : ∃ a, N = 3 * a + 1 ∨ N = 3 * a + 2 := ⟨N / 3, by omega⟩ <;> omega
  have all : K.all = Icc 1 N := by rw [Com.all, eN]
  have line {j} (h : j ∈ Icc 1 N) : K.line j = some (keys (j - 1)) := by
    have := mem_Icc.1 h
    simp [Com.line, K, show j ≠ 0 by omega, show j - 1 < N by omega]
  have eb : bad P F K = Icc (g + 1) N := by
    ext j
    rw [bad, all, mem_filter, owner, List.find?_eq_none]
    refine ⟨fun ⟨h, _, z⟩ => ?_, fun h => ?_⟩
    · have := mem_Icc.1 h
      refine mem_Icc.2 ⟨by_contra fun l => z ⟨base + (j - 1), by omega⟩ (List.mem_finRange _) ?_, this.2⟩
      simp [line h, keys, show j - 1 < g by omega]
    · have := mem_Icc.1 h
      have h' : j ∈ Icc 1 N := mem_Icc.2 (by omega)
      refine ⟨h', by simp [line h'], fun p _ => ?_⟩
      have := hB p p.2
      simp only [line h', keys, if_neg (show ¬ j - 1 < g by omega), Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq]; omega
  have card : #(bad P F K) = K.f := by rw [eb, ef, Nat.card_Icc]; omega
  refine ⟨K, eN, ef, rfl, ⟨⟨by omega, by omega, by omega, eN.trans_le room, ?_, fun s => ?_⟩, card.le⟩, card, fun j hj => ?_⟩
  · simp only [K, List.filterMap_map, comp_def, id, List.filterMap_eq_map', List.map_map]
    refine List.nodup_range.map fun a b (z : (keys a).1 = (keys b).1) => ?_
    simp only [keys] at z
    split at z <;> split at z <;> dsimp only at z
    · have := inj _ (by omega) _ (by omega) z; omega
    · have := hB (base + a) (by omega); omega
    · have := hB (base + b) (by omega); omega
    · omega
  · have := seeds s; omega
  · rw [eb, all, mem_sdiff] at hj
    have := mem_Icc.1 hj.1; have := mt mem_Icc.2 hj.2
    have l : j - 1 < g := by omega
    exact ⟨base + (j - 1), by omega, by simp [line hj.1, keys, l], (home _ l).symm⟩
theorem small_seats (n cap S epoch) (h : 4 * epoch + 3 ≤ n) : Seats (small n cap S) 4 epoch :=
  seats_of _ ⟨0, false⟩ (base := 4 * epoch) le_rfl (by decide) (by decide) (show 4 ≤ 7 by decide) (fun _ => by decide) h fun i hi =>
    Prod.ext rfl (show (4 * epoch + i) / 4 = epoch by omega)

end KeyMoves.Bytes.Witness
