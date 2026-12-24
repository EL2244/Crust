import Rime.Proof.Core.Stock.Code
import Rime.Proof.Core.Stock.CodeBits
import Rime.Proof.Core.Stock.Fix
import Rime.Proof.Core.Stock.Ring
noncomputable section
namespace Shared.Games.Roster.Core.Stock
open Classical Finset Function Common Shared.Games.Roster.Core.Spread
open Shared.Games.Groups.Stock (ball w1_form)
variable (g : Table)

theorem loop_some {step : ℕ → X (Option Bytes)} {y : Bytes} {n : ℕ} : ∀ left n₀,
    (some y, n) ∈ (fixed g (loop step left n₀)).support →
    (∃ j, some y ∈ (fixed g (step j)).support) ∧ n₀ + 1 ≤ n ∧ n ≤ n₀ + left
  | 0, _, h => by cases (PMF.mem_support_pure_iff ..).1 h
  | left + 1, n₀, h => by
    rw [loop, fixed_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨r, hr, h⟩ := h
    cases r with
    | none => obtain ⟨a, b, c⟩ := loop_some left (n₀ + 1) h; exact ⟨a, by omega, by omega⟩
    | some y' => cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨⟨n₀, hr⟩, le_rfl, by omega⟩
theorem bounded_le (x : Bytes) (k : Fin 256) : |bounded x k| ≤ 2 := by
  rw [bounded_form, List.getD_eq_getElem?_getD]
  cases h : (List.map _ _)[k.val]? with
  | none => simp
  | some v =>
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h)
    rw [Option.getD_some, abs_le]
    omega
theorem take_length (o : Out) : (take 64 o).length = 64 := by simp only [take, List.length_take, List.length_ofFn]; rfl
theorem at_verify (pk : Groups.Stock.Key) (msg : Bytes) (o : Out) (z : Vec 7 Fq) (h : Vec 8 Bool)
    (hz : size (centred z) < 524288 - 120) (hh : #{i | h i} ≤ 75)
    (hw : take 64 o = take 64 (hashAt g (take 64 (hashAt g (take 64 (hashAt g pk.encode) ++ msg)) ++ bitPack 4 fun i =>
      (useHint (h i) ((app pk.2.1 z - scale (ball (hashAt g (take 64 o))) fun i => ((pk.2.2 i).val * 2 ^ 13 : Fq)) i)).val))) :
    fixed g (lift (Groups.Stock.verify pk msg (sigEncode (take 64 o) (centred z) h))) = .pure True := by
  unfold Groups.Stock.verify
  rw [decodes _ z h (take_length o) hz hh]
  simp only [Option.elim, w1_form]
  exact congrArg PMF.pure (eq_true ⟨hz, hw⟩)
theorem key_form (xi : Rho) : ∃ rho K s1 s2, (∀ i, |s2 i| ≤ 2) ∧ keyAt g xi = ((pubAt g rho s1 s2).encode,
    ⟨rho, K, take 64 (hashAt g (pubAt g rho s1 s2).encode), s1, s2,
      fun i => modpm ((app (matAt g rho) (modq s1) + modq s2) i).val 8192⟩) :=
  ⟨_, _, _, _, fun _ => bounded_le _ _, rfl⟩
theorem correct : Correct := by
  intro g k hk ctx m y n hy
  rw [at_keygen] at hk
  obtain ⟨xi, -, e⟩ := (PMF.mem_support_map_iff (keyAt g) ..).1 hk
  obtain ⟨rho, K, s1, s2, short, e'⟩ := key_form g xi
  obtain rfl := e'.symm.trans e
  dsimp only [ident] at hy ⊢
  unfold sign at hy
  split_ifs at hy with hc
  swap
  · cases (PMF.mem_support_pure_iff ..).1 hy
  rw [fixed_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨rnd, -, hy⟩ := hy
  rw [at_bind g (at_expandA g _), at_bind g (at_hash g _), at_bind g (at_hash g _)] at hy
  obtain ⟨⟨j, hj⟩, n1, n2⟩ := loop_some g _ _ hy
  refine ⟨?_, n1, n2⟩
  unfold attempt at hj
  simp only [w1_form, highBits_form, lowBits_form, makeHint_form] at hj
  rw [at_bind g (at_expandMask g ..), at_bind g (at_hash g _), at_bind g (at_hash g _)] at hj
  replace hj := (PMF.mem_support_pure_iff ..).1 hj
  split_ifs at hj with ok
  obtain ⟨ok1, ok2, ok3, ok4⟩ := ok
  cases hj
  obtain ⟨k1, k2, k3⟩ := keys (pubAt g rho s1 s2)
  unfold verify
  rw [if_pos ⟨k1, hc⟩, at_bind g (at_expandA g _), k2,
    show matAt g (pubAt g rho s1 s2).1 = (pubAt g rho s1 s2).2.1 from rfl, k3]
  refine at_verify g _ _ _ _ _ ok1 ok4 ?_
  have same (mu : Bytes) {v v' : Vec 8 ℕ} (h : ∀ i, v i = v' i) :
      take 64 (hashAt g (mu ++ bitPack 4 v)) = take 64 (hashAt g (mu ++ bitPack 4 v')) := by rw [funext h]
  refine same _ fun i => ?_
  have hi := highs (matAt g rho) s1 _ s2 _ short ok2 ok3 i
  dsimp only [pubAt] at hi ⊢
  rw [hi]
end Shared.Games.Roster.Core.Stock
