import MoulinMajority.Counted.Proof.Forgery.AnsLayEnd
import MoulinMajority.Counted.Proof.Forgery.AnsLayLive
open MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option exponentiation.threshold 2100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Forgery.Ans
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy
variable {a g b : ℕ} {low : Bool} {K K' Y : Ab'} {r r' k k' z z' w s : ℕ} {T : Shape} {l : ℕ → ℕ} {s₀ s₁ s₂ : ℕ}

theorem nz_two [Wire' (node K (kn (num 10240))) r] [Txt' (node K (kn (num 10240))) k] [Siz (node K (kn (num 10240))) z]
    [Wire' (node K' (kn (num 268425216))) r'] [Txt' (node K' (kn (num 268425216))) k'] [Siz (node K' (kn (num 268425216))) z'] :
    Nz (lends low) a g twoC (node (node (node K (kn (num 10240))) (node K' (kn (num 268425216)))) Y) 268435457 0
      (fun n => r + k + r' + k' + 40 + min n 10241 + min n 10240 + min (skip (n - 10240)) 268425217 + min n 268435456)
      (fun n => sponge z 10240 n + sponge z' 268425216 (skip (n - 10240))) fun _ => 0 :=
  (nz_add (nz_keep gt_fst (by decide)) (nz_shlLive (nz_keep gt_snd (by decide)) (Gt'.sh inferInstance) (by decide) (by decide)) (by decide) (by decide)).le
    (by decide) le_rfl fun n => ⟨by omega, le_rfl, by omega⟩
theorem slack_le {m q : ℕ} (e : m / 18446744073709551616 = q) : 1048576 * q ≤ m := by omega
theorem two_le {n p : ℕ} (h : n ≤ 1088 * p + 1 ∨ 2 ^ 28 ≤ 1088 * p) :
    min n 10241 + min n 10240 + min (skip (n - 10240)) 268425217 + min n 268435456 ≤ 3267 + 3264 * (p - 1) := by
  have : skip (n - 10240) ≤ n - 10240 := by generalize n - 10240 = m; unfold skip; split_ifs <;> omega
  omega
theorem lays_hash (r : Row l 2 [s₀, s₁, s₂, 1651, 2, 0, 0, 0, 0, 1, 1, 20, 0, 0, 0, 0]) : Lays l low b T hashC 2 := fun a _ g u v w => by
  have keys : Gt' (lends low) a g (.pair (.pair (.pair (.num 3) (.pair (.num 0) (.pair (.num 0) Ans.rest))) (.num 512)) (.num 0))
    (node (node (kn (num 11)) (Ab'.nat u 0)) (around T)) _ _ := inferInstance
  refine (tot_after keys (nz_topLive (k := 513) (nz_keep gt_id (by decide)) (Gt'.sh inferInstance) Nat.size_pow (by decide) (by decide)).tot).row
    ⟨trivial, ⟨trivial, rfl, string_has u⟩, around_has T⟩ r (by decide) (W := 513) rfl fun n p h1 h2 => ?_
  simp +ground only [sponge, Nat.zero_mul]
  refine ⟨by omega, ?_, by split_ifs <;> omega⟩
  split_ifs <;> omega
theorem lays_ownH (r : Row l 0 [s₀, s₁, s₂, 3371, 2, 0, 0, 0, 0, 1, 1, 17, 2879, 0, 1, 0]) : Lays l low b T ownH 0 := fun a _ g u v w => by
  have keys : Gt' (lends low) a g (.pair (.pair (.pair (.num 1) Ans.rest) (.num 2048)) (.num 0))
    (node (node (kn (num 9)) (Ab'.nat u 0)) (around T)) _ _ := inferInstance
  refine (tot_after keys (nz_topLive (k := 2049) (nz_keep gt_id (by decide)) (Gt'.sh inferInstance) Nat.size_pow (by decide) (by decide)).tot).row
    ⟨trivial, ⟨trivial, rfl, string_has u⟩, around_has T⟩ r (by decide) (W := 2049) rfl fun n p h1 h2 => ?_
  simp +ground only [sponge, Nat.zero_mul]
  refine ⟨by omega, ?_, by split_ifs <;> omega⟩
  split_ifs <;> omega
theorem lays_prf (r : Row l 4 [s₀, s₁, s₂, 3483, 3, 0, 0, 0, 0, 1, 1, 43, 3264, 0, 1, 0]) : Lays l low b T prfC 4 := fun a _ g u v w => by
  have keys : Gt' (lends low) a g (.pair (.pair (.pair (.pair (.num 5) Ans.rest) (.num 10240)) (.pair (.pair (.num 5) Ans.rest) (.num 268425216))) (.num 0))
    (node (node (kn (num 13)) (node (Ab'.nat u 0) (node (Ab'.nat v 0) (Ab'.nat w 0)))) (around T)) _ _ := inferInstance
  refine (tot_after keys nz_two.tot).row ⟨trivial, ⟨trivial, rfl, trivial, string_has u, trivial, string_has v, string_has w⟩, around_has T⟩ r
    (by decide) (width_stream (by decide)) fun n p h1 h2 => ⟨?_, ?_, by omega⟩
  · have := two_le h2
    generalize min (skip (n - 10240)) 268425217 = m₀ at *; generalize min n 10241 = m₁ at *
    generalize min n 10240 = m₂ at *; generalize min n 268435456 = m₃ at *
    simp +ground only []; omega
  · by_cases c : u + v + w < 900
    · exact (sponge_two (m := 1000) (j := 4) (by simp +ground only []; omega) (by simp +ground only []; omega) h2 (by decide)).trans (by split_ifs <;> omega)
    · exact sponge_two (by simp +ground only []; omega) (by simp +ground only []; omega) h2 (by decide)
theorem lays_genK (r : Row l 3 [s₀, s₁, s₂, 6772, 4, 0, 0, 0, 0, 1, 1, 41, 3264, 0, 1, 0]) : Lays l low b T genK 3 := fun a _ g u v w => by
  have tail : Gt' (lends low) a g Ans.tailC (node (Ab'.nat (min (v - 536) 584) (min (0 - 536) 584)) (kn (num Moulin.P))) (Ab'.nat 1 1) 3000 :=
    gt_tail.from (nodes (nat_le (by omega) (by decide)) (.refl _))
  have keys : Gt' (lends low) a g (.pair (.comp keysK Ans.rest) (.num 0))
    (node (node (kn (num 12)) (node (Ab'.nat u 0) (Ab'.nat v 0))) (around T)) _ _ := inferInstance
  refine (tot_after keys nz_two.tot).row ⟨trivial, ⟨trivial, rfl, trivial, string_has u, string_has v⟩, around_has T⟩ r
    (by decide) (width_stream (by decide)) fun n p h1 h2 => ⟨?_, ?_, by omega⟩
  · have := two_le h2
    generalize min (skip (n - 10240)) 268425217 = m₀ at *; generalize min n 10241 = m₁ at *
    generalize min n 10240 = m₂ at *; generalize min n 268435456 = m₃ at *
    simp +ground only []; clear keys tail h1 h2
    have := min_le_left v 24; have := min_le_right v 24
    have : min v 24 + (v - 1120) ≤ v := by omega
    have := Nat.sub_le v 536
    generalize min v 24 = i at *; generalize v - 536 = i₁ at *; generalize v - 1120 = i₂ at *
    iterate 11 (generalize e : _ / 18446744073709551616 = q; replace e := slack_le e)
    linarith
  · clear keys tail
    by_cases c : u + v + w < 900
    · exact (sponge_two (m := 1000) (j := 3) (by simp +ground only []; omega) (by simp +ground only []; omega) h2 (by decide)).trans (by split_ifs <;> omega)
    · exact sponge_two (by simp +ground only []; omega) (by simp +ground only []; omega) h2 (by decide)
end MoulinMajority.Counted.Forgery.Ans
