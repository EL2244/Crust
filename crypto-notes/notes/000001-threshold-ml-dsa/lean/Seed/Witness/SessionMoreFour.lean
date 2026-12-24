import Common.Tools.Calls
import Seed.Witness.SessionControls
import Seed.Witness.SessionMoreSecret
import Seed.Witness.SessionMoreFalse
/-! # More runs and controls with four parties

The parties sit at the points 1 to 4 of F_3329, with f = 1, T = 3 and two processes for each party. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Session
open Classical Finset Common Seed.Session Seed.Session.Frame
variable {U V : Type} [Fintype U] [Fintype V] (row : U → V) (keyed : V → Prop)

abbrev twice := sizedFrame 4 1 3 2 row keyed
/-- The process number c of the party at j. -/
def procAt (c : Fin 2) (j : Zp) : pts 4 × Fin 2 := ((procOf j).1, c)
theorem teamAt (c : Fin 2) : Team (twice row keyed) (procAt c) (pts 4) () :=
  ⟨fun j hj => ⟨rfl, by simp [procAt, procOf, frame, hj]⟩, Subset.refl _,
    by rw [card_pts (by omega)]; exact (by decide : 3 ≤ 4)⟩
theorem finds_twice : AllFind (twice row keyed) := fun _ _ => ⟨decoder_finds _, decoder_finds _, decoder_finds _⟩
theorem proc_ne : ∀ i ∈ pts 4, ∀ j ∈ pts 4, procAt 1 i ≠ procAt 0 j := fun _ _ _ _ e => by cases congrArg Prod.snd e

/-- Party 4 is corrupt and complains of party 1. On every draw party 1 answers, a table becomes final with the flag
true, and a test of the seed is answered. -/
theorem four_complaint (u : U) (real : Bool) : ∃ 𝒜 : (twice row keyed).Adversary Key Bool, play Safe real 𝒜
    (fun c _ σ => c = true ∧ procAt 0 4 ∈ σ.book.exposed ∧ (∃ t, (t, true) ∈ σ.fixed) ∧
      ∃ x y, (procAt 0 1, x, .answer y) ∈ σ.log ∧ (y 4).isSome) = 1 := by
  have s := setting row keyed
  have e : pts 4 = _ := s.all
  exact ⟨_, complaint_answered (small_ok 2 row keyed) (finds_twice row keyed) (e ▸ teamAt row keyed 0) s.card.ge s.x_not
    s.y_mem le_rfl (fun _ _ _ _ e => e) u⟩
/-- All restart after a first run. On every draw two runs of the attempt end with a final table each. -/
theorem four_restart (rule real) : ∃ 𝒜 : (twice row keyed).Adversary Key Unit, play rule real 𝒜
    (fun _ _ σ => ∃ t t', (t, true) ∈ σ.fixed ∧ (t', true) ∈ σ.fixed ∧ t.s = t'.s ∧
      t.run = runOf' (twice row keyed) (procAt 0) (pts 4) () ∧
      t'.run = runOf' (twice row keyed) (procAt 1) (pts 4) () ∧ t.run ≠ t'.run) = 1 :=
  ⟨_, restart_ends (small_ok 2 row keyed) (finds_twice row keyed) (teamAt row keyed 0) (teamAt row keyed 1) proc_ne
    (mem_pts 0 (by norm_num))⟩
/-- A party that is corrupted between its erasures shows its tails and not its memory, and a tail is tested. -/
theorem four_tails (v : V) (real : Bool) : play (Y := Key) Safe real
    (quiet (twice row keyed) (procAt 0) (pts 4) (pts 4) () fun _ => .ask (.erase (procAt 0 1) false) fun _ =>
      .ask (.corrupt 1) fun _ => .ask (.carry (procAt 0 1)) fun c => .ask (.memory (procAt 0 1)) fun m =>
      .ask (.testTail (runOf' (twice row keyed) (procAt 0) (pts 4) ()) v) fun y =>
        .ret (c.isSome && m.isNone && y.isSome)) (fun c _ _ => c = true) = 1 :=
  tails_kept (small_ok 2 row keyed) (finds_twice row keyed) (teamAt row keyed 0) (a := 1)
    (pts_mono (by norm_num) (setting row keyed).y_mem) le_rfl (fun _ _ _ _ e => e) v
variable {row keyed} in
/-- At most three calls of H(pad; ·), none of H(stream; ·) or H(weigh; ·), and one of H(seed; ·). -/
def Few (𝒜 : (twice row keyed).Adversary Key Bool) : Prop := 𝒜.Calls (· matches .hashPad ..) 3 ∧
  𝒜.Calls (· matches .hashStream .. | .hashWeigh ..) 0 ∧ 𝒜.Calls (· matches .hashSeed ..) 1
/-- Two exposed parties open a seed. -/
theorem four_needs_few_exposed (u : U) : ∃ 𝒜 : (twice row keyed).Adversary Key Bool, Few 𝒜 ∧
    1 - 1 / Fintype.card Key ≤
    |play OneExposedMore true 𝒜 (fun b _ _ => b = true) - play OneExposedMore false 𝒜 fun b _ _ => b = true| :=
  ⟨_, ⟨(fromMemory_calls (n := 0) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
      (fun _ => rfl) _).mono (by decide),
    fromMemory_calls (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _,
    fromMemory_calls (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _⟩,
    needs_few_exposed (Y := Key) (small_ok 2 row keyed) (finds_twice row keyed) (teamAt row keyed 0)
    (fun _ _ _ _ e => e) (E := pts 2) (pts_mono (by norm_num)) (card_pts (by norm_num)) (by decide : 1 + 1 < 3) u⟩
/-- If H refuses no secret, a seed is open with no vote. -/
theorem four_needs_refusal (u : U) : ∃ 𝒜 : (twice row keyed).Adversary Key Bool, Few 𝒜 ∧
    1 - 1 / Fintype.card Key ≤
    |chance (loose Safe true) {} 𝒜 (fun b _ _ => b = true) - chance (loose Safe false) {} 𝒜 fun b _ _ => b = true| :=
  ⟨_, ⟨fromSecrets_calls (c := 1) (n := 0) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (small_ok 2 row keyed)
      (teamAt row keyed 0) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl,
    fromSecrets_calls (c := 0) (n := 0) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (small_ok 2 row keyed)
      (teamAt row keyed 0) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl,
    fromSecrets_calls (c := 0) (n := 1) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (small_ok 2 row keyed)
      (teamAt row keyed 0) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl⟩,
    needs_refusal (Y := Key) (small_ok 2 row keyed) (finds_twice row keyed) (teamAt row keyed 0) u⟩
/-- If addresses name the attempt alone, votes in a first run open the seed of a second. -/
theorem four_needs_join_list (u : U) : ∃ 𝒜 : (twice row keyed).Adversary Key Bool, Few 𝒜 ∧
    1 - 1 / Fintype.card Key ≤
    |chance (fun z => game Safe true (byAttempt z)) {} 𝒜 (fun b _ _ => b = true) -
      chance (fun z => game Safe false (byAttempt z)) {} 𝒜 fun b _ _ => b = true| :=
  ⟨_, ⟨fromRestart_calls (c := 1) (n := 0) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (small_ok 2 row keyed)
      (teamAt row keyed 0) (fun _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl,
    fromRestart_calls (c := 0) (n := 0) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (small_ok 2 row keyed)
      (teamAt row keyed 0) (fun _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl,
    fromRestart_calls (c := 0) (n := 1) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (small_ok 2 row keyed)
      (teamAt row keyed 0) (fun _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl⟩,
    needs_join_list (Y := Key) (small_ok 2 row keyed) (finds_twice row keyed) (teamAt row keyed 0)
    (teamAt row keyed 1) proc_ne (mem_pts 0 (by norm_num)) u 0⟩
/-- With an unsound decoder in the last round an honest run ends in a false table, with no true field and another
value. -/
theorem four_needs_sound (v : V) (rule real) : ∃ c, ∃ 𝒜 : (twice row keyed).Adversary Key Unit,
    chance (gameBy (unsound (twice row keyed) c) rule real) {} 𝒜
      (fun _ z σ => FalseTable σ ∧ NoField z σ ∧ OtherValue z σ) = 1 := by
  let E : Entries (sized 4 1 3 row keyed) := fun _ _ => ((1, 0), 0)
  refine ⟨entryVec _ E, _, needs_sound (small_ok 2 row keyed) (finds_twice row keyed) (teamAt row keyed 0) (E := E)
    (fun _ _ y => by simp [frame]) (v := v) (ζ := (1, 0)) (fun e => ?_) (fun _ => rfl) (mem_pts 0 (by norm_num)) 0⟩
  exact one_ne_zero (congrFun (congrArg Prod.fst e) ⟨0, (by decide : 0 < 21)⟩)
end Seed.Witness.Session
