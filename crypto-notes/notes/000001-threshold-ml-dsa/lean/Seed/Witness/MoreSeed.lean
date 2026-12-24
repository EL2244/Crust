import Seed.Witness.MorePlays
import Seed.Witness.Controls
import Seed.Proof.Complete
/-! # More runs on the specification's setup: a missing party's vote, and tests of a tail

The parties 1 to 20 are counted and 21 to 25 are missing, as in Seed.Witness.Controls. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness
open Classical Finset Common Setup Uq
variable {U V : Type} {row : U → V} {keyed : V → Prop} {c : Bool}

/-- Party j votes on the row v, and the adversary returns the keys that the vote shows. -/
def voteOf (v : V) (j : Zp) : (text row keyed c).Adversary Key Key (Zp → Option Key) :=
  start () deal files (.ask (.vote () v j) fun r => .ret r)

variable [Fintype U] [Fintype V]
/-- The keys that any party's vote shows hold a field that passes and reads P_v(j), on every draw. -/
theorem vote_passes (v : V) {j : Zp} (hj : j ∈ pts 25) (real : Bool) :
    play Safe real (voteOf (row := row) (keyed := keyed) (c := c) v j) (fun r ω _ => ∃ J,
      (∀ h ∈ J, r h = some (derived ω () files v j h)) ∧ Passes ω () deal files v j J (derived ω () files v j) ∧
      Setup.read ω () deal files v j J (derived ω () files v j) = point ω () deal v j) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun ω => ?_).trans share_true
  set σ := started () (deal (row := row) (keyed := keyed) (c := c)) files ({} : (text row keyed c).State Key)
  have m : move σ (.vote () v j) = { σ with votes := insert ((), v, j) σ.votes } := by
    simp [move, σ, started, hj, text]
  have s1 : step σ Safe (.vote () v j) = { σ with votes := insert ((), v, j) σ.votes } := by
    rw [step_free (by rw [m]; rfl) (by rw [m]; rfl), m]
  refine ⟨_, start_empty (Runs.ask (Runs.ret _ _ _)), iff_true_intro ?_⟩
  obtain ⟨J, hp, hr⟩ := complete (p := text row keyed c) ω () deal files v j (card_pts (by norm_num))
    (fun h => zero_notMem_pts (pts_mono (by norm_num) h)) (by simp [files]) (notMem_empty j)
  refine ⟨J, fun h hh => ?_, hp, hr⟩
  dsimp only [host]
  rw [s1]
  simp only [reply, σ, started, Function.update_self, Option.bind_some, mem_insert, true_or, true_and]
  rw [if_pos (hp.1 hh)]

/-- The vote of the missing party 21 shows the keys of f + 1 = 9 listed helpers that pass and read P_v(21). -/
theorem missing_vote (v : V) (real : Bool) :
    play Safe real (voteOf (row := row) (keyed := keyed) (c := c) v 21) (fun r ω _ => ∃ J ⊆ pts 17, #J = 9 ∧
      (∀ h ∈ J, r h = some (derived ω () files v 21 h)) ∧ Passes ω () deal files v 21 J (derived ω () files v 21) ∧
      Setup.read ω () deal files v 21 J (derived ω () files v 21) = point ω () deal v 21) = 1 := by
  have out : (21 : Zp) ∉ pts 20 := fun h => by
    obtain ⟨i, hi, e⟩ := mem_image.1 h
    have := (ZMod.natCast_eq_natCast_iff' (i + 1) 21 3329).1 e
    have := mem_range.1 hi
    omega
  refine Eq.trans (congrArg _ (funext fun r => funext fun ω => funext fun _ => propext ?_))
    (vote_passes (row := row) (keyed := keyed) (c := c) v (mem_image.2 ⟨20, by simp, by simp⟩) real)
  refine exists_congr fun J => ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
  · exact h.2.1.1.trans (le_of_eq (if_neg out))
  · exact h.2.1.2.1.trans (if_neg out)

/-- The parties 1 to n vote on the row v, and the adversary returns the answer to a test of that row's tail. -/
def tailProbe (v : V) (n : ℕ) : (text row keyed c).Adversary Key Key (Option ((text row keyed c).Tail v)) :=
  start () deal files (ballots () v (pts n).toList (.ask (.testTail () v) fun r => .ret r))

theorem tailProbe_runs (v : V) {n : ℕ} (hn : n ≤ 20) (real : Bool) (ω : (text row keyed c).Draws Key Key) :
    ∃ r, Runs (host Safe real ω) (tailProbe v n) {} r ∧ r.1 = if n < 17 then
      some (if real then (point ω () deal v 0).2 else ω.freshTail () v) else none := by
  obtain ⟨W, hW, hr⟩ := ballots_runs (p := text row keyed c) (s := ()) (v := v) (rule := Safe) (real := real)
    (ω := ω) (α := Option ((text row keyed c).Tail v)) (pts n).toList (started () deal files {}) (by simp [started])
    rfl rfl fun j hj => (voters hn j hj).1
  set σ := { started () (deal (row := row) (keyed := keyed) (c := c)) files ({} : (text row keyed c).State Key) with
    votes := W }
  have hD : σ.deal () = some deal := by simp [σ, started]
  have e := count (n := n) (by omega) (G := fun j => j ∈ σ.corrupt ∨ ((), v, j) ∈ σ.votes) fun j => by
    simp only [σ, started]; rw [hW]; simp [started]
  have ts := testTail_step (rule := Safe) (v := v) hD rfl rfl rfl
  refine ⟨_, start_empty (hr _ _ (Runs.ask (Runs.ret _ _ _))), ?_⟩
  dsimp only [host]
  rw [ts]
  by_cases h : n < 17
  · rw [if_pos ⟨by simp [σ, started], (e _).trans_lt h⟩, if_pos h]
    simp [reply, hD]
  · rw [if_neg (fun hs => h ((e _).symm.trans_lt hs.2)), if_neg h]
    simp [reply, σ, started]

/-- After T - 1 votes a test of a tail is answered, with the true tail or a fresh one. -/
theorem tail_answered (v : V) (real : Bool) : play Safe real (tailProbe (row := row) (keyed := keyed) (c := c) v 16)
    (fun r ω _ => r = some (if real then (point ω () deal v 0).2 else ω.freshTail () v)) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun ω => ?_).trans share_true
  obtain ⟨r, h1, h2⟩ := tailProbe_runs (n := 16) v (by norm_num) real ω
  exact ⟨r, h1, iff_true_intro (by rw [h2, if_pos (by norm_num)])⟩
/-- After T votes it is refused. -/
theorem tail_refused (v : V) (real : Bool) : play Safe real (tailProbe (row := row) (keyed := keyed) (c := c) v 17)
    (fun r _ _ => r = none) = 1 := by
  refine (chance_of_runs (G := fun _ => True) fun ω => ?_).trans share_true
  obtain ⟨r, h1, h2⟩ := tailProbe_runs (n := 17) v (by norm_num) real ω
  exact ⟨r, h1, iff_true_intro (by rw [h2, if_neg (by norm_num)])⟩
end Seed.Witness
