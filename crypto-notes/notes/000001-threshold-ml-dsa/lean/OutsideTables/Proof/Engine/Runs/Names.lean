import MoulinCores.Proof.Engine.Runs.Enters
import Common.Tools.Prog

/-! # The simulator of the engine hashes no request -/
noncomputable section
namespace OutsideTables.Run.Names
open Common Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Run.Enters (zero_bind)

variable {G : Setting} [G.Chosen]
def isName : G.Adv → Bool | .hash (.name _) => true | _ => false
theorem quiet {z : G.Adv} (e : isName z = false) : (call z : G.Acts _).Calls isName 0 := Calls.call_zero e 0
theorem grow_calls (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → G.Acts (G.K.Λ × G.K.Λ)} (hp : ∀ i z, (part i z).Calls isName 0) (n : ℕ) :
    (grow (fun c => (call (Adv.hash c) : G.Acts _)) g j part n).Calls isName 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact zero_bind ih fun _ => zero_bind (hp ..) fun _ => zero_bind (quiet rfl) fun _ => trivial
theorem trees_calls (P : G.Program) (g : G.Dg) (m : G.Msg) (l : List G.H) :
    (trees (fun c => (call (Adv.hash c) : G.Acts _)) P g m l).Calls isName 0 := by
  induction l with
  | nil => trivial
  | cons j l ih => exact zero_bind (grow_calls g j (fun _ _ => Calls.pure _ 0) _) fun _ => zero_bind ih fun _ => trivial
theorem advance_calls (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    (advance (fun c => (call (Adv.hash c) : G.Acts _)) X P j v sent e).Calls isName 0 := by
  unfold advance
  dsimp only
  split
  · trivial
  · refine Calls.ite trivial (zero_bind (quiet rfl) fun _ => ?_)
    refine Calls.ite (zero_bind (quiet rfl) fun y => ?_) (Calls.ite (zero_bind (quiet rfl) fun y => ?_) (zero_bind trivial fun y => ?_)) <;>
      exact Calls.ite (zero_bind (trees_calls ..) fun _ => trivial) trivial
theorem spoils_calls (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) : (spoils M P t rid T).Calls isName 0 := by
  unfold spoils
  refine Calls.ite (zero_bind (quiet rfl) fun a => ?_) trivial
  split
  · trivial
  · split
    · exact (Calls.sample _ 0).map
    · trivial
theorem follows_calls (P : G.Program) (v : G.View) (T : G.Track) : (follows P v T).Calls isName 0 := by
  unfold follows
  dsimp only
  refine Calls.ite (zero_bind (quiet rfl) fun _ => Calls.sample_bind fun _ => zero_bind trivial fun _ => ?_) (zero_bind trivial fun _ => ?_) <;>
    exact Calls.ite (zero_bind (quiet rfl) fun _ => trivial) trivial
theorem fails_calls (s : G.Sim) (i : G.H) (n : ℕ) : (fails s i n).Calls isName 0 := (quiet rfl).map
variable {i : G.H} {n : ℕ}
theorem sendsRound_calls (s : G.Sim) (L : G.Copy) (T : G.Track) : (sendsRound s i n L T).Calls isName 0 := by
  unfold sendsRound
  exact zero_bind (quiet rfl) fun _ => zero_bind (quiet rfl) fun _ => Calls.sample_bind fun _ => Calls.sample_bind fun _ =>
    zero_bind (quiet rfl) fun _ => zero_bind (grow_calls _ _ (fun _ _ => Calls.ite (Calls.pure _ 0) (Calls.sample _ 0)) _) fun _ => trivial
theorem sends_calls (X : G.Profile) (M : G.Matching) (s : G.Sim) (L : G.Copy) (T : G.Track) : (sends X M s i n L T).Calls isName 0 := by
  unfold sends
  exact Calls.ite (Calls.ite (zero_bind (sendsRound_calls ..) fun _ => trivial) trivial)
    (zero_bind (quiet rfl) fun _ => zero_bind (quiet rfl) fun _ => Calls.sample_bind fun _ => trivial)
variable (X : G.Profile) (M : G.Program → G.Matching) (s : G.Sim)
theorem join_calls (y) : (simulator X M (.join i n y) s).Calls isName 0 := by
  simp only [simulator]
  split
  · split
    · exact Calls.ite (zero_bind (quiet rfl) fun _ => sends_calls ..) (fails_calls ..).map
    · trivial
  · trivial
theorem reply_calls (e) : (simulator X M (.reply i n e) s).Calls isName 0 := by
  simp only [simulator]
  split
  · split
    · refine Calls.ite (zero_bind (advance_calls ..) fun a => ?_) (fails_calls ..).map
      split
      · exact (fails_calls ..).map
      · exact Calls.ite (zero_bind (zero_bind (follows_calls ..) fun _ => spoils_calls ..) fun _ => sends_calls ..)
          (zero_bind trivial fun _ => sends_calls ..)
    · trivial
  · trivial
theorem verdict_calls (y) : (simulator X M (.verdict i n y) s).Calls isName 0 := by
  simp only [simulator]
  split
  · split
    · exact zero_bind (quiet rfl) fun _ => Calls.ite (zero_bind (quiet rfl) fun _ => trivial) (fails_calls ..).map
    · trivial
  · trivial

theorem started_calls (x rid) : (simulator X M (.started i n x rid) s).Calls isName 0 := by
  simp only [simulator]
  split
  · trivial
  · exact Calls.sample_bind fun _ => trivial

end OutsideTables.Run.Names
