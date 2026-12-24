import SeedEngine.Statement.Simulator
import Common.Tools.Calls

/-! # The simulator of the engine enters at most once for each call, and only for the run of this call -/
noncomputable section
namespace MoulinCores.Run.Enters
open Common Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
variable {G : Setting} [G.Chosen] {o : G.Adv → Bool}

/-- The call is an entry. -/
def isEnter : G.Adv → Bool | .enter .. => true | _ => false
/-- The mark `o` holds at entries alone. -/
def Only (o : G.Adv → Bool) : Prop := ∀ z, isEnter z = false → o z = false

theorem zero_bind {α β : Type} {p : G.Acts α} {f : α → G.Acts β} {k : ℕ} (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o k) :
    (p >>= f).Calls o k := Calls.bind_le hp hf (by omega)
theorem bind_zero {α β : Type} {p : G.Acts α} {f : α → G.Acts β} {k : ℕ} (hp : p.Calls o k) (hf : ∀ x, (f x).Calls o 0) :
    (p >>= f).Calls o k := Calls.bind_le hp hf (by omega)
variable (h : Only o)
include h
theorem quiet {z : G.Adv} (e : isEnter z = false) (k : ℕ) : (call z : G.Acts _).Calls o k := Calls.call_zero (h z e) k

theorem grow_calls (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → G.Acts (G.K.Λ × G.K.Λ)} (hp : ∀ i z, (part i z).Calls o 0) (n : ℕ) :
    (grow (fun c => (call (Adv.hash c) : G.Acts _)) g j part n).Calls o 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact zero_bind ih fun _ => zero_bind (hp ..) fun _ => zero_bind (quiet h rfl 0) fun _ => trivial
theorem trees_calls (P : G.Program) (g : G.Dg) (m : G.Msg) (l : List G.H) :
    (trees (fun c => (call (Adv.hash c) : G.Acts _)) P g m l).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons j l ih => exact zero_bind (grow_calls h g j (fun _ _ => Calls.pure _ 0) _) fun _ => zero_bind ih fun _ => trivial
theorem advance_calls (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    (advance (fun c => (call (Adv.hash c) : G.Acts _)) X P j v sent e).Calls o 0 := by
  unfold advance
  dsimp only
  split
  · trivial
  · refine Calls.ite trivial (zero_bind (quiet h rfl 0) fun _ => ?_)
    refine Calls.ite (zero_bind (quiet h rfl 0) fun y => ?_) (Calls.ite (zero_bind (quiet h rfl 0) fun y => ?_) (zero_bind trivial fun y => ?_)) <;>
      exact Calls.ite (zero_bind (trees_calls h ..) fun _ => trivial) trivial
theorem spoils_calls (M : G.Matching) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) : (spoils M P t rid T).Calls o 0 := by
  unfold spoils
  refine Calls.ite (zero_bind (quiet h rfl 0) fun a => ?_) trivial
  split
  · trivial
  · split
    · exact (Calls.sample _ 0).map
    · trivial
theorem follows_calls (P : G.Program) (v : G.View) (T : G.Track) : (follows P v T).Calls o 0 := by
  unfold follows
  dsimp only
  refine Calls.ite (zero_bind (quiet h rfl 0) fun _ => Calls.sample_bind fun _ => zero_bind trivial fun _ => ?_) (zero_bind trivial fun _ => ?_) <;>
    exact Calls.ite (zero_bind (quiet h rfl 0) fun _ => trivial) trivial
theorem fails_calls (s : G.Sim) (i : G.H) (n k : ℕ) : (fails s i n).Calls o k := (quiet h rfl k).map

variable {i : G.H} {n k : ℕ} (hk : ∀ e y, (o (.enter i n e y)).toNat ≤ k)
include hk
theorem sendsRound_calls (s : G.Sim) (L : G.Copy) (T : G.Track) : (sendsRound s i n L T).Calls o k := by
  unfold sendsRound
  exact zero_bind (quiet h rfl 0) fun _ => zero_bind (quiet h rfl 0) fun _ => Calls.sample_bind fun _ => Calls.sample_bind fun _ =>
    bind_zero ((Calls.call _).mono (hk ..)) fun _ => zero_bind (grow_calls h _ _ (fun _ _ => Calls.ite (Calls.pure _ 0) (Calls.sample _ 0)) _) fun _ => trivial
theorem sends_calls (X : G.Profile) (M : G.Matching) (s : G.Sim) (L : G.Copy) (T : G.Track) : (sends X M s i n L T).Calls o k := by
  unfold sends
  exact Calls.ite (Calls.ite (bind_zero (sendsRound_calls h hk ..) fun _ => trivial) trivial)
    (bind_zero ((Calls.call _).mono (hk ..)) fun _ => zero_bind (quiet h rfl 0) fun _ => Calls.sample_bind fun _ => trivial)
variable (X : G.Profile) (M : G.Program → G.Matching) (s : G.Sim)
theorem join_calls (y) : (simulator X M (.join i n y) s).Calls o k := by
  simp only [simulator]
  split
  · split
    · exact Calls.ite (zero_bind (quiet h rfl 0) fun _ => sends_calls h hk ..) (fails_calls h ..).map
    · trivial
  · trivial
theorem reply_calls (e) : (simulator X M (.reply i n e) s).Calls o k := by
  simp only [simulator]
  split
  · split
    · refine Calls.ite (zero_bind (advance_calls h ..) fun a => ?_) (fails_calls h ..).map
      split
      · exact (fails_calls h ..).map
      · exact Calls.ite (zero_bind (zero_bind (follows_calls h ..) fun _ => spoils_calls h ..) fun _ => sends_calls h hk ..)
          (zero_bind trivial fun _ => sends_calls h hk ..)
    · trivial
  · trivial
omit hk
theorem fix_calls (t) : (simulator X M (.fix t) s).Calls o 0 := (quiet h rfl 0).map
omit h in
theorem started_calls (x rid) : (simulator X M (.started i n x rid) s).Calls o 0 := by
  simp only [simulator]
  split
  · trivial
  · exact Calls.sample_bind fun _ => trivial
theorem aside_calls (p y) : (simulator X M (.aside i n p y) s).Calls o 0 := by
  simp only [simulator]
  split
  · exact Calls.ite trivial (fails_calls h ..).map
  · trivial
theorem verdict_calls (y) : (simulator X M (.verdict i n y) s).Calls o 0 := by
  simp only [simulator]
  split
  · split
    · exact zero_bind (quiet h rfl 0) fun _ => Calls.ite (zero_bind (quiet h rfl 0) fun _ => trivial) (fails_calls h ..).map
    · trivial
  · trivial

end MoulinCores.Run.Enters
