import Sylvanite.Spec.Passwords.LoginStory
import Sylvanite.Spec.Passwords.Harden
/-! Correctness: a story of honest calls on new keys, with every message delivered unchanged, ends well. -/
open ENNReal
namespace Sylvanite.Pw
open Final Login
variable {K St SK Leak : Type}

/-- A story takes the keys and says whether its results were right. -/
abbrev Story := ∀ {K St SK : Type}, List (Both K SK) → Party K St SK Prop

/-- A new key, validated by the client, for the costs `c`. -/
def newKey (c : Stretch) : Party K St SK (Both K SK) := do
  let (sk, pk, kref) ← need .oprf (← call (.oprf .gen))
  pure ⟨kref, ← need .oprf (← call (.oprf (.validate pk kref))), sk, c⟩

/-- One key for each of the costs, then the story. -/
def onNew (cs : List Stretch) (p : Story) : Party K St SK Prop := do p (← cs.mapM newKey)

open Classical in
/-- The game without calls. Its verdict is that no step failed and the results were right. -/
noncomputable def told (cs : List Stretch) (p : Story) : Game Empty (fun _ => Unit) Unit where
  σ _ _ _ := Bool
  init := (fun r => decide (r = .ok True)) <$> (onNew cs p).run
  step q := q.elim
  tick _ s := s
  judge _ s := s

/-- With a random oracle, the story fails with probability at most `ε`. -/
def Works (S : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes) (cs : List Stretch) (p : Story)
    (ε : ℝ≥0∞) : Prop := (told cs p).play (M := rom Bytes H) S hard (pure ()) false ≤ ε

/-- A story on two keys. -/
def ofTwo (p : ∀ {K St SK : Type}, (old new : Both K SK) → Party K St SK Prop) : Story
  | _, _, _, [old, new] => p old new
  | _, _, _, _ => pure False

namespace Harden
variable (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant account : Bytes) (keys : List (Key SK))
  (w : Web K) (t : Tables)

/-- The service's answer, with its tables in the state `t`. -/
def answer (msg : Bytes) : Party K St SK Bytes := do
  need .oprf (← serve shape keys t.seen rates tenant msg t.now t.full t.quota).1

/-- An enrolment or a move: the record and the data key. -/
def setUp (first : Party K St SK (Bytes × Waiting St × Bytes)) : Party K St SK (Bytes × Bytes) := do
  let (m, p, secret) ← first
  pure (← enrolled p secret (← answer shape rates tenant keys t m), secret)

def test (pw record : Bytes) : Party K St SK Opened := do
  let (m, p, stale) ← verify shape w account pw (some record)
  verified p stale (← answer shape rates tenant keys t m)

/-- Set the password under `old` and check it; check it while `new` and `old` are live and move the record; check it
under `new` alone; change the password to `pw'`, keeping the data key, and check it. The result says that every check
gave the first data key, and that the first, third and fourth checks did not find the record stale. `t i` is the state
of the tables at call `i`. -/
def story (t : ℕ → Tables) (decoy pw pw' : Bytes) (old new : Both K SK) : Party K St SK Prop := do
  let (a, b) : Key K × Key K := ((old.kref, old.pk), (new.kref, new.pk))
  let (x, y) : Key SK × Key SK := ((old.kref, old.sk), (new.kref, new.sk))
  let (w₁, w₂, w₃) : Web K × Web K × Web K := (⟨tenant, a, [], old.stretch, decoy⟩,
    ⟨tenant, b, [a], new.stretch, decoy⟩, ⟨tenant, b, [], new.stretch, decoy⟩)
  let (r, k) ← setUp shape rates tenant [x] (t 0) (enrol shape w₁ account pw none)
  let o₁ ← test shape rates tenant account [x] w₁ (t 1) pw r
  let o₂ ← test shape rates tenant account [y, x] w₂ (t 2) pw r
  let (r', _) ← setUp shape rates tenant [y, x] (t 3) (rekey shape w₂ o₂)
  let o₃ ← test shape rates tenant account [y] w₃ (t 4) pw r'
  let (r'', _) ← setUp shape rates tenant [y] (t 5) (enrol shape w₃ account pw' (some o₃.secret))
  let o₄ ← test shape rates tenant account [y] w₃ (t 6) pw' r''
  pure ((∀ o ∈ [o₁, o₂, o₃, o₄], o.secret = k) ∧ ∀ o ∈ [o₁, o₃, o₄], o.stale = none)
end Harden

end Sylvanite.Pw
