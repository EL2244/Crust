import ExactSeeds.Prep.Statement.KeyEngine
/-! # The draws of keys over a whole run, counted by names

The ideal world of `Realized` gets two notes. One lists the names on which the simulator asks the ideal step for the seed and `t`. The
other holds what the environment sees of runs. The simulator asks once for a name, and only after an honest holder has taken replies to
all rounds before the round of the seed under this name. This can be earlier than the first message that shows a part of the seed.

The adversary sees the seed and `t` before it lets a key pass, and it may start many names. So a stored key has the distribution of
one draw only up to the choice among these names, which costs their number as a factor. -/
noncomputable section
namespace ExactSeeds.Prep.Key
open Classical Finset Function Common
open SeedEngine (Setting)
open SeedEngine.Setting (put User Both Call Counts frontBy sampler)

/-- A layer that hands each call on and keeps a note of calls and answers. -/
def noting {Q β : Type} {R : Q → Type} (f : (x : Q) → R x → β → β) (x : Q) (b : β) : Prog Q R (R x × β) :=
  (fun a => (a, f x a b)) <$> call x
variable {G : Setting} [G.Chosen]
/-- The names in the calls of draw, one entry for each call. -/
def asked : (x : G.User ⊕ Ask G) → Two (User.Ans G) Ask.Ans x → List G.Dg → List G.Dg
  | .inr (.draw rid), _, l => rid :: l
  | _, _, l => l
/-- The simulator between the calls of the engine's functionality and the ideal step, as in `simulated`. -/
def layer {c g : ℕ} (K : Link G c g) (M : G.Program → G.Matching) :
    (x : G.Both) → Book G c g → Prog (G.User ⊕ Ask G) (Two (User.Ans G) Ask.Ans) (Both.Ans G x × Book G c g)
  | .inl x, book => (·, book) <$> call (R := Two (User.Ans G) Ask.Ans) (.inl x)
  | .inr x, book => (simulator K M x book).via fun y => call (R := Two (User.Ans G) Ask.Ans) (.inr y)
/-- What the environment sees of runs: the number of salts of each holder, the name of each run, and the replies that it took. -/
structure Seen (G : Setting) where (salts : G.H → ℕ) (name : G.H → ℕ → Option G.Dg) (taken : G.H → ℕ → ℕ)
def Seen.next : (x : G.Call) → Call.Ans G x → Seen G → Seen G
  | .draw i, some _, w => { w with salts := update w.salts i (w.salts i + 1) }
  | .start i .., some a, w => { w with name := put w.name i (w.salts i) (some a.1) }
  | .reply i n .., .round _, w | .reply i n .., .verdict _, w => { w with taken := put w.taken i n (w.taken i n + 1) }
  | _, _, w => w

namespace Design
variable {D : Design} (π : D.Picker) (X : D.setting.Profile)
/-- The world of `Realized` with both notes. -/
def Picker.watched : Env D.setting.Call (Call.Ans _) :=
  ((((step X π.matching D.reading D.expandA).served (noting asked) []).served (layer π.link π.matching) fun _ => none).served
    (frontBy X π.matching (sampler D.tools))
    ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩).served
    (noting Seen.next) ⟨0, fun _ _ => none, 0⟩
/-- The notes and the state of the ideal step at the end of a run. -/
def Picker.ends {α : Type} (E : Prog D.setting.Call (Call.Ans _) α) : PMF (Seen D.setting × List D.base.Dg × State D.setting) :=
  (π.watched X).start.bind fun s => (lawWith (π.watched X).answer E s).map fun r => (r.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1)

/-- **Draws are counted by names.** The notes change no answer. At the end of each run, the list holds no name twice. Under each of its
names an honest holder has taken replies to all rounds before the round of the seed. A name with a key that is not in the list is
spoiled, and each name on which a party has passed is in the list. Names with a key, those of the list among them, number at most the
names that the environment starts. -/
def Drawn : Prop := ∀ (D : Design) (π : D.Picker) (X : D.setting.Profile), D.Ok → π.Serves X →
  ∀ (α : Type) (E : Prog D.setting.Call (Call.Ans _) α), (π.watched X).law E = (π.world X).law E ∧
    ∀ w l s v, (w, l, s, v) ∈ (π.ends X E).support → l.Nodup ∧
      (∀ rid ∈ l, v rid ≠ none ∧ ∃ i ∉ D.base.corrupt, ∃ n, w.name i n = some rid ∧ D.times.seed ≤ w.taken i n + 1) ∧
      (∀ rid, v rid ≠ none → rid ∈ l ∨ ∃ R ∈ s.records rid, R.spoiled) ∧ (∀ rid, ∀ R ∈ s.records rid, R.first ≠ none → rid ∈ l) ∧
      ∀ c : Counts, c.Bound E → #{rid | v rid ≠ none} ≤ c.names
/-- **The choice among draws costs their number as a factor.** The chance that the list has at most `n` names, and that the seed and key
of one of them lie in a set, is at most `n` times the chance for one draw. -/
def Choice : Prop := ∀ (D : Design) (π : D.Picker) (X : D.setting.Profile), D.Ok → π.Serves X →
  ∀ (α : Type) (E : Prog D.setting.Call (Call.Ans _) α) (S : Rho × Pair → Prop) (n : ℕ),
    mean (π.ends X E) (fun r => ind (r.2.1.length ≤ n ∧ ∃ rid ∈ r.2.1, ∃ k ∈ r.2.2.2 rid, S k)) ≤
      n * mean (do pure (← unif Rho, ← Stock.key)) fun k => ind (S k)
end Design
end ExactSeeds.Prep.Key
