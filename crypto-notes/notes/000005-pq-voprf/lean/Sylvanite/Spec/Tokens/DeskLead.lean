import Sylvanite.Spec.Tokens.DeskSwap
/-! What the ideal client of Spec/Tokens/DeskIdeal.lean shows of the lead of its clock. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Gate

variable {Λ : Keys.Lists} (F : Feed Λ) (l : Limits) (D P : ℕ) (k : Kind)

def Due (n : ℕ) : Prop := 3600 ≤ n % P ∧ n % P < P - 7200

/-- A start reads only the period of the clock and whether a refill is due. -/
def StartReads : Prop := ∀ (j : Job) c field u n n', n / P = n' / P → (Due P n ↔ Due P n') →
  j.start P c field u n = j.start P c field u n'

/-- Away from a `Turn` for visits and from a `Gate` for refills, a start does not depend on the lead; forgetting never does. -/
def StartBlind : Prop := ∀ (j : Job) c field u t (a a' : Fin 3001) jit, a.val ≤ D → a'.val ≤ D → jit ≤ 300 →
  (j.op = 0#u8 → ¬ Turn D P t) → (j.op ≠ 0#u8 → j.op ≠ 3#u8 → ¬ Gate D P t) →
  j.start P c field u (t + a + jit) = j.start P c field u (t + a' + jit)

/-- For a pass over the cells that began away from a `Gate`, the verdict of `opens` does not depend on the lead, at equal jitter and time elapsed. -/
def OpensBlind : Prop := ∀ (c : accept.Config) t (a a' : Fin 3001) jit (b b' n n' : U64), c.period.val = P → a.val ≤ D → a'.val ≤ D →
  jit ≤ 300 → t < 2 ^ 62 → b.val = t + a + jit → b'.val = t + a' + jit → n.val + b'.val = n'.val + b.val → ¬ Gate D P t →
  ∃ x, desk.opens c b n = .ok x ∧ desk.opens c b' n' = .ok x

def Ideal.level (s : Ideal Λ) : Ideal Λ := { s with clients := fun n => (s.clients n).map fun c => (c.1, { c.2 with lead := 0 }) }

/-- No later step depends on a lead, whatever the simulator. -/
def GoBlind : Prop := ∀ {Q : Type} {R : Q → Type} {M : Model Q R} {G RG} (Y : Simulation M G RG) (s s' : Ideal Λ) σ h x,
  s.level = s'.level → (fun o => (o.1, o.2.1.level, o.2.2)) <$> ideal F l D P k Y (.go h x) (s, σ) =
    (fun o => (o.1, o.2.1.level, o.2.2)) <$> ideal F l D P k Y (.go h x) (s', σ)

/-- A lead of one second shows at each of the four times: before the end of a period in the shelf that a visit reads, before
refills become due and before they cease to be due in the answer to a start, and three hours before the end in `opens`. -/
def LeadShows : Prop :=
  (∀ (j : Job) c field u, j.op = 0#u8 → (j.start P c field u (P - 1)).2.phase = .look →
    (j.start P c field u (P - 1)).2.shelf = 0 ∧ (j.start P c field u (P - 1 + 1)).2.shelf = 1 ∧ Turn 1 P (P - 1)) ∧
  (∀ (j : Job) c field u, j.op = 1#u8 → j.used = false →
    ((j.start P c field u 3599).1 = .count 0 ∧ (j.start P c field u (3599 + 1)).1 ≠ .count 0 ∧ Gate 1 P 3599) ∧
    (j.start P c field u (P - 7201)).1 ≠ .count 0 ∧ (j.start P c field u (P - 7201 + 1)).1 = .count 0 ∧ Gate 1 P (P - 7201)) ∧
  ∀ (c : accept.Config) (b b' : U64), c.period.val = P → P < 2 ^ 63 → b.val = P - 10801 → b'.val = P - 10801 + 1 →
    desk.opens c b b = .ok true ∧ desk.opens c b' b' = .ok false ∧ Gate 1 P (P - 10801)

end Sylvanite.Tok.Desk
