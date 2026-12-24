import Gyre.Keyed.Quantum.Proof.ShiftState
/-! # Three claims on one move of honest code in the two runs

From a memory with the invariant and a shift that moves nothing shown, one move of honest code runs alike on the tables and
on the shifted tables: a test, a dealing, and every other move. The shifted run holds the moved keys. A move that discloses a
moved key may reply differently; it opens the address, after which the shift no longer hides anything there. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- The move discloses the keys of a process whose address the shift moves. -/
def Shift.Discloses (δ : Shift p) (m : Mem p π) (mv : Move p π) (o : Sent p π) : Prop :=
  (∃ n τ, mv = .disclose n τ) ∧ o.keys ≠ [] ∧
    ∃ x b, m.state.procs[mv.proc]? = some x ∧ x.batch = some b ∧ ∃ l, δ.dk (b.sid, x.party) l ≠ 0
/-- A test by an honest member. -/
def TestSim : Prop := ∀ (p : Setup) (π : Primitives) (δ : Shift p) (z₀ : Seeds p.N π) (T : Table p π) (u : Party p → Party p → Key)
  (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (m : Mem p π) (l₀ : Log p π)
  (c : Record p π) (n : ℕ) (x : Proc p π) (b : Batch p π) (D : Finset (Party p)) (h : Party p → Option (Head p))
  (w : Party p → Option (Parcel π)) (s : Sigs p π) (a : Party p → Option (π.kem.CT × Key)),
  Function.Injective enc → Sound T (withU z₀ u) (nth ω.2) ((1 : Stage) = 3) enc m l₀ → δ.Live m →
  m.state.record = some c → m.state.procs[n]? = some x → x.batch = some b →
  Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) (nth ω.2) ((1 : Stage) = 3) m (δ.mem m) (fun bk l => bk = m.book ∧ l₀ <:+ l)
    (test enc mat c (δ.proc x) b D h w s a) (test enc mat c x b D h w s a) fun r' r _ _ => r'.1 = r.1 ∧ r'.2 = δ.proc r.2
/-- A step of a process that has dealt. -/
def StepSim : Prop := ∀ (p : Setup) (π : Primitives) (δ : Shift p) (z₀ : Seeds p.N π) (T : Table p π) (u : Party p → Party p → Key)
  (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out)
  (E : Rho → Mat) (m : Mem p π) (l₀ : Log p π) (mv : Move p π) (c : Record p π) (x : Proc p π) (b : Batch p π),
  Function.Injective enc → Sound T (withU z₀ u) (nth ω.2) ((1 : Stage) = 3) enc m l₀ → δ.Live m →
  m.state.record = some c → m.state.procs[mv.proc]? = some x → x.batch = some b →
  Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) (nth ω.2) ((1 : Stage) = 3) m (δ.mem m) (fun bk l => bk = m.book ∧ l₀ <:+ l)
    (step enc mat Γ H E c mv.proc (δ.proc x) b mv (δ.state m.state)) (step enc mat Γ H E c mv.proc x b mv m.state)
    fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ δ.Discloses m mv r'.1)
/-- Every move but a dealing of a process under a record. -/
def DriveSim : Prop := ∀ (p : Setup) (π : Primitives) (δ : Shift p) (z₀ : Seeds p.N π) (T : Table p π) (u : Party p → Party p → Key)
  (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out)
  (E : Rho → Mat) (m : Mem p π) (l₀ : Log p π) (mv : Move p π),
  Function.Injective enc → Sound T (withU z₀ u) (nth ω.2) ((1 : Stage) = 3) enc m l₀ → δ.Live m →
  (∀ n M a o, mv = .deal n M a o → m.state.record = none ∨ m.state.procs[n]? = none) →
  Sim T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) (nth ω.2) ((1 : Stage) = 3) m (δ.mem m) (fun bk l => bk = m.book ∧ l₀ <:+ l)
    (drive enc mat Γ H E z₀.public mv (δ.state m.state)) (drive enc mat Γ H E z₀.public mv m.state)
    fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ δ.Discloses m mv r'.1)
/-- A dealing of a process under a record. A dealing at an address whose key the shift moves for a corrupt member shows it, and
then the shift is no longer live on either side. -/
def DealSim : Prop := ∀ (p : Setup) (π : Primitives) (δ : Shift p) (z₀ : Seeds p.N π) (T : Table p π) (u : Party p → Party p → Key)
  (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes) (m : Mem p π) (l₀ : Log p π) (c : Record p π) (n : ℕ) (x : Proc p π)
  (M : Hellos p π) (a : Sigs p π) (o : Party p → Sigs p π),
  Function.Injective enc → Sound T (withU z₀ u) (nth ω.2) ((1 : Stage) = 3) enc m l₀ → δ.Live m →
  m.state.record = some c → m.state.procs[n]? = some x →
  Coupled (fun y' y => (y'.1 = y.1 ∧ y'.2.1 = δ.mem y.2.1 ∧ y'.2.2 = y.2.2) ∨ (Clash y'.2.2 ∧ Clash y.2.2) ∨
    (¬ δ.Live y'.2.1 ∧ ¬ δ.Live y.2.1)) 1 0
    (fixed (δ.table z₀ T) (dealAt 1 (withU z₀ (δ.uni u)) ω enc c n (δ.proc x) M a o (δ.mem m) l₀))
    (fixed T (dealAt 1 (withU z₀ u) ω enc c n x M a o m l₀))
end Gyre.Keyed.Typed.Lifted
