import Gyre.Records.Quantum.Proof.HideHost
import Gyre.Records.Quantum.Proof.Sound
/-! # Shifts of hidden values on fixed tables

A shift moves one hidden value and relabels the private table around it, so that honest code reads the same values at
the moved places. It moves a dealer's key for one member, the value of a tag key, the value of one half of a pad key, or a
uniform link key. Honest code that holds a dealer's key holds the moved key, so a memory moves with the tables. A key at an
address that has not dealt moves alone, since honest code does not read it.

The shifted run reads the private table for a mask or a gift only where the key came from a link. So it does not depend on
whether another key meets a hidden one. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {π : Primitives}

/-- The link whose key `secret` finds for the ciphertext `ct`. -/
def owner (z : Seeds p.N π) (ct : π.kem.CT) : Option (Tag π.seats × Slot π) :=
  (List.finRange π.slots).findSome? fun b => ((List.finRange (π.seats * 2)).find? fun t => (z.link t b).1 = ct).map (·, b)
/-- Offsets for uniform link keys, for dealers' keys, for keys that nobody holds, for tag keys and for halves of pad keys. The last four
are indexed by the dealer's address and the number of the receiver. -/
structure Shift (p : Setup) (π : Primitives) where
  (du : Tag π.seats → Slot π → Key) (dk dr : Address → Fin (p.T + 1) → Key) (dt dh : Address → ℕ → Key)
variable (δ : Shift p π) (z : Seeds p.N π)
/-- The offset of the hidden key of a ciphertext. -/
def Shift.U (ct : π.kem.CT) : Key := (owner z ct).elim 0 fun o => δ.du o.1 o.2
/-- The offset of the key of dealer number `i` in the batch `sid` for number `l`. -/
def Shift.D (sid : Digest) (i l : ℕ) : Key := nth (δ.dk (sid, i)) l
/-- The private table of the shifted run, read off the private table `T`. -/
def Shift.priv (T : Table p π) : (x : In p π) → x.Out
  | .mask b K ct sid i l κ => (T (.inr (.inr (.inl (.mask b (K + δ.U z ct) ct sid i l κ)))) : Key) + δ.D sid i l
  | .give K ct sid V i l => T (.inr (.inr (.inl (.give (K + δ.U z ct) ct sid V i l))))
  | .kappa k sid i l => T (.inr (.inr (.inl (.kappa (k + δ.D sid i l) sid i l))))
  | .stream k sid i l => T (.inr (.inr (.inl (.stream (k + δ.D sid i l) sid i l))))
  | .half k sid i l => (T (.inr (.inr (.inl (.half (k + δ.D sid i l) sid i l)))) : Key) + δ.dh (sid, i) l
  | .tagKey k sid i l => (T (.inr (.inr (.inl (.tagKey (k + δ.D sid i l) sid i l)))) : Key) + δ.dt (sid, i) l
  | x => T (.inr (.inr (.inl x)))
/-- The tables of the shifted run. -/
def Shift.table (T : Table p π) : Table p π
  | .inl y => T (.inl y)
  | .inr (.inl x) => T (.inr (.inl x))
  | .inr (.inr (.inl x)) => δ.priv z T x
  | .inr (.inr (.inr a)) => (T (.inr (.inr (.inr a))) : Fin (p.T + 1) → Key) + δ.dk a + δ.dr a
/-- The uniform link keys of the shifted run. -/
def Shift.uni (u : Tag π.seats → Slot π → Key) : Tag π.seats → Slot π → Key := u + δ.du
/-- A process of the shifted run: a dealer holds its moved keys, and a member the moved keys of its dealers. -/
def Shift.proc (x : Proc p π) : Proc p π := match x.batch with
  | some b => { x with
      out := fun l => x.out l + if (b.M l).isSome then δ.D b.sid (x.num x.party) (x.num l) else 0
      keys := fun i => (x.keys i).map (· + δ.D b.sid (x.num i) (x.num x.party)) }
  | none => x
/-- The memory of the shifted run. -/
def Shift.mem (m : Mem p π) : Mem p π := { m with state := { m.state with procs := m.state.procs.map δ.proc } }
/-- The state of the Hide host in the shifted run. -/
def Shift.hst (s : HState p π) : HState p π := (δ.uni s.1, δ.mem s.2.1, s.2.2)
/-- The shift moves nothing that is shown, no held key at the number of a corrupt member of a batch, and no lone key at an address
that has dealt. -/
def Shift.Live (m : Mem p π) : Prop :=
  (∀ a l, (δ.D a.1 a.2 l ≠ 0 ∨ δ.dt a l ≠ 0 ∨ δ.dh a l ≠ 0) → ¬ m.Shown a.1 a.2 l) ∧
  (∀ e ∈ m.dealt, ∀ i ∈ e.2, δ.dk (e.1.1, i) = 0) ∧
  ∀ a, δ.dr a ≠ 0 → ¬ m.Dealt a.1 a.2

/-! ## Keys that come from links -/
/-- The tables with each private entry outside `ψ` replaced by the adversary's entry. -/
def Table.blind (T : Table p π) (ψ : In p π → Prop) : Table p π
  | .inr (.inr (.inl x)) => if ψ x then T (.inr (.inr (.inl x))) else T (.inr (.inl x))
  | y => T y
/-- A test on the ciphertext and the receiver's number, for masks and gifts. -/
def Through (f : π.kem.CT → ℕ → Prop) : In p π → Prop
  | .mask _ _ ct _ _ l _ | .give _ ct _ _ _ l => f ct l
  | _ => True
/-- The encapsulation to `ek` for the purpose `u` is a link. -/
def Finds (σ : Drawn p π) (u : Digest) (ek : π.kem.EK) : Prop :=
  (σ.slot fun x => x.2.2.2 = ek ∧ x.2.1 = u).isSome ∨ (σ.slot fun x => x.2.2.2 = ek ∧ x.2.2.1 = some u).isSome
/-- The ciphertext is that of a link to slot `b`. -/
def Reaches (b : Slot π) (ct : π.kem.CT) : Prop := ∃ t, (z.link t b).1 = ct
/-- In the move, the key for this ciphertext and receiver comes from a link. -/
def linkedAt [Inhabited π.kem.EK] (s : State p π) : Move p π → π.kem.CT → ℕ → Prop
  | .deal n .. => fun _ l => ∃ x ∈ s.procs[n]?, ∃ j ∈ x.duty.who.com.members, x.num j = l ∧ Finds s.seeds x.duty.purpose (x.duty.who.keys j)
  | .release n => fun _ l => ∃ x ∈ s.procs[n]?, ∃ j ∈ x.duty.next.com.members, num x.duty.next.com j = l ∧
      Finds s.seeds x.duty.purpose (x.duty.next.keys j)
  | .test n .. => fun ct _ => ∃ x ∈ s.procs[n]?, Reaches z x.slot ct
  | .receive j _ _ c .. => fun ct _ => ∃ b, (z.kem b).1 = (c.seated z.public).keys j ∧ Reaches z b ct
  | _ => fun _ _ => True
def Linked [Inhabited π.kem.EK] (m : Mem p π) (mv : Move p π) : In p π → Prop := Through (linkedAt z m.state mv)

theorem key_add_self (a : Key) : a + a = 0 := by funext i; exact CharTwo.add_self_eq_zero (a i)
theorem key_add_add (a b : Key) : a + b + b = a := by rw [add_assoc, key_add_self, add_zero]
theorem keys_add_add {ι : Type} (a b : ι → Key) : a + b + b = a := by funext i; exact key_add_add (a i) (b i)
theorem Table.congr_priv (T : Table p π) {x y : In p π} (h : x = y) : HEq (T (.inr (.inr (.inl x)))) (T (.inr (.inr (.inl y)))) := by
  subst h; rfl
theorem Shift.table_keys (T : Table p π) (a : Address) (l : ℕ) :
    (δ.table z T).keys a l = T.keys a l + δ.D a.1 a.2 l + nth (δ.dr a) l := by
  simp only [Table.keys, Shift.table, Shift.D, nth]
  split
  · rfl
  · simp
theorem Shift.table_hash (T : Table p π) : (δ.table z T).hash = T.hash := rfl
theorem Shift.table_inl (T : Table p π) (y) : δ.table z T (.inl y) = T (.inl y) := rfl
theorem Shift.table_pub (T : Table p π) (x) : δ.table z T (.inr (.inl x)) = T (.inr (.inl x)) := rfl
theorem Shift.table_table (T : Table p π) : δ.table z (δ.table z T) = T := by
  funext y
  rcases y with y | x | x | a
  · rfl
  · rfl
  · cases x with
    | mask b K ct sid i l κ =>
      simp only [Shift.table, Shift.priv]; rw [key_add_add]; exact eq_of_heq (T.congr_priv (by rw [key_add_add]))
    | half k sid i l =>
      simp only [Shift.table, Shift.priv]; rw [key_add_add]; exact eq_of_heq (T.congr_priv (by rw [key_add_add]))
    | tagKey k sid i l =>
      simp only [Shift.table, Shift.priv]; rw [key_add_add]; exact eq_of_heq (T.congr_priv (by rw [key_add_add]))
    | give K ct sid V i l => exact eq_of_heq (T.congr_priv (by rw [key_add_add]))
    | kappa k sid i l => exact eq_of_heq (T.congr_priv (by rw [key_add_add]))
    | stream k sid i l => exact eq_of_heq (T.congr_priv (by rw [key_add_add]))
    | _ => rfl
  · simp only [Shift.table]
    rw [add_right_comm _ (δ.dr a), keys_add_add, keys_add_add]
theorem Shift.uni_uni (u : Tag π.seats → Slot π → Key) : δ.uni (δ.uni u) = u := by
  funext i; exact keys_add_add (u i) (δ.du i)
theorem uniformKey_withU (u : Tag π.seats → Slot π → Key) (b : Slot π) (ct : π.kem.CT) :
    uniformKey True (withU z u) b ct = ((List.finRange (π.seats * 2)).find? fun t => (z.link t b).1 = ct).map (u · b) := by
  simp only [uniformKey, withU]; congr 2; funext t; exact decide_eq_decide.2 (by simp)
theorem secret_owner (u : Tag π.seats → Slot π → Key) (ct : π.kem.CT) :
    secret (withU z u) ct = (owner z ct).map fun o => u o.1 o.2 := by
  unfold secret owner
  rw [List.map_findSome?]
  congr 1; funext b
  rw [uniformKey_withU]; simp only [Function.comp, Option.map_map]; rfl
theorem secret_uni (u : Tag π.seats → Slot π → Key) (ct : π.kem.CT) :
    secret (withU z (δ.uni u)) ct = (secret (withU z u) ct).map (· + δ.U z ct) := by
  rw [secret_owner, secret_owner, Shift.U]
  cases owner z ct <;> rfl
theorem Shift.mem_shown (m : Mem p π) (sid : Digest) (i l : ℕ) : (δ.mem m).Shown sid i l ↔ m.Shown sid i l := Iff.rfl
theorem Shift.mem_dealt (m : Mem p π) (sid : Digest) (i : ℕ) : (δ.mem m).Dealt sid i ↔ m.Dealt sid i := Iff.rfl
end Gyre.Records.Typed.Lifted
