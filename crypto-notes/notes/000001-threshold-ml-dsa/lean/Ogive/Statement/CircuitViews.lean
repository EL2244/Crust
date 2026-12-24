import Ogive.Statement.Circuit
/-! # What an adversary sees of the circuit of a kit

Lemma 2 (d) for the layers of one pool, given an exact test. The adversary is the network, and at most one party. It need not keep the lock step of Circuit.run. A cheater can
read layer m + 1 before it sends layer m, and the network can give a party strings that nobody has sent yet. So the claims read only the stores at the end of all layers. In any
order, what the adversary sends is a function of its streams, its coins and all that it sees, and the stores solve the equations below. Coins are fixed, since the claims hold
for each such function. A run that stops early shows a part of the view of a full run. A pad is a uniform string that serves once.

*The view* is the strings of the layers alone, as they travel. The messages of Prove, Swap and Show are outside, also a Prove that the cheater reads before it sends its last
layer. No claim says that these messages show nothing, that a false string fails the real check or the MACs, that an honest run passes them, or that their verdicts follow from
the view.

*Missing from Lemma 2* are the parts (a) and (b), the tosses, streams and pads from a hash under one pid, the step over many pools, and the term ε_pool. The part of ε_pool that
is linear in Q_h is 67 Q_h / 2^256, about ten times that of frontTerm. No claim leads from a game with real pools to Three.game or to the adaptive game, so the theorems on
forgery keep their ideal pools. -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common
variable {J : ℕ}

namespace Circuit
variable (C : Circuit)
/-- Place i has read its two streams, and it has sent the strings that its stores give. -/
def Honest (s : Fin 3 → C.Streams J) (x : Places J) (i : Fin 3) : Prop :=
  (x i).1.bit = ext (s i).1 ∧ (x i).1.blind = ext (s i).2 ∧ (x i).2.bit = ext (s (i + 2)).1 ∧ (x i).2.blind = ext (s (i + 2)).2 ∧
    ∀ t, (x i).1.z t = if t < C.size then C.term i (x i).1 (x i).2 t else 0

/-! ## A cheater at place c -/
/-- The view: the strings to c, and the strings between the two others under their pad. -/
abbrev View (J : ℕ) := C.Strings J × C.Strings J
def seen (c : Fin 3) (pad : C.Strings J) (x : Places J) : C.View J := (fun t => (x (c + 2)).1.z t, fun t => (x (c + 1)).1.z t + pad t)
/-- The stores of the two other parties at the end. The function lie gives the strings from c, and the padded strings that the network delivers between the two others. -/
def Solves (c : Fin 3) (lie : C.View J → C.View J) (s : Fin 3 → C.Streams J) (pad : C.Strings J) (x : Places J) : Prop :=
  (∀ i ≠ c, C.Honest s x i) ∧ (x (c + 1)).2.z = ext (lie (C.seen c pad x)).1 ∧ (x (c + 2)).2.z = ext ((lie (C.seen c pad x)).2 + pad)
/-- Two views agree on all that was sent before the time n. -/
def Before (toC sent : ℕ → ℕ) (n : ℕ) (y y' : C.View J) : Prop :=
  (∀ u : Fin C.size, toC (C.layer u) < n → y.1 u = y'.1 u) ∧ ∀ u : Fin C.size, sent (C.layer u) < n → y.2 u = y'.2 u
/-- The lie follows an order fixed ahead, which gives a time to each layer on each link: to c, from c + 1, from c, and into c + 2. An honest party sends a layer after it has sent and got all
lower ones. With the times 4 m, 4 m + 2, 4 m + 5 and 4 m + 3, the cheater reads layer m + 1 before it sends layer m. -/
def Follows (lie : C.View J → C.View J) : Prop := ∃ toC sent fromC passed : ℕ → ℕ,
  (∀ m, ∀ l < m, toC l < toC m ∧ passed l < toC m ∧ sent l < sent m ∧ fromC l < sent m) ∧ ∀ y y' (t : Fin C.size),
    (C.Before toC sent (fromC (C.layer t)) y y' → (lie y).1 t = (lie y').1 t) ∧ (C.Before toC sent (passed (C.layer t)) y y' → (lie y).2 t = (lie y').2 t)

/-! ## No cheater in the set -/
/-- The view: the strings on all three links, under their pads. -/
def wire (pad : Fin 3 → C.Strings J) (x : Places J) : Fin 3 → C.Strings J := fun i t => (x i).1.z t + pad i t
/-- The stores of all parties at the end, where lie gives the padded strings that the network delivers. -/
def Relayed (lie : (Fin 3 → C.Strings J) → Fin 3 → C.Strings J) (s : Fin 3 → C.Streams J) (pad : Fin 3 → C.Strings J) (x : Places J) : Prop :=
  ∀ i, C.Honest s x i ∧ (x (i + 1)).2.z = ext (lie (C.wire pad x) i + pad i)
end Circuit

/-! ## The ideal pool -/
section
variable {Γ : Setting}
/-- The kits of the ideal pool, as the game of three signers reads them from new cells. -/
def ideal (pid : Hash) (S : Three.Seats Γ) (x : Three.Named Γ) (J : ℕ) : PMF (Kept Γ.ρ J) :=
  lazy Ora.law (each J fun n => each 3 fun g => do pure (← Three.mask pid S x n g, ← Three.piece pid S x n g)) fun _ => none
/-- The simulator, on the streams a and b of the groups c and c + 2, the view y and the answer x of the cheater. It tests that the padded strings were delivered and that the
strings from c meet their relations, and then it names the masks and pieces of both groups. -/
def named (c : Fin 3) (a b : (circuit Γ.ρ).Streams J) (y x : (circuit Γ.ρ).View J) : Option (Three.Named Γ) :=
  let store (g : Fin 3) : Store J := if g = c then ⟨ext a.1, ext a.2, ext x.1⟩ else ⟨ext b.1, ext b.2, ext y.1⟩
  if x.2 = y.2 ∧ (circuit Γ.ρ).Meets c (store c) (store (c + 2)) then some ⟨fun n g => if h : n < J then mask Γ.ρ (store g).bit ⟨n, h⟩ else 0,
    fun n g => if h : n < J then pieces Γ.ρ g (store g) ⟨n, h⟩ else 0⟩ else none
/-- Let x give the end of the run for each value of the hidden streams and pads. The view is uniform, the verdict of the test follows from it, and if the test holds the honest
parties keep the kits of the ideal pool. The first part has u at place c, and the second has u outside the set. -/
def Pooled (Γ : Setting) : Prop := ∀ pid (S : Three.Seats Γ) J, Seated .three S → let C := circuit Γ.ρ
  (∀ c, S c = Γ.u → ∀ (s : Fin 3 → C.Streams J) lie (x : C.Streams J × C.Strings J → Places J), (∀ h, C.Solves c lie (update s (c + 1) h.1) h.2 (x h)) →
    (fun h => (C.seen c h.2 (x h), if C.Tested c (x h) then some (kept Γ.ρ (beside c (x h))) else none)) <$> unif _ =
    do let y ← unif _; (named c (s c) (s (c + 2)) y (lie y)).elim (pure (y, none)) fun v => (fun k => (y, some k)) <$> ideal pid S v J) ∧
  ((∀ p, S p ≠ Γ.u) → ∀ v lie (x : (Fin 3 → C.Streams J) × (Fin 3 → C.Strings J) → Places J), (∀ h, C.Relayed lie h.1 h.2 (x h)) →
    (fun h => (C.wire h.2 (x h), if Arrived (x h) then some (kept Γ.ρ fun g => (x h g).1) else none)) <$> unif _ =
    do let y ← unif _; if lie y = y then (fun k => (y, some k)) <$> ideal pid S v J else pure (y, none))
end

/-! ## The claims -/
/-- **Lemma 2 (d), beside a cheater.** Fix its two streams and any lie, and draw the streams of the group that it lacks and the pad. The view is uniform, the numbers E have the
law kitLaw, the hidden masks are uniform, and all of these are independent. -/
def Hides : Prop := ∀ ρ, Shaped ρ → let C := circuit ρ; ∀ J c (s : Fin 3 → C.Streams J) lie (x : C.Streams J × C.Strings J → Places J),
  (∀ h, C.Solves c lie (update s (c + 1) h.1) h.2 (x h)) →
  (fun h => (C.seen c h.2 (x h), drawn ρ fun g => ext (update s (c + 1) h.1 g).1, mask ρ (ext h.1.1))) <$> unif _ =
  do pure (← unif _, ← each J fun _ => ρ.kitLaw, ← unif _)
/-- **The pool of the game,** on each shape, and on the rows with their samplers. -/
def Models : Prop := (∀ Γ : Setting, Shaped Γ.ρ → Γ.D.kit = Γ.ρ.kitLaw → Pooled Γ) ∧ ∀ r ∈ Three.rows ++ Three.wider, ∀ Γ : Setting, Γ.At r.ρ → Pooled Γ
/-- **The equations can be met,** for each lie that follows an order fixed ahead. -/
def Solvable : Prop := ∀ C : Circuit, C.Ordered → ∀ J c (lie : C.View J → C.View J), C.Follows lie → ∀ s pad, ∃ x, C.Solves c lie s pad x
/-- **Honest play is a lie.** The faithful run, which passes the test by Runs, solves the equations for one lie, whatever the hidden streams are. With no cheater in the set, a network may add any
fixed strings. -/
def Plays : Prop := ∀ C : Circuit, C.Ordered → ∀ J (s : Fin 3 → C.Streams J),
  (∀ c, ∃ lie, C.Follows lie ∧ ∀ h pad, C.Solves c lie (update s (c + 1) h) pad (C.run faithful (update s (c + 1) h))) ∧
  ∀ δ pad, C.Relayed (· + δ) s pad (C.run (fun _ z i => z i + ext (δ i)) s)
/-- **Control: the check.** One lie inside the circuit flips the top bit of the low part of each number E, and all verdict bits follow the changed number. This moves the law of E,
and the test fails. -/
def Moves : Prop := ∀ ρ, Shaped ρ → ρ.kitLaw (2 ^ (ρ.g - 1)) < ρ.kitLaw 0 ∧ ∀ J c (s : Fin 3 → (circuit ρ).Streams J), ∃ lie, (circuit ρ).Follows lie ∧
  ∀ h pad x, let s := update s (c + 1) h; (circuit ρ).Solves c lie s pad x → ∀ n, ¬ (circuit ρ).Tested c x ∧
    ∀ v, ∑ g, pieces ρ g (beside c x g) n v = ρ.verdict (drawn ρ (fun g => ext (s g).1) n ^^^ 2 ^ (ρ.g - 1)) (∑ g, mask ρ (ext (s g).1) n) v
end Ogive.Wires
