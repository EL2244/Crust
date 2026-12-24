import Glaze.Committees.Statement.Rows
import Ogive.Statement.CircuitViews
/-! # The circuit of one pool (section 3.1, and parts of Lemma 2 (c) and (d) under an exact test)

Wires, gates, layers, the run on pieces, the network, the exact test and the views are those of Ogive (Ogive/Statement/Circuit and CircuitViews, which are read first). Their
claims Sums, Runs, Solvable and Plays hold for each circuit in order, so for this one too. The equations on the stores are shown met
beside a cheater for lies that follow an order fixed ahead, and with no cheater for networks that read no later layer. A pool makes J numbers side by side. Place i leads group i, holds group i + 2 and lacks group i + 1.
The chain is made before the low part, which changes the numbering of the gates and no count or layer.

Of (c) only the sum and the law are stated. The value e is read from one honest store for each group, so a false piece at Show cannot enter, and (P6), equal values e at all keepers and the toss are assumed. The abort is one
joint bit, and an abort at one party after the layers is outside.

*Left out* are parts (a) and (b) of Lemma 2, the tosses, streams and pads from a hash, the real check and the MACs with the messages of Prove and Swap, the digests of Show, the step over many
pools and ε_pool. No claim joins these pools to the core. -/
noncomputable section
namespace Glaze.Committees.Pool
open Classical Finset Function Common
open Ogive
open Ogive.Wires hiding Number Outputs made outputs circuit drawn mask pieces Shaped Shapes Counts Computes Needs Moves
export Ogive.Wires (At)

/-! ## The program -/
/-- Steps 1 to 4: the wires of E. -/
def Number (g nb nc : ℕ) (thr al : List ℕ) : Build (List Wire) := do
  let idx ← (List.range g).mapM fun _ => Rand; let m ← Mono idx; let keep ← Coin thr m; let p ← Prefix nc
  let low ← (List.range g).mapM fun b => let x := Table m fun i => (al.getD i 0).testBit b; do pure (x + (← Dot [(keep, At idx b + x)]))
  let hot (j : ℕ) : Wire := if j < nc then At p j + At p (j + 1) else At p j
  pure (low ++ (List.range (nb - g)).map fun b => (((List.range (nc + 1)).filter (·.testBit b)).map hot).sum)
/-- The wires of E, the numbers of the random wires of the masks, and the wires of e. -/
structure Outputs where (number : List Wire) (r : List ℕ) (e : List Wire)
/-- Step 5: one carry-save layer and two adders. -/
def Masked (nb : ℕ) (E : List Wire) : Build Outputs := do let x ← Start nb; pure ⟨E, x.1, (← Adder E x.2 false).1⟩
section
variable (ρ : Row) (τ : Test) {J : ℕ}
def made : Outputs × Circuit := let t := Alias.of (lowMasses ρ.g); (Number ρ.g ρ.bits τ.chain t.thr t.alias >>= Masked ρ.bits).run ⟨0, []⟩
abbrev outputs : Outputs := (made ρ τ).1
abbrev circuit : Circuit := (made ρ τ).2
/-- The number E of attempt n in the clear. The random wires are the index, the coin, the chain and the masks, in this order. -/
def drawn (R : Fin 3 → ℕ → Bits J) (n : Fin J) : ℕ := let x (f : ℕ) := ∑ g, R g f n
  number ρ τ (Fin.ofNat _ (numeral ρ.g x)) (fun j => x (ρ.g + j) = 1) fun j => x (ρ.g + 80 + j) = 1
/-- The mask r_G of attempt n, from the pieces of the random wires of G. -/
def mask (bit : ℕ → Bits J) (n : Fin J) : ρ.Circle := numeral ρ.bits fun j => bit ((outputs ρ τ).r.getD j 0) n
/-- The pieces of the bits of e that Show opens for the group g, and the value that the three pieces give. -/
def pieces (g : Fin 3) (s : Store J) (j : Fin ρ.bits) : Bits J := (At (outputs ρ τ).e j).piece g s
def opened (b : Fin ρ.bits → Bits J) (n : Fin J) : ρ.Circle := numeral ρ.bits fun j => ext b j n
/-- The values of g, bits and n_c. -/
def Shaped : Prop := (ρ.g, ρ.bits, τ.chain) ∈ [(5, 9, 12), (5, 9, 13), (5, 10, 16), (5, 10, 17)]
end

/-! ## The claims -/
/-- **Gates and layers.** All rows have one of four shapes. The circuit is in order and holds its outputs. In the layers a party sends one bit for each gate: 155 in 25 layers at n_c = 13.
The list gives gates, layers and products. -/
def Counts : Prop := (∀ r ∈ rows, Shaped r.ρ r.test) ∧ ∀ ρ τ, Shaped ρ τ → let C := circuit ρ τ
  C.Ordered ∧ (∀ w ∈ (outputs ρ τ).number ++ (outputs ρ τ).e, C.Has w) ∧ C.rands = 85 + τ.chain + ρ.bits ∧
    [C.size, C.depth, (C.gates.map List.length).sum] =
      if τ.chain = 12 then [154, 25, 232] else if τ.chain = 13 then [155, 25, 233] else if τ.chain = 16 then [161, 26, 239] else [162, 26, 240]
/-- **The circuit on plain bits.** It gives the number E of Statement/Test, and e = E + Σ r_G on the circle. -/
def Computes : Prop := ∀ ρ τ, Shaped ρ τ → ∀ J (R : Fin 3 → ℕ → Bits J) n,
  numeral ρ.bits (fun j => (circuit ρ τ).value R (At (outputs ρ τ).number j) n) = drawn ρ τ R n ∧
  opened ρ (fun j => (circuit ρ τ).value R (At (outputs ρ τ).e j)) n = drawn ρ τ R n + ∑ g, mask ρ τ (R g) n
/-- **The sum in Lemma 2 (c), and (d) for the layers, beside a cheater at c.** Fix its two streams and any lie, and draw the streams of the group that it lacks and the pad. The view of the layers is uniform, and the verdict of the
test follows from it. If the test holds, the pieces open values e that are uniform and apart from the view, the numbers E have the law of the circuit and are apart from both, and the hidden mask completes
the sum. The piece that Show adds is e less the two pieces that c holds. -/
def Beside : Prop := ∀ ρ τ, Shaped ρ τ → let C := circuit ρ τ; ∀ J c (s : Fin 3 → C.Streams J) lie (x : C.Streams J × C.Strings J → Places J),
  (∀ h, C.Solves c lie (update s (c + 1) h.1) h.2 (x h)) →
  (fun h => (C.seen c h.2 (x h), if C.Tested c (x h) then some (opened ρ (∑ g, pieces ρ τ g (beside c (x h) g)),
    drawn ρ τ fun g => ext (update s (c + 1) h.1 g).1, mask ρ τ (ext h.1.1)) else none)) <$> unif _ = do
  let y ← unif (C.View J); let E ← each J fun _ => numberLaw ρ τ; let e ← unif (Fin J → ρ.Circle)
  pure (y, if (lie y).2 = y.2 ∧ C.Meets c ⟨ext (s c).1, ext (s c).2, ext (lie y).1⟩ ⟨ext (s (c + 2)).1, ext (s (c + 2)).2, ext y.1⟩ then
    some (e, E, fun n => e n - E n - mask ρ τ (ext (s c).1) n - mask ρ τ (ext (s (c + 2)).1) n) else none)
/-- **The sum in Lemma 2 (c), and (d) for the layers, with no cheater in the set.** The padded strings are uniform, and they arrive, as ideal MACs test, exactly when the network relays them. Then the numbers E have the law of the circuit, the three masks
are uniform, two of the three pieces that Show opens are uniform, all of these are independent, and the three pieces open E + Σ r_G. -/
def Outside : Prop := ∀ ρ τ, Shaped ρ τ → let C := circuit ρ τ; ∀ J lie (x : (Fin 3 → C.Streams J) × (Fin 3 → C.Strings J) → Places J),
  (∀ h, C.Relayed lie h.1 h.2 (x h)) →
  (fun h => (C.wire h.2 (x h), if Arrived (x h) then some (opened ρ (∑ g, pieces ρ τ g (x h g).1), drawn ρ τ fun g => ext (h.1 g).1,
    fun g => mask ρ τ (ext (h.1 g).1), pieces ρ τ 1 (x h 1).1, pieces ρ τ 2 (x h 2).1) else none)) <$> unif _ = do
  let y ← unif _; let E ← each J fun _ => numberLaw ρ τ; let r ← unif (Fin 3 → Fin J → ρ.Circle); let a ← unif _; let b ← unif _
  pure (y, if lie y = y then some (fun n => E n + ∑ g, r g n, E, r, a, b) else none)
/-- **On the premises.** With no cheater in the set the equations are met for each network that reads the layers up to the one that it delivers. Beside a cheater, under the test, both holders of the hidden group have one store. -/
def Solved : Prop := ∀ C : Circuit, C.Ordered → ∀ J,
  (∀ lie : (Fin 3 → C.Strings J) → Fin 3 → C.Strings J, (∀ y y' i (t : Fin C.size), (∀ l (u : Fin C.size), C.layer u ≤ C.layer t → y l u = y' l u) → lie y i t = lie y' i t) →
    ∀ s pad, ∃ x, C.Relayed lie s pad x) ∧
  ∀ c lie s pad (x : Places J), C.Solves c lie s pad x → C.Tested c x → (x (c + 2)).2 = (x (c + 1)).1
/-- **Control: the values η.** With no η from the group that place c lacks, a string that c receives shows a product of its own piece of a mask bit and the piece that it lacks. -/
def Needs : Prop := ∀ ρ τ, Shaped ρ τ → ∀ J c, let C := circuit ρ τ
  ∀ j < ρ.bits - 1, ∃ t : Fin C.size, ∀ s : Fin 3 → C.Streams J, (s (c + 1)).2 = 0 → let r g := ext (s g).1 ((outputs ρ τ).r.getD j 0)
    (C.run faithful s c).2.z t + (s (c + 2)).2 t = r (c + 2) * (r (c + 1) + if c = 0 then 1 else 0)
/-- **Control: the check.** Some lie inside the circuit flips the top bit of the low part of each E, and e follows the changed number. This moves the law of E, and the test fails. -/
def Moves : Prop := ∀ ρ τ, Shaped ρ τ → numberLaw ρ τ 16 < numberLaw ρ τ 0 ∧ ∀ J c (s : Fin 3 → (circuit ρ τ).Streams J), ∃ lie, (circuit ρ τ).Follows lie ∧
  ∀ h pad x, let s := update s (c + 1) h; (circuit ρ τ).Solves c lie s pad x → ∀ n, ¬ (circuit ρ τ).Tested c x ∧
    opened ρ (∑ g, pieces ρ τ g (beside c x g)) n = (drawn ρ τ (fun g => ext (s g).1) n ^^^ 16 : ℕ) + ∑ g, mask ρ τ (ext (s g).1) n
end Glaze.Committees.Pool
