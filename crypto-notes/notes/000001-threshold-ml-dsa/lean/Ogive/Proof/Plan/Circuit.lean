import Ogive.Statement.CircuitViews
/-! # The circuit of a kit: the steps of the proof -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common
variable {J : ℕ}

/-- The values z meet the equation of each gate. -/
def Circuit.Holds (C : Circuit) (R : Fin 3 → ℕ → Bits J) (z : ℕ → Bits J) : Prop := ∀ t < C.size, z t = Gate.value R z (C.gates.getD t [])
/-- The strings of the layers up to m. -/
def Circuit.cut (C : Circuit) (m : ℕ) (z : ℕ → Bits J) : ℕ → Bits J := fun t => if C.layer t ≤ m then z t else 0
/-- The stores at the end of a run solve these equations. -/
structure Circuit.Settled (C : Circuit) (net : Net J) (s : Fin 3 → C.Streams J) (x : Places J) : Prop where
  ledBit : ∀ i, (x i).1.bit = ext (s i).1
  ledBlind : ∀ i, (x i).1.blind = ext (s i).2
  heldBit : ∀ i, (x i).2.bit = ext (s (i + 2)).1
  heldBlind : ∀ i, (x i).2.blind = ext (s (i + 2)).2
  sent : ∀ i t, (x i).1.z t = if t < C.size then C.term i (x i).1 (x i).2 t else 0
  got : ∀ i t, (x i).2.z t = if t < C.size then net (C.layer t) (fun l => C.cut (C.layer t) (x l).1.z) (i + 2) t else 0
def Settles : Prop := ∀ C : Circuit, C.Ordered → ∀ J (net : Net J) s, C.Settled net s (C.run net s)
/-- The number of gates of lines 1 to 6. -/
def early (ρ : Row) : ℕ := let t := Alias.of (lowMasses ρ.g); ((Number ρ.g ρ.bits ρ.a t.thr t.alias).run ⟨0, []⟩).2.size
/-- The places of the random wires, and the form of the last gates, of the gates of line 7 and of the wires e. -/
structure Form (ρ : Row) : Prop where
  rands : (circuit ρ).rands = ρ.g + 80 + ρ.links + ρ.bits
  masks : (outputs ρ).r = List.range' (ρ.g + 80 + ρ.links) ρ.bits
  room : ρ.G ≤ (circuit ρ).size
  unread : ∀ G ∈ (circuit ρ).gates, G.most (· + 1) ≤ (circuit ρ).size - ρ.G
  last : ∀ v < ρ.G, ∃ w : Wire, w.most (· + 1) ≤ (circuit ρ).size - ρ.G ∧ At (outputs ρ).b v = w + .gate ((circuit ρ).size - ρ.G + v)
  carry : ∀ j < ρ.bits - 1, ∃ t < (circuit ρ).size, let o := Wire.only (ρ.g + 80 + ρ.links + j); (circuit ρ).gates.getD t [] = [(o 0 + o 2, o 1 + o 2)]
  flip : ∃ t, t + 1 = early ρ ∧ t < (circuit ρ).size ∧ (∀ j, j ≠ ρ.g - 1 → (At (outputs ρ).e j).most (· + 1) ≤ t) ∧
    ∃ w : Wire, w.most (· + 1) ≤ t ∧ At (outputs ρ).e (ρ.g - 1) = w + .gate t
def Forms : Prop := ∀ ρ, Shaped ρ → Form ρ
/-- One uniform group of random wires makes the numbers E and its own masks. -/
def Draws : Prop := ∀ ρ, Shaped ρ → ∀ J (R : Fin 3 → Fin (circuit ρ).rands → Bits J) g,
  (fun b => (drawn ρ fun g' => ext (update R g b g'), mask ρ (ext b))) <$> unif _ = do pure (← each J fun _ => ρ.kitLaw, ← unif _)
/-- The kits of the ideal pool from the numbers, and from masks and pieces for all groups, where the group l completes the sums. -/
def dealt (ρ : Row) (l : Fin 3) (E : Fin J → ℕ) (r : Fin 3 → Fin J → ρ.Circle) (b : Fin 3 → Fin J → ρ.Circle → ZMod 2) : Kept ρ J := fun n g =>
  (r g n, if g = l then fun v => ρ.verdict (E n) (∑ g, r g n) v + b (g + 1) n v + b (g + 2) n v else b g n)
/-- The ideal pool draws its cells independently. -/
def Cells : Prop := ∀ (Γ : Setting) pid (S : Three.Seats Γ) (x : Three.Named Γ) J, ideal pid S x J = do
  let E ← each J fun _ => Γ.D.kit; let r ← unif (Fin 3 → Fin J → Γ.ρ.Circle); let b ← unif (Fin 3 → Fin J → Γ.ρ.Circle → ZMod 2)
  pure (dealt Γ.ρ (Three.last S) E (fun g n => if Three.Hidden S g then r g n else x.mask n g) fun g n => if Three.Hidden S g then b g n else x.piece n g)
end Ogive.Wires
