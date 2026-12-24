import Common.OracleGames.Proof.RelayComp
import MoulinUnaided.Whole.Commit.Scheme
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical
open _root_.Common (Two laws)
open _root_.Common (Layer Game Nothing onBelow odds)
variable {G : Setup} {I Q α β : Type} {R : Q → Type}

inductive Name | ct (k : ℕ) | ka | ca | cb | cm | ae (i j : ℕ) | w (label : Bytes) (i j : ℕ) | com (label : Bytes) (i j : ℕ)
def Name.law (x : Name) : PMF O := distM 0 <| match x with
  | ct _ | ka | cm => elt 1 (below Moulin.Engine.Q) | ca | cb => elt 1 (below Q0) | ae .. | w .. => elt 16 (below Q0)
  | com .. => elt 64 (below p)
abbrev Place (G : Setup) :=
  Fin 176 ⊕ Fin 4 ⊕ Fin 6 × Fin 6 ⊕ Party G × Fin 32 × Fin 6 ⊕ Party G × (Fin 142 × Fin 6 ⊕ Fin 142)
abbrev Public (G : Setup) := Crs G × ComKeys G
variable (label : ℕ → Bytes)
def Place.name : Place G → Name
  | .inl k => .ct k
  | .inr (.inl e) => ![.ka, .ca, .cb, .cm] e
  | .inr (.inr (.inl (i, j))) => .ae i j
  | .inr (.inr (.inr (.inl (c, i, j)))) => .w (label (G.home c)) (32 * (G.point c - 1) + i) j
  | .inr (.inr (.inr (.inr (c, .inl (j, i))))) => .com (label (G.home c)) (7 * (G.point c - 1) + i) j
  | .inr (.inr (.inr (.inr (c, .inr j)))) => .com (label (G.home c)) (7 * (G.point c - 1) + 6) j
def Public.of (g : Place G → O) : Public G :=
  (⟨fun k => g (.inl k), fun _ => g (.inr (.inl 0)), g (.inr (.inl 1)), g (.inr (.inl 2)), g (.inr (.inl 3)),
    fun i j => g (.inr (.inr (.inl (i, j)))), fun c i j => g (.inr (.inr (.inr (.inl (c, i, j)))))⟩,
   fun c => (fun j i => g (.inr (.inr (.inr (.inr (c, .inl (j, i)))))), fun j => g (.inr (.inr (.inr (.inr (c, .inr j)))))))

variable (L : Layer I R α (Public G) Nothing Bool)
def aside (q : Prog (Empty ⊕ L.Z) (Two Nothing L.V) β) :
    Prog (Empty ⊕ (L.Z ⊕ Name)) (Two Nothing (Two L.V fun _ => O)) β :=
  q.via fun | .inl e => e.elim | .inr z => call (Sum.inr (Sum.inl z))
def sourced : Game I (Two R fun _ : Name => O) α where
  σ := L.σ
  Z := L.Z ⊕ Name
  V := Two L.V fun _ => O
  ν := laws L.ν Name.law
  first _ := do
    let e := Fintype.equivFin (Place G)
    let g : Fin _ → O ← each _ fun i => call (Sum.inr (Sum.inr ((e.symm i).name label)))
    aside L (L.first (.of (g ∘ e)))
  host | .inl x, s => aside L (L.host x s) | .inr x, s => (·, s) <$> call (Sum.inr (Sum.inr x))
  last a s := aside L (L.last a s)

end MoulinUnaided.Whole.LatticeCommit
