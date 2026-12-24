import Block.Joined.Layout.Outputs
import MoulinUnaided.Layout.Script
/-! # The formulas that each program of the black box takes, and the values that it opens, in the order of its calls -/
open Moulin
noncomputable section
namespace Block.Joined.Layout
open Classical Function MoulinUnaided.Box Shared.Games
open MoulinTracked.Lines (p18)
export MoulinUnaided.Layout (Trail Trail.nil Trail.all Trail.loop Trail.takes Trail.shows)
namespace Trail
variable {S ι κ : Type} [Fintype ι] [Fintype κ]
variable (V : View)

/-- The trail of `signs`. -/
def signs (s : ι → Sign) : Trail Lin :=
  all [takes fun i => atom (.cell (.sign (s i))), takes fun i => prod (.sign (s i)), shows (V.sq ∘ s)]
/-- The trail of `trits`. -/
def trits : Trail Lin := all [takes fun i : Trit => atom (.cell (.source i)), takes fun i : Trit => prod (.sq i), takes V.cube,
  shows fun i : Trit => V.sh (.cube i)]
/-- The trail of a number. -/
def num (n : NumId) : Trail Lin := all [signs V fun p : Fin n.g × Fin 2 => .bit n p.1 p.2, takes (V.num n).pair]
/-- The trail of one round of a comparison. -/
def joined (c : Cmp) (r : Fin 5) : ℕ → List (Lin × Lin) → Trail Lin
  | j, x :: y :: l => all [takes fun _ : Unit => V.both (.round c r (.ofNat 12 j) 0) x.2 y.1,
      if l = [] then nil else takes fun _ : Unit => V.both (.round c r (.ofNat 12 j) 1) x.2 y.2, joined c r (j + 1) l]
  | _, _ => nil
/-- The trail of a comparison. -/
def less (c : Cmp) : Trail Lin := loop 5 fun r => joined V c r 0 (V.segs c r)
/-- The trail of a candidate. -/
def candidate (c : Cand) : Trail Lin := all [num V (.cand c), less V (.good c), shows fun _ : Unit => V.sh (.good c)]
/-- The trail of one join. -/
def join (i : Tn) (c : Fin 2) (A B : Finset (Fin 7)) : Trail Lin := takes fun T : {T // Joins A B T} => V.sets i c 2 T.1
/-- The trail of the one-hot bits. -/
def hot (i : Tn) (c : Fin 2) : Trail Lin :=
  all [join V i c {5, 6} {3, 4}, join V i c {1, 2} {0}, join V i c {3, 4, 5, 6} {0, 1, 2}]
/-- The trail of a test against a cap. -/
def atMost (x : Fin 2) : Trail Lin := all [shows fun _ : Unit => V.sh (.o x), less V (.cap x 0), less V (.cap x 1)]

variable (ρ : κ → RowId)
/-- The trail of MAC rows. -/
def rows (ix : ∀ b, ι → Fin (ρ b).size) : Trail Lin := all [takes fun x : κ × Fin 3 => alpha (ρ x.1) x.2,
  takes fun p : κ × Fin 3 × ι => V.rowProd (ρ p.1) p.2.1 (ix p.1 p.2.2)]
/-- The trail of ties. -/
def ties (m : κ → ι → Mask) : Trail Lin :=
  all [takes fun x : κ × ι => cell (m x.1 x.2), shows fun x : κ × ι => V.tie (m x.1 x.2)]
/-- The trail of tied rows. -/
def tied (ix : ∀ b, ι → Fin (ρ b).size) : Trail Lin := all [ties V fun b i => .mask (ρ b) (ix b i), rows V ρ ix]
/-- The trail of rows on fresh masks. -/
def untied (ix : ∀ b, ι → Fin (ρ b).size) : Trail Lin :=
  all [takes fun x : κ × ι => cell (.mask (ρ x.1) (ix x.1 x.2)), rows V ρ ix]
/-- The trail of rows with three more masks. -/
def tiedBeside (ix : ∀ b, ι ⊕ Fin 3 → Fin (ρ b).size) : Trail Lin :=
  all [ties V fun b i => .mask (ρ b) (ix b (.inl i)), rows V ρ ix]

/-- The trail of the tags. -/
def tags : Trail Lin := takes fun x : Fin 3 × Fin 982 × Fin 3 => let i : Fin 2946 := ⟨3 * x.2.1 + x.2.2, by omega⟩
  V.tie (.mask .tag i) • alpha .tag x.1 + V.rowProd .tag x.1 i
/-- The trail of a pairing, with the products `p`. -/
def pairing (p : ℕ → Lin) : Trail Lin :=
  all [takes fun c : Fin (5 * 256) => p c, takes fun c : Fin (6 * 256) => p (1280 + c)]
/-- The trail of a dealing to a committee with threshold `t`. -/
def dealing (t : ℕ) : Trail Lin := all [takes fun l : Fin 6 => V.base (.inr l),
  takes fun x : Fin (t - 1) × Place => atom (.loose (.ofNat 127 x.1) x.2), shows fun l : Fin 6 => V.sh (.Y l)]
/-- The trail of the rows of share conversion. -/
def moving : Trail Lin := all [takes fun x : Fin 7 × Fin 3 => cell (.mask (.tie x.1) (tieIx (.inr x.2))),
  tiedBeside V .tie fun _ => tieIx, untied V .omega fun _ (i : Fin 3) => i]
/-- The trail of key generation. -/
def making (t : ℕ) : Trail Lin := all [takes fun p : Spot => V.base (.inl p), dealing V t, trits V, moving V,
  pairing V.mirror, takes (alpha .tag), tags V, loop 6 fun c => candidate V (.key c),
  takes fun i : Fin 127 => V.square (.gram i), atMost V 0, atMost V 1,
  tied V (fun _ : Unit => .bits) fun _ (i : Fin 2) => i, signs V fun x : Fin (6 * 256) × Fin 20 => .qm x.1 x.2,
  tied V .tz fun _ => tzIx, shows fun p : Spot => V.sh (.Δ p)]
/-- The trail of the masks for the key. -/
def entering : Trail Lin := all [takes fun p : Spot => V.base (.inl p), tags V, tiedBeside V .key fun _ => keyIx]
/-- The trail of a resharing. -/
def handing (t : ℕ) : Trail Lin := all [entering V, dealing V t, moving V]

/-- The trail of the nonces. -/
def nonces : Trail Lin := all [signs V .pt, signs V fun x : Fin 2 × p18.Line => .own x.1 x.2, signs V .sg, takes V.entry, takes V.nx]
/-- The trail of the noise. -/
def noise (i : Tn) : Trail Lin :=
  all [loop 12 fun j => num V (.U i j), signs V (.nb i), loop 13 fun j => less V (.th i j)]
/-- The trail of the cover rows. -/
def covering (i : Tn) : Trail Lin := all [takes (veil i),
  ties V fun (g : Fin 426) (_ : Unit) => .mask (.cover i (g.natAdd 3)) 0, rows V (.cover i) fun _ (_ : Unit) => 0]
/-- The trail of one attempt. -/
def trying (i : Tn) : Trail Lin := all [noise V i, candidate V (.try i 0), candidate V (.try i 1), (V.taken i).elim nil fun c =>
  all [pairing fun c => V.twins (.mask (.gate i) (.ofNat 3201 c)) (.copy (Tn.triple i) (Tn.slot i) (.ofNat 2816 c)) (.cross i (.ofNat 2816 c)),
    tied V (fun _ : Unit => .gate i) fun _ => gateIx, hot V i c, tied V (fun _ : Unit => .cell i) fun _ (x : Fin 120) => x,
    untied V (.digit i) fun _ (x : Fin 3) => x, covering V i]]
/-- The trail of a block. -/
def block : Trail Lin := all [entering V, nonces V, loop 238 (trying V)]
end Trail
end Block.Joined.Layout
