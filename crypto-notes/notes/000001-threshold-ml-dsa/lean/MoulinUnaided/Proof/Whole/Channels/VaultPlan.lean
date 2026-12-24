import Common.Laws
import MoulinUnaided.Whole.Pairwise.Prf
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset
section
variable {X ι α σ Q' : Type} {V : X → Type} {R : Q' → Type}
inductive With (X : Type) | base (a : Ask) | ora (x : X)
abbrev With.Reply (V : X → Type) : With X → Type | base a => a.Reply | ora x => V x
abbrev Over (V : X → Type) := Coin.Prog (With X) (With.Reply V)
def up (p : M α) : Over V α := Prod.fst <$> p.serve (fun a _ => (·, ()) <$> Coin.call (With.base a)) ()
def Over.under (p : Over V α) (lift : (a : Ask) → Coin.Prog Q' R a.Reply) (h : (x : X) → σ → Coin.Prog Q' R (V x × σ)) (s : σ) :
    Coin.Prog Q' R α := Prod.fst <$> p.serve (fun | .base a, s => (·, s) <$> lift a | .ora x, s => h x s) s
def lazily [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (x : X) (T : (x : X) → Option (V x)) :
    Coin.Prog Q' R (V x × ((x : X) → Option (V x))) := match T x with
  | some v => pure (v, T)
  | none => (fun v => (v, Function.update T x (some v))) <$> Coin.unif _

variable (K : Kem) (H : Bytes → Out)
def Kem.ccaM (D : Bytes → Bytes × Block → Over (fun _ : Bytes => Option Block) Bool) : ℝ :=
  let game (real : Bool) : M Bool := do
    let k := K.gen (← Coin.unif _); let c := K.enc k.1 (← Coin.unif _); let u ← Coin.unif Block
    (D k.1 (c.1, if real then c.2 else u)).under Coin.call (fun y _ => pure (if y = c.1 then none else some (K.dec k.2 y), ())) ()
  |PrM H (game true) - PrM H (game false)|

def prfM [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (f : Block → (x : X) → V x) (D : Over (fun y : ι × X => V y.2) Bool) : ℝ :=
  |PrM H (D.under Coin.call (fun y T => (fun r => (f r.1 y.2, r.2)) <$> lazily (V := fun _ => Block) y.1 T) fun _ => none) -
    PrM H (D.under Coin.call lazily fun _ => none)|
end

end MoulinUnaided.Whole.Pairwise
