import Rime.Proof.Bound.NumCert
import Rime.Proof.HashBytes.Spec
/-! # Rime: what the option of fewer attempts changes

The claims on forgery of suites 1, 2 and 5 up to five parties, also with wanted attempts, adaptive corruption and
bound sessions, stand at each row of allowed and for each wire. This file says which rows these are and which bytes
the option adds. Rows says that a row is allowed if it is a listed row whose K is kept or lowered to a K' above T.
Written gives the bytes of the description: those of the plain suites, or with the two bytes of K after the length of
the name. Wires says that a wire with 32 added to its suite byte and with the row's K meets the premises on wires, and
that the sum does not carry if that bit was clear. Apart says that two such descriptions differ if their K differ.
Needed is a control: at 2 of 3 with stock pieces, the certificate of the Rényi term passes at the listed K and fails
at one attempt more. K' is fixed with the row before the game starts, as T and N are. The game of proofs/rime.md lets the adversary name it, so this is less
than Corollary 3 there. A late choice costs a sum over K - T values, 239 at 5 of 5 (7.9
bits, computed), and no claim states this step. One seed under two values of K serves two descriptions and is outside
the games.

The game runs no test (V1) on K', and no premise ties the suite byte, the number in the description and the row, so no
claim shows why the description carries K'. The list forgets the suite: at each parameter set it reaches the largest K
of any suite. The constants of the bound with numbers and the cap of 2^64 sessions are those of the listed K, and no
claim says that terms fall with K'. Sessions that fail count toward the cap, so fewer attempts cover fewer signatures.
The claims on suites 7 and 11, the open form and the bound over counted steps stand at their listed rows alone, and
the rows of suite 2 above five parties have no claim. -/
open Common Rime.Num Rime.Whole
noncomputable section
namespace Rime.Fewer
open Shared.Games Rime.Encoding
def Rows : Prop := (∀ ρ, ρ ∈ allowed ↔ ∃ ρ₀ ∈ rows, ∃ K, ρ₀.t < K ∧ K ≤ ρ₀.K ∧ ρ = { ρ₀ with K := K }) ∧ ∀ ρ ∈ rows, ρ ∈ allowed
def Written : Prop := ∀ (G : Setting) (w : Wire G) (p : Description G),
  let head : Bytes := [1, w.suite, .ofNat 256 G.t, .ofNat 256 G.n, .ofNat 256 p.name.length]
  let tail := p.name ++ (parties G).flatMap fun j => w.vk (p.keys j)
  (w.attempts = none → paramsBytes w p = head ++ tail) ∧
  ∀ K, w.attempts = some K → paramsBytes w p = head ++ [.ofNat 256 K, .ofNat 256 (K / 256)] ++ tail
/-- The wire of the option at a row: 32 more in the suite's byte, and the row's K in the description. -/
def option {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) : Wire (Masked.setting ρ W) :=
  { w with suite := w.suite + 32, attempts := some ρ.K }
def Wires : Prop := ∀ (ρ : Row) (W : World ρ.n) (w : Wire (Masked.setting ρ W)), (WiredMasked w → WiredMasked (option w)) ∧
  (∀ pre, Whole.Wired w pre → Whole.Wired (option w) pre) ∧ (w.suite.val / 32 % 2 = 0 → (option w).suite.val = w.suite.val + 32)
def Apart : Prop := ∀ ρ ∈ allowed, ∀ ρ' ∈ allowed, ∀ W W' (w : Wire (Masked.setting ρ W)) (w' : Wire (Masked.setting ρ' W')) p p',
  paramsBytes (option w) p = paramsBytes (option w') p' → ρ.K = ρ'.K
def Needed : Prop := ∀ x ∈ (rows.zip tableMasked)[11]?, ∀ y ∈ Num.highStock[1]?, (x.1.t = 2 ∧ x.1.n = 3 ∧ x.1.dist = .uniform) ∧
  FitsMasked x.1 x.2.lam true y.1 y.2 ∧ ¬ FitsMasked { x.1 with K := x.1.K + 1 } x.2.lam true y.1 y.2
def Claims : Prop := Rows ∧ Written ∧ Wires ∧ Apart ∧ Needed
end Rime.Fewer
