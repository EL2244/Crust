import Rime.Model.ExpandA
noncomputable section
namespace Rime.Wide
open Classical Function Shared.Games Common Rime.Keygen
variable {G : Setting} {T : Signer G}
def lifting : (c : Call T) → Prog (Ask (Plain (T := T))) (Ask.Reply Call.Reply) c.Reply := fun c =>
  if h : Plain c then .ask (.send c h) .ret else match c with
    | .ora (.a rho) => expandA (fun p => .ask (.x p) .ret) rho
    | .ora (.h x) => .ask (.send (.ora (.h x)) nofun) .ret | .ora (.s x) => .ask (.send (.ora (.s x)) nofun) .ret
    | .ora (.f y) => .ask (.send (.ora (.f y)) nofun) .ret
    | .name _ => pure () | .start _ | .step .. | .request .. | .away .. => pure none | .recover .. => pure (false, [])
def Carried : Prop := ∀ G (T : Signer G) C' ld w c (B : Rime.Attacker T), Keygen.Fit T C' ld w →
  0 < (Rime.game T c).chance B → 0 < (game (Rime.game T c).last).chance fun vk => (B vk).via lifting
def Tied : Prop := ((1753 : Fq) ^ brv 1 = 4808194 ∧ (1753 : Fq) ^ brv 255 = 7648983 ∧ zeta 0 = 1753 ∧ zeta 1 = -1753) ∧
  ∀ (a : Poly) (v : Vec 1 Fq), ntt (ringMul a v 0) = ntt a * ntt fun k => v (finProdFinEquiv (0, k))
def Needed : Prop := (∃ u : Stream, (taken u).length < 256 ∧ unif Stream u ≠ 0 ∧ rej (fill 1 u) ≠ 1) ∧
  ∀ x y : Stream, (∀ i, if i.val % 3 = 2 then (x i).val % 128 = (y i).val % 128 else x i = y i) → rej x = rej y
def Witnessed : Prop := Carried ∧ Tied ∧ Needed
end Rime.Wide
