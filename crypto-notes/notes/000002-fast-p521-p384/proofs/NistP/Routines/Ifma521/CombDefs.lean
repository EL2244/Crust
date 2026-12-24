import NistP.Models.P521Ifma256.Combs
import NistP.Models.Specs.JacUVFTurn
import NistP.Models.Specs.JacNHom
/-! # [k]G on P-521 in four lanes (gen/comb521.go, join521.go): rules and script -/
namespace NistP.Routines.Ifma521
open NistP.Sched NistP.Link NistP.Arith.Net NistP.Models.P521Ifma256

/-- A lane gives minus the sum of its entries, but for entries 14 and 21, which pass one sum fewer. The chain takes S to −8S + T, so lanes 2 and 0 take their entries negated. -/
def comb : Comb := { small with lanes := small.lanes.zipIdx.map fun l => l.1.zipIdx.map fun e => (e.1.1, e.1.2.1, (l.2 % 2 == 0) != (e.2 == 14 || e.2 == 21)) }

def ext (B : Comb) (k : Nat) : List (Entry P521) := E.hom P521 :: baseExt B k

def cfg (S : Stages) (B : Comb) : Cfg :=
  { baseCfg S B with rules := baseRules S B ++ [Specs.jacUVF_turn.rule, Specs.jacN_hom.rule], fin := [Id.jac, Id.jacN, Id.jacUVF, Id.hom] }

/-- The step that starts the chain has three arguments and seven results, its addition eight and six. Rule 9 gives the state; the two new rules follow those of the tables. -/
def script (S : Stages) (B : Comb) : Script := fun i f =>
  match S.progs.lookup f.id with
  | some p =>
    let k := f.args.length + f.n + p.nIn + p.lines.length
    if p.nIn == 3 && f.n == 7 then [.inline :: B.acts k ++ [.use { rule := 9, vars := [some (.var 3), some (.var 4), none, some (.var 6), some (.var 7), some (.var 8)] }]]
    else if p.nIn == 8 && f.n == 6 then [.inline :: chainActs 10 11 f p 1 true ++ [.each { rule := 46 + B.tabs.length } Id.jacUVF 1]]
    else baseScript S B i f
  | none => baseScript S B i f

def job (B : Comb) (ls : List (List (Nat × Nat))) (res : List Arith.Net.Lin) : Job :=
  { baseJob B ls res with
    last := [.use { rule := 47 + B.tabs.length, glob := true, vars := [none, some (linE (res.getD 1 default)), none, some (linE (res.getD 0 default)), some (linE (res.getD 2 default))] }]
    rep := Id.hom }

/-- `A` is half the base point, `ls` are the entries of the tables, and the steps pass the check. -/
def check (S : Stages) (B : Comb) (A : Nat × Nat) (ls : List (List (Nat × Nat))) (fs : List FStep) (res : List Arith.Net.Lin) : Bool :=
  params521.isTables (B.tabs.map (·.1)) 2 A ls && B.tabs.all (fun e => e.2 % params521.p != 0) &&
    decide (params521.n < 2 ^ B.bits) && decide (B.tabs.length ≤ 900) &&
    (job B ls res).passes (cfg S B) (script S B) fs res (B.c + 1) (B.c + params521.n - 1)
      [⟨B.c + 1, 2 ^ (B.bits - 1) - 1, 520⟩, ⟨2 ^ (B.bits - 1), B.c + params521.n - 1, 520⟩] 2 (1 - 2 ^ B.bits) []

end NistP.Routines.Ifma521
