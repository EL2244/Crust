import Sponge.Def
import Small.Stmt
/-! The machine with the permutation in the place of one function of the image. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang Sponge

variable (c : Call) (k : Nat) (π : Sponge.St → Sponge.St)
/-- The word at fp + 8 is the address of the state. The result is 0, and the workspace from fp on holds anything afterwards. An empty
leak marks the call. -/
def Call.permute (s : State) : Option (Events × State) := do
  let fp := s.reg c.T.fp
  let a := load s.mem (fp + 8) 8
  guard (inside [(c.P.work, c.work)] fp 16 ∧ inside c.rights.write a 200)
  let y := π fun i => .ofNat 256 (rd s.mem (a + i))
  let t ← c.leave s (c.T.free ++ c.T.own) fun x => fp ≤ x ∧ x < c.P.work + c.work
  pure ([.leak [], .leak [s.ip, t.ip, fp, s.reg c.T.sp, load s.mem fp 8, a]],
    { t.set 0 0 with mem := splice t.mem a (.ofFn fun i => (y i).val) })
/-- As Call.run, with the code of the hash functions, and with π at byte k of the image. -/
def Call.runOn : Nat → State → Events
  | 0, _ => [.fault]
  | n + 1, s =>
    if s.ip = c.P.back then c.last s else
    match (match (c.P.shell.drop 1).idxOf? s.ip with
      | some j => c.out (j + 1) s
      | none => if s.ip = c.P.code + k then c.permute π s else c.step s) with
    | some (l, t) => l ++ Call.runOn n t
    | none => [.fault]

variable {ε : Type} (B : Binary ε) (code : ε → Proc)
/-- For every π: the events are those of the run whose oracles are the sponge over π, with G in the place of
each call of a hash function. -/
def Sponged (G : Dom → List Nat → List (List Nat)) : Prop :=
  ∀ π e P ins junk s, let c := B.call code e P ins junk true
    c.Ready s ins → Ev.fault ∉ trace (sponge π) (code e) ins → c.runOn k π fuel s = replace G (c.events (sponge π) s)
/-- The same bytes with their own code for Keccak-f have the events of the run under Keccak-f, with G in the place of each
call. -/
def Permutes (G : List Nat → List (List Nat)) : Prop :=
  ∀ e P ins junk s O, let c := B.call code e P ins junk false
    c.Ready s ins → Ev.fault ∉ trace keccakOracle (code e) ins → c.events O s = fill G (c.runOn k keccakF fuel s)
end Small
