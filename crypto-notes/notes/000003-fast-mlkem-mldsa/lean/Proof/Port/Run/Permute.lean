import Proof.Port.Text
import Proof.Port.FlatSound
import Proof.Keccak.Cert
import Proof.Kem.Join
/-! # The portable permutation, with its summary -/
namespace PQ.Port
open Isa Isa.Core Isa.X86 Isa.Sym Lean Elab Command Meta PQ.Keccak PQ.Top

c_function perm keccakText "fastpq_keccak_one_portable" stateSig

run_cmd liftTermElabM <| deep do
  let fn ← evalC Fn ``Fn `PQ.Port.perm.fn
  let top : Fn := ⟨25, [.app 0 ((List.range 25).map .n) 25], (List.range 25).map fun i => .n (25 + i)⟩
  let want := (List.range 25).map (Out.lane (Term.load ((List.range 25).map .n)).permute)
  let r := (start want []).1.walk (tables ()) [(0, fn)] top (Keccak.inputs [] 25)
  let (some S, some (hs, _)) := (r.x.summaries.lookup 0, r.x.proofs.lookup 0) | throwError "no summary"
  unless check [] S fn hs do throwError "refused"
  addDef `PQ.Port.perm.summary (mkConst ``Summary) (mkApp3 (mkConst ``Summary.mk) (listE (mkConst ``Desc) (S.prog.map descE))
    (listE (mkConst ``Keccak.V) (S.ins.map vE)) (listE (mkConst ``Keccak.V) (S.outs.map vE)))
  discard <| addChecked `PQ.Port.perm (listE (prodT natT (mkConst ``Summary)) []) (mkConst `PQ.Port.perm.summary) (mkConst `PQ.Port.perm.fn) hs

def perm.calls : Isa.Calls := Keccak.extend noCalls 0 perm.fn
def perm.table : List (Nat × Summary) := [(0, perm.summary)]

theorem perm.holds : Table perm.calls perm.table := fun e he => by
  cases List.mem_singleton.1 he
  exact check_sound (F := noCalls) perm.wf (fun _ h => absurd h List.not_mem_nil) (check.k_eq ▸ perm.checked)

theorem callee_post {f : Fn} (l : f.outs.length = 25) (n : f.nIn = 25) (x) :
    (callee (Keccak.extend noCalls 0 f)).post (cut stateSig.inSizes x) (cut stateSig.outSizes (f.eval noCalls x)) := by
  have w : Worded stateSig := by constructor <;> decide
  have e : cut stateSig.inSizes (stateSig.words x) = cut stateSig.inSizes x := Kem.cut_words _ (by decide) x
  refine ⟨_, ?_, rfl⟩
  show _ = (List.range 25).map ((f.eval noCalls (toWords (cut stateSig.inSizes x).flatten)).getD · 0)
  rw [← e, w.words]
  have : f.eval noCalls (stateSig.words x) = f.eval noCalls x := by
    simp only [Fn.eval, Fn.nodes, n]
    rw [show (List.range 25).map ((stateSig.words x).getD · 0) = (List.range 25).map (x.getD · 0) from
      List.map_congr_left fun i hi => by simp [Sig.words, show stateSig.size = 25 from rfl, List.mem_range.1 hi]]
  rw [this]
  generalize hy : f.eval noCalls x = y
  have : y.length = 25 := by rw [← hy, Fn.eval, List.length_map, l]
  exact List.ext_getElem (by simp [this]) fun i h _ => by simp [h]

theorem perm.steady {X Λ} : Steady (wrapped keccakText) X Λ "fastpq_keccak_one_portable" (callee perm.calls) :=
  (Steady.untight · rfl rfl) <| steady_of_flat (μ := callee perm.calls) keccakText.globs_eq perm.found perm.own perm.flat (by kernel_rfl) perm.wf
    fun x _ => callee_post (by kernel_rfl) (by kernel_rfl) x

end PQ.Port
