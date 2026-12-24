import Lang.Machine
import Lang.Eval
import Lang.Trace
/-! Under an oracle function, the events of a program give its trace and a hash gives its stream; a hash draws no coin. -/
namespace MlDsa.Lang
open Skel

def relGives (O : Oracle) : MRel (StateT Events Orc) (StateM Events) where
  R x y := ∀ tr, Gives O (x.run tr) (y.run tr)
  pure _ _ := rfl
  bind hx hf tr := Gives.bind (hx tr) (hf _ _)

/-- The oracle and the sink of Proc.events. -/
abbrev askP (q : XQ) : StateT Events Orc Chunk := StateT.lift (Prog.ask q .ret)
abbrev emitP (e : Ev) : StateT Events Orc Unit := modify (· ++ [e])

theorem events_gives (O : Oracle) (p : Proc) (ins : List Bytes) : Gives O (p.events ins) (trace O p ins) :=
  Gives.map ((relGives O).run (emit := emitP) (ask := askP) (emit' := keepAll) (ask' := askO O) (fun _ _ => rfl) (fun _ _ => rfl) p ins []) (·.2)

theorem hash_gives (O : Oracle) (d : Dom) (x : Bytes) (n : Nat) : Gives O (hash d x n) (stream O d x n) := by
  let M : MRel Orc (StateM Events) :=
    { R := fun x y => ∀ tr, Gives O x (y.run tr).1 ∧ (y.run tr).2 = tr
      pure := fun _ _ => ⟨rfl, rfl⟩
      bind := fun {_ _ x y f g} hx hf tr => by
        have h := hf (y.run tr).1 (y.run tr).2
        exact ⟨Gives.bind (hx tr).1 h.1, h.2.trans (hx tr).2⟩ }
  have h := (M.xof (ask := fun p => Prog.ask p .ret) (ask' := askO O) (fun _ _ => ⟨rfl, rfl⟩) d x n []).1
  rwa [xof_askO] at h

theorem hash_noCoin (d : Dom) (x : Bytes) (n : Nat) : NoCoin (hash d x n) := by
  let M : MRel Orc Id := { R := fun x _ => NoCoin x, pure := fun _ => trivial, bind := fun hx hf => NoCoin.bind hx hf }
  exact M.xof (ask := fun p => Prog.ask p .ret) (ask' := fun _ _ => 0) (fun _ _ => trivial) d x n

end MlDsa.Lang
