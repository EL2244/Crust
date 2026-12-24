import Refine.MoulinMajorityFull.Proof.ReshareDeal
import Refine.MoulinMajorityFull.Proof.StartSeam
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup}

def setupVal (K : Kem) (d : Duty G) (H : Here G) : Prg (MoulinMajority.Stream × ℕ × List (Party G × Bytes × Coins)) := do
  let l := H.l; let t := l.task; let j := l.party
  let some u ← query (.fresh (if t.attempts = 0 then 0 else 2)) | halt .source
  let targets := (l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)
  let (sent, pos) ← targets.foldlM (fun (acc : List (Party G × Bytes × Coins) × ℕ) i => do
      need (K.key (d.hostKey i))
      let y := K.enc (d.hostKey i) (Rust.fix 32 (u.read acc.2 32))
      pure (acc.1 ++ [(i, y.1, y.2)], acc.2 + 32)) ([], 0)
  let (u, pos) ← if t.attempts = 0 then do
      let some v ← query (.fresh 1) | halt .source
      pure (v, 0)
    else pure (u, pos)
  pure (u, pos, sent)
def setupState (d : Duty G) (H : Here G) (v : MoulinMajority.Stream × ℕ × List (Party G × Bytes × Coins)) : Here G :=
  let l := H.l; let t := l.task; let j := l.party; let u := v.1; let pos := v.2.1
  let seeds := (List.range (if j ∈ t.rounders then t.candidates else 0)).map fun c => u.read (pos + 64 + 64 * c) 64
  let sentOf : Party G → Bytes × Coins := fun i => ((v.2.2.find? (·.1 = i)).map fun x => (x.2.1, x.2.2)).getD ([], 0)
  { H with l := { l with nonce := u.read pos 64 }, seeds := seeds, keys := d.keys, sent := sentOf }

theorem setup_normal (K : Kem) (d : Duty G) (H : Here G) :
    (setup K d).run H = (do let v ← setupVal K d H; pure ((), setupState d H v)) := by
  simp only [setup, setupVal, setupState, lift, StateT.run_bind, StateT.run_get, StateT.run_lift, pure_bind,
    LawfulMonad.bind_assoc]
  refine bind_congr fun x => ?_
  rcases x with _ | u
  · simp [halt]
  · simp only [StateT.run_bind, StateT.run_lift, LawfulMonad.bind_assoc, pure_bind]
    refine bind_congr fun acc => ?_
    split_ifs <;> simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, LawfulMonad.bind_assoc, pure_bind]
    all_goals first
      | rfl
      | (refine bind_congr fun y => ?_
         rcases y with _ | v
         · simp [halt]
         · simp only [StateT.run_set, pure_bind])

theorem reshareRun_open (K : Kem) (d : Duty G) (key : KeyInfo) (ρ : ℕ) (H : Here G) (hnew : H.l.task.receivers ≠ ∅) :
    (reshareRun K d key ρ).run H = (((setup K d *> Here.send K ({} : Message G) ∅ false false .other : Run G (Last (Broadcast G × (Party G → Vals)))) >>=
      fun v => match v with
      | .last m => reshareRest K d key ρ (.last m)
      | .done _ => earlyP (partyRole K) (reshareDealFlow H.l.task H.l.party) >>= reshareRest K d key ρ) : Run G (Last Bytes)).run H := by
  rw [reshareRun_eq]
  simp only [seqRight_eq_bind, StateT.run_bind, StateT.run_get, setup_normal, LawfulMonad.bind_assoc, pure_bind]
  refine bind_congr fun v => ?_
  simp only [setupState]
  rw [party_reshare_split H.l.task H.l.party hnew]
  simp only [early, earlyP, Here.send, StateT.run_bind, StateT.run_get, LawfulMonad.bind_assoc, pure_bind]
  refine bind_congr fun x => ?_
  rcases x with ⟨⟨r, l⟩ | m, H1⟩
  · simp [partyRole, StateT.run_bind]
  · simp [StateT.run_pure]
end Refine.MoulinMajorityFull
