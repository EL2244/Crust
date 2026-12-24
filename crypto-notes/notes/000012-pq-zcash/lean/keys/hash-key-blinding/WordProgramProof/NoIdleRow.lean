import WordProgramProof.EndTheorem
/-! Unused rows and tests in L's or the row's program (for any start): with its advice, the run of the op list uses every zero test and fixed row except n rows of L, which are read elsewhere, and the reference looks up every nonempty test of the op list except nonces and one test of L's. No proof uses this test. -/
namespace TowerProofs.SlotPrograms
open SlotProgramsModel ReferenceVerifier KeccakPrograms SliceQuantum
variable {τ ρ : Type} (P : KeccakPrograms.Prog) (a : AdL τ ρ)
/-- rows that the run does not use -/
def idle1 (v : PG SlotProgramsModel.Fm) : Option ℕ := let t := P.tb; let y := a.AK ()
  let A : Adv (τ × Array Bool) := ⟨fun s i => let x := y.1.next s.1 i; ((x.1, s.2), x.2), y.1.find, fun s q => (y.1.note s.1 q, q.foldl (·.setIfInBounds · true) s.2)⟩
  (KeccakPrograms.sym P.ncall t A v (y.2, t.R.map fun _ => false)).map fun o =>
    let u := fun r : SlotProgramsModel.Row => r = ⟨[], []⟩ || let j := y.1.find r; t.R[j]? = some r && o.2.2.getD j false
    let v := fun r => let s := KeccakPrograms.split r; u r || 1 < s.length && s.tail.all u
    P.az.countP (fun i => let r := P.row i; !(v (nrm r.ps r.c) || (P.lrow [] i).head?.any u)) + P.fx.countP fun r => !v (nrm [] ((0, r.2.2) :: (lv 0 r.1 ++ lv 1 r.2.1)))
/-- tests of the op list that the reference does not look up, less the empty ones (hints) and one per nonce step (its tag, which the layout reads) -/
def idle2 (evs kv : List KeccakPrograms.HI) (cks : List ReferenceVerifier.Ins) : Option ℕ := do
  let (p, n) ← strip evs kv 0; let X := (List.range n).map ReferenceVerifier.lane; let y := walkK P.VT a.VK a.vidK p X.toArray [] {}; let k := y.2; let V := (X ++ y.1).toArray
  let s ← cks.foldlM (fun (s : KB × Memo) i => match i with
    | .chk t => do let x ← sev a.VK a.vidK a.ptr k V t s.2; some (s.1.put (.zero (← ReferenceVerifier.split k 99 (nrm x.1.1.ps x.1.1.c))) 0, x.2)
    | .nz t => do let x ← lin (sev a.VK a.vidK a.ptr k V t s.2); some (s.1.put (.nz x.1) 0, x.2)
    | _ => none) ({}, {})
  some ((k.K.countP fun x => match x.1 with | .zero ⟨[], []⟩ => false | .zero _ | .nz _ => (s.1.find x.1).isNone | _ => false) - kv.countP fun | .step _ (some _) => true | _ => false)
def Rw.idle (R : Rw) (kv : List KeccakPrograms.HI) : List (Unit → Option ℕ) := [fun _ => match kv with | .cap c :: p => idle1 P a (KeccakPrograms.startN false 20 16 (R.cid.l.map KeccakPrograms.e) c p) | _ => none, fun _ => idle2 P a R.evs kv R.cks]
def idleL (l : Lf) : List (Unit → Option ℕ) := [fun _ => idle1 l.KP a (KeccakPrograms.start false 20 (l.cid.l.map KeccakPrograms.e) l.kv), fun _ => let z := l.nl.run (0, 0); idle2 l.KP a z.2.2.1 l.kv z.2.2.2]
/-- n rows of L are read elsewhere (its ties); the leaf programs, V's too, hold one test that the reference does not need -/
def noIdle (L : Lf) (aL : AdL τ ρ) (n : ℕ) (R : Rw) (kv : List KeccakPrograms.HI) : List (Unit → Bool) := ((idleL aL L ++ R.idle P a kv).zip [n, 1, 0, 0]).map fun x _ => x.1 () = some x.2
end TowerProofs.SlotPrograms
