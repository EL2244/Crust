import Coordinator.DFace
import Honest.FPhDef
/-! The true values of a phase, from the processes and the values of the batch. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable (o : Ops) (U : Setup) (s : Sheet) (hon : Place → Prop) (P : Place → Option SP) (b : Bat)

def proc (i : Place) : SP := (P i).getD { p := (0, 0), hd := b.hd, name := none, i := i, nonce := default, dk := [], cts := [], sv := [], share := .nil, pk := fun _ => [] }
def Sheet.partySlotAt (i : Place) : E2E.PartySlot := ⟨s.f, s.S, i⟩
namespace Bat
/-- The challenges by number, the rows, and the sides with their values. -/
def cs : List (Sig.NP Int) := match b.picks o s with | some L => flatP L | none => List.replicate (2 * s.n) 0
def rows : Rows := withKits s.I (b.kits s) (b.cs o s)
def opens : List (Nat × FP) := (sides (b.kits s)).zip ((b.rows o s).map (Hon.vOf b.x b.d))
def stT : List FP := tab 3840 fun n => (b.x n : FP) - (b.d.sh n : FP)
def entT (z key : Sec) (i : Place) (k : Nat) : List FP :=
  if k = 0 then (form o.E z key (.psi s.I s.M)).p else if k = 1 then (form o.E z key (.v b.stT s.I (b.rows o s))).p
  else partOf (s.partySlotAt i) z s.I (b.opens o s) (k - 2)
def zT (z key : Sec) : List Fq := zShare z key ((nonces s.I).getD (b.chalIx o s / 2) 0) ((b.cs o s).getD (b.chalIx o s) 0)
/-- f + 1 honest holders, and the polynomials through their shares. -/
def H : List Place := (s.S.filter fun i => (U.par b.hd).C i = false).take (s.f + 1)
def gT (k t : Nat) : FP → FP := interp ptP (b.H U s) fun i => (b.entT o s (b.fam i) (b.kf i) i k).getD t 0
def cT (k : Nat) (y : FP) : List FP := tab (s.len k) (b.gT o U s k · y)
/-- The th and the name of the echo tags of messages 1 and 2. -/
def thE (k : Nat) : Y := let th2 := pubH o (.view (s.th1 o) .nil); if k = 0 then th2 else pubH o (.view th2 (comB s (b.cT o U s 0) 0))
def nmE (k : Nat) : Tn := if k = 0 then .wListed else .gv (b.cs o s)
def phaseT (Q : SP) (r : Nat) : RPhase :=
  let φ : RPhase := { I := s.I, ms := s.ms, M := s.M, μ := s.mu o, th1 := s.th1 o, th := b.thE o U s 0 }
  if r ≤ 1 then φ else { φ with th := b.thE o U s 1, r := r, sent := ⟨b.entT o s Q.out Q.share.sec Q.i 1, []⟩, picks := b.cs o s }
end Bat
def skT (Q : SP) (i : Place) : Bytes := sumKey o Q (s.th1 o) none (s.bound i)
def tagsT (Q : SP) (i : Place) (k : Nat) : Bytes :=
  (s.peers i).flatMap fun u => tag o Q (b.thE o U s k) (b.nmE o s k) i u u ⟨b.entT o s Q.out Q.share.sec i k, []⟩
def shutT (Q : SP) (y : Shut) : Bytes := evalH o.H (shut Q.out Q.share.sec s.I y)
def tru : Tru :=
  let Q := proc P b; let p := phNo s.I; let ent := fun i => b.entT o s (Q i).out (Q i).share.sec i
  { act := fun i => i ∈ s.S ∧ hon i ∧ P i = some (Q i) ∧ UpS U (Q i) ∧ s.M.head? ≠ some 255 ∧ (∀ c ∈ s.I, c ∈ (Q i).unused) ∧ Masks U b.hd i s.ms
    g := b.gT o U s
    gz := fun t => interp ptQ (b.H U s) fun i => (b.zT o s (b.fam i) (b.kf i)).getD t 0
    L := b.picks o s
    chalIx := b.chalIx o s
    m1 := fun i => let m := zeros 64 ++ (encP (ent i 0) ++ tagsT o U s b (Q i) i 0)
      ((s.peers i).flatMap fun u => derive o ((Q i).pk u) (.vtag i u (s.th1 o) none)) ++
        xorB m ((o.ro (.key (skT o s (Q i) i) (.stream (s.th1 o) i none))).take m.length)
    sk := fun i => skT o s (Q i) i
    encResp := fun i => shutT o s (Q i) (.encResp (b.chalIx o s) ((b.cs o s).getD (b.chalIx o s) 0))
    ent := ent
    key := fun i j => keyO (Q i).out p j (b.gT o U s (2 + j) 0 0)
    tags := fun i => tagsT o U s b (Q i) i
    m3 := fun i lk => encP (ent i 2) ++ ((shuts (s.partySlotAt i) s.I (b.opens o s) (b.cs o s)).map fun y => sent lk y (shutT o s (Q i) y)).flatten
    z := fun i => b.zT o s (Q i).out (Q i).share.sec
    vt := fun u i => derive o ((Q i).pk u) (.vtag u i (s.th1 o) none)
    et := fun k u i => tag o (Q i) (b.thE o U s k) (b.nmE o s k) u i u ⟨b.cT o U s k (ptP u), []⟩
    ok := fun i j u => TermOk (Q i).out p j u
    tk := fun i j u y => (o.ro (.key ((Q i).pk u) (ticketCall s.rid i u p j y))).take 32
    F := fun l j e y => through ((s.peers l).take s.f) (xiAt (Q l).out p (20 * j + e)) (ownAt (Q l).out p · (20 * j + e)) y * b.gT o U s (2 + j) 0 y +
      through ((s.peers l).take (2 * s.f)) (xiAt (Q l).out p (20 * j + 10 + e)) (ownAt (Q l).out p · (20 * j + 10 + e)) y
    st := fun i r => if r = 0 then Q i else { Q i with
      unused := (Q i).unused.filter (· ∉ s.I), psk := (Q i).psk ++ [skT o s (Q i) i], phases := (Q i).phases ++ [b.phaseT o U s (Q i) r] } }
end
end Threshold.Moulin.Out
