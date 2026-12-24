import Coordinator.Bridge
import Coordinator.Iface
import Coordinator.Stmt
import Moulin.JFaceDef
import Model.PH.Ready
/-! The stage of a phase on the specification, its premises and its claims. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
open Sig.Assemble (toq)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

/-- As Stage, by place. P i is none where no process answers. -/
structure Pit where
  D : PhaseCoord := {}
  P : Place → Option SP
  queue : Place → List Bytes
  told : Bytes := []
  (full lates : Nat := 0)
  kept : Bool := true
variable (o : Ops) (U : Setup) (s : Sheet) (hon : Place → Prop) (X : List Place)
def entryOf (i : Place) (a : Bytes) : Entry :=
  if a.head? = some 8 then .phase else if a.head? ≠ some 7 then .free else if i.val ∈ asked a.tail then .begin else .assist
def serveS (P : Option SP) (i : Place) (a : Bytes) : Bytes × Option SP := match P with
  | none => ([], none)
  | some Q => let r := call o U Q (entryOf i a) a.tail (if a.head? = some 7 then s.M else []); (outOf r.1, some r.2.1)
def Pit.start (P : Place → Option SP) : Pit := { P := P, queue := fun i => if i ∈ s.S then [7 :: (s.ms ++ s.I.flatMap (le 2))] else [] }
def Pit.move (t : Pit) : Move → Pit
  | .xof _ | .drop _ => t
  | .hand k a => if k < s.S.length ∧ ¬ hon (s.at k) then { t with D := take o s t.D (s.at k) a.nat } else t
  | .take k => let i := s.at k; match (t.queue i).head? with
    | some c => if hon i then let r := serveS o U s (t.P i) i c
        { t with D := take o s t.D i r.1, P := upd t.P i r.2, queue := upd t.queue i (t.queue i).tail
                 kept := t.kept && ¬ (i ∈ X ∧ c.head? = some 7 ∧ r.1 = []) } else t
    | none => t
  | .skip k => let i := s.at k
    if t.queue i ≠ [] ∧ i ∉ X then { t with D := take o s t.D i [], queue := upd t.queue i (t.queue i).tail } else t
  | .next h => let all := ∀ i ∈ X, t.queue i = []; let D := next o s t.D (h.nat.headD 0 = 1)
    (List.range s.S.length).foldl (fun t k => let c := dial s t.D (s.at k) (h.nat.getD (k + 1) 0)
      { t with D := c.1, queue := upd t.queue (s.at k) (t.queue (s.at k) ++ [c.2].filter (· ≠ [])) })
      { t with D := D, told := report s D, full := t.full + if all then 1 else 0, lates := t.lates + if h.nat.headD 0 = 1 then 1 else 0
               kept := t.kept && (all ∨ h.nat.headD 0 ≠ 1) }

/-- The process lives and has taken the last reply of its batch. -/
def UpS (Q : SP) : Prop := Q.dead = false ∧ Q.hd.kind = .batch ∧ ∃ cs, Q.cs = some cs ∧ cs.length = (U.par Q.hd).k + 9
/-- The values of a batch: its task, the secret, the draw, the kits that are not trivial, and the shares. -/
structure Bat where
  hd : E2E.Head
  x : Nat → Int
  d : BatchDraw
  live : Nat → Bool
  (a ka : Sec)
  (fam kf : Place → Sec)
def Bat.kits (b : Bat) : List Nat := (((List.range 80).filter b.live).drop (3 * phNo s.I)).take s.n
/-- The process Q at place i holds the values b and agrees with the sheet. -/
structure HasSlot (b : Bat) (i : Place) (Q : SP) : Prop where
  me : Q.hd = b.hd ∧ Q.i = i ∧ Q.rid = some s.rid ∧ Q.th = s.th ∧ i ∈ (U.par b.hd).hon (U.par b.hd).S
  inv : SInv U Q
  out : (∀ n, n < pv → Q.out.p n = (b.fam i).p n) ∧ Q.out.q = (b.fam i).q ∧ Q.share.sec = b.kf i ∧
    Q.st = tab 3840 fun n => (b.x n : FP) - (b.d.sh n : FP)
  cs : ∀ cs, Q.cs = some cs → (∀ t, ((U.par b.hd).cand cs t).isSome = b.live t) ∧ (∀ c ∈ Q.unused, 1024 ≤ c → c - 1024 < (U.par b.hd).nph cs) ∧
    ∀ j, j < s.n → ∀ m, m < 2048 → wFull (o.E.xa s.k.ρ) (U.par b.hd) cs Q.wh ((nonces s.I).getD j 0) m = s.w j m
/-- The premises on the processes P at the start. -/
structure Base (P : Place → Option SP) (b : Bat) : Prop where
  sheet : ∃ req M pub yp, IsBytes req ∧ IsBytes M ∧ Reads s req M pub yp
  few : (s.S.filter (¬ hon ·)).length ≤ s.f
  par : ∀ i ∈ s.S, ∀ Q, hon i → P i = some Q → UpS U Q → HasSlot o U s b i Q ∧ b.hd.kh = some s.k ∧ s.S = (U.par b.hd).S ∧ s.f = (U.par b.hd).f ∧
    s.T = (U.com b.hd.desc).t ∧ s.need = (U.com b.hd.desc).need s.S.length ∧ Truth (U.par b.hd) b.x b.d b.live b.a b.ka b.fam b.kf
  pair : ∀ i ∈ s.S, ∀ j ∈ s.S, ∀ Q Q', hon i → hon j → P i = some Q → P j = some Q' → UpS U Q → UpS U Q' → j ≠ i →
    Q.pk j = Q'.pk i ∧ ∀ p n, p < 32 → n < 60 → ownAt Q.out p j n = farAt Q'.out p i n
/-- No false sum or key that the coordinator has kept starts its stream as the true one, and no ticket is zero. -/
def Calm (P : Place → Option SP) (D : PhaseCoord) : Prop := ∀ i ∈ s.S, ∀ Q, hon i → P i = some Q → UpS U Q →
  let p := phNo s.I; let sk := sumKey o Q (s.th1 o) none (s.bound i); let hd := fun x => (bytesOf (o.H x)).take 64
  (∀ x, (D.partySlot i).sum = some x → (o.ro (.key x (.stream (s.th1 o) i none))).take 64 = (o.ro (.key sk (.stream (s.th1 o) i none))).take 64 → x = sk) ∧
  (∀ x ∈ (D.partySlot i).keys, (∀ j, j < 2 → hd (partPt (j + 1) x 0) = hd (partPt (j + 1) (keyO Q.out p j 0) 0) → x = keyO Q.out p j 0) ∧
    ∀ g, g < 6 → hd (encRespPt g x 0) = hd (encRespPt g (keyOf Q.out p g) 0) → x = keyOf Q.out p g) ∧
  ∀ j, j < 3 → ∀ u ∈ s.peers i,
    (o.ro (.key (Q.pk u) (ticketCall s.rid i u p j ((val D (2 + j) (ptP u)).headD 0 :: term s D i j u)))).take 32 ≠ zeros 32
/-- The late coin, the challenges, the number of the selected challenge and the response that the values b give. -/
def Bat.seed (b : Bat) : List FP := tab 10 fun e => (b.d.ex (8192 * phNo s.I + e) : FP)
def Bat.picks (b : Bat) := (evalH o.H (pickSeed o.E (o.E.xa s.k.ρ) (s.mu o) (b.seed s) (tab s.n s.w).zipIdx)).mapM id
def Bat.chalIx (b : Bat) : Nat := match b.picks o s with
  | none => 7
  | some L => (Hon.selected b.x b.d (withKits s.I (b.kits s) (flatP L))).getD 6
def StandsS (b : Bat) (told : Bytes) : Prop :=
  let g := b.chalIx o s; let A := o.E.xa s.k.ρ; let y := o.H (gPt (b.seed s) (g / 2)); let wt := wShift A (s.w (g / 2)) y
  told.head? = some g ∧ ∀ L, g < 6 → b.picks o s = some L → let c := (flatP L).getD g 0
    Hon.Tests A s.k wt (Hon.offsetOf o s.k s.M wt c) c (fun n => b.a.q (3840 * (nonces s.I).getD (g / 2) 0 + n) +
      (toq c * polyQ b.ka.q 0 (n / 256)).coeff (n % 256) + s.yp (g / 2) n + ((offs y n : Int) : Fq)) → told.drop 516 ≠ []
def WideS (L : List Place) : Prop := s.need ≤ L.length ∧ s.T ≤ (L.filter (· ∈ inMask s.ms 16)).length
/-- **The claims on the specification**, for a fixed list X of good holders. -/
def Holds : Prop := ∀ o U s hon X P b (l : List Move), Base o U s hon P b →
  let t := l.foldl (Pit.move o U s hon X) (.start s P); let later := back s.I (t.told.headD 0); Calm o U s hon P t.D →
  (∀ k, k < 128 → t.told.getD (4 + k) 0 ≠ 0 → k < s.S.length ∧ ¬ hon (s.at k)) ∧ t.told.getD 3 0 = 0 ∧
  (t.told.getD 1 0 ≠ 0 → StandsS o s b t.told) ∧ (9 ≤ t.lates → t.told.getD 2 0 ≠ 0) ∧
  (∀ i ∈ s.S, ∀ Q, hon i → P i = some Q → UpS U Q → ∃ Q', t.P i = some Q' ∧ UpS U Q' ∧ ∀ u ∈ Q.unused, u ∉ s.I → u ∈ Q'.unused) ∧
  (X.Nodup → t.kept = true → (∀ i ∈ X, i ∈ s.S ∧ hon i) → (∀ k, k < s.S.length → s.at k ∈ X → t.told.getD (132 + k) 0 = 0) ∧
    ((∀ i ∈ X, t.queue i = []) → (∀ i ∈ X, ∃ Q, P i = some Q ∧ UpS U Q ∧ ∀ c ∈ s.I, c ∈ Q.unused) ∧
      (∀ k Q Q', k < s.S.length → s.at k ∈ X → t.told.getD (388 + k) 0 ≠ 0 → P (s.at k) = some Q → t.P (s.at k) = some Q' →
        ∀ u ∈ later, u ∉ s.I → u ∉ Q.phases.flatMap (·.I) → u ∈ Q'.unused) ∧
      (WideS s X → t.told.getD 2 0 ≠ 0 ∨ 8 ≤ t.full → t.told.getD 1 0 ≠ 0 ∧
        (later = [] ∨ ∀ k, k < s.S.length → s.at k ∈ X → t.told.getD (388 + k) 0 ≠ 0) ∧ (s.S ⊆ X → t.told.getD 2 0 ≠ 0))))
/-- A reported signature comes from Assemble. -/
def Signs : Prop := ∀ o U s hon X P (l : List Move), (∃ req M pub yp, Reads s req M pub yp) → let t := l.foldl (Pit.move o U s hon X) (.start s P)
  t.told.drop 516 = [] ∨ ∃ D z L, t.told.drop 516 = asm o s D z ∧ D.picks = flatP L ∧ D.chalIx < 2 * s.n ∧
    (evalH o.H (pickSeed o.E (o.E.xa s.k.ρ) (s.mu o) (val D 0 0) (tab s.n s.w).zipIdx)).mapM id = some L
end
end Threshold.Moulin.Out
