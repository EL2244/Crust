import Refine.Freshet.Statement.Prepare.Masked
import Refine.Freshet.Statement.Prepare.Safety
import Refine.Freshet.Statement.Prepare.Bounds
/-!
# A failed link is a collision, a preimage of zeros, or a break of the vault

The finder plays the game itself, with the crate's calls, on a table that it holds whole. So its terms are a mean over the tables, as in Prepare.Signer. It lists
the inputs of G that honest parties hash or are shown. A collision under the fixed G is read as in Common.Hardness: one exists, and the finder prints it.
-/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (cut zeros)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
section
variable [Lock] {Y : Setting}

abbrev Input := String × Bytes
def dig (O : Oracles) (e : Input) : Bytes := bytesG O e.1 e.2 64
variable (g : Group)
/-- The strings for the decisions of party j, its join and its keys. -/
def owns (j : Party Y) (n : Notes Y) : List Input := n.hashed ++ ("freshet/join", n.sid ++ le 1 (j + 1) ++ n.keys g j) ::
  (List.finRange Y.s.n).map fun i => ("freshet/ek", Y.O.kemKey n.seeds[i.val]!)
/-- The strings that a request shows to party l, with the parcel that was sent. -/
def asked (N : Party Y → Notes Y) (κ : Fin Y.U) (l : Party Y) : Local → Ask → List Input
  | _, .join _ lives => [("freshet/session", g.mark ++ bytes lives.val ++ (shapeOf (Y.sh κ)).bytes)]
  | .joined x, .deal req => (List.finRange Y.s.n).flatMap fun j =>
      let y := shownJoin g (bytes req.val) ((x.admit Y.O g (bytes req.val)).toOption.getD []) j
      [("freshet/join", x.session.sid ++ le 1 (j + 1) ++ y.take (64 * g.s.n)), ("freshet/ek", cut y (64 * g.s.n) 1568)]
  | .dealt x, .take i front pc => let key := cut x.keys (64 * (i.val - 1)) 64
      ("freshet/ek", cut (bytes front.val) g.headerLen 2592) :: ("freshet/parcel", key ++ bytes pc.val) ::
        frontStrings g x.session.sid i.val (bytes front.val) ++
        ((partyAt Y i.val).bind fun j => (N j).links l).toList.map fun e => ("freshet/parcel", key ++ e.parcel)
  | _, _ => []
/-- The one-time key of a waiting process. -/
def lifeOf (O : Oracles) : Local → List Input | .greeted x => (oneTime O x.once).toOption.toList.map fun k => ("freshet/ek", k.1) | _ => []
variable (T : Y.Table) (a : Rho × Mat) (k : Pairs Y)
def inputs (s s' : State Y) : Move Y → List Input
  | .ask κ l c => s.group.toList.flatMap fun grp => let g := groupOf Y a grp
      asked g (s.notes κ) κ l (s.hall.enter Proc.read .idle .gone κ l c).read c ++ owns g l (s'.notes κ l) ++
        s'.hall.pool.getLast?.toList.flatMap fun e => lifeOf Y.O e.2.read
  | _ => []
/-- The host of the game, with the list of inputs. -/
def lists (y : Move Y) (u : State Y × List Input) : Play (y.Reply × State Y × List Input) :=
  (fun r => (r.1, r.2, inputs a u.1 r.2 y ++ u.2)) <$> host T a k y u.1
/-- The inputs of one run of the adversary. -/
def listed (A : Adversary Y) : Play (List Input) := do
  let a ← sample (unif (Rho × Mat)); let k ← each Y.s.n fun _ => sample Y.keygen
  (·.2.2) <$> (A (a, fun i => (k i).1)).serve (lists T a k) (.start, [])
/-- **The finder of a collision**, and the chance that it finds one. -/
def toClash (A : Adversary Y) : Play (Input × Input) :=
  (fun L => ((L ×ˢ L).find? fun e => e.1 ≠ e.2 ∧ dig Y.O e.1 = dig Y.O e.2).getD default) <$> listed T A
def clash (A : Adversary Y) : ℝ := collision .closed (fun e => pure (dig Y.O e)) (toClash T A)
/-- **The finder of an input with a digest of zeros**, and the chance that it finds one. -/
def toZero (A : Adversary Y) : Play Input := (fun L => (L.find? (dig Y.O · = zeros 64)).getD default) <$> listed T A
def zero (A : Adversary Y) : ℝ := Env.closed.Pr ((dig Y.O · = zeros 64) <$> toZero T A)
/-- The mean over tables of both chances. -/
def hashing (A : Adversary Y) : ENNReal := overTables fun T => .ofReal (clash T A + zero T A)
end

/-- **A link fails only by a collision of G, a preimage of zeros, a forged identity key, marks that meet, or a break of the vault.** -/
def Vaulted : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y) (q n u : ℕ), Y.Ok → Counted A q n u →
  chance A (¬ ·.2) ≤ hashing A + .ofReal (loss E A q n + breaks (.random Point.law) (toVault A))

end Refine.Freshet.Whole.Links
