import Honest.Eng
import Model.PP.Defs
/-! The rare events and the key as functions of the streams alone: no coordinator and no message enters. -/
namespace E2E.Hon
open Lean.Grind MM Fields Classical
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section
variable (R : Par) (w : Ix → FP)

/-- The streams modulo P of place i, and the sign of a source as a bit. -/
def lane (i : Id) : Lab → Id → Id → Nat → FP := (vw (w, fun _ => 0, fun _ => 0) i).s.p
def bitOf (a : FP) : Bool := decide (a * (LK.lowRoot (a * a))⁻¹ = 1)
/-- Value n of the deal plain of a key generation; the pairs of bits that are kept; the candidates; the key. -/
def dealtK (n : Nat) : FP := lsum R.D fun i => ptP i ^ (n % R.wd) * R.dpoly ptP (lane w i) false (n / R.wd) i 0
def keptK : List Nat := (List.range 7800).filter fun j => !(bitOf (dealtK R w (2 * j)) && bitOf (dealtK R w (2 * j + 1)))
def candK (c : Nat) : Nat := ((List.range 34).map fun t => 2 ^ t * (bitOf (dealtK R w (15600 + 34 * c + t))).toNat).sum
def tritK (n : Nat) : Int := let j := (keptK R w).getD n 0
  ((bitOf (dealtK R w (2 * j))).toNat : Int) - (bitOf (dealtK R w (2 * j + 1))).toNat
def keyK (i : Nat) : Int := 3 * tritK R w (2 * i) + tritK R w (2 * i + 1)
/-- A source is 0, too few pairs or candidates serve, or the last coin is a point of the second fold. -/
def FewK : Prop := (∃ n, n < 18728 ∧ dealtK R w n = 0) ∨ (keptK R w).length < 5632 ∨
  ((List.range 92).filter fun c => candK R w c < 16291530649).length < 73 ∨
  ∃ j, 1 ≤ j ∧ j ≤ 329 ∧ eltAt XP (dealtK R w) (27914 + 24) = XP.emb (nat j)
/-- Value n of deal 0 of a batch in slot g, value n of deal 1, and element e of the check. -/
def dealt0 (n g : Nat) : FP := let T := R.task
  lsum R.places fun i => ptP i ^ (n % T.wd) *
    Packed.dealPoly ptP R.places (openSet R.places T.fb (n / T.wd)) i (fun j => lane w i (.point false) i j (n / T.wd)) (slP g)
def dealt1 (n : Nat) : FP := let T := R.task
  lsum R.places fun i => ptP i ^ (n % T.wd) *
    Packed.dealPoly ptP R.S (openSet R.S R.f (n / T.wd)) i (fun j => lane w i (.point true) i j (n / T.wd)) 0
def eltP (e : Nat) : EP := eltAt XP (fun t => dealt1 R w ((Packed.Layout.srcWN R.task (Packed.Layout.iel R.task e t)).getD 0)) 0
/-- A source is 0 in a slot, the coin of the slots is 0, or the last coin is a point of the second fold. -/
def FewP : Prop := (∃ u g, u < R.task.R ∧ g < R.kap ∧ dealt0 R w (R.task.wd * R.task.nmx + u) g = 0) ∨ eltP R w 1 = 0 ∨
  ∃ j, 1 ≤ j ∧ j ≤ R.task.M2 ∧ eltP R w 3 = XP.emb (nat j)
/-- The draw d is read from the streams: ŝ and the uniform values are dealt values, nonces and kits come from the signs of the sources,
and a kit is valid exactly if both its masks are below P. -/
def Drawn (cs : List Common) (d : BatchDraw) : Prop :=
  let T := R.task; let σ := fun n h => bitOf (dealt0 R w (T.wd * T.nmx + n) h); let r := fun t s => PP.candR R σ (2 * (t / R.kap) + s) (t % R.kap)
  (∀ n, n < 2816 → (d.sh n : FP) = dealt1 R w (Packed.Lay.oS T + n)) ∧
  d.x = (PP.partOf rowL.p1 (PP.signsAt R σ false), PP.partOf rowL.p2 (PP.signsAt R σ true)) ∧
  (∀ t, ((R.cand cs t).isSome ↔ t < 80 ∧ ∀ s, s < 2 → r t s < 16291530649) ∧
    ((R.cand cs t).isSome → d.nonceKit t = PP.kitOf (PP.coinOf R σ (t / R.kap) (t % R.kap)) (r t))) ∧
  ∀ n, R.inX n → (d.ex (n - xb) : FP) = dealt1 R w (Packed.Lay.oX T + R.xNo n)

def TrueK : Prop := ∀ R A ω key sd, AllHonest R → R.kind = .keygen → ¬ FewK R ω.1 → Passes R A ω key sd ∧ OutK R A ω key sd (keyK R ω.1)
def TrueP : Prop := ∀ R A ω key sd, AllHonest R → R.kind = .batch → R.WordP 0 (sd.wd 0) → R.WordP 1 (sd.wd 1) → ¬ FewP R ω.1 →
  Passes R A ω key sd ∧ ∃ d, OutB R A ω key sd d ∧ Drawn R ω.1 (play R A ω key sd 17).cs d
end
end E2E.Hon
