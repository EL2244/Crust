import Model.Ideal
/-! Honest runs of the three engines: the coordinator as a function of the messages, and what is claimed of a run. -/
namespace E2E.Hon
open Lean.Grind MM Fields Classical
open MM.Index (rank cdiv)
open MM.Packed (corrSet)
attribute [local instance] Semiring.natCast Ring.intCast
noncomputable section

abbrev Msgs := Id → Msg
def Msgs.nil : Msgs := fun _ => {}
def sumV (G : List Id) (len : Nat × Nat) (x : Id → Vec) : Vec :=
  ⟨tab len.1 fun n => lsum G fun i => (x i).p.getD n 0, tab len.2 fun n => lsum G fun i => (x i).q.getD n 0⟩
/-- The receiver and the dealing of each correction of dealer i, and the sums for j. -/
def corrIx (G : List Id) (dg wd cnt : Nat) (i : Id) : List (Id × Nat) :=
  G.flatMap fun j => ((List.range (cdiv cnt wd)).filter fun ι => j ∈ corrSet G (openSet G dg ι) i).map (j, ·)
def sums {F : Type} [Field F] (pt : Id → F) (S G : List Id) (dg wd cnt : Nat) (x : Id → List F) (j : Id) : List F :=
  (summed G dg wd cnt j).map fun n => lsum S fun i => if j ∈ corrSet G (openSet G dg (n / wd)) i then
    pt i ^ (n % wd) * (x i).getD ((corrIx G dg wd cnt i).idxOf (j, n / wd)) 0 else 0
/-- The points for j of the polynomials with the values val u in the first k slots and 0 at the places of rank below f. -/
def back (G : List Id) (f k cnt : Nat) (val : Nat → Nat → FP) (j : Id) : List FP :=
  (given G cnt f j).map fun u => Packed.pk ptP slP (G.filter fun i => rank G.length (G.idxOf i) u < f) k (fun _ => 0) (val u) (ptP j)

section
variable (R : Par) (A : Mat) (cs : List Common) (h : List Msgs)
def deal (i : Id) : Vec := (h.headD .nil i).give
def len0 (i : Id) : Nat := (corrIx R.places R.task.fb R.task.wd R.task.n0 i).length
def len1 (i : Id) : Nat := (corrIx R.S R.f R.task.wd R.task.n1 i).length
/-- The offset of mask μ in slot g, and value j of round n in slot g. -/
def off (μ g : Nat) : FP := if g = 0 then 0 else lsum R.places fun i =>
  ptP i ^ (μ % R.task.wd) * (deal h i).p.getD (len0 R i + len1 R i + ((R.kap - 1) * (μ / R.task.wd) + (g - 1))) 0
def opened (n j g : Nat) : FP :=
  interp ptP R.places (fun i => (h.getD (n - 2) .nil i).give.p.getD j 0) (slP g) + off R h (R.task.maskNo (R.live cs) n j) g
/-- The values returned to all places after round n. -/
def valS (n u g : Nat) : FP :=
  let T := R.task; let o := opened R cs h n
  if n = 3 then (if u < T.R then LK.lowRoot (o u g) else (LK.lowRoot (o (u - T.R) g))⁻¹)
  else if n = 5 ∧ u < T.b then Packed.mix 8 1 (fun e => o (T.c * (u / T.c) + e % T.c) (e / T.c)) (T.c * g + u % T.c)
  else if n = 6 then o (T.b + u) g else o u g
/-- The public part of nonce a, and of its commitment. -/
def ypub (a n : Nat) : Fq :=
  lsum R.D (fun i => (h.getD 1 .nil i).tell.q.getD (3840 * R.live cs a + n) 0) +
    ((roundL n (opened R cs h 6 (R.task.crd a n).1 (R.task.crd a n).2).val 0 : Int) : Fq)
def wpubs : List Fq := (List.range R.K).flatMap fun a => tab 2048 fun n => (abar A (polyQ (ypub R cs h a) 0) (n / 256)).coeff (n % 256)

/-- What the engines take from outside: the first two Words of a batch as the parties keep them, and parts that they do not read. -/
structure Side where
  wd : Nat → Word
  aux : Nat → List (List Y)
  ok : Nat → Id → Id → Bool
/-- **The coordinator.** The reply to the last messages in h, after the common parts cs. -/
def com (sd : Side) : Common :=
  let r := h.length - 1; let m := h.getLastD .nil
  { sum := sumV R.places (R.sumLen r) fun i => (m i).sum
    ents := fun i => match R.lst r with | some L => if i ∈ L.snd then (m i).ent else .nil | none => .nil
    word := if ¬ R.pk then .none else if r ≤ 1 then sd.wd r else if r = 5 then .wrnd (wpubs R A cs h)
      else if r = 9 then .vals (tab (248 * R.task.G * R.kap) fun x => opened R cs h 11 (x / R.kap) (x % R.kap)) else .none
    aux := sd.aux r }
def prv (sd : Side) (j : Id) : Priv :=
  let r := h.length - 1; let m := h.getLastD .nil; let T := R.task
  { plain := fun i => (m i).plain j, kept := fun i => (m i).kept j, sym := fun _ => .nil, ok := sd.ok r j
    gS := if ¬ R.pk then [] else if r = 0 then sums ptP R.places R.places T.fb T.wd T.n0 (fun i => (deal h i).p) j
      else back R.places R.f R.kap (R.toS (r + 2)) (valS R cs h (r + 2)) j
    gW := if ¬ R.pk then .nil else if r = 0 then
        ⟨sums ptP R.places R.S R.f T.wd T.n1 (fun i => (deal h i).p.drop (len0 R i)) j, sums ptQ R.places R.S R.f T.wd T.n2 (fun i => (deal h i).q) j⟩
      else if j ∈ R.S then ⟨back R.S R.f 1 (R.toW (r + 2)) (fun u _ => opened R cs h 6 (u / R.kap) (u % R.kap)) j, []⟩ else .nil }
end

/-- The view of place i when all keys are true. -/
def vw (ω : Om) (i : Id) : View := view (fun _ => false) ω i ⟨fun _ => true, ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, .nil⟩
/-- Place i sends a message of the engine on r replies. -/
def Sends (R : Par) (r : Nat) (i : Id) : Prop := i ∈ R.places ∧ (r < R.stop i ∨ (r = R.stop i ∧ ¬ R.keeps i))
structure Play where
  cs : List Common
  h : List Msgs
  tr : Id → List Reply
section
variable (R : Par) (A : Mat) (ω : Om) (key : Id → Vec) (sd : Side)
/-- The run after r replies. -/
def play : Nat → Play
  | 0 => ⟨[], [], fun _ => []⟩
  | r + 1 => let p := play r
    let h := p.h ++ [fun i => if Sends R r i then R.send (vw ω i) (key i) i (p.tr i) else {}]
    let c := com R A p.cs h sd
    ⟨p.cs ++ [c], h, fun j => p.tr j ++ [⟨c, prv R p.cs h sd j⟩]⟩
/-- Each reply that a place takes passes Form, Own and the tests. -/
def Passes : Prop := ∀ r i, i ∈ R.places → r < R.stop i →
  let p := play R A ω key sd r; let x := ((play R A ω key sd (r + 1)).tr i).getD r .nil
  R.Form i r x ∧ (∀ L, R.lst r = some L → i ∈ L.snd → x.com.ents i = (R.send (vw ω i) (key i) i (p.tr i)).ent) ∧ R.test p.cs x.com
/-- The outputs of i that are shares, and their values. -/
def shr (i : Id) : Sec :=
  let tr := (play R A ω key sd (R.stop i)).tr i; let v := vw ω i
  match R.kind with
  | .batch => R.outP (tr.map (·.com)) (R.onW v i tr) (R.onQ v i tr)
  | .keygen => R.outK (tr.map (·.com)) (R.shP v i tr) (R.shQ v i tr)
  | .reshare => Par.outR (R.shP v i tr) (R.shQ v i tr)
def val : Sec := secOf R.S (shr R A ω key sd)

/-- A square that is 0, too few triples or candidates, or a coin among the points of the second fold. -/
def RareK : Prop := let cs := (play R A ω key sd 22).cs; let z := fun r n => (cs.getD r .nil).sum.p.getD n 0
  (∃ n, n < 22628 ∧ z 1 n = 0) ∨ ((List.range 6500).filter fun j => z 2 j = 0).length < 3840 ∨
  ((List.range 92).filter fun e => z 8 e = 1).length < 73 ∨ ∃ j, 1 ≤ j ∧ j ≤ 338 ∧ R.coinAt cs 19 = R.layout.q2 j
def RareP : Prop := let p := play R A ω key sd 17
  (∃ u g, u < R.task.R ∧ g < R.kap ∧ opened R p.cs p.h 3 u g = 0) ∨ R.pCoin p.cs 10 1 = 0 ∨
  ∃ j, 1 ≤ j ∧ j ≤ R.task.M2 ∧ R.pCoin p.cs 14 0 = (R.lay p.cs).Φ.e2 j
/-- The outputs share a short x, its Γ and the two sums of its test. -/
def OutK (x : Nat → Int) : Prop := let a := val R A ω key sd
  FitS R.f R.S (shr R A ω key sd) a ∧ Short x ∧ (∀ n, n < 3840 → a.p n = (x n : FP)) ∧
  (∀ m, m < 128 → a.p (3840 + m) = (((rowL.Gam x).coeff m : Int) : FP)) ∧ a.p 5504 = testSum x 0 ∧ a.p 5505 = testSum x 1
/-- The outputs modulo P share the values of the ideal batch on the draw d. A nonce modulo q is a sum of rounded shares of x. -/
def OutB (d : BatchDraw) : Prop := let a := val R A ω key sd; let p := play R A ω key sd 17
  FitS R.f R.S (shr R A ω key sd) a ∧ (batchDraw R.f R.K).Supp d ∧
  (∀ n, a.p n = (newB R.f R.K (fun t => (R.cand p.cs t).isSome) R.inX (fun _ => 0) (fun _ => 0) d).p n) ∧
  ∀ c, c < 32 → ∀ n, n < 3840 → ∃ (X : Id → FP) (δ : FP), lsum R.D X + δ = (d.nonce c n : FP) ∧
    a.q (3840 * c + n) + ypub R p.cs p.h c n =
      lsum R.D (fun i => ((roundL n (X i).val (R.dither (vw ω i) (3840 * R.live p.cs c + n)) : Int) : Fq)) + ((roundL n δ.val 0 : Int) : Fq)
end

def AllHonest (R : Par) : Prop := R.Ok ∧ ∀ i, R.C i = false
def EngR : Prop := ∀ R A ω key sd κ, AllHonest R → R.kind = .reshare → (∀ i ∈ R.S, (key i).Len (3968, 1792)) →
  FitS R.f R.S (fun i => (key i).sec) κ → Passes R A ω key sd ∧
    FitS R.f' R.N (fun j => (stored .reshare (shr R A ω key sd j) ((play R A ω key sd 5).cs.getD 2 .nil).sum).sec) κ
end
end E2E.Hon
