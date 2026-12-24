import Target.PlantDef
/-! The reduction. The table of SampleInBall is made from a random map ι of its keys into slots, each of which names a challenge.
A value of H is found by inverting ι at a slot of the challenge that the oracle gives. -/
namespace MlDsa.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open Problems (Y Mat Sb unifT bytesOf)
open Modular (Fq)

/-- A slot names a challenge. A spare value names a slot of a given challenge and a value of H. -/
abbrev Slot (J : Type) := Ball × J
abbrev Aux (J : Type) := J × Y
instance : Nonempty Ball := ⟨first⟩
/-- A map of the keys into the slots, and a map back. -/
abbrev Maps (J : Type) := (Key → Slot J) × (Slot J → Option Key)
def Inverse {K V : Type} (ι : K → V) (b : V → Option K) : Prop := ∀ k v, b v = some k ↔ ι k = v
structure Plan (J : Type) where
  ι : Key → Slot J
  inv : Slot J → Option Key
  s : Sb
variable {J : Type} [FinSum.FinT J] [Nonempty J]
/-- D is the law of the two maps. -/
noncomputable def planLaw (D : Dist (Maps J)) : Dist (Plan J) := D.bind fun m => (unifT Sb).map fun s => ⟨m.1, m.2, s⟩
noncomputable def Plan.table (P : Plan J) : Sb := fun k => replant (P.s k) (P.ι k).1
/-- The key in the slot (c, a.1), if there is one. -/
noncomputable def Plan.back (P : Plan J) (c : Tern) (a : Aux J) : Option Key := if h : _ then P.inv (⟨c, h⟩, a.1) else none
/-- A value of H that begins with this key. -/
noncomputable def Plan.answer (P : Plan J) (c : Tern) (a : Aux J) : Y :=
  (P.back c a).elim a.2 fun k i => if h : i.val < 64 then k ⟨i, h⟩ else a.2 i

/-- A prefix code for lists of numbers, which at most doubles the length of a string of bytes. -/
def code1 (n : Nat) : Octets := .replicate (n / 255) 255 ++ [.ofNat 256 (n % 255)]
def point (μ : Bytes) (w1 : Nat → Nat → Int) : Pt := (fun i j => FinSum.nat (523776 * (w1 i j).toNat), μ.flatMap code1)
/-- The input of the oracle for an input μ ‖ w1Encode(w1) of H. -/
@[irreducible] noncomputable def parse (x : Bytes) : Option Pt :=
  let w := x.drop (x.length - 1024)
  let w1 : Nat → Nat → Int := fun i j => OnLists.unpack 4 ((w.drop (i * 128)).take 128) j
  if w = Sig.Encode.w1Encode w1 ∧ ∀ i < 8, ∀ j < 256, w1 i j < 16 then some (point (x.take (x.length - 1024)) w1) else none
/-- A and t, from [A | -t]. -/
def left (A : Wide) : Mat := Problems.matOf fun n =>
  if n < 14336 then (A (.ofNat 8 (n / 1792)) (.ofNat 8 (n / 256 % 7)) (.ofNat 256 n)).val else 0
noncomputable def right (A : Wide) : List Fq := Problems.tab 2048 fun n => - A (.ofNat 8 (n / 256)) 7 (.ofNat 256 n)
/-- y = (e, z, c), for the challenge c at the target. -/
def finish (x : Problems.Sol) : Prog Pt Ball ((Nat → Int) × Octets) := .ask (point x.μ x.w1) fun c =>
  .ret (fun n => if n < 2048 then x.e n else if n < 3840 then x.z (n - 2048) else c.coef (.ofNat 256 n), (point x.μ x.w1).2)

section
variable {K : Type} (hot : K → Option Pt) (P : Plan J)
/-- The value at κ, for the answer c of the oracle and the spare value a. -/
noncomputable def value (κ : K) (c : Tern) (a : Aux J) : Y := if (hot κ).isSome then P.answer c a else a.2
/-- A classical query. τ holds the spare values drawn so far. -/
noncomputable def step (τ : Table K (Aux J)) (κ : K) : Prog Pt Ball (Y × Table K (Aux J)) :=
  .coin (lazy (FinSum.univ (Aux J)) τ κ) fun r => match hot κ with
    | some g => .ask g fun c => .ret (value hot P κ c.1 r.1, r.2)
    | none => .ret (r.1.2, r.2)
end
/-- **The classical reduction.** -/
noncomputable def reduce (D : Dist (Maps J)) (B : Sb → Mat → List Fq → Prog Bytes Y Problems.Sol) (A : Wide) : Prog Pt Ball ((Nat → Int) × Octets) :=
  .coin (planLaw D) fun P => ((B P.table (left A) (right A)).via (step parse P) []).bind fun r => finish r.1

section
variable {X K α : Type} (hot : K → Option Pt) (key : X → K) (R : Reg X Y)
/-- The registers of R, and one for a challenge, where a call maps z to c - z. At points without an input of the oracle both calls go
to a fixed input and cancel. -/
noncomputable def reg : Reg Pt Ball where
  B := R.B × Tern
  uB := FinSum.pairs R.uB (FinSum.univ Tern)
  nodup := FinSum.nodup_pairs R.nodup FinSum.nodup_univ
  all _ := FinSum.mem_pairs.2 ⟨R.all _, FinSum.mem_univ _⟩
  b0 := (R.b0, fun _ => 0)
  y0 := first
  pt b := (hot (key (R.pt b.1))).getD (fun _ _ => 0, [])
  act c b := (b.1, fun j => c.1 j - b.2 j)
  act_act c b := Prod.ext rfl (funext fun j => by
    show c.1 j - (c.1 j - b.2 j) = b.2 j
    generalize c.1 j = x; generalize b.2 j = y; revert x y; decide)
  pt_act _ _ := rfl
/-- A call of H in superposition: call the oracle, add the value that its answer gives, and call it again. -/
noncomputable def compile (P : Plan J) : QP R X Y α → Table K (Aux J) → QP (reg hot key R) Pt Ball α
  | .ret x, _ => .ret x
  | .ask p k, τ => (QP.ofProg (step hot P τ (key p))).bind fun r => compile P (k r.1) r.2
  | .coin d k, τ => .coin d fun b => compile P (k b) τ
  | .meas I k, τ => .meas (insOf I.l fun o b b' => if b'.2 = b.2 then I.M o b.1 b'.1 else 0) fun o => compile P (k o) τ
  | .qry u k, τ => .qry [] <| .meas (perm (R := reg hot key R) fun b => (R.act (over u (fun p =>
      value hot P (key p) b.2 ((look τ (key p)).getD (Classical.ofNonempty, R.y0))) (R.pt b.1)) b.1, b.2)) fun _ => .qry [] (compile P k τ)
end
/-- Inputs of H, and points of the spare oracle. -/
def keyOf {X : Type} (inH : X → Option Bytes) (p : X) : Bytes ⊕ X := (inH p).elim (.inr p) .inl
noncomputable def hotOf {X : Type} : Bytes ⊕ X → Option Pt := Sum.elim parse fun _ => none
/-- **The quantum reduction.** The spare values at the points of the registers are drawn first. -/
noncomputable def reduceQ (D : Dist (Maps J)) (B : QRed) : Solver where
  R := reg hotOf (keyOf B.inH) B.R
  run A := .coin (planLaw D) fun P => .coin (fill (FinSum.univ (Aux J)) (B.R.pts.map (keyOf B.inH)) []) fun τ =>
    (compile hotOf (keyOf B.inH) B.R P (B.solve P.table (left A) (right A)) τ).bind fun x => .ofProg (finish x)

/-- But for a small chance the maps are inverse and the challenges uniform, and there are at most F times as many slots as keys. -/
structure Fits (D : Dist (Maps J)) (F : Rat) : Prop where
  law : ∀ g, Test g → (unifT (Key → Ball)).E g ≤
    D.E (fun m => if Inverse m.1 m.2 then g (fun k => (m.1 k).1) else 0) + 1 / 2 ^ 528
  size : (FinSum.card (Slot J) : Rat) ≤ F * FinSum.card Key
end MlDsa.Target
