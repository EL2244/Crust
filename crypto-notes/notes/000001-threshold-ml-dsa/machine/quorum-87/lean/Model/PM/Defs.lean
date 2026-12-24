import Model.PM.End
import Model.PM.Sis
import Model.PW.Cells
/-! The ends and the solvers of the strong form. -/
namespace E2E.PM
open Lean.Grind MM Fields Classical Skel Skel.U PF2
open Lighter (CallS AnsS Vq Got Ph PS Pos Played ysLaw plant takeAll)
open Lighter.Layer (hashAll stock)
open Sig.Encode (sigC IsBytes w1Encode)
open Sig.Assemble (coef ofInts matVec)

/-- A string as a list of signatures. -/
def cutS (σ : Bytes) : List Bytes := tab (σ.length / 4627) fun i => (σ.drop (4627 * i)).take 4627
noncomputable def allV (E : Env) (k : Key) (M : Bytes) : List Bytes → Prog Bytes Y Bool
  | [] => .ret true
  | σ :: l => (verifyProg E k M σ).bind fun b => (allV E k M l).map (b && ·)
def Shaped (l : Nat) (σ : Bytes) : Prop := IsBytes σ ∧ (cutS σ).Nodup ∧ cutS σ ≠ [] ∧ (cutS σ).length ≤ l
/-- At most l distinct signatures, more than requests were launched. -/
noncomputable def many (l : Nat) : End :=
  ⟨fun σ => (cutS σ).length, fun E k M σ => if Shaped l σ then allV E k M (cutS σ) else .ret false, 3 * l⟩
/-- Two signatures with one c̃. -/
noncomputable def single : End :=
  ⟨fun _ => 0, fun E k M σ => if Shaped 2 σ ∧ ∃ a b, cutS σ = [a, b] ∧ sigC a = sigC b then allV E k M (cutS σ) else .ret false, 6⟩

/-! ### One layer of records. Only an accepting record at a live position is written over H. -/
structure Plant where
  μ : Y
  w : Vq
  d : Y
  ys : List Y
/-- Where values come from: at a new point, for a rejecting record at a live position, and at the other positions. -/
structure Src (Q A : Type) : Type 1 where
  hash : Bytes → Prog Q A Y
  fill : Nat → Prog Q A Unit
  live : Nat × Nat → List Y → List Bytes → Prog Q A (List Y)
  other : List Bytes → Prog Q A (List Y)
def srcH : Src Bytes Y := ⟨askH, fun _ => .ret (), fun _ _ => hashAll, hashAll⟩
abbrev SM := PS Got Ph × List Plant
def sM0 : SM := (.init, [])
def rawOf : Lighter.Rec → Got | .fresh ys w v o => ⟨w, ys, v, o⟩ | _ => ⟨fun _ => 0, [], (0, 0), none⟩
section
variable {Q A : Type} (S : Src Q A) (sb : Lighter.Ball) (M : Mat)
noncomputable def playM (μ : Y) : Bool → Nat → List (Pos × Got) → Table Bytes Y → Prog Q A (Played × List Plant)
  | _, _, [], τ => .ret (⟨[], τ, true, [], none, []⟩, [])
  | live, j, (p, g) :: l, τ => .coin (unifT Y) fun d =>
    let w : Vq := fun i => g.w i + p.2.2 i; let pts := KL.pointsAt M μ w d; let acc := live && g.o.isSome
    if pts.any fun x => (look τ x).isSome then Prog.fail else
    (if acc then .ret g.ys else if live then S.live (p.1, p.2.1) g.ys pts else S.other pts).bind fun ys =>
      .coin (if live then .pure g.v else unifP.bind fun v => unifP.map (v, ·)) fun v => let pr := (KL.select sb ys).isSome
        (playM μ (live && g.o.isNone && pr) (j + 1) l (plant pts ys τ)).map fun r =>
          (⟨d :: r.1.ds, r.1.tbl, pr && r.1.ok, v :: r.1.v, if acc then g.o.map (j, ·) else r.1.o,
            if live then r.1.back else ((p.1, p.2.1), g) :: r.1.back⟩, if acc then ⟨μ, w, d, ys⟩ :: r.2 else r.2)
/-- Two of the values give one challenge. -/
def Twice (ys : List Y) : Prop := ¬ (ys.map (KL.chal sb)).Nodup
/-- ka is the first answer of Key, D the laws of the records. With cut, a block with such values ends the run. -/
noncomputable def srv (cut : Bool) (ka : Lighter.Ans) (D : Lighter.Laws) (s : SM) : CallS → Prog Q A (AnsS × SM)
  | .base (.hash x) => match look s.1.low.tbl x with
    | some v => .ret (.base (.y v), s)
    | none => (S.hash x).map fun v => (.base (.y v), { s.1 with low := { s.1.low with tbl := (x, v) :: s.1.low.tbl } }, s.2)
  | .base .key => .ret (if s.1.low.stage = 0 then (.base ka, { s.1 with low := { s.1.low with stage := 1 } }, s.2) else (.base .no, s))
  | .base (.convert V) => if s.1.low.stage = 1 then
      .coin (D.conv V) fun m => .ret (.base (.ints m), { s.1 with low := { s.1.low with stage := 2 } }, s.2) else .ret (.base .no, s)
  | .base (.sample row f xa _) => match KL.rows[row]? with
    | some R => if 1 ≤ f ∧ f ≤ 63 then .coin (D.smp R f xa fun _ => false) fun b => let gs := tab 32 fun a => rawOf (b a)
        if cut ∧ ∃ g ∈ gs, Twice sb g.ys then Prog.fail else (S.fill s.1.blocks).map fun _ => ((stock s.1 gs).1, (stock s.1 gs).2, s.2)
      else .ret (.base .no, s)
    | none => .ret (.base .no, s)
  | .phase μ l => match takeAll (l.map fun p => (p.1, p.2.1)) s.1.pool with
    | some (gs, pool) => if 1 ≤ l.length ∧ l.length ≤ 20 then (playM S sb M μ true 0 (l.zip gs) s.1.low.tbl).map fun r =>
        (.offsets r.1.ds, ⟨{ s.1.low with tbl := r.1.tbl }, s.1.blocks, pool,
          s.1.phases ++ [if r.1.ok then .fixed r.1.v r.1.o r.1.back else .done]⟩, r.2 ++ s.2) else .ret (.base .no, s)
    | none => .ret (.base .no, s)
  | q => .coin (KL.inner sb M s.1 q) fun r => .ret (r.1, r.2, s.2)
end

/-! ### From signatures to solutions. -/
/-- The offset ν as a flat vector. -/
def offV (ν n : Nat) : Int := if n = ν % 256 then (if ν % 512 < 256 then 1 else -1) else if n = 256 + ν / 512 then 1 else 0
/-- The difference of two signatures at the offsets ν, ν' of one position; e is what is left, centred modulo q. -/
noncomputable def sisOf (E : Env) (k : Key) (σ σ' : Bytes) (ν ν' : Nat) : Sis :=
  let z := fun n => sigFlat σ n - sigFlat σ' n - offV ν n + offV ν' n; let c := (E.sib (sigC σ) - E.sib (sigC σ')).coeff
  ⟨z, c, fun n => Sig.cmod (coef (ofInts c * polyQ (k.t.getD · 0) 0 (n / 256) - matVec (E.xa k.ρ) (polysQ z) (n / 256)) (n % 256)) 8380417⟩
/-- The commitment with its late shift d. -/
def Plant.at (M : Mat) (p : Plant) : Vq := fun i => p.w i + if i < KL.k then KL.mul M (polysQ (Lighter.dvec p.d)) i else 0
/-- The written points, each with the number of its list and its offset. -/
noncomputable def tags (M : Mat) (pl : List Plant) : Table Bytes (Nat × Nat) :=
  pl.zipIdx.flatMap fun p => (KL.rank M (p.1.at M)).map fun ν => (bytesOf p.1.μ ++ KL.enc (KL.cand M (p.1.at M) ν), p.2, ν)
/-- The first two entries with one number. -/
def meet {α : Type} (old : Table Nat α) : List (Nat × α) → Option (α × α)
  | [] => none
  | x :: l => match look old x.1 with | some y => some (y, x.2) | none => meet (x :: old) l
noncomputable def pickM (E : Env) (k : Key) (μ : Y) (l : List Bytes) (pl : List Plant) : Sol ⊕ Sis :=
  let w1 := fun σ => (sigW1 E k σ).getD fun _ _ => 0; let τ := tags (cutA (E.xa k.ρ)) pl
  let tg := l.map fun σ => (σ, look τ (bytesOf μ ++ w1Encode (w1 σ)))
  match tg.find? (·.2 = none) with
  | some x => .inl (solOf E k x.1 (w1 x.1) μ)
  | none => .inr (((meet [] (tg.map fun x => ((x.2.getD (0, 0)).1, x.1, (x.2.getD (0, 0)).2))).map fun r =>
      sisOf E k r.1.1 r.2.1 r.1.2 r.2.2).getD ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩)

/-! ### The solver for many. -/
abbrev ForgerM := Sb → Mat → FB2 (Sol ⊕ Sis)
section
variable (H : AnaL) (E : Env) (ρ : Rho) (sd : Nat → Nat) (m : Nat → Int) (n : Nat)
noncomputable def srvT {Q A : Type} (S : Src Q A) (cut : Bool) (t : List Fq) : SM → CallS → Prog Q A (AnsS × SM) :=
  srv S E.sib (cutA (E.xa ρ)) cut (.key sd (fun _ => 0) m) (KL.simLaws E.sib (cutA (E.xa ρ)) H.ana.toSims (vq (t.getD · 0)))
/-- t is asked for at the shift. -/
noncomputable def funM (s : Option (List Fq) × SW × SM) (q : Q2) : FB2 (A2 × Option (List Fq) × SW × SM) :=
  let go := fun (ot : Option (List Fq)) => (liftB ((funW (E.xa ρ) ρ (ot.getD []) n s.2.1 q).via (srvT H E ρ sd m srcH true (ot.getD [])) s.2.2)).map
    fun r => (r.1.1, ot, r.1.2, r.2)
  match s.1, q with
  | none, .kg (.shift e) => .ask (.inr (shiftOf (E.xa ρ) e)) fun a => match a with | .inr t => go (some t) | _ => Prog.fail
  | ot, _ => go ot
noncomputable def endM (t : List Fq) (e : Option (Nat → Fq)) (o : Sg) (s : SM) : Prog Bytes Y (Sol ⊕ Sis) :=
  match e with
  | some e => let k : Key := ⟨ρ, moveT (E.xa ρ) t e⟩
    ((upH (muProg k o.1)).via (srvT H E ρ sd m srcH true t) s).map fun r => pickM E k r.1 (cutS o.2) r.2.2
  | none => Prog.fail
noncomputable def bodyM (A : Adv2) : FB2 (Sol ⊕ Sis) :=
  (A.via (funM H E ρ sd m n) (none, sW0, sM0)).bind fun r => liftB (endM H E ρ sd m (r.2.1.getD []) r.2.2.1.2.2.2.e r.1 r.2.2.2)
end
noncomputable def koM (H : AnaL) (n : Nat) (A : Env → Adv2) : ForgerM := fun sb M =>
  .coin xaLaw fun xa => .coin (draws unifP 0 12) fun sd =>
    let ρ := FKey.rho ⟨fun _ => 0, sd⟩; let E := Env.plant ⟨xa, sb⟩ ρ M
    .coin H.ana.simW fun m => bodyM H E ρ sd m n (A E)
/-- **The forger for Q key generations.** -/
noncomputable def koAllM (H : AnaL) (n Q : Nat) (T : Nat → Env → Adv2) : ForgerM :=
  fun sb M => .coin (Dist.unif (List.range Q)) fun j => koM H n (T j) sb M
noncomputable def checkM (sb : Sb) (A : Mat) (t : List Fq) : Sol ⊕ Sis → Prog Bytes Y Bool
  | .inl x => solCheck sb A t x
  | .inr x => .ret (decide (x.Ok sisWide A t))
noncomputable def shiftedM (B : ForgerM) (sb : Sb) (A : Mat) (t : List Fq) : Prog Bytes Y Bool :=
  ((B sb A).via (feed fun _ => t) none).bind fun r => checkM sb A (addL t (r.2.getD [])) r.1
noncomputable def succKM (B : ForgerM) : Rat :=
  (unifT Sb).E fun sb => matLaw.E fun A => keyLaw.E fun s => ((shiftedM B sb A (tOf A s)).out sysH).Pr id
/-- **The distinguisher** for MLWE and **the solvers** for SelfTargetMSIS and MSIS. -/
noncomputable def distM (B : ForgerM) (A : Mat) (t : List Fq) : Dist Bool := (unifT Sb).bind fun sb => (shiftedM B sb A t).out sysH
def solveM (B : ForgerM) (sb : Sb) (A : Mat) (t : List Fq) : Prog Bytes Y Sol :=
  ((B sb A).via (feed (subL t)) none).bind fun r => match r.1 with | .inl x => .ret x | .inr _ => Prog.fail
noncomputable def sisM (B : ForgerM) (A : Mat) (t : List Fq) : Dist Sis := (unifT Sb).bind fun sb =>
  (((B sb A).via (feed (subL t)) none).bind fun r => match r.1 with | .inr x => .ret x | .inl _ => Prog.fail).out sysH
noncomputable def hardM (B : ForgerM) : Rat := advMLWE (distM B) + succSTM (solveM B) + succSIS sisWide (sisM B)

/-! ### The solver for single. It plants A and draws the key itself. -/
noncomputable def sisOne (n Q : Nat) (T : Nat → Env → Adv2) (M : Mat) (_ : List Fq) : Dist Sis :=
  (Dist.unif (List.range Q)).bind fun j => envLaw.bind fun E₀ => fkey.bind fun k => let E := E₀.plant k.rho M
    ((pool n).realGame (((T j E).via (fun3 E k n) ({}, {}, [])).map fun r =>
      sisOf E ⟨k.rho, []⟩ ((cutS r.1.2).getD 0 []) ((cutS r.1.2).getD 1 []) 0 0)).out sysH

end E2E.PM
