import Model.AW.Share
/-! Rows, keys and strings on own late tables. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel Skel.U PF2 PW
attribute [local instance] Semiring.natCast Ring.intCast

def prv (V : Views) (H : List Id) (t : Ix → FP) (i : Id) : Sec := (V.a i).add ⟨privAt (rdS t (.inl ())) H i, fun _ => 0⟩
/-- A string: batch, items, owner, number. -/
abbrev Str := Nat × List Nat × Id × Nat
structure Bat where
  B : HBat
  m : Nat
  d : Vec
  V : Views
structure SE where
  bats : List HBat := []
  rd : Nat → Option Bat := fun _ => none
  C : Nat → List Id := fun _ => []
  ns : Nat := 0
  dat : Table (Nat × List Nat) Data := []
  /-- own H on Lk, and the coins of closed strings of parties that are not corrupted -/
  tb : Table Bytes Y := []
  shut : Table Str (List Y) := []
abbrev Ob2 := List FP × List (Ix → FP)
abbrev EP (N : Nat) (α : Type) := Prog (QS JL ⊕ (((Lt N → Bool) × Nat) × (Lt N → Ob2))) (AS ⊕ Ob2) α
section
variable {N : Nat} (s : SE)
def down {α : Type} (q : QS JL) (f : AS → EP N α) : EP N α := .ask (.inl q) fun a => match a with | .inl y => f y | _ => Prog.fail
/-- An observation o; h is a hit of weight n, which only the proof reads. -/
noncomputable def spy {α : Type} (h : Lt N → Prop) (n : Nat) (o : Lt N → Ob2) (f : Ob2 → EP N α) : EP N α :=
  .ask (.inr ((fun t => decide (h t), n), o)) fun a => match a with | .inr y => f y | _ => Prog.fail
noncomputable def read {α : Type} (o : Lt N → List FP) (f : List FP → EP N α) : EP N α := spy (fun _ => False) 0 (fun t => (o t, [])) fun y => f y.1
def SE.prv (lt : Lt N) (b : Nat) (i : Id) : Sec := ((s.rd b).map fun r => AW.prv r.V r.B.H (ltAt lt b) i).getD .zero
def SE.key (lt : Lt N) (σ : Str) : List FP := keyO (s.prv lt σ.1 σ.2.2.1) (phNo σ.2.1) (pos σ.2.2.2) (PW.sgn σ.2.2.2)
def Hit (lt : Lt N) (x : Bytes) (σ : Str) : Prop := x ∈ usePts σ.2.2.2 (s.key lt σ)
noncomputable def own (x : Bytes) : EP N (Y × SE) :=
  spy (fun lt => ∃ e ∈ s.shut, Hit s lt x e.1) s.shut.length (fun _ => ([], [])) fun _ =>
    .coin (lazy (univ Y) s.tb x) fun r => .ret (r.1, { s with tb := r.2 })
noncomputable def ownAll : List Bytes → SE → EP N (List Y × SE)
  | [], s => .ret ([], s)
  | x :: l, s => (own s x).bind fun r => (ownAll l r.2).map fun z => (r.1 :: z.1, z.2)
def Data.Open (y : Data) (u : Nat) : Prop := cf (sOf y.js (pos u)) u = 0
/-- The text of string u on the share z and the part v. -/
def textOf (u : Nat) (z : List Fq) (v : List FP) : Bytes := if u < 6 then encRespText z else List.replicate 64 0 ++ packP v
noncomputable def str (r : Bat) (y : Data) (σ : Str) : EP N (AS × SE) :=
  let i := σ.2.2.1; let u := σ.2.2.2; let G := r.V.partySlot r.B i; let p := phNo σ.2.1
  let n := (textOf u (tab 1792 fun _ => 0) (partAt G .zero p 0 0)).length
  let out := fun (c : List Y) (s : SE) => (.ret (.a (.bytes (xorY (List.replicate n 0) c)), s) : EP N _)
  if y.Open u then read (s.key · σ) fun k => read (fun lt => partAt G (s.prv lt σ.1 i) p (u - 5) (y.x (u - 5) i)) fun v =>
    let t := textOf u (y.z i) v
    (ownAll ((usePts u k).take ((t.length + 63) / 64)) s).map fun z => (.a (.bytes (xorY t z.1)), z.2)
  else match look s.shut σ with
    | some c => out c s
    | none => spy (fun lt => (∃ e ∈ s.tb, Hit s lt e.1 σ) ∨ ∃ e ∈ s.shut, e.1.2.2.2 = u ∧ s.key lt e.1 = s.key lt σ) (s.tb.length + s.shut.length)
        (fun _ => ([], [])) fun _ => .coin (iid (unifT Y) ((n + 63) / 64)) fun c => out c { s with shut := (σ, c) :: s.shut }
noncomputable def late (r : Bat) (b : Nat) (y : Data) (i : Id) : Job → EP N (AS × SE)
  | .part I j => str s r y (b, I, i, j + 5)
  | .encResp I g => str s r y (b, I, i, g)
  | .key I g x => if y.Open g then read (s.key · (b, I, i, g)) fun k =>
        if x = k then down (.job b i (.back I g)) fun _ => .ret (.a (keyAns true), s) else .ret (.a (keyAns false), s)
      else spy (fun lt => x = s.key lt (b, I, i, g)) 1 (fun _ => ([], [])) fun _ => .ret (.a (keyAns false), s)
  | .chk I j ys =>
    let l := (r.V.partySlot r.B i).peers.zipIdx; let ok := fun lt (x : Id × Nat) => TermOk (s.prv lt b i) (phNo I) j x.1 (slot11 ys x.2)
    let odd := fun x : Id × Nat => x.1 ∉ s.C r.m ∧ sOf y.js j / 3 = j ∧ (slot11 ys x.2).headD 0 ≠ y.x j x.1
    spy (fun lt => ∃ x ∈ l, odd x ∧ ok lt x) 128 (fun lt => (l.map fun x => if ¬ odd x ∧ ok lt x then 0 else 1, [])) fun o => .ret (.a (.vec ⟨o.1, []⟩), s)
  | w => read (fun lt => partAt (r.V.partySlot r.B i) (s.prv lt b i) (phNo w.codes) 0 (y.x 0 i)) fun v => .ret (.a (.vec ⟨v, []⟩), s)
/-- The values of H under which the coins c open to the text t. -/
def under' (t : Bytes) (c : List Y) : List Y := c.zipIdx.map fun y n => Fin.ofNat 256 ((y.1 n).val ^^^ t.getD (64 * y.2 + n) 0)
/-- The points of a closed string of the party that is corrupted, from its shares o, l and its late values t. -/
noncomputable def written (o : Sec) (l : Nat → Sec) (t : List (Ix → FP)) (e : Str × List Y) : Table Bytes Y :=
  let b := e.1.1; let I := e.1.2.1; let i := e.1.2.2.1; let u := e.1.2.2.2
  match s.rd b, look s.dat (b, I) with
  | some r, some y => let v := prv r.V r.B.H (t.getD b fun _ => 0) i
    (usePts u (keyO v (phNo I) (pos u) (PW.sgn u))).zip (under' (textOf u
      (zShare (l b) (stored (kindOf r.m) o r.d).sec ((nonces I).getD (u / 2) 0) (y.cs.getD u 0))
      (partAt (r.V.partySlot r.B i) v (phNo I) (u - 5) (bOf (y.L.map (bShare (l b))) (u - 5)))) e.2)
  | _, _ => []
noncomputable def eta : QS Job → EP N (AS × SE)
  | .hash x => if Lk x then (own s x).map fun r => (.a (.y r.1), r.2) else down (.hash x) fun a => .ret (a, s)
  | .kg q => down (.kg q) fun a => .ret (a, s)
  | .share f C a => down (.share f C a) fun a => .ret (a, { s with C := E2E.upd s.C s.ns C, ns := s.ns + 1 })
  | .sample f H xk => down (.sample f H xk) fun a => .ret (a, { s with bats := s.bats ++ [pubB f H fun _ => 0] })
  | .ready b m d V => down (.ready b m d V) fun a => .ret (a, { s with rd := E2E.upd s.rd b ((s.bats[b]?).map fun B => ⟨B, m, d, V⟩) })
  | .lin b i w => down (.lin b i w) fun a => .ret (a, s)
  | .job b i (.psi I M) => down (.job b i (.psi I M)) fun a => .ret (a, s)
  | .job b i (.test I cs) => down (.job b i (.test I cs)) fun a => down (.job b i (.data I)) fun y => match y with
    | .data y => .ret (a, { s with dat := s.dat ++ [((b, I), y)] })
    | _ => Prog.fail
  | .job b i w => match s.rd b, look s.dat (b, w.codes) with
    | some r, some y => if i ∈ r.B.H ∧ i ∉ s.C r.m ∧ w.Late then late s r b y i w else Prog.fail
    | _, _ => Prog.fail
  | .corruption m i => down (.corruption m i) fun a => match a with
    | .opened o l _ =>
      let on := fun b => (s.rd b).map (·.m) = some m; let z := s.shut.partition fun e => on e.1.1 ∧ e.1.2.2.1 = i
      spy (fun _ => False) 0 (fun lt => ([], tab s.bats.length fun b => if on b then slice i (ltAt lt b) else fun _ => 0)) fun t =>
        .ret (.opened o l t.2, { s with tb := z.1.flatMap (written s o l t.2) ++ s.tb, shut := z.2, C := E2E.upd s.C m (i :: s.C m) })
    | _ => Prog.fail
/-- The table lt below eta. -/
def table (lt : Lt N) (_ : Unit) : QS JL ⊕ (((Lt N → Bool) × Nat) × (Lt N → Ob2)) → Prog (QS JL) AS ((AS ⊕ Ob2) × Unit)
  | .inl q => .ask q fun a => .ret (.inl a, ())
  | .inr q => .ret (.inr (q.2 lt), ())
end
noncomputable def etaOf {N : Nat} {α : Type} (lt : Lt N) (A : AdvS Job α) : AdvS JL α := ((A.via eta {}).via (table lt) ()).map (·.1.1)
/-- **The adversary against fun3, and the forger.** -/
noncomputable def twoS {α : Type} (N : Nat) (E : Env) (A : AdvS Job α) : Prog Q2 A2 α := dealt N E (.coin (unifT (Lt N)) (etaOf · A))
end E2E.AW
