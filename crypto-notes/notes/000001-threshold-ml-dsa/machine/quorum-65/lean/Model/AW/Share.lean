import Model.AW.Fun
import Model.AW.Orbit
/-! The dealer of shares over the functionality with challenges. -/
namespace E2E.AW
open Lean.Grind MM Fields Classical Skel Skel.U PF2 PW
attribute [local instance] Semiring.natCast Ring.intCast

inductive Lin | w (x : What) | bit (L : List (Nat × FP)) (j : Nat) | zed (a : Nat) (c : Sig.NP Int)
noncomputable def Lin.ev (E : Env) (o key : Sec) : Lin → Vec
  | .w x => form E o key x
  | .bit L j => ⟨[bOf (L.map (bShare o)) j], []⟩
  | .zed a c => ⟨[], zShare o key a c⟩
structure Ph where
  b : Nat
  I : List Nat
  ψ : List FP
  y : Option (Ch × List FP × Option Nat × List Fq) := none
/-- sd, t, the answer of Convert; families, whose visible parts take up the fake values; batches with their commitments; phases. -/
structure SL where
  sd : Nat → Nat := fun _ => 0
  t : List Fq := []
  d2 : List (List Int) × (Nat → Int) := ([], fun _ => 0)
  shs : List Fam := []
  C : Nat → List Id := fun _ => []
  bats : List (HBat × List Fq) := []
  rd : Nat → Option (Nat × Vec × Views) := fun _ => none
  phs : List Ph := []
noncomputable def SL.at (s : SL) (b : Nat) (I : List Nat) : Option (Ph × Nat) := s.phs.zipIdx.find? fun x => x.1.b = b ∧ x.1.I = I
def SL.fam (s : SL) : Bool × Nat → Option Fam
  | (false, m) => s.shs[m]?
  | (true, b) => (s.bats[b]?).bind fun B => (s.rd b).map fun x => famB B.1.f x.1 x.2.2
abbrev Ob := (Id → List Vec) × (Bool × Nat → Sec)
abbrev Hid := FKey × (Nat → Int) × List HBat
abbrev SP (N : Nat) (α : Type) := Prog ((Q2 ⊕ Unit) ⊕ ((Us N → Us N) × (Us N → Ob))) ((A2 ⊕ Hid) ⊕ Ob) α
section
variable {N : Nat} (E : Env) (s : SL)
def SL.vis (u : Us N) (x : Bool × Nat) (j : Id) : Sec := ((s.fam x).map (·.vis u x j)).getD .zero
def SL.key (u : Us N) (x : Bool × Nat) (j : Id) : Sec :=
  if x.1 then ((s.rd x.2).map fun r => (stored (kindOf r.1) (s.vis u (false, r.1) j) r.2.1).sec).getD .zero else .zero
def SL.on (x : Bool × Nat) (m : Nat) : Bool := (s.fam x).map (·.m) = some m
/-- The forms l on the visible shares of family x, and the visible shares of i on sharing m. -/
noncomputable def SL.see (x : Bool × Nat) (l : List Lin) (u : Us N) : Ob := (fun j => l.map (Lin.ev E (s.vis u x j) (s.key u x j)), fun _ => .zero)
def SL.show (m : Nat) (i : Id) (u : Us N) : Ob := (fun _ => [], fun x => if s.on x m then s.vis u x i else .zero)
def ask2 {α : Type} (q : Q2) (f : A2 → SP N α) : SP N α := .ask (.inl (.inl q)) fun a => match a with | .inl (.inl y) => f y | _ => Prog.fail
def askO {α : Type} (mv : Us N → Us N) (o : Us N → Ob) (f : Ob → SP N α) : SP N α :=
  .ask (.inr (mv, o)) fun a => match a with | .inr y => f y | _ => Prog.fail
/-- Values that give all openings so far, with key, nonces, u' and s-hat at 0. -/
def fakeK : Sec :=
  let x : Nat → Fq := fun n => if 1280 ≤ n then s.t.getD (n - 1280) 0 else 0
  ⟨fun n => if 4494 ≤ n ∧ n < 4580 then (s.d2.2 (n - 4494) : FP) else 0,
   fun n => if n < 2816 then x n else if n < 2902 then (s.d2.2 (n - 2816) : Fq) - rowV s.d2.1 x (n - 2816) else 0⟩
/-- Challenges of batch b that were tested: nonce, side, v, and the response if the challenge has opened. -/
def SL.chalIxs (b : Nat) (V : Views) : List (Nat × Nat × FP × Option (List Fq)) := (s.phs.filter (·.b = b)).flatMap fun φ => match φ.y with
  | some (cs, v, js, z) => (V.rows φ.I cs).zipIdx.map fun x => (x.1.1, x.1.2.1, v.getD x.2 0, if js = some x.2 then some z else none)
  | none => []
noncomputable def cell1 (v : FP) : Option Nat := (List.range 122).find? fun j => decide (rowL.Admits v.val (2 ^ 27 * j : Nat))
noncomputable def fakeB (b : Nat) (ws : List Fq) (V : Views) : Sec :=
  let z := fun a m => ((((s.chalIxs b V).find? fun g => g.1 = a ∧ g.2.2.2.isSome).bind (·.2.2.2)).getD []).getD m 0
  ⟨fun n => if xb ≤ n then (((s.phs.find? fun φ => φ.b = b ∧ phNo φ.I = (n - xb) / 8192).map (·.ψ)).getD []).getD ((n - xb) % 8192) 0 else
      match (s.chalIxs b V).find? fun g => side g.2.1 ≤ n ∧ n < side g.2.1 + 123 with
      | some g => if n = side g.2.1 then g.2.2.1 else if g.2.2.2.isSome ∧ cell1 g.2.2.1 = some (n - side g.2.1 - 1) then 1 else 0
      | none => 0,
   fun n => let a := n / 2816; let m := n % 2816
     if 32 ≤ a then 0 else if m < 1280 then z a m else ws.getD (1536 * a + (m - 1280)) 0 -
       (Sig.Assemble.matVec (E.xa (FKey.rho ⟨fun _ => 0, s.sd⟩)) (polyQ (z a) 0) ((m - 1280) / 256)).coeff ((m - 1280) % 256)⟩
noncomputable def SL.fake : Bool × Nat → Sec
  | (false, m) => if m = 0 then fakeK s else .zero
  | (true, b) => match s.bats[b]?, s.rd b with | some B, some r => fakeB E s b B.2 r.2.2 | _, _ => .zero
def SL.hid (h : Hid) : Bool × Nat → Sec
  | (false, m) => if m = 0 then PB.hidK h.1 h.2.1 else PB.hk h.1
  | (true, b) => match h.2.2[b]?, s.rd b with | some B, some r => PB.hidB h.1 B.f B.K r.2.2.live r.2.2.ins B.xk B.d | _, _ => .zero
/-- y times l_C - l_{C+i} at place j. -/
def drop (y : Sec) (C : List Id) (i j : Id) : Sec := (y.at C j).sub (y.at (i :: C) j)
noncomputable def SL.corruption (m : Nat) (i : Id) : SL := { s with
  shs := s.shs.zipIdx.map fun F => if F.2 = m then { F.1 with a := fun j => (F.1.a j).add (drop (s.fake E (false, m)) (s.C m) i j) } else F.1
  rd := fun b => (s.rd b).map fun r => if r.1 = m then
    (r.1, r.2.1, { r.2.2 with a := fun j => (r.2.2.a j).add (drop (s.fake E (true, b)) (s.C m) i j) }) else r
  C := E2E.upd s.C m (i :: s.C m) }
/-- The move of the proof: coefficients of y X l_D(X) / pt i, D the places that were corrupted after the family was fixed. -/
noncomputable def coef {F : Type} [Field F] (pt : Id → F) (D : List Id) : Nat → F := choose (ell_isPoly pt D).exists_coeffs
noncomputable def cutC {F : Type} [Field F] (pt : Id → F) (D : List Id) (i : Id) (r : Nat) : F := if r ≤ D.length then coef pt D r * (pt i)⁻¹ else 0
noncomputable def shiftU (y : Bool × Nat → Sec) (D : Bool × Nat → List Id) (i : Id) (u : Us N) : Us N := fun x r =>
  (fun n => (u x r).1 n + (y (x.1, x.2)).p n * cutC ptP (D (x.1, x.2)) i r, fun n => (u x r).2 n + (y (x.1, x.2)).q n * cutC ptQ (D (x.1, x.2)) i r)
def SL.since (m : Nat) (x : Bool × Nat) : List Id := (s.C m).take ((s.C m).length - (((s.fam x).map (·.C0)).getD []).length)
noncomputable def SL.gap (h : Hid) (m : Nat) (x : Bool × Nat) : Sec := if s.on x m then (s.hid h x).sub (s.fake E x) else .zero
def val (ws : List Fq) : What → Vec
  | .tz .. => ⟨[], s.t⟩
  | .tee _ => ⟨[0, 0] ++ tab 86 fun l => (s.d2.2 l : FP), tab 86 fun l => (s.d2.2 l : Fq)⟩
  | .load .. => ⟨tab 2816 fun _ => 0, ws⟩
  | _ => ⟨tab 12 fun _ => 0, []⟩
noncomputable def one (x : Bool × Nat) (m : Nat) (i : Id) (w : What) (v : Vec) : SP N (AS × SL) :=
  askO id (s.see E x [.w w]) fun o => .ret (.a (.vec (((o.1 i).headD .nil).plus v (s.C m) i)), s)
def forms (I : List Nat) (cs : Ch) (L : List (Nat × FP)) (js : Option Nat) : List Lin :=
  tab 3 (fun j => .bit (if sOf js j / 3 = j then L else []) j) ++ js.toList.map fun g => .zed ((nonces I).getD (g / 2) 0) (cs.getD g 0)
noncomputable def jobS (b m : Nat) (B : HBat) (V : Views) (i : Id) : JL → SP N (AS × SL)
  | .psi I M => match s.at b I with
    | some (φ, _) => one E s (true, b) m i (.psi I M) ⟨φ.ψ, []⟩
    | none => ask2 (.psi b I M V.kn ((V.vt.drop (3 * phNo I)).take (nonces I).length)) fun a => match a with
      | .p ψ => one E { s with phs := s.phs ++ [{ b := b, I := I, ψ := ψ }] } (true, b) m i (.psi I M) ⟨ψ, []⟩
      | _ => Prog.fail
  | .test I cs => match s.at b I with
    | some (φ, u) => ask2 (.chalIx b I) fun a => match a with
      | .terms v js z => one E { s with phs := s.phs.set u { φ with y := some (cs, v, js, z) } } (true, b) m i
          (.v (tab 2816 fun n => (B.d.sh n : FP)) I (V.rows I cs)) ⟨v, []⟩
      | _ => Prog.fail
    | none => Prog.fail
  | .data I => match (s.at b I).bind (·.1.y) with
    | some (cs, v, js, z) => let L := ((V.rows I cs).map (·.2.1)).zip v
      askO id (s.see E (true, b) (forms I cs L js)) fun o => .ret (.data ⟨cs, L, js,
        fun j k => if sOf js j / 3 = j then ((o.1 k).getD j .nil).p.headD 0 + cOf (sOf js j) * ell ptP (s.C m) (ptP k) else 0,
        fun k => (((o.1 k).getD 3 .nil).plus ⟨[], z⟩ (s.C m) k).q⟩, s)
    | none => Prog.fail
  | .back I g => ask2 (.key b I g) fun _ => .ret (.a (.vec .nil), s)
noncomputable def shareS : QS JL → SP N (AS × SL)
  | .hash x => ask2 (.hash x) fun a => match a with | .y y => .ret (.a (.y y), s) | _ => Prog.fail
  | .kg q => ask2 (.kg q) fun a => match a with
    | .kg x => .ret (.a (.kg x), match q, x with
      | _, .masked _ sd => { s with sd := sd } | _, .t t => { s with t := t } | .tie V, .ints d => { s with d2 := (V, d) } | _, _ => s)
    | _ => Prog.fail
  | .share f C a => .ret (.a (.vec .nil),
      { s with shs := s.shs ++ [⟨f, C, mskS (s.shs.length = 0), a, s.shs.length⟩], C := E2E.upd s.C s.shs.length C })
  | .sample f H xk => ask2 (.sample f 32 H xk) fun a => match a with
    | .drawn sh w => .ret (.a (.drawn sh w), { s with bats := s.bats ++ [(pubB f H sh, w)] })
    | _ => Prog.fail
  | .ready b m d V => .ret (.a (.vec .nil), { s with rd := E2E.upd s.rd b (some (m, d, V)) })
  | .lin none i w => one E s (false, 0) 0 i w (val s [] w)
  | .lin (some b) i w => match s.bats[b]?, s.rd b with
    | some B, some r => one E s (true, b) r.1 i w (val s B.2 w)
    | _, _ => Prog.fail
  | .job b i w => match s.bats[b]?, s.rd b with
    | some B, some r => jobS E s b r.1 B.1 r.2.2 i w
    | _, _ => Prog.fail
  | .corruption m i => .ask (.inl (.inr ())) fun a => match a with
    | .inl (.inr h) => askO (shiftU (s.gap E h m) (s.since m) i) ((s.corruption E m i).show m i) fun o =>
        .ret (.opened (o.2 (false, m)) (fun b => low (o.2 (true, b))) (s.bats.map fun _ _ => 0), s.corruption E m i)
    | _ => Prog.fail
end
/-- In the reduction nothing leaks and nothing moves. -/
def plain {N : Nat} (u : Us N) (_ : Unit) : (Q2 ⊕ Unit) ⊕ ((Us N → Us N) × (Us N → Ob)) → Prog Q2 A2 (((A2 ⊕ Hid) ⊕ Ob) × Unit)
  | .inl (.inl q) => .ask q fun a => .ret (.inl (.inl a), ())
  | .inl (.inr _) => .ret (.inl (.inr (⟨fun _ => 0, fun _ => 0⟩, fun _ => 0, [])), ())
  | .inr q => .ret (.inr (q.2 u), ())
noncomputable def dealt {α : Type} (N : Nat) (E : Env) (A : AdvS JL α) : Prog Q2 A2 α :=
  .coin (unifT (Us N)) fun u => ((A.via (shareS E) {}).via (plain u) ()).map (·.1.1)

end E2E.AW
