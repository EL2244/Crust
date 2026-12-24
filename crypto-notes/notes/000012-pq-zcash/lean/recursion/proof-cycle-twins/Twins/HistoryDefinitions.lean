import Twins.LedgerDefinitions
/-! # History proofs in their own format. Definitions only. -/
open Classical
noncomputable section
namespace LazyTwins
/-- tags, bodies (chaining value and block, fillers included), statements, columns, tables -/
structure HTy where (K B X Co W : Type)
variable {T : Ty} {U : HTy}
/-- statement, bodies of the steps (newest first), bodies along each opened route, the hint v0 -/
structure HNode (T : Ty) (U : HTy) where (x : U.X) (bs : List U.B) (ops : ℕ × List U.K → List U.B) (v0 : T.F)
abbrev HA (T : Ty) (U : HTy) := Option T.Rec × (List U.K → U.Co)
abbrev HTr (T : Ty) (U : HTy) := List (U.B × HA T U × T.V)
abbrev HCt (T : Ty) (U : HTy) := List (U.B × T.V)
structure HSys (T : Ty) (U : HTy) where
  /-- the cell of a body under a tag; the one digest that it holds for another tag; tags of steps -/
  (enc : U.K → U.B → Option T.C) (rank : U.K → ℕ) (wn : U.K → U.B → U.K → Option T.G) (stp : ℕ → U.K) (len : ℕ)
  /-- full twins: the step that absorbs λ (none: light twin, no record), λ, the id of the format -/
  (ls : Option ℕ) (lam : U.B → T.G) (hid : T.Id)
  /-- queries (step, route of tags), columns, decision (start constant and statement are tested here) -/
  (qs : HCt T U → List (ℕ × List U.K)) (colOf : List U.K → List U.B → U.Co) (col0 : U.Co)
  (dec : U.X → HCt T U → List U.Co → T.F → Prop) (xi : HCt T U → T.Pt)
  (bad : HTr T U → U.B → HA T U → T.V → Prop) (Ext : HTr T U → U.W) (valid : U.X → U.W → Prop) (Lam : U.W → T.Rec)
  /-- the history proofs that a table holds, and their links in its record -/
  (hist : T.Id → T.W → List (HNode T U)) (links : T.Id → T.Rec → List (Link T))
namespace HSys
open Sys
variable (H : HSys T U) (S : Sys T)
def parse (c : T.C) : Option (U.K × U.B) := if h : ∃ e : U.K × U.B, H.enc e.1 e.2 = some c then some h.choose else none
def find : L T → U.K × T.G → Option (U.B × T.V)
  | [], _ => none
  | (c, v) :: D, x => if (H.parse c).map (·.1) = some x.1 ∧ S.dg v = x.2 then (H.parse c).map (·.2, v) else find D x
def rcd (D : L T) (g : T.G) : Option T.Rec :=
  match S.find D (.rcd, g) with | some (.rcd i R, _) => if i = H.hid then some R else none | _ => none
/-- the bodies along a route of tags -/
def walk (D : L T) : U.K → U.B → List U.K → Option (List U.B)
  | _, _, [] => some []
  | k, b, j :: r => (H.wn k b j).bind fun g => (H.find S D (j, g)).bind fun e => (walk D j e.1 r).map (e.1 :: ·)
def side (D : L T) (n : ℕ) (b : U.B) : HA T U :=
  (if H.ls = some n then H.rcd S D (H.lam b) else none, fun r => ((H.walk S D (H.stp n) b r).map (H.colOf r)).getD H.col0)
/-- the rounds before step n with body b -/
def pre (D : L T) : ℕ → U.B → Option (HTr T U)
  | 0, _ => some []
  | n + 1, b => (H.wn (H.stp (n + 1)) b (H.stp n)).bind fun g => (H.find S D (H.stp n, g)).bind fun e =>
      (pre D n e.1).map ((e.1, H.side S D n e.1, e.2) :: ·)
/-- the one value that the older entry p bars for the cell c -/
def bar (c : T.C) (p : T.C × T.V) : Option T.G := (H.parse p.1).bind fun e => match H.parse c with
  | some e' => if e.1 = e'.1 then some (S.dg p.2) else H.wn e.1 e.2 e'.1
  | none => if S.cls c = .rcd ∧ H.ls.map H.stp = some e.1 then some (H.lam e.2) else none
def Clash (D : L T) (c : T.C) (v : T.V) : Prop := ∃ p ∈ D, H.bar S c p = some (S.dg v)
def BadCoin (D : L T) (c : T.C) (v : T.V) : Prop :=
  ∃ n b, H.parse c = some (H.stp n, b) ∧ ∃ t ∈ H.pre S D n b, H.bad t b (H.side S D n b) v
def Ev (D : L T) (c : T.C) (v : T.V) : Prop := H.Clash S D c v ∨ H.BadCoin S D c v
/-- cells of the format, and record cells in full twins -/
def size (D : L T) : ℕ := D.countP fun p => H.parse p.1 ≠ none ∨ (H.ls ≠ none ∧ S.cls p.1 = .rcd)
def ask (k : U.K) (b : U.B) : P T T.V := match H.enc k b with | some c => .call c .ret | none => .fail
def chain : List U.B → P T (HCt T U)
  | [] => .ret []
  | b :: bs => (chain bs).bind fun t =>
      (test (∀ r ∈ t.head?, H.wn (H.stp bs.length) b (H.stp (bs.length - 1)) = some (S.dg r.2))).bind fun _ =>
      (H.ask (H.stp bs.length) b).bind fun v => .ret ((b, v) :: t)
def down : U.K → U.B → List U.K → List U.B → P T Unit
  | _, _, [], [] => .ret ()
  | k, b, j :: r, e :: es => (H.ask j e).bind fun v => (test (H.wn k b j = some (S.dg v))).bind fun _ => down j e r es
  | _, _, _, _ => .fail
/-- **the verifier of a history proof** -/
def ver (c : HNode T U) : P T (HCt T U) :=
  (test (c.bs.length = H.len + 1)).bind fun _ => (H.chain S c.bs).bind fun t =>
  (each (fun q => match nth c.bs q.1 with | some b => H.down S (H.stp q.1) b q.2 (c.ops q) | none => .fail) (H.qs t)).bind fun _ =>
  (test (H.dec c.x t ((H.qs t).map fun q => H.colOf q.2 (c.ops q)) c.v0)).bind fun _ => .ret t
/-- its link (full twins) -/
def link (c : HNode T U) (t : HCt T U) : Option (Link T) :=
  (H.ls.bind (nth c.bs)).map fun b => ⟨H.hid, H.lam b, H.xi t, c.v0⟩
/-- **the extractor**: read from the last step and the log -/
def tab (D : L T) (c : HNode T U) : Option U.W := c.bs.head?.bind fun b => (run (get D) (H.ask (H.stp H.len) b)).bind fun v =>
  (H.pre S D H.len b).map fun t => H.Ext ((b, H.side S D H.len b, v) :: t)
def NoBad : HTr T U → Prop
  | [] => True
  | r :: t => ¬ H.bad t r.1 r.2.1 r.2.2 ∧ NoBad t
/-- the conditions on a format -/
structure Form : Prop where
  inj : ∀ k b k' b' c, H.enc k b = some c → H.enc k' b' = some c → (k, b) = (k', b')
  low : ∀ k b j g, H.wn k b j = some g → H.rank j < H.rank k
  stp : Function.Injective H.stp
  apart : ∀ k b c, H.enc k b = some c → S.cls c ≠ .rcd
  ls : ∀ n ∈ H.ls, n ≤ H.len
/-- soundness of the format, with its history clause -/
structure Sound : Prop extends H.Form S where
  HProof : ∀ x t v0, let ct := t.map fun r => (r.1, r.2.2); let R := (H.ls.bind (nth t)).bind (·.2.1.1)
    t.length = H.len + 1 → H.dec x ct ((H.qs ct).map fun q => ((nth t q.1).map (·.2.1.2 q.2)).getD H.col0) v0 →
    (H.ls ≠ none → R.map (S.ev · (H.xi ct)) = some v0) → H.NoBad t →
    H.valid x (H.Ext t) ∧ (H.ls ≠ none → R = some (H.Lam (H.Ext t)))
  HGates : ∀ (O : T.C → T.V) s W, (∀ p ∈ S.cst, O p.1 = p.2) → S.valid s W →
    (∀ q ∈ S.pairs s.id (S.Lam s.id W), S.ok q.2 (O q.1)) → ∃ out : HNode T U → HCt T U,
    (∀ c ∈ H.hist s.id W, run (on O (S.pairs s.id (S.Lam s.id W))) (H.ver S c) = some (out c)) ∧
    H.links s.id (S.Lam s.id W) = (H.hist s.id W).filterMap fun c => H.link c (out c)
/-- c has the valid table w in D; in a full twin its pairs are true and logged -/
def Got (D : L T) (c : HNode T U) (w : U.W) : Prop := H.tab S D c = some w ∧ H.valid c.x w ∧
  (H.ls ≠ none → ∀ q ∈ S.pairs H.hid (H.Lam w), ∃ v ∈ get D q.1, S.ok q.2 v)
end HSys
namespace Sys
variable (S : Sys T) (Hs : List (HSys T U))
/-- The system whose visits also follow the links of the history formats Hs; its TV is the twin verifier. -/
def plus : Sys T := { S with links := fun i R => S.links i R ++ Hs.flatMap (·.links i R) }
def EvH (D : L T) (c : T.C) (v : T.V) : Prop := S.Ev D c v ∨ ∃ H ∈ Hs, H.Ev S D c v
/-- entries in classes, history classes included -/
def sizeH (D : L T) : ℕ := D.countP fun p => S.cls p.1 ≠ .free ∨ ∃ H ∈ Hs, H.parse p.1 ≠ none
def SpentH {α} (P : P T α) (D₀ : L T) (Q : ℕ) : Prop :=
  ∀ r E, Ends P D₀ r E → ∀ D, D <:+ E → Free (S.EvH Hs) D.tail → S.sizeH Hs D ≤ Q
/-- Below u each history proof has a table, fixed from D to E, and its calls are older than its parent's step 1. -/
def Hists (E D : L T) (u : Node T) : Prop := ∀ a, Relation.ReflTransGen (S.Child D) u a → ∀ W ∈ S.tab D a, ∀ z ∈ S.one a,
  ∀ H ∈ Hs, ∀ c ∈ H.hist a.id W, (run (get (older D z)) (H.ver S c)).isSome ∧
    ∃ w, H.Got S D c w ∧ ∀ D', D <:+ D' → D' <:+ E → H.tab S D' c = some w
/-- the conclusion of the unfolding theorem with history formats, at every moment -/
def AlwaysH (s : ℕ) (D0 E : L T) : Prop := ∀ D, D0 <:+ D → D <:+ E → ∀ u Rs,
  run (get D) ((S.plus Hs).TV u Rs) = some () → S.Unfolds s E D u ∧ S.Hists Hs E D u
end Sys
end LazyTwins
