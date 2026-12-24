import Gyre.Async.Proof.Keys.LuckChk
import Gyre.Async.Proof.Keys.LuckDeal
import Gyre.Async.Quantum.Proof.Hashed.Steps
open Gyre.Async.Base.Luck Gyre.Async.Rename Common
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Luck Gyre.Async.Luck.Deal Gyre.Async.Hiding Classical
open Gyre.Async.Coupling.Luck (EnvU inner PremD freeCols badOn badM mK mM)
open Gyre.Async.Base.Luck (claims zD rD callM thetaOf colsOn)

section Syn
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
def positionsU (c : Ctx K A P) (s : Sid P A) (D : Stmts P A) (i : ℕ) (H : Header P A) : List ℕ :=
  (if c.honest s i then s.members.erase i else
    s.members.filter fun l => c.honest s l && D.any fun z => decide (z.1 = l) && (z.2.goodOn i H || z.2.doneOn i H)).take (s.f + 1)
def synHd (c : Ctx K A P) (s : Sid P A) (i : ℕ) (H : Header P A) : Header P A := let N := (s.members.erase i).take s.f
  ⟨H.prev, N, s.positions.map (fun l => c.mkRoot s i H.prev N l (.replicate (s.f + 1) 0)
    (.replicate (c.itemVals s i H.prev N l).length 0)) ++ [s.members.map fun l => totLeaf s H.b i l (.replicate (s.f + 1) 0)],
    [], .replicate 4 (.replicate (s.f + 1) 0)⟩
def synSts (c : Ctx K A P) (tag : Stmts P A → ℕ) (s : Sid P A) (b : ℕ) (D : Stmts P A) : Stmts P A := D.map fun z =>
  (z.1, { z.2 with
    count := tag D
    about := z.2.about.mapIdx fun n o => o.map fun y =>
      { y with hd := (countedAt .none s b D (n + 1)).elim y.hd fun H => Equiv.swap H (synHd c s (n + 1) H) y.hd } })
def synAll (c : Ctx K A P) (tag : Stmts P A → ℕ) (s : Sid P A) (Ds : List (Stmts P A)) : List (Stmts P A) :=
  Ds.mapIdx fun n => synSts c tag s (n + 1)
def syn (c : Ctx K A P) (tag : ℕ) (pt : ℕ → ℕ → ℕ → Val → A) (w : ℕ → A) : Ctx K A P :=
  { c with
    dealTag := fun D => (D.head?.map (·.2.count)).getD tag
    strm := fun _ b i l _ u => match u with | .point v => pt b i l v | _ => 0
    colW := 0, coefW := 0, forms := fun _ _ _ _ _ _ _ => ⟨0, 0⟩, digestW := fun _ => w }
def Kin (c c' : Ctx K A P) : Prop := c' = { withCalls c c' with dealTag := c'.dealTag, strm := c.strm }
structure Twin (c c' : Ctx K A P) (s : Sid P A) (Ds Ds' : List (Stmts P A)) : Prop where
  same : c' = { withCalls c c' with dealTag := c'.dealTag }
  shapes : c'.shapes .none s Ds' = c.shapes .none s Ds
  wires : ∀ k x ms acks vals, c'.wires .none s ⟨Ds'.take k, ms, acks, vals⟩ (c'.truePt s x) =
    c.wires .none s ⟨Ds.take k, ms, acks, vals⟩ (c.truePt s x)
end Syn

variable {L : Type} [Field L] [Algebra Fq L]
abbrev Db (L : Type) := Finset (In (V L) × Ans L)
inductive Chain (D : Db L) (x₀ : In (V L)) : List (List (V L)) → List (In (V L) × Ans L) → In (V L) → Prop
  | zero : Chain D x₀ [] [] x₀
  | tot {y} (ro) : (x₀, y) ∈ D → Chain D x₀ [[]] [(x₀, y)] (.totals y.1 ro)
  | step {ws es x y} (w) : Chain D x₀ ws es x → (x, y) ∈ D →
      Chain D x₀ (ws ++ [w]) (es ++ [(x, y)]) (.next y.1 (ws.length + 1) w)
def ans (s : Sd L) (es : List (In (V L) × Ans L)) (n : ℕ) : V L := drop (degree s.committee) ((es.map (·.2.2)).getD n 0)
def tab (s : Sd L) (es : List (In (V L) × Ans L)) : Place (V L) → V L
  | .deal _ _ n hd => ans s es (if n = 0 then 0 else hd.masked.length / 2 + 1) | .check _ _ _ _ pf => ans s es (pf.masked.length / 2) | _ => 0
def tabM (s : Sd L) (es : List (In (V L) × Ans L)) (y : MulCall (V L)) : V L :=
  ans s es (if y.n ≤ 1 then y.n else y.pf.masked.length / 2 + 1)
structure Base (L : Type) [Field L] [Algebra Fq L] where
  (E : Coupling.Env L) (H : Bytes → Common.Out) (τ : Place (V L) → V L) (π : PadName L → V L)
namespace Base
variable (B : Base L) (D : Db L)
def U : EnvU L := ⟨B.E, 0, 0, B.π⟩
def c : Ctx Fq (V L) ℕ := Coupling.Luck.inner B.U B.H B.τ
def O : Opn ℕ (V L) := ⟨fun r => (openRoot D r).map (Digests.mover B.E.p B.τ B.c).leaf, openVec D, id⟩
def Whole (s : Sd L) (i : ℕ) (Hd : Header ℕ (V L)) (l : ℕ) : Prop :=
  l ∈ s.members ∧ ∃ key item, openRoot D (rootOf Hd l) = B.c.mkRoot s i Hd.prev Hd.N l key item
def Opened (s : Sd L) (Ds : List (Stmts ℕ (V L))) : Prop := s.n ≤ 128 ∧ s.f ≤ 63 ∧ Ds.length ≤ 3 ∧
  ∀ b, ∀ d ∈ counted .none s (b + 1) (Ds.getD b []), ∀ l ∈ positionsU B.c s (Ds.getD b []) d.1 d.2, B.Whole D s d.1 d.2 l
def pts (s : Sd L) (Ds : List (Stmts ℕ (V L))) (b i l : ℕ) (v : Val) : V L := let X := Ds.getD (b - 1) []
  (((counted .none s (b - 1 + 1) X).lookup i).map fun Hd => family B.c s i ((B.O D).hd Hd) (positionsU B.c s X i Hd) l v).getD 0
def at' (s : Sd L) (Ds : List (Stmts ℕ (V L))) (w : ℕ → V L) : Ctx Fq (V L) ℕ := syn B.c (B.E.p.tag []) (B.pts D s Ds) w
def Found (s : Sd L) (i n : ℕ) (Hd : Header ℕ (V L)) (x y : ℕ) : Prop :=
  (∃ k, (openRoot D (rootOf Hd x))[s.m]? = some (keyLeaf s Hd.b i x k)) ∧ if n = 0 then
    ∃ lf, (openRoot D (rootOf Hd x))[s.members.idxOf y]? = some lf ∧ lf.l ≠ 0 ∧ lf.h < 130 ∧ lf.frag.length < 2 ^ 30
  else B.c.itemVals s i Hd.prev Hd.N x = [] ∨ ∃ tot : List (V L), tot.length = s.f + 1 ∧
    (openRoot D (Hd.roots.getD s.n []))[s.members.idxOf x]? = some (totLeaf s Hd.b i x tot)
def freed (τ : Place (V L) → V L) (s : Sd L) (i n : ℕ) (h : Header ℕ (V L)) (t : List ℕ × Option (ℕ × ℕ)) (a : V L) : Prop :=
  let c := B.c; let m := rounds s h.prev; let w := zeroOf s i h; let e := degree s.committee; let u := freeCols c s h.prev
  let z := τ (zD s i h.prev h.N h.roots); let θ := thetaIn e m z; let r := roundsIn e τ (rD s i h.prev h.N h.roots) h.masked m
  match t.2 with
  | some y => if n = 0 then FreedLeaf c s i (w.hdr [] []) (Luck.colsOn u (colsIn e a)) t.1 y.1 y.2 else
      n = 3 ∧ FreedTotal c s i (w.hdr [] []) (Luck.colsOn u (colsIn e z)) (wt (thetaIn e 28 a)) t.1 y.1
  | none => if n = 0 then FreedZero c (claims c) w (thetaIn e m a) t.1 else n ≠ 3 ∧ if n = 1 then
      ∃ k : Fin m, h.masked.length = 2 * k + 2 ∧ FreedRound c (claims c) w θ h.masked k r (down e a 0) t.1
    else FreedEnd c (claims c) w θ h.masked r (zetaIn e a) t.1
abbrev num (m j : ℕ) : ℕ := if j = 0 then 0 else if j = 1 then 3 else if j ≤ m + 1 then 1 else 2
variable [Fintype L] (x : In (V L)) (a : V L)
def BadD : Prop := ∃ s i Hd ws es t, Chain D (.deal s i { Hd with roots := Hd.roots.take s.n, masked := [], shown := [] }) ws es x ∧
  (∀ w ∈ ws.tail, w.length = 2) ∧ ws.length ≤ 30 ∧
  (ws ≠ [] → ∃ d, (es.map (·.1) ++ [x])[1]? = some (.totals d (Hd.roots.drop s.n))) ∧
  PremD B.U B.c s i Hd.prev ∧ t.1 ∈ (lowest s (textC B.c s)).sublistsLen (s.f + 1) ∧ (∀ l ∈ t.1, B.Whole D s i Hd l) ∧
  (∀ y ∈ t.2, y.1 ∈ s.cyc i ∧ y.2 ∈ s.members ∧ B.Found D s i (num (rounds s Hd.prev) ws.length) Hd y.1 y.2) ∧
  B.freed (tab s es) s i (num (rounds s Hd.prev) ws.length) { (B.O D).hd Hd with masked := ws.flatten, shown := [] } t a
def BadG : Prop := ∃ dg, x = .kings dg ∧ B.Opened D dg.sid [dg.deal] ∧ (dg.sums.length ≤ 2 ^ 28 ∧ Low B.E.p.eps dg.sid) ∧
  (withDigest (B.at' D dg.sid [dg.deal] 0) 28 (thetaIn (degree dg.sid.committee) 28 a)).LuckySums
    { dg with deal := synSts B.c B.E.p.tag dg.sid 1 dg.deal }
def BadK : Prop := ∃ s st j dg, ∃ y : Ans L, ∃ ts ws es, Chain D (.check s st j dg.deal y.1 ts) ws es x ∧ (.kings dg, y) ∈ D ∧
  (∀ w ∈ ws, w.length = 2) ∧ ws ≠ [] ∧ ws.length ≤ 29 ∧ B.Opened D s [dg.deal] ∧
  let c := B.at' D s [dg.deal] fun v => algebraMap L _ (digestWeight 28 (thetaOf 28 (drop (degree s.committee) y.2)) v)
  let dg' : Digest ℕ (V L) := { dg with deal := synSts B.c B.E.p.tag s 1 dg.deal }
  a ∈ badOn B.U c (tab s es) (.check s st j (decide (mK B.U s (Chk.η c s dg') st < ws.length)) ⟨some dg', [], ts, ws.flatten⟩)
def BadM : Prop := ∃ s ds st j hs hs' ws es, Chain D (.prove s ds st j hs) ws es x ∧ (∀ w ∈ ws.tail, w.length = 2) ∧
  ws.length ≤ 30 ∧ B.Opened D s ds ∧ (∀ n e, hs'[n]? = some e → e.1 ≠ [] → hs[n]? = some e ∨
    n < 128 ∧ ∃ y : Ans L, hs[n]? = some ([], (y.1 : ℕ)) ∧ (.vec (s, st, j, n + 1) e, y) ∈ D) ∧
  (∀ (n n' : ℕ) e e', hs'[n]? = some e → hs'[n']? = some e' → e.1 ≠ [] → e'.1 ≠ [] → n = n') ∧
  (ws ≠ [] → hs' = []) ∧ let c := B.at' D s ds 0; let ds' := synAll B.c B.E.p.tag s ds; let m := mM B.E.p s (c.shapes .none s ds') st
  a ∈ badM B.E.p c (tabM s es) B.E.p.eps (callM s ds' st j hs' (ws.headD []) ws.tail.flatten
    (if ws.length ≤ 1 then ws.length else if ws.length ≤ m + 1 then 2 else 3))
def Bad : Prop := B.BadD D x a ∨ B.BadG D x a ∨ B.BadK D x a ∨ B.BadM D x a
end Base
def digsOf (ro : List (List (Leaf ℕ (V L)))) : List ℕ := ro.filterMap fun r => r.head?.map (·.h - 130)
def rootDigs (Hd : Header ℕ (V L)) : List ℕ := digsOf (Hd.roots.take 128)
def dealDigs (s : Sd L) (Ds : List (Stmts ℕ (V L))) : List ℕ := (List.range 3).flatMap fun b =>
  ((counted .none s (b + 1) (Ds.getD b [])).take 128).flatMap fun d => rootDigs d.2
def names : In (V L) → Finset ℕ
  | .next d .. | .leaf _ d => {d} | .totals d ro => (d :: digsOf (ro.take 1)).toFinset | .node l r => {l, r} | .deal _ _ Hd => (rootDigs Hd).toFinset
  | .kings dg => (dealDigs dg.sid [dg.deal]).toFinset | .check s _ _ D d _ => (d :: dealDigs s [D]).toFinset
  | .prove s ds _ _ hs => ((hs.take 128).map (·.2) ++ dealDigs s ds).toFinset | _ => ∅
structure Shape (W : Db L) (x : In (V L)) : Prop where
  last : (part x).isSome
  one : ∀ a ∈ W, ∀ b ∈ W, (part a.1).isSome → part a.1 = part b.1 → a = b
  rest : (W.filter fun a => part a.1 = none).card ≤ 3 * 128 * 64 * 385 + 1
  linked : ∀ a ∈ W, a.1 ≠ x → ∃ b ∈ W, b.1 ≠ a.1 ∧ (a.2.1 : ℕ) ∈ names b.1
def wit [Fintype L] (B : Base L) (W : Db L) (x : In (V L)) : Prop :=
  Shape W x ∧ ∃ y, (x, y) ∈ W ∧ B.Bad (W.erase (x, y)) x y.2
structure Apart (D : Db L) : Prop where
  fn : ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 → a = b
  heads : ¬ HashChain.Clash (fun y : Ans L => (y.1 : ℕ)) D
def _root_.Gyre.Async.Hashed.Scene.base (S : Scene L) (h : S.p.Dims) : Base L := ⟨⟨S.p, S.u, h⟩, S.H, S.τ, S.π⟩
def _root_.Gyre.Async.Hashed.Scene.env (S : Scene L) (h : S.p.Dims) : EnvU L := ⟨⟨S.q, S.u, h⟩, S.υN, S.ς, S.π⟩
end Gyre.Async.Hashed.Doom
