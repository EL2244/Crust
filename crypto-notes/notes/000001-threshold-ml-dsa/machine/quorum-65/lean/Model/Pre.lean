import Model.Pack
namespace E2E
open Lean.Grind MM MM.Pg Fields Classical
open MM.Reshare (cmb)
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Val := Nat ⊕ Nat

namespace Par
variable (R : Par)

/-- Sources and working masks; output values modulo P and q; M₂; lengths of the Sums of Reveals, all in a key generation. -/
def nsm (_ : Par) : Nat := 18728 + 9186
def nP (_ : Par) : Nat := 3241
def nq (_ : Par) : Nat := 2902
def M2 (_ : Par) : Nat := 329
def lens : List Nat := if R.kind = .batch then List.replicate 8 0 else keygenShape.map List.length
def c1 : Nat := R.nsm + 12 * (4 + 2 * 972 + 2 * R.M2)
/-- The counts of the deal plain (false) and kept (true), modulo P and modulo q. -/
def cntP (kept : Bool) : Nat := if R.kind = .reshare then (if kept then 2960 else 32) else if kept then R.nP + 12 else R.c1
def cntQ (kept : Bool) : Nat := if R.kind = .reshare then (if kept then 1312 else 64) else if kept then R.nq + 32 else 32
/-- The number of replies on which step 1 of the check is formed. -/
def k : Nat := if R.pk then 10 else R.lens.length + 1

/-- The shares of party i as dealt, from its streams and the pieces of the reply to round 2: inl for the deal plain, inr for
the deal kept. -/
def shP (v : View) (i : Id) (tr : List Reply) : Val → FP
  | .inl n => R.share ptP v.s.p false (fun j => ((tr.headD .nil).prv.plain j).p) i n
  | .inr n => R.share ptP v.s.p true (fun j => ((tr.headD .nil).prv.kept j).p) i n
def shQ (v : View) (i : Id) (tr : List Reply) : Val → Fq
  | .inl n => R.share ptQ v.s.q false (fun j => ((tr.headD .nil).prv.plain j).q) i n
  | .inr n => R.share ptQ v.s.q true (fun j => ((tr.headD .nil).prv.kept j).q) i n
/-- Round 2: the two Hand fields. -/
def dealMsg (v : View) (i : Id) : Msg :=
  { plain := fun j => ⟨R.piece ptP v.s.p false (R.cntP false) i j, R.piece ptQ v.s.q false (R.cntQ false) i j⟩
    kept := fun j => ⟨R.piece ptP v.s.p true (R.cntP true) i j, R.piece ptQ v.s.q true (R.cntQ true) i j⟩ }

/-- The draw of the audit (specs/moulin-majority-bytes.md, section 6.4): K audited pairs below 2K, rising, and 40 rows of 2816 K bits. -/
def DrawOk (aud : List Nat) (rows : List (List Bool)) : Prop :=
  aud.Pairwise (· < ·) ∧ aud.length = R.K ∧ (∀ c ∈ aud, c < 2 * R.K) ∧ rows.length = 40 ∧ ∀ r ∈ rows, r.length = 2816 * R.K
noncomputable def draw (cs : List Common) : List Nat × List (List Bool) :=
  match (cs.getD 1 .nil).word with
  | .draw _ aud rows => if R.DrawOk aud rows then (aud, rows) else ([], [])
  | _ => ([], [])
/-- Attempt a takes entry a of what is left. -/
noncomputable def pair (cs : List Common) (a : Nat) : Nat := ((List.range (2 * R.K)).filter (· ∉ (R.draw cs).1)).getD a 0
def plc (_ : Par) (_ : List Common) : Pl → Val := keygenPlace
/-- The opened values of all relations in one row. -/
def zp (cs : List Common) : Nat → FP := rowOf R.lens ((cs.drop 1).map fun c t => c.sum.p.getD t 0)
noncomputable def rounds (cs : List Common) : List (List (Ent FP)) :=
  ((keygen realC).run (R.zp cs) 0 (cnt3 0 0 0)).1
noncomputable def log (cs : List Common) : Log Val FP := toLog (R.plc cs) (R.rounds cs).flatten (R.zp cs)
/-- The table of elements in specs/moulin-majority-bytes.md, section 4.1. -/
def layout : Layout FP EP Val where
  X := XP
  M1 := 972
  M2 := R.M2
  ζ := zetaL
  p2 := nat
  seg := keySeg
  el e k := .inl (R.nsm + 12 * min e (2 * 972 + 2 * R.M2 + 3) + k % 12)
/-- A coin as read from the list in common part r, and the sums of steps 2 and 4 (specs/moulin-majority-bytes.md, section 4.4). -/
def coinAt (cs : List Common) (r : Nat) : EP := eltAt XP (valAt ptP R.D fun i => ((cs.getD r .nil).ents i).p) 0
def coinQ (cs : List Common) : EQ := eltAt XQ (valAt ptQ R.D fun i => ((cs.getD R.k .nil).ents i).q) 0
def s2 (cs : List Common) (e : Nat) : EP := eltAt XP ((cs.getD (R.k + 1) .nil).sum.p.getD · 0) (12 * (R.layout.m1 e - 3))
def s4 (cs : List Common) (ε : Nat) : EP := eltAt XP ((cs.getD (R.k + 3) .nil).sum.p.getD · 0) (12 * (ε - 1))
def pts1 (_ : Par) : List Nat := tab 971 (fun j => 2 * (j + 1)) ++ tab 971 fun j => 2 * j + 1
def pts2 : List Nat := 0 :: tab (2 * R.M2 - 1) (· + 2)

/-- Reveal (specs/moulin-majority.md, section 3; specs/moulin-majority-bytes.md, section 4.2), on r replies. -/
noncomputable def reveal (v : View) (i : Id) (cs : List Common) (s : Val → FP) : List FP :=
  addPad v.s.p (.show (cs.length + 2)) R.D i
    (((R.rounds cs).getD (cs.length - 1) []).map fun e => R.wt ptP i * (mapR (R.plc cs) e.rel).eval s)
/-- The dither of coefficient n mod 2816 of pair ⌊n / 2816⌋, X^(i), and the rounding message (specs/moulin-majority.md,
section 7.2; specs/moulin-majority-bytes.md, section 6.4). -/
def dither (v : View) (n : Nat) : Int := ditherL R.f (n % 2816) fun k => Sig.gauss gaussM (v.blk (n / 2816) (n % 2816) k)
def addShare (v : View) (i : Id) (s : Val → FP) (n : Nat) : FP := R.wt ptP i * s (.inr n) + padAt v.s.p .round R.D i n
def rounded (v : View) (i : Id) (s : Val → FP) (n : Nat) : Fq :=
  ((roundL (n % 2816) (R.addShare v i s n).val (R.dither v n) : Int) : Fq)
def rounding (v : View) (i : Id) (s : Val → FP) (u : Val → Fq) : List Fq :=
  tab (5632 * R.K) fun n => R.rounded v i s n - R.wt ptQ i * u (.inr n) + padAt v.s.q .round R.D i n
/-- Row j of the audit on a vector over all pairs. -/
noncomputable def row {F : Type} [Field F] (cs : List Common) (x : Nat → F) (j : Nat) : F :=
  lsum (List.range (2816 * R.K)) fun n =>
    if ((R.draw cs).2.getD j []).getD n false then x (2816 * (R.draw cs).1.getD (n / 2816) 0 + n % 2816) else 0
noncomputable def audit (cs : List Common) (s : Val → FP) (u : Val → Fq) : Vec :=
  ⟨tab 40 (R.row cs fun n => ((rowL.lam (n % 2816) : Int) : FP) * s (.inr n)), tab 40 (R.row cs fun n => u (.inr n))⟩
/-- Step 6 of the check. -/
noncomputable def gate (i : Id) (cs : List Common) (s : Val → FP) (u : Val → Fq) : Vec :=
  let L := R.layout; let lg := R.log (cs.take R.k)
  let γ := R.coinAt cs R.k; let γ' := R.coinAt cs (R.k + 2); let γ'' := R.coinAt cs (R.k + 4)
  ⟨coords XP (comb XP (fun k => .inr (R.nP + k)) R.nP .inr γ s) ++
    if i ∈ R.D then coords XP (L.X2 lg γ γ' s γ'') ++ coords XP (L.Y2 lg γ' s γ'') ++
      coords XP (L.z2 lg γ (R.s2 cs) γ' (R.s4 cs) γ'' s) ++ coords XP (comb XP (L.el L.eblind) (R.c1 - 12) .inl γ s) else [],
   coords XQ (comb XQ (fun k => .inr (R.nq + k)) R.nq .inr (R.coinQ cs) u)⟩
noncomputable def sendKB (v : View) (i : Id) (tr : List Reply) : Msg :=
  let cs := tr.map (·.com); let r := tr.length; let s := R.shP v i tr; let u := R.shQ v i tr
  let L := R.layout; let lg := R.log (cs.take R.k)
  if r = 0 then R.dealMsg v i
  else if r = R.k + 5 then { ent := R.gate i cs s u }
  else if r < R.k then
    { sum := if i ∈ R.D then ⟨R.reveal v i cs s, []⟩ else .nil
      tell := if R.kind = .batch then
          (if r = 1 ∧ i ∈ R.D then ⟨[], R.rounding v i s u⟩ else if r = 2 then R.audit cs s u else .nil) else .nil
      seeds := if R.kind = .batch ∧ r = 2 ∧ i ∈ R.D then (R.draw cs).1.map v.blk else [] }
  else if i ∉ R.D then {}
  else if r = R.k then { ent := ⟨coords XP (L.elt 0 s), tab 32 fun k => u (.inl k)⟩ }
  else if r = R.k + 1 then { sum := ⟨addPad v.s.p (.show (r + 2)) R.D i (R.pts1.flatMap fun e =>
      coords XP (XP.emb (R.wt ptP i) * L.term1 lg (R.coinAt cs R.k) e s)), []⟩ }
  else if r = R.k + 2 then { ent := ⟨coords XP (L.elt 1 s), []⟩ }
  else if r = R.k + 3 then { sum := ⟨addPad v.s.p (.show (r + 2)) R.D i (R.pts2.flatMap fun ε =>
      coords XP (XP.emb (R.wt ptP i) * L.term2 lg (R.coinAt cs R.k) (R.coinAt cs (R.k + 2)) ε s)), []⟩ }
  else if r = R.k + 4 then { ent := ⟨coords XP (L.elt 2 s), []⟩ }
  else {}

/-- The tests after Auth on the reply c to the message formed on the common parts cs: those on revealed values, Fit, and those
of the check. -/
def testKB (cs : List Common) (c : Common) : Prop :=
  let r := cs.length; let z := fun t => c.sum.p.getD t 0; let eP := fun i => (c.ents i).p; let eQ := fun i => (c.ents i).q
  (r = 1 → ∀ y ∈ c.sum.p, LK.NzSquare y) ∧
  (R.kind = .keygen → r = 2 → (∀ j, j < 7800 → z j = 0 ∨ z j = 1) ∧ 5632 ≤ ((List.range 7800).filter fun j => z j = 0).length) ∧
  (R.kind = .keygen → r = 8 → (∀ e, e < 92 → z e = 0 ∨ z e = 1) ∧ 73 ≤ ((List.range 92).filter fun e => z e = 1).length) ∧
  (r = R.k → FitAll ptP R.f R.D eP 0 12 ∧ FitAll ptQ R.f R.D eQ 0 32) ∧
  (r = R.k + 2 → FitAll ptP R.f R.D eP 0 12) ∧
  (r = R.k + 4 → FitAll ptP R.f R.D eP 0 12 ∧ ∀ j, 1 ≤ j → j ≤ R.M2 → eltAt XP (valAt ptP R.D eP) 0 ≠ R.layout.q2 j) ∧
  (r = R.k + 5 → FitAll ptP R.f R.S eP 0 12 ∧ FitAll ptQ R.f R.S eQ 0 32 ∧ FitAll ptP R.f R.D eP 12 60 ∧
    eltAt XP (valAt ptP R.D eP) 12 * eltAt XP (valAt ptP R.D eP) 24 = eltAt XP (valAt ptP R.D eP) 36)

def coinP' (c : Common) : EP' := eltAt XP' (valAt ptP R.S fun i => (c.ents i).p) 0
def coinQ' (c : Common) : EQ' := eltAt XQ' (valAt ptQ R.S fun i => (c.ents i).q) 0
noncomputable def sendR (v : View) (key : Vec) (i : Id) (tr : List Reply) : Msg :=
  let r := tr.length; let s := R.shP v i tr; let u := R.shQ v i tr; let c := (tr.getD 3 .nil).com
  if r = 4 then
    { ent := if i ∈ R.S then
        ⟨coords XP' (cmb XP' 2944 (R.coinP' c) (eltAt XP' (fun n => s (.inl n)) 16) (key.p.getD · 0)),
         coords XQ' (cmb XQ' 1280 (R.coinQ' c) (eltAt XQ' (fun n => u (.inl n)) 32) (key.q.getD · 0))⟩
      else
        ⟨coords XP' (cmb XP' 2944 (R.coinP' c) (eltAt XP' (fun n => s (.inr n)) 2944) fun n => s (.inr n)),
         coords XQ' (cmb XQ' 1280 (R.coinQ' c) (eltAt XQ' (fun n => u (.inr n)) 1280) fun n => u (.inr n))⟩ }
  else if i ∉ R.S then {}
  else if r = 0 then R.dealMsg v i
  else if r = 2 then
    { sum := ⟨addPad v.s.p .late R.S i (tab 2960 fun n =>
        R.wt ptP i * (if n < 2944 then key.p.getD n 0 else s (.inl (16 + (n - 2944)))) - R.part ptP v.s.p i n),
      addPad v.s.q .late R.S i (tab 1312 fun n =>
        R.wt ptQ i * (if n < 1280 then key.q.getD n 0 else u (.inl (32 + (n - 1280)))) - R.part ptQ v.s.q i n)⟩ }
  else if r = 3 then { ent := ⟨tab 16 fun n => s (.inl n), tab 32 fun n => u (.inl n)⟩ }
  else {}
/-- Fit on the coin, and for a new party Fit on both lists and Agree (old value less new value). -/
def testR (cs : List Common) (c : Common) : Prop :=
  let eP := fun i => (c.ents i).p; let eQ := fun i => (c.ents i).q; let d := (cs.getD 2 .nil).sum; let c3 := cs.getD 3 .nil
  (cs.length = 3 → FitAll ptP R.f R.S eP 0 16 ∧ FitAll ptQ R.f R.S eQ 0 32) ∧
  (cs.length = 4 → FitAll ptP R.f R.S eP 0 16 ∧ FitAll ptQ R.f R.S eQ 0 32 ∧
    FitAll ptP R.f' R.N eP 0 16 ∧ FitAll ptQ R.f' R.N eQ 0 32 ∧
    eltAt XP' (valAt ptP R.S eP) 0 - eltAt XP' (valAt ptP R.N eP) 0
      = cmb XP' 2944 (R.coinP' c3) (eltAt XP' (d.p.getD · 0) 2944) (d.p.getD · 0) ∧
    eltAt XQ' (valAt ptQ R.S eQ) 0 - eltAt XQ' (valAt ptQ R.N eQ) 0
      = cmb XQ' 1280 (R.coinQ' c3) (eltAt XQ' (d.q.getD · 0) 1280) (d.q.getD · 0))

/-- The shares of x̂ by pair and coefficient, and of deal 2, in the form that the rounding reads. -/
def xsP (v : View) (i : Id) (tr : List Reply) : Val → FP | .inl _ => 0 | .inr n => R.onW v i tr (R.xAt n)
/-- Value j of round n on the shares a, before its full-degree mask: a square, or a relation of specs/moulin-majority-bytes.md,
section 7.4. A masked relation subtracts the next mask of products. The other relations subtract nothing. -/
noncomputable def opening (n j : Nat) (a : Nat → FP) : FP :=
  let T := R.task; let ρ := Packed.Real.at' (F := FP) T n j; let ev := fun φ : Packed.Aff FP => φ.fn (fun m _ => a m) 0
  if n = 3 then a (Packed.Lay.isrc T j) * a (Packed.Lay.isrc T j)
  else lsum (Packed.Layout.prodsOf T ρ) (fun x => ev x.1 * ev x.2) + ev (Packed.Layout.form T ρ.lin)
    - if n ≤ 10 ∧ ¬ ((n = 5 ∨ n = 6) ∧ j < T.b) then a (Packed.Lay.imask T (T.pmNo n j)) else 0
/-- PackedReveal (specs/moulin-packed.md, section 3): each i ∈ S sends z^(i) − Z(i), with no weight and no pad, under the masks of
the table of specs/moulin-majority-bytes.md, section 7.3. -/
noncomputable def gives (v : View) (i : Id) (tr : List Reply) : List FP :=
  let n := tr.length + 2
  tab (R.task.cnt n) fun j => R.opening n j (R.onS v i tr) - R.zAt v i (R.task.maskNo (R.live (tr.map (·.com))) n j)
noncomputable def rowP {F : Type} [Field F] (cs : List Common) (x : Nat → F) (j : Nat) : F :=
  lsum (List.range (2816 * R.task.Ka)) fun n =>
    if ((R.pDraw cs).2.getD j []).getD n false then x (2816 * (R.pDraw cs).1.getD (n / 2816) 0 + n % 2816) else 0
/-- Shares as constants over 𝔼. -/
def upE (a : Nat → FP) : Nat → EP → EP := fun n _ => XP.emb (a n)
/-- specs/moulin-majority-bytes.md, section 7.5: party i sends L^ς_i H_1^(i), and a party of 𝒟 adds L_i (H_2^(i) − ĥ^(i)) with L_i over 𝒟. -/
noncomputable def foldTerm (cs : List Common) (i : Id) (h1 h2 hh : EP) : List FP :=
  let L := R.lay cs
  coords XP (L.P.Lsig (fun j => XP.emb (ptP j)) R.places L.ς i * h1 + XP.emb (R.wt ptP i) * (h2 - hh))
/-- Round 17. -/
noncomputable def gateP (i : Id) (cs : List Common) (a b : Nat → FP) (u : Nat → Fq) : Vec :=
  let L := R.lay cs; let T := R.task; let x := XP.emb (ptP i); let A := upE a; let B := upE b
  ⟨coords XP (L.P.lx L.Φ A B L.ς L.γ L.γ1 L.γ2 x) ++ coords XP (L.P.ly L.Φ A B L.ς L.γ L.γ1 L.γ2 x) ++
    coords XP (Packed.comb (fun _ => eltAt XP a (Packed.Lay.nS T)) (Packed.Lay.nS T) A L.γ x) ++
    if i ∈ R.S then coords XP (L.P.lx' L.Φ A B L.γ L.γ1 L.γ2 x) ++ coords XP (L.P.ly' L.Φ A B L.γ L.γ1 L.γ2 x) ++
      coords XP (L.P.lz L.Φ A B L.ς L.γ L.γ1 L.γ2 L.s1 L.s2 x) ++
      coords XP (Packed.comb (fun _ => eltAt XP b (Packed.Lay.nW T)) (Packed.Lay.nW T) B L.γ x) else [],
   if i ∈ R.S then coords XQ (Packed.comb (fun _ => eltAt XQ u (2816 * T.Kc)) (2816 * T.Kc) (fun n _ => XQ.emb (u n)) (R.pCoinQ cs) 0)
   else []⟩
/-- The table of specs/moulin-majority-bytes.md, section 7.6. -/
noncomputable def sendP (v : View) (i : Id) (tr : List Reply) : Msg :=
  let cs := tr.map (·.com); let r := tr.length; let L := R.lay cs; let T := R.task; let x := XP.emb (ptP i)
  let a := R.onS v i tr; let b := R.onW v i tr; let u := R.onQ v i tr; let lg := L.P.log (upE a) (upE b)
  let el := fun e => tab 12 fun t => b (Packed.Layout.iel T e t)
  if r = 0 then { give := R.pDeal v i }
  else if r ≤ 9 then
    { give := ⟨R.gives v i tr, []⟩
      sum := if r = 5 ∧ i ∈ R.D then ⟨addPad v.s.p (.show 7) R.D i (tab (648 * T.K) fun t =>
          R.wt ptP i * (L.C.uval t (fun n _ => b n) 0 - b (Packed.Lay.oU T + t))), []⟩ else .nil
      tell := if r = 1 ∧ i ∈ R.D then ⟨[], tab (2816 * T.Kc) fun n =>
          R.rounded v i (R.xsP v i tr) n - R.wt ptQ i * u n + padAt v.s.q .round R.D i n⟩
        else if r = 2 ∧ i ∈ R.S then
          ⟨tab 40 (R.rowP cs fun n => ((rowL.lam (n % 2816) : Int) : FP) * b (R.xAt n)), tab 40 (R.rowP cs u)⟩ else .nil
      seeds := if r = 2 ∧ i ∈ R.D then (R.pDraw cs).1.map v.blk else [] }
  else if r = 11 then { sum := ⟨addPad v.s.p (.show 13) R.places i ((tab (2 * T.M1 - 2) (· + 1)).flatMap fun j =>
      R.foldTerm cs i (Packed.Prog.in1 L.Φ (lg.first L.γ L.ς) (L.Φ.e1 j) x) (Packed.Prog.in1 L.Φ (lg.second L.γ) (L.Φ.e1 j) x)
        ((L.P.h1 j).fn (upE b) x)), []⟩ }
  else if r = 13 then { sum := ⟨addPad v.s.p (.show 15) R.places i ((0 :: tab (2 * T.M2 - 1) (· + 2)).flatMap fun j =>
      R.foldTerm cs i (Packed.Prog.in2 L.Φ (L.P.x0.fn (upE a)) (L.P.y0.fn (upE a)) (lg.first L.γ L.ς) L.γ1 (L.Φ.e2 j) x)
        (Packed.Prog.in2 L.Φ (L.P.x0'.fn (upE b)) (L.P.y0'.fn (upE b)) (lg.second L.γ) L.γ1 (L.Φ.e2 j) x)
        ((L.P.h2 j).fn (upE b) x)), []⟩ }
  else if r = 15 then { ent := R.gateP i cs a b u }
  else if i ∉ R.D then {}
  else if r = 10 then { ent := ⟨el 0 ++ el 1, tab 32 fun t => u (2816 * T.Kc + 32 + t)⟩ }
  else if r = 12 then { ent := ⟨el 2, []⟩ }
  else if r = 14 then { ent := ⟨el 3, []⟩ }
  else {}
/-- specs/moulin-packed.md, section 5: Every party makes every test but Auth, which signers make. -/
def testP (cs : List Common) (c : Common) : Prop :=
  let r := cs.length; let eP := fun i => (c.ents i).p; let eQ := fun i => (c.ents i).q; let L := R.lay cs
  let slot := fun (o h : Nat) => eltAt XP (fun n => interp ptP R.places (fun i => (eP i).getD n 0) (slP h)) o
  (r = 9 → ∀ j, j < 2 * R.task.G → ∀ h, h < R.kap → R.opened (cs ++ [c]) j h = 0 ∨ R.opened (cs ++ [c]) j h = 1) ∧
  (r = 10 → FitAll ptP R.f R.D eP 0 24 ∧ FitAll ptQ R.f R.D eQ 0 32 ∧ eltAt XP (valAt ptP R.D eP) 12 ≠ 0) ∧
  (r = 12 → FitAll ptP R.f R.D eP 0 12) ∧
  (r = 14 → FitAll ptP R.f R.D eP 0 12 ∧ ∀ j, 1 ≤ j → j ≤ R.task.M2 → eltAt XP (valAt ptP R.D eP) 0 ≠ L.Φ.e2 j) ∧
  (r = 15 → FitAll ptP R.task.fb R.places eP 0 36 ∧ FitAll ptP R.f R.S eP 36 84 ∧ FitAll ptQ R.f R.S eQ 0 32 ∧
    lsum (List.range R.kap) (fun h => L.ς ^ (h + 1) * (slot 0 h * slot 12 h))
      + eltAt XP (valAt ptP R.S eP) 36 * eltAt XP (valAt ptP R.S eP) 48 = eltAt XP (valAt ptP R.S eP) 60)

noncomputable def send (v : View) (key : Vec) (i : Id) (tr : List Reply) : Msg :=
  if R.kind = .reshare then R.sendR v key i tr else if R.pk then R.sendP v i tr else R.sendKB v i tr
def test (cs : List Common) (c : Common) : Prop :=
  if R.kind = .reshare then R.testR cs c else if R.pk then R.testP cs c else R.testKB cs c
end Par

/-- A List (no name) or Echo: senders, receivers of tags, and the lengths of each sender's entry. -/
structure Lst where
  nm : Option Tn
  snd : List Id
  rcv : List Id
  len : Id → Nat × Nat

namespace Par
variable (R : Par)
/-- specs/moulin-majority-bytes.md, section 7.6: Each Echo goes from all of S to the holders. -/
def lstP (r : Nat) : Option Lst :=
  if r = 1 then some ⟨some .dealt, R.places, R.S, fun _ => (0, 0)⟩
  else if r = 9 then some ⟨some .held, R.places, R.S, fun _ => (0, 0)⟩
  else if r = 10 then some ⟨none, R.D, [], fun _ => (24, 32)⟩
  else if r = 12 ∨ r = 14 then some ⟨none, R.D, [], fun _ => (12, 0)⟩
  else if r = 15 then some ⟨some .gate, R.places, R.S, fun i => if i ∈ R.S then (84, 32) else (36, 0)⟩
  else if r = 16 then some ⟨some .locked, R.places, R.S, fun _ => (0, 0)⟩
  else none
/-- The List or Echo of the round whose message is formed on r replies. -/
def lst (r : Nat) : Option Lst :=
  if R.pk then R.lstP r
  else if r = 1 then some ⟨some .dealt, R.places, R.places, fun _ => (0, 0)⟩
  else if R.kind = .reshare then
    (if r = 3 then some ⟨some .coin, R.S, R.places, fun _ => (16, 32)⟩
     else if r = 4 then some ⟨some .rows, R.places, R.N, fun _ => (16, 32)⟩ else none)
  else if r = R.k then some ⟨none, R.D, [], fun _ => (12, 32)⟩
  else if r = R.k + 2 ∨ r = R.k + 4 then some ⟨none, R.D, [], fun _ => (12, 0)⟩
  else if r = R.k + 5 then some ⟨some .gate, R.S, R.S, fun i => (if i ∈ R.D then 60 else 12, 32)⟩
  else if r = R.k + 6 then some ⟨some .locked, R.S, R.S, fun _ => (0, 0)⟩
  else none
def sumLen (r : Nat) : Nat × Nat :=
  if R.kind = .reshare then (if r = 2 then (2960, 1312) else (0, 0))
  else if R.pk then (if r = 5 then 648 * R.task.K else if r = 11 then 12 * (2 * R.task.M1 - 2) else if r = 13 then 24 * R.task.M2 else 0, 0)
  else if 1 ≤ r ∧ r < R.k then (R.lens.getD (r - 1) 0, 0)
  else if r = R.k + 1 then (12 * (2 * 972 - 2), 0) else if r = R.k + 3 then (24 * R.M2, 0) else (0, 0)
def WordOk (r : Nat) : Word → Prop
  | .none => ¬ (R.kind = .batch ∧ r ≤ 2)
  | .salt _ => R.kind = .batch ∧ r = 0
  | .draw _ aud rows => R.kind = .batch ∧ r = 1 ∧ R.DrawOk aud rows
  | .wrnd w => R.kind = .batch ∧ r = 2 ∧ w.length = 1536 * R.K
  | .tie _ => False
  | .vals _ => False
def WordP (r : Nat) : Word → Prop
  | .none => r ∉ [0, 1, 5, 9]
  | .salt _ => r = 0
  | .draw _ aud rows => r = 1 ∧ R.pDrawOk aud rows
  | .wrnd w => r = 5 ∧ w.length = 1536 * R.task.K
  | .tie _ => False
  | .vals o => r = 9 ∧ o.length = 248 * R.task.G * R.kap
def FormP (i : Id) (r : Nat) (x : Reply) : Prop :=
  x.com.sum.Len (R.sumLen r) ∧ R.WordP r x.com.word ∧ (∀ L, R.lst r = some L → ∀ j ∈ L.snd, (x.com.ents j).Len (L.len j)) ∧
  x.prv.gS.length = (R.gLen i (r + 2)).1 ∧ x.prv.gW.Len (R.gLen i (r + 2)).2
/-- specs/moulin-majority.md, section 2: Form. Lengths and ranges are as expected. Ranges are in the types. -/
def Form (i : Id) (r : Nat) (x : Reply) : Prop :=
  if R.pk then R.FormP i r x else
  x.com.sum.Len (R.sumLen r) ∧ R.WordOk r x.com.word ∧ (∀ L, R.lst r = some L → ∀ j ∈ L.snd, (x.com.ents j).Len (L.len j)) ∧
  (r = 0 → ∀ j, (R.Sends false j i → (x.prv.plain j).Len (ndeal (R.cntP false) R.wd, ndeal (R.cntQ false) R.wd)) ∧
    (R.Sends true j i → (x.prv.kept j).Len (ndeal (R.cntP true) R.wd, ndeal (R.cntQ true) R.wd)))
/-- The number of replies that place i takes here. With the last one it keeps only its outputs: it has passed the commit
point, or, as a new party, step 6 of Algorithm 14 of specs/moulin-majority.md. An old party of a resharing ends with its message of round 6, and a helper with the echo locked. -/
def stop (i : Id) : Nat :=
  if R.kind = .reshare then (if i ∈ R.S then 4 else 5) else if R.pk ∧ i ∉ R.S then R.k + 6 else R.k + 7
def keeps (i : Id) : Prop := (R.kind ≠ .reshare ∨ i ∉ R.S) ∧ ¬ (R.pk ∧ i ∉ R.S)
end Par

end E2E
