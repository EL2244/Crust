import LedgerRules.RecursiveNode
/-! History slot hQuad (pooled runs). Window rule with two = false (any lag), or two = true. File: four words a leaf, 4-ary,
    absent nodes 0; record = (prev, w, lo, the four top nodes at the file's least depth). Evidence: m port rows (ka, lo, be),
    C pick rows (outerQuad, in V), R read rows (innerQuad, in the child). The state reads none of d, R, m, cv. -/
namespace LedgerRules.ChainCircuits
namespace DomainTagNumber
abbrev leaf := 64
abbrev quad := 65
abbrev record := 66
abbrev ka := 67    -- cv = true: chaining value of H_nf after (mk, 0)
abbrev fin := 68   -- cv = true: last block of H_nf
end DomainTagNumber
section
variable {W N B : Type} (A : Alg W N B) (P : Par) (two cv : Bool) (d : Nat)
def kaOf (mk : W) : W := if cv then A.H DomainTagNumber.ka [mk] else mk
def finOf (ka : W) (j : N) : W := if cv then A.H DomainTagNumber.fin [ka, A.n j] else nfOf P A ka j
def oneQuad : W := let m := A.cN (0 - 1); A.pk m m m m
def linkQuad (c : W) (w lo : N) (R : List W) (f : N := A.cN 0) : W := A.H DomainTagNumber.record (c :: A.pk w lo f (A.cN 0) :: R)
def Row.w (r : Row W N B) (i : Nat) : W := r.ws.getD i A.z
def Row.n (r : Row W N B) (i : Nat) : N := r.ns.getD i (A.cN 0)
def Row.b (r : Row W N B) (i : Nat) : B := r.bs.getD i (A.cB false)
def anyB (l : List B) : B := l.foldr A.or (A.cB false)
/-- block l of a read row: the leaf (l = 0), then the children at each level; block d + 1 is the record -/
def Row.q (r : Row W N B) (l : Nat) : List W := [r.w A (4*l+1), r.w A (4*l+2), r.w A (4*l+3), r.w A (4*l+4)]
def Row.pick (r : Row W N B) (l : Nat) : W :=
  A.sel (r.b A (2*l+4)) (A.sel (r.b A (2*l+3)) (r.w A (4*l+8)) (r.w A (4*l+7))) (A.sel (r.b A (2*l+3)) (r.w A (4*l+6)) (r.w A (4*l+5)))
def Row.gap (r : Row W N B) (k : Nat) : W := A.sel (r.b A 2) (r.w A (k+3)) (A.sel (r.b A 1) (r.w A (k+2)) (r.w A (k+1)))
def Row.pass (r : Row W N B) (l : Nat) : B := if l = 0 then A.cB false else r.b A (2*d+4+l)
def Row.ka (r : Row W N B) : W := r.w A (4*d+9)
def Row.go (r : Row W N B) : B := r.b A (3*d+5)
def Row.ex (r : Row W N B) (j : Nat) : B := r.b A (3*d+6+j)
/-- One read under link c. ws = prev, blocks, ka; ns = lo, w, format byte (free: the link fixes them);
    bs = live, two gap bits, two bits a level, pass bits of levels 1..d, go, export bits -/
def rowQuad (c : W) (r : Row W N B) : Cks W N B := let g := finOf A P cv (r.ka A d) (r.n A 1)
  [(.gapAt, .eqW (r.b A 0) c (linkQuad A (r.w A 0) (r.n A 1) (r.n A 0) (r.q A (d+1)) (r.n A 2))),
   (.gapLo, .isT (r.b A 0) (A.ltW (r.gap A 0) g)), (.gapHi, .isT (r.b A 0) (A.ltW g (r.gap A 1)))] ++
  (List.range (d+1)).flatMap fun l =>
    (.gapIn, .eqW (A.and (r.b A 0) (A.not (r.pass A d l))) (A.H (if l = 0 then DomainTagNumber.leaf else DomainTagNumber.quad) (r.q A l)) (r.pick A l)) ::
    [1, 2, 3, 4].map fun j => (.slot 10, .eqW (r.pass A d l) (r.w A (4*(l+1)+j)) (r.w A (4*l+j)))
/-- a row starts at hr or goes on from the row before it (live lv, prev pv, key k) -/
def runsQuad (hr : W) : B → W → W → List (Row W N B) → Cks W N B
  | _, _, _, [] => []
  | lv, pv, k, r :: rs => [(.slot 11, .isT (r.go A d) lv), (.gapMk, .eqW (r.go A d) (r.ka A d) k)] ++
      rowQuad A P cv d (A.sel (r.go A d) pv hr) r ++ runsQuad hr (r.b A 0) (r.w A 0) (r.ka A d) rs
/-- widths of lo, w and the format byte (byte fields of one lane in the child) -/
def widQuad (r : Row W N B) : Cks W N B := [(.slot 19, .isT A.tt (A.lt (r.n A 1) (A.cN 0x1000000))),
  (.slot 19, .isT A.tt (A.lt (r.n A 0) (A.cN 0x1000000))), (.slot 19, .isT A.tt (A.lt (r.n A 2) (A.cN 256)))]
/-- the child's relation on (hr, ports) -/
def innerQuad (hr : W) (ports rs : List (Row W N B)) : Cks W N B :=
  rs.flatMap (widQuad A) ++ runsQuad A P cv d hr (A.cB false) A.z A.z rs ++ ports.zipIdx.flatMap fun y =>
    (.slot 12, .isT (y.1.b A 0) (anyB A (rs.map (·.ex A d y.2)))) :: rs.flatMap fun r =>
      [(.slot 13, .isT (r.ex A d y.2) (r.b A 0)), (.slot 14, .eqW (r.ex A d y.2) (r.ka A d) (y.1.w A 0)),
       (.slot 15, .eqN (r.ex A d y.2) (r.n A 0) (y.1.n A 0))]
def lo0 (x : N) : N := if two then A.sub x (A.bits [A.lt (A.cN 0) x]) else x
/-- V's part: a keyed position that owes history picks a port in use, with its key and lo <= b -/
def outerQuad (x : N) (ports : List (Row W N B)) (ps : List ((B × W × N) × Row W N B)) : Cks W N B :=
  ps.flatMap fun p =>
    (.cover, .isT (A.and p.1.1 (A.lt p.1.2.2 (lo0 A two x))) (anyB A (ports.zipIdx.map fun y => p.2.b A y.2))) ::
    ports.zipIdx.flatMap fun y => [(.slot 16, .isT (p.2.b A y.2) (y.1.b A 0)),
      (.slot 17, .eqW (p.2.b A y.2) (y.1.w A 0) (kaOf A cv p.1.2.1)), (.slot 18, .isT (p.2.b A y.2) (A.le (y.1.n A 0) p.1.2.2))]
def chkQuad (m : Nat) (hr : W) (x : N) (ps : List (B × W × N)) (rs : List (Row W N B)) : Cks W N B :=
  outerQuad A two cv x (rs.take m) (ps.zip (rs.drop m)) ++ innerQuad A P cv d hr (rs.take m) (rs.drop (m + P.C))
end

variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (two cv : Bool) (d m : Nat)
def seqQuad (ks : List W) (i : Nat) : W := (zero o :: ks).getD i (oneQuad (val o))
def four (f : Nat → W) (k : Nat) : List W := [f k, f (k+1), f (k+2), f (k+3)]
def nodeQuad (ks : List W) : Nat → Nat → W
  | 0, p => if p ≤ ks.length / 3 then o.H DomainTagNumber.leaf (four (seqQuad o ks) (3*p)) else zero o
  | l+1, p => if p * 4^(l+1) ≤ ks.length / 3 then o.H DomainTagNumber.quad (four (nodeQuad ks l) (4*p)) else zero o
def depQuad (ks : List W) : Nat := (ks.length / 3).log2 / 2
def topQuad (ks : List W) : List W := four (nodeQuad o ks (depQuad ks)) 0
/-- lo of file w = cursor of its prev -/
def nxt (w : Nat) : Nat := if two then w - w % 2 else w
/-- the link at cursor n (0: none, w + 1: file w) -/
def chQuad (files : Nat → List W) : Nat → W
  | 0 => zero o
  | w+1 => linkQuad (val o) (chQuad files (nxt two w)) (.ofNat w) (.ofNat (nxt two w)) (topQuad o (sortW o (files w)))
termination_by n => n
decreasing_by unfold nxt; split <;> omega
def mkRowQuad (c ka : W) (w lo : U) (go : Bool) (ex : Option Nat) (ks : List W) (i : Nat) : Row W U Bool :=
  ⟨(List.range (4*d+10)).map fun j => if j = 4*d+9 then ka else if j = 0 then c else if j < 5 then seqQuad o ks (3*(i/3) + (j-1))
      else nodeQuad o ks (min ((j-5)/4) (depQuad ks)) (4*(i/3/4^(min ((j-5)/4) (depQuad ks))/4) + (j-5)%4), [lo, w, 0],
   (List.range (3*d+6+m)).map fun j => if 3*d+5 ≤ j then (if j = 3*d+5 then go else ex == some (j - (3*d+6)))
      else if j = 0 then true else if j < 3 then i % 3 == j
      else if 2*d+4 < j then decide (2*d+4 + depQuad ks < j)
      else if j % 2 = 1 then i/3/4^((j-3)/2) % 2 == 1 else i/3/4^((j-3)/2) % 4 / 2 == 1, []⟩
def idleQuad : Row W U Bool := ⟨.replicate (4*d+10) (zero o), [0, 0, 0], .replicate (3*d+6+m) false, []⟩
/-- the run of key ka from cursor n down to b, exported on port j -/
def runQuad (files : Nat → List W) (ka : W) (b j : Nat) : Bool → Nat → Option (List (Row W U Bool))
  | _, 0 => some []
  | go, w+1 => if w < b then some [] else
      let ks := sortW o (files w); let g := finOf (val o) P cv ka (.ofNat w); let i := (ks.takeWhile (o.lt · g)).length
      if o.lt (seqQuad o ks i) g ∧ o.lt g (seqQuad o ks (i+1)) then (runQuad files ka b j true (nxt two w)).map
        (mkRowQuad o d m (chQuad o two files (nxt two w)) ka (.ofNat w) (.ofNat (nxt two w)) go (if nxt two w ≤ b then some j else none) ks i :: ·)
      else none
termination_by _ n => n
decreasing_by unfold nxt; split <;> omega
def owesQuad (n : Nat) (p : Bool × W × U) : Bool := p.1 && decide (p.2.2.toNat < n)
def poolQuad (files : Nat → List W) (n : Nat) : List ((Bool × W × U) × Nat) → Option (List (Row W U Bool))
  | [] => some []
  | y :: ps => (if y.1.1 then runQuad o P two cv d m files (kaOf (val o) cv y.1.2.1) y.1.2.2.toNat y.2 false n else some []).bind
      fun a => (poolQuad files n ps).map (a ++ ·)
def portQuad (n : Nat) (ps : List (Bool × W × U)) (j : Nat) : Row W U Bool := match ps[j]? with
  | some p => if owesQuad n p then ⟨[kaOf (val o) cv p.2.1], [.ofNat (nxt two p.2.2.toNat)], [true], []⟩ else ⟨[zero o], [0], [false], []⟩
  | none => ⟨[zero o], [0], [false], []⟩
def buildQuad (R : Nat) (files : Nat → List W) (n : Nat) (ps : List (Bool × W × U)) : Option (List (Row W U Bool)) :=
  (poolQuad o P two cv d m files n ps.zipIdx).bind fun rs => if rs.length ≤ R then
    some ((List.range m).map (portQuad o two cv n ps) ++ (ps.zipIdx.map (fun y => ⟨[], [], (List.range m).map fun j => owesQuad n y.1 && j == y.2, []⟩) ++
      (rs ++ .replicate (R - rs.length) (idleQuad o d m)))) else none

/-- links: under the next file, newest, in force (none = 0). With two = false file j is linked lag/2 blocks after its cut, with two = true at its cut. -/
structure Ch (W : Type) where (base last cur : Option W)
def shuts (t : Nat) : Bool := if two then drops P two t else P.E ≤ t && t % P.E == P.lag / 2
def Ch.step (c : Ch W) (t : Nat) (s : Win W) : Ch W :=
  let w := t / P.E - 1
  let e : Ch W := if shuts P two t then
    let y := linkQuad (val o) (c.base.getD (zero o)) (.ofNat w) (.ofNat (nxt two w)) (topQuad o (sortW o s.s0))
    ⟨if nxt two (w+1) = w+1 then some y else c.base, some y, c.cur⟩ else c
  if P.turn t then { e with cur := if two then c.last else e.last } else e
def Win.roll (s : Win W) (t : Nat) : Win W :=
  if (t + 1) % P.E = 0 then ⟨s.s1, s.s2, [], [], []⟩ else ⟨if drops P two t then [] else s.s0, s.s1, s.s2, [], []⟩
/-- actions a block under which every file has depth <= d + 1 -/
def wideQuad : Nat := (3 * 4^(d+1) - 1) / (P.E + two.toNat * (P.E + P.E) - if two then P.L else 0)
def hQuad (R : Nat) : Hist where
  S W := Win W × Ch W
  Un W := (Win W × Nat × Nat × Nat) × Ch W
  exp := P.exp two
  early := (hGap P two R).early
  kept := (hGap P two R).kept
  cap := (hGap P two R).cap
  shape := .replicate m (1, 1, 1, 0) ++ (.replicate P.C (0, 0, m, 0) ++ .replicate R (4*d+10, 3, 3*d+6+m, 0))
  Nf A := nfOf P A
  chk A := chkQuad A P two cv d m
  init := (⟨[], [], [], [], []⟩, ⟨none, none, none⟩)
  step o s t v := (v.pairs.foldlM (Win.file P two t) s.1).map fun w => (w.roll P two t, s.2.step o P two t w)
  mark t s := ((hGap P two 0).mark t s.1, s.2)
  undo t s r := (Win.undo P t s.1 r.1, r.2)
  root o s := s.2.cur.getD (zero o)
  doc s := .list [.ws s.1.s0, .ws s.1.s1, .ws s.1.s2, .ws s.2.base.toList, .ws s.2.last.toList, .ws s.2.cur.toList,
    s.1.shut.doc, s.1.cur.doc]   -- the last two are empty on runs
  build o vs := buildQuad o P two cv d m R (setOf P two vs) (P.x vs.length - two.toNat)
  start := (!two || P.lag == 0) && P.C ≤ m && P.dH - P.lgE ≤ 24 && P.room ≤ wideQuad P two d
  asks := reads two
  store o vs := let files := setOf P two vs
    (reads two 0 (P.x vs.length)).flatMap fun w => let ks := sortW o (files w)
      (gaps o ks).zipIdx.map fun (g, i) =>
        (w, g.1 :: g.2 :: (mkRowQuad o (depQuad ks) 0 (chQuad o two files (nxt two w)) (zero o) 0 0 false none ks i).ws)
  pub o vs j := if two.toNat ≤ j then [chQuad o two (setOf P two vs) (j - two.toNat + 1)] else []
/-- duty of the hash instance when cv = true -/
def Split : Prop := ∀ mk j, finOf (val o) P cv (kaOf (val o) cv mk) j = nfOf P (val o) mk j
/-- 0 is least and all-ones greatest (true on bytes); only liveness needs it -/
def Ends : Prop := ∀ x, (x ≠ zero o → o.lt (zero o) x = true) ∧ (x ≠ oneQuad (val o) → o.lt x (oneQuad (val o)) = true)
theorem split_plain : Split o P false := fun _ _ => rfl
end LedgerRules.ChainCircuits
