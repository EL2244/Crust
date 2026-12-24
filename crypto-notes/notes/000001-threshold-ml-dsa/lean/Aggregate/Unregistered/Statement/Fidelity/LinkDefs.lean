import Aggregate.Circuit.Statement.Fidelity.Link
import Aggregate.Unregistered.Statement.Fidelity.InnerDefs
/-! # The link with four sides and the four links on the slot oracle, in the circuit

This module records the rows by which the outer circuit runs the link of the inner verifier for unregistered keys. It
follows section 7 of specs/aggregate-inner-proof.md, with the changes in section 5 of specs/unregistered-keys.md. The first part runs steps 1 to 8 of the link.
The second part draws the four links on O1 and
evaluates their weights in the linear check. The parameter `n` is nu, the number of slot bits. -/

namespace Aggregate.Iop.Fidelity.Link.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Tree

variable {R : Type} [Add R] [Mul R] (O : Ops R)

/-- Requires `want` = Mix(`v0`, `v1`, `v2`), the test of steps 7 and 8 of the link. The point `low` has `n` - 3
coordinates, of which the last one weighs `v0` and the last three weigh `v1`. The values `s0` and `s1` are the two
coordinates of the side, and `hf` is the coordinate of the half. -/
def sides (n : Nat) (low : Pt R) (s0 s1 hf v0 v1 v2 want : Lc R) : M R Unit := do
  let a ← prod O [compl O (low (n - 4)), v0]
  let b ← prod O [compl O (low (n - 6)), compl O (low (n - 5)), compl O (low (n - 4)), v1]
  let old ← mulAdd O s0 (add O a b) a
  let new ← mulAdd O hf v2 v2
  assertMul s1 (add O old new) (add O want old)

/-- Records the tests of steps 3 and 5 of the link. It builds the weights cs_o eq(sqrt^ex(o)(`r`), `pt`) on 14
coordinates, and takes the last weight as `h` times weight 5. It requires that the values `y0` weighted by eq at `fs`
sum to 1 + `value`, and that the weights combined by eq at `sp`, times `av` and 1 + `pv`, give `claim`. -/
def twist (g h : Lc R) (y0 : List (Lc R)) (fs r pt sp : Pt R) (value claim pv av : Lc R) : M R Unit := do
  let w ← eachFold O (none :: [5, 4, 3, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12, 13].map some) [] (rung O g r pt)
  let t ← mul O h (w.getD 5 [])
  let two ← each O [(y0, fs), (w ++ [t], sp)] fun x => slots O x.1 (toList 5 x.2)
  assertEq O (two.getD 0 []) (compl O value)
  let u ← mul O (two.getD 1 []) av
  assertMul u (compl O pv) claim

/-- Starts step 8 of the link by merging the points `tp` and `rt` on `n` + 8 coordinates. It requires the product of the
factors dn_k to have an inverse, and fixes a hinted claim by claim times that product = `dv`. It returns the claim and
the merged point without its four segment coordinates. -/
def merged (n : Nat) (tp rt : Pt R) (dv : Lc R) : M R (Lc R × Pt R) := do
  let s ← eachFold O (List.range (n + 8)) (one O, fun _ => []) (mergeAt O tp rt)
  let _ ← inv O s.1
  let claim ← hintE O
  assertMul claim s.1 dv
  pure (claim, cat (n + 1) s.2 (frm (n + 5) s.2))

/-- Runs step 8 of the link on the table claim (`rb`, `tp`, `rt`, `dv`). After `n` + 4 rounds of degree 4 it reads x_0 to
x_3, tests them against the claim, draws nu_0 and nu_1, reads Gv, Kv and Ua, and tests their Mix against the extension
of x at (nu_0, nu_1). It returns (nu_0, nu_1) followed by the point of the rounds, the coordinate of the half, and the
three values. -/
def bases (n : Nat) (rb tp rt : Pt R) (dv : Lc R) : T R (Pt R × Lc R × Lc R × Lc R × Lc R) := do
  let st ← lift (merged O n tp rt dv)
  let s ← eqRoundsD O 4 (n + 4) st
  let x ← readEs O 4
  lift (tableRows O rb x s.1)
  let nu ← chals O 2
  let gk ← readEs O 3
  let xv ← lift (mle O x nu)
  lift (sides O n (frm 4 s.2) (s.2 (n + 1)) (s.2 (n + 2)) (s.2 (n + 3)) (gk.getD 0 []) (gk.getD 1 []) (gk.getD 2 []) xv)
  pure (cat 2 (ofList nu) s.2, s.2 (n + 3), gk.getD 0 [], gk.getD 1 [], gk.getD 2 [])

/-- The output of steps 6 to 8 of the link: the fields of `Link.Tail` and two more values. The field `vA` holds VA, the
value of the claim on lane 31. The field `gaVal` holds Ua, the value of the claim on the bases of the block WA. -/
structure Tail (R : Type) extends Link.Tail R where
  (vA gaVal : Lc R)

/-- Runs steps 6 to 8 of the link from the claim `pv` at the point made of six coordinates of `u`, ten of `pp`, and `y`.
It runs Dense of height `n` + 1 and Bottom(`n` + 4), reads VL, VK and VA, tests their Mix against the value of the bit
claim, and calls `bases` on the table claim. The word coordinates stay in the order (low, seg, s0, s1, half), and the
returned row point is the bit claim's row point followed by the word coordinates from seg on. -/
def roots (n : Nat) (u pp : Pt R) (y pv : Lc R) : T R (Tail R) := do
  let l ← dense O 10 7 (n + 1) (pv, cat 6 u (cat 10 pp fun _ => y))
  let o ← bot O 10 (n + 4) l
  let v ← readEs O 3
  boundary O
  lift (sides O n o.word (o.word (n + 1)) (o.word (n + 2)) (o.word (n + 3)) (v.getD 0 []) (v.getD 1 []) (v.getD 2 [])
    o.value)
  let t ← bases O n o.rb o.tp o.rt o.dv
  pure ⟨⟨cat 10 o.row (frm (n - 3) o.word), o.bit, o.word, v.getD 0 [], v.getD 1 [], t.1, t.2.1, t.2.2.1, t.2.2.2.1⟩,
    v.getD 2 [], t.2.2.2.2⟩

/-- Runs steps 1 to 8 of the link on the point `xi` and the values LL0 = `ll` and NL0 = `nl`. It requires that `xi` has 13
coordinates and that `n` is at least 6. It returns the claim of link 0, the claim on O2, the claim on omega, the claim
VA, and the points gp, kp and ap with their values, where ap has the half coordinate zero. -/
def verify (n : Nat) (xi : List (Lc R)) (ll nl : Lc R) : T R (Top.Any.LinkOut R) := do
  lift (need (xi.length == 13 && decide (6 ≤ n)))
  let om ← chal O
  let v ← lift (mulAdd O om (add O ll nl) ll)
  let l ← dense O 6 8 5 (v, cat 10 (ofList xi) (cat 1 (fun _ => om) (frm 10 (ofList xi))))
  let y0 ← readSlots O
  let g ← chal O
  let h ← chal O
  let claim ← lift (horner O g h y0)
  let s ← plainRounds O 29 claim
  let d := s.2
  let pt : Pt R := fun k => if k < 6 then d (5 - k) else d k
  let sp : Pt R := fun k => d (18 - k)
  let pp : Pt R := fun k => if k < 4 then d (22 - k) else d (19 + k)
  let pv ← readE O
  let av ← readE O
  boundary O
  lift (twist O g h y0 (frm 6 l.2) (cat 6 l.2 (frm 11 l.2)) pt sp l.1 s.1 pv av)
  let t ← roots O n pt pp (pt 13) pv
  pure {
    l := {
      row := toList n (cat 4 (frm 2 t.bit) t.word)
      word := toList 10 (cat 2 (frm 4 t.row) (cat 2 t.bit (frm 8 t.row)))
      bit := toList 6 (cat 2 (frm 6 t.row) t.row)
      value := t.vL }
    kKey := toList n (cat 6 t.bit t.word), kU := toList 6 t.row, kPi := toList 8 (frm 6 t.row)
    kValue := t.vK
    gPt := toList (n + 2) t.gPt ++ [t.half], gValue := t.gVal
    gkPt := toList n t.gPt ++ [t.half], gkValue := t.gkVal
    kHalf := t.word (n + 3)
    omega := ⟨toList 12 (cat 5 sp (frm 6 pt)), toList 10 pp, av⟩
    a := {
      row := toList n (cat 3 (frm 3 t.bit) t.word)
      word := toList 12 (cat 7 (frm 6 t.row) (cat 3 t.bit (frm 13 t.row)))
      bit := toList 6 t.row
      value := t.vA }
    gaPt := toList (n + 3) t.gPt ++ [[]], gaValue := t.gaVal }

/-- The data from which the weights of the four links on O1 are evaluated. The field `blockL` holds the bit point of link
0 and then its word point with four ones put in after coordinate 7, and `clear` holds the point of link 1. The field
`planes` holds the bit point and word point of link 2, and `cw` holds the 13 coordinates cw' of link 3. -/
structure Links (R : Type) where
  blockL : List (Lc R)
  clear : Point R
  (planes cw : List (Lc R))

/-- Builds the four links on O1 from the claims `l` (link 0) and `a` (link 2) and the digest words `words`. It draws u for
the point and value of link 1, draws u', cuts its repeated squares into cw' (the first 13) and cs' (the rest), and
takes Pv as a hint. It returns the data for the weights, the four links with slot point, base, count of word
coordinates and value, and the claim (cs', cw', Pv) on the record table. -/
def pushLinks (n : Nat) (l a : Top.BitClaim R) (words : List (Lc R)) :
    T R (Links R × List (Top.Link R) × Top.MessageClaim R) := do
  let u ← chal O
  let p ← lift (point O u n)
  let v ← lift (value O words p)
  let u' ← chal O
  let c ← lift (scope O (squares O (12 + n) u'))
  let pv ← lift (hintE O)
  pure (⟨l.bit ++ (l.word.take 8 ++ List.replicate 4 (one O) ++ l.word.drop 8), p, a.bit ++ a.word, c.take 13⟩,
    [⟨l.row, 114688, 14, l.value⟩, ⟨p.pl, 114688, 13, v⟩, ⟨a.row, 126976, 12, a.value⟩, ⟨c.drop 13, 122880, 13, pv⟩],
    ⟨c.drop 13, c.take 13, pv⟩)

/-- The weight of link 1, which ties the digest words to O1. It is `Link.weight` at `ps` and at `pj` without its
coordinates 8 to 11, times the product of these four coordinates. -/
def clearWeight (p : Point R) (ps pj : List (Lc R)) : M R (Lc R) := do
  let w ← Link.weight O p ps (pj.take 8 ++ pj.drop 12)
  prod O (cut pj 8 4 ++ [w])

/-- The point whose coordinate i is the product of coordinate i of `a` and coordinate i of `b`, for i below `n`. Each
product is the weight of the case that bit i is 1 at both points. -/
def ones (n : Nat) (a b : Pt R) : M R (Pt R) := do
  let o ← each O (List.range n) fun i => mul O (a i) (b i)
  pure (ofList o)

/-- The sum 1 + `a` + `b` + `ab`. It equals (1 + `a`)(1 + `b`) when `ab` is the product of `a` and `b`. -/
def zero (a b ab : Lc R) : Lc R := sum O [one O, a, b, ab]

/-- The value of eq on the first `n` coordinates of the points `a` and `b`. -/
def eqOn (n : Nat) (a b : Pt R) : M R (Lc R) := eqEval O (toList n a) (toList n b)

/-- The sum over k < 6 of eq(`a`, k) eq(`b`, k), on the first three coordinates of the two points. This holds when `o0`
and `o1` are the products of the two points at coordinates 1 and 2. -/
def six (a b : Pt R) (o0 o1 : Lc R) : M R (Lc R) := do
  let all ← eqOn O 2 (frm 1 a) (frm 1 b)
  let top ← mul O o0 o1
  mul O (eq1 O (a 0) (b 0)) (add O all top)

/-- The part of the weight of link 3 on lane 30: the sum of eq(`cw`, a) eq(`pj`, a) over the addresses a at steps 120 to
127 of blocks below 30. The caller passes the coordinate products `o`, the value `e3` of eq on coordinates 0 to 2, and
the products `top` and `o46` of `o` over coordinates 8 to 11 and 4 to 6. -/
def onRho (cw pj o : Pt R) (e3 top o46 : Lc R) : M R (Lc R) := do
  let all ← eqOn O 4 (frm 8 cw) (frm 8 pj)
  let blocks ← mul O (eq1 O (cw 7) (pj 7)) (add O all top)
  prod O [e3, o 3, o46, blocks, zero O (cw 12) (pj 12) (o 12)]

/-- The part of the weight of link 3 on steps 92 to 127 of the blocks k + 8 y with k < 6, without the factor for lane 31.
These steps hold the addresses of Pub and of Dst in those blocks. The caller passes the coordinate products `o` and
the values `e2` and `e3` of eq on the first two and three coordinates. -/
def onOwn (cw pj o : Pt R) (e2 e3 : Lc R) : M R (Lc R) := do
  let e5 ← prod O [e3, eq1 O (cw 3) (pj 3), eq1 O (cw 4) (pj 4), o 5]
  let low ← prod O [e2, o 2, o 3, o 4, zero O (cw 5) (pj 5) (o 5)]
  let k ← six O (frm 7 cw) (frm 7 pj) (o 8) (o 9)
  let y ← eqOn O 2 (frm 10 cw) (frm 10 pj)
  prod O [add O e5 low, o 6, k, y]

/-- The part of the weight of link 3 on the sources of copies, without the factor for lane 31. It is the sum over d in Dst
of eq(`cw`, d) eq(`pj`, source of d) on coordinates 0 to 11. The copy at step 96 + e of block k + 8 y (e < 23, k < 6)
has its source at step y + 4 e of block 6 + (k mod 2) + 8 floor(k / 2). -/
def onSource (cw pj : Pt R) : M R (Lc R) := do
  let b := frm 2 pj
  let o ← ones O 5 cw b
  let l3 ← eqOn O 3 cw b
  let h2 ← eqOn O 2 (frm 3 cw) (frm 3 b)
  let from24 ← mul O (o 3) (o 4)
  let most ← mul O l3 (add O h2 from24)
  let at23 ← prod O [o 0, o 1, o 2, zero O (cw 3) (b 3) (o 3), o 4]
  let kb := cat 1 (frm 7 pj) (frm 10 pj)
  let ko ← ones O 2 (frm 8 cw) (frm 1 kb)
  let k ← six O (frm 7 cw) kb (ko 0) (ko 1)
  let y ← eqOn O 2 (frm 10 cw) pj
  prod O [cw 5, cw 6, pj 8, pj 9, add O most at23, k, y]

/-- The sum over addresses a of eq(`pj`, a) om[a], where om is taken at the point `cw`. It adds `onRho` to the product at
coordinate 12 times three parts on lane 31. These parts are `onOwn`, `onSource` and the words of mu at steps 112 to
119 of block 31. -/
def byAddress (cw pj : Pt R) : M R (Lc R) := do
  let o ← ones O 13 cw pj
  let e2 ← eqOn O 2 cw pj
  let e3 ← mul O e2 (eq1 O (cw 2) (pj 2))
  let o78 ← prod O [o 8, o 9]
  let o11 ← prod O [o 10, o 11]
  let top ← mul O o78 o11
  let o46 ← prod O [o 4, o 5, o 6]
  let rho ← onRho O cw pj o e3 top o46
  let own ← onOwn O cw pj o e2 e3
  let src ← onSource O cw pj
  let mu ← prod O [e3, zero O (cw 3) (pj 3) (o 3), o46, o 7, top]
  let lane31 ← mul O (o 12) (sum O [own, src, mu])
  pure (add O rho lane31)

/-- The weight of link 3: `byAddress` times the product over k < 6 of 1 + ps_k (1 + X^(2^k)). It requires that `ps` has 6
coordinates and that `pj` and `cw` have 13 each. -/
def weight (cw ps pj : List (Lc R)) : M R (Lc R) := do
  need (ps.length == 6 && pj.length == 13 && cw.length == 13)
  let w ← byAddress O (ofList cw) (ofList pj)
  prod O ((List.range 6).map (fun k => add O (one O) (scale O (ps.getD k []) (O.ck (1 ^^^ 2 ^ 2 ^ k)))) ++ [w])

/-- The weight of link `q` at the bit point `ps` and the word point `pj`. Links 0 and 2 take eq of their stored point with
`ps` followed by `pj`, and link 1 takes `clearWeight`. Every other `q` takes `weight`, the weight of link 3. -/
def linkEval (p : Links R) (q : Nat) (ps pj : List (Lc R)) : M R (Lc R) :=
  match q with
  | 0 => eqEval O p.blockL (ps ++ pj)
  | 1 => clearWeight O p.clear ps pj
  | 2 => eqEval O p.planes (ps ++ pj)
  | _ => weight O p.cw ps pj

end Aggregate.Iop.Fidelity.Link.Any
