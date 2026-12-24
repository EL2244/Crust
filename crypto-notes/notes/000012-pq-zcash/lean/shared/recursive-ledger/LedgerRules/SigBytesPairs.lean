import LedgerRules.SigBytesFill
/-! The signer, and what a valid signature is compared with: pairs (input of the verifier, honest input under the same address). -/
namespace ChainSigSet
open TowerField RowChecker Leaf CompiledCircuits
/-- secret values by address: layer, key -> 64 chain starts; index, tree, leaf -/
structure Sec where
  w : Nat → List Bool → List (L K)
  f : List Bool → Nat → List Bool → L K
abbrev Pairs := List (List K × List K)
variable (c : Cf) (k : Dg) (z : Sec)
section
variable (adr : Nat → List Bool → L K) (leaf : List Bool → Dg)
/-- node of height h above the index bits bs -/
def node : Nat → List Bool → Dg
  | 0, bs => leaf bs
  | h + 1, bs => kh (kL c) k (flat [adr (h + 1) bs, lo (node h (false :: bs)), lo (node h (true :: bs))])
def auth : Nat → Nat → List Bool → List (L K)
  | n + 1, j, b :: bs => lo (node c k adr leaf j ((!b) :: bs)) :: auth n (j + 1) bs
  | _, _, _ => []
def nodeI (j : Nat) (x : Dg) (b : Bool) (bs : List Bool) (s : L K) : List K := flat [adr (j + 1) bs, if b then s else lo x, if b then lo x else s]
def climbP : Nat → Dg → List Bool → List (L K) → Pairs
  | j, x, b :: bs, s :: ss => let u := nodeI adr j x b bs s
      (u, flat [adr (j + 1) bs, lo (node c k adr leaf j (false :: bs)), lo (node c k adr leaf j (true :: bs))]) :: climbP (j + 1) (kh (kL c) k u) bs ss
  | _, _, _, _ => []
/-- input of the last call -/
def climbI : Nat → List K → List Bool → List (L K) → List K
  | j, w, b :: bs, s :: ss => climbI (j + 1) (nodeI adr j (kh (kL c) k w) b bs s) bs ss
  | _, w, _, _ => w
end
/-- value at position p of the chain that starts at x -/
def cval (g : Bool → Bool → L K → L K) (x : L K) : Nat → L K
  | 0 => g false false (g true false (g false true x))
  | 1 => g true false (g false true x)
  | 2 => g false true x
  | _ => x
def grind (p : K → Bool) : Nat → Nat → Option K
  | 0, _ => none
  | n + 1, t => if p (n64 t) then some (n64 t) else grind p n (t + 1)
section
variable (d l : Nat) (bs : List Bool)
def vals (p : Nat → Nat) : List (L K) := (z.w l bs).zipIdx.map fun v => cval (step (kL c) k l bs · · (.twoPow 64 v.2)) v.1 (p v.2)
def adW (j : Nat) (b : List Bool) : L K := ((kL c).n 0 b, ad (kL c) 3 l j)
def leafW (b : List Bool) : Dg := kh (kL c) k (two (kL c) k l b (vals c k z l b fun _ => 0))
/-- the least counter whose digest has sum d and is windowed -/
def ctr (x : Dg) : Option K := grind (fun t => let y := msg (kL c) k l bs x t; sumOk d y && win d y 0 0 64) (2 ^ 24) 0
def stepI (p : Nat) (t : K) (x : L K) : List K := [(kL c).n 0 bs, ad (kL c) 1 l 0 ^^^ (kL c).n 14 [p == 1, p == 2], x.1, x.2, t]
def runP (t : K) (x : L K) : Nat → L K → Pairs
  | 0, _ => []
  | p + 1, v => (stepI c l bs p t v, stepI c l bs p t (cval (step (kL c) k l bs · · t) x (p + 1))) :: runP t x p (th (kL c) k (stepI c l bs p t v))
def msgI (x : Dg) (t : K) : List K := [(kL c).n 0 bs, ad (kL c) 4 l 0, x.a, x.b, t]
end
variable (d : Nat)
def signL : List Nat → List Bool → Dg → Option (List (Lay K))
  | [], _, _ => some []
  | h :: r, bs, x => let l := r.length
      (ctr c k d l bs x).bind fun t => (signL r (bs.drop h) (node c k (adW c l) (leafW c k z l) h (bs.drop h))).map
        (⟨t, vals c k z l bs (digit (msg (kL c) k l bs x t)), auth c k (adW c l) (leafW c k z l) h 0 bs⟩ :: ·)
/-- x = message of the layer in the signature, x0 = the one message that the honest key signs. Second part: some chain is opened at its true value above the honest opening. -/
def walkP : List (Lay K) → List Bool → Dg → Dg → Pairs × Bool
  | [], _, _, _ => ([], false)
  | y :: r, bs, x, x0 => let l := r.length; let h := y.path.length; let m := msg (kL c) k l bs x y.ctr; let e := ends (step (kL c) k l bs) m y.vs; let e0 := vals c k z l bs fun _ => 0
      let t := ctr c k d l bs x0; let m0 := (t.map (msg (kL c) k l bs x0)).getD (0, 0)
      let u := walkP r (bs.drop h) (up (kL c) k l bs e y.path) (node c k (adW c l) (leafW c k z l) h (bs.drop h))
      ((msgI c l bs x y.ctr, msgI c l bs x0 (t.getD 0)) :: (leafI (kL c) l bs 0 (e.take 59), leafI (kL c) l bs 0 (e0.take 59)) :: (two (kL c) k l bs e, two (kL c) k l bs e0) ::
        (climbP c k (adW c l) (leafW c k z l) 0 (kh (kL c) k (two (kL c) k l bs e)) bs y.path ++
        (((y.vs.zip (z.w l bs)).zipIdx.flatMap fun v => runP c k l bs (.twoPow 64 v.2) v.1.2 (digit m v.2) v.1.1) ++ u.1)),
       y.vs == vals c k z l bs (digit m) && (List.range 64).any (fun i => digit m0 i < digit m i) || u.2)
def walkI : List (Lay K) → List Bool → List K → List K
  | [], _, w => w
  | y :: r, bs, w => let l := r.length
      walkI r (bs.drop y.path.length) (climbI c k (adW c l) 0 (two (kL c) k l bs (ends (step (kL c) k l bs) (msg (kL c) k l bs (kh (kL c) k w) y.ctr) y.vs)) bs y.path)
section
variable (a : Nat) (ib : List Bool)
def adF (i j : Nat) (b : List Bool) : L K := ((kL c).n 0 ib, ad (kL c) 6 j (512 * i) ^^^ (kL c).n 14 b)
def secI (i : Nat) (b : List Bool) (x : L K) : List K := [(kL c).n 0 ib, ad (kL c) 5 0 (512 * i) ^^^ (kL c).n 14 b, x.1, x.2]
def leafF (i : Nat) (b : List Bool) : Dg := kh (kL c) k (secI c ib i b (z.f ib i b))
def signF : Nat → Nat → List Bool → List (L K × List (L K))
  | 0, _, _ => []
  | n + 1, i, fb => (z.f ib i (fb.take a), auth c k (adF c ib i) (leafF c k z ib i) a 0 (fb.take a)) :: signF n (i + 1) (fb.drop a)
def keyI (r : List (L K)) : List K := (kL c).n 0 ib :: 7 :: flat r
def roots (n i : Nat) : List (L K) := (List.range' i n).map fun i => lo (node c k (adF c ib i) (leafF c k z ib i) a [])
def treesP : Nat → List Bool → List (L K × List (L K)) → Pairs
  | _, _, [] => []
  | i, fb, t :: l => let b := fb.take a; (secI c ib i b t.1, secI c ib i b (z.f ib i b)) ::
      (climbP c k (adF c ib i) (leafF c k z ib i) 0 (kh (kL c) k (secI c ib i b t.1)) b t.2 ++ treesP (i + 1) (fb.drop a) l)
end
variable (S : Set) (ak m : Dg)
def root : Dg := node c k (adW c 0) (leafW c k z 0) (S.hs.headD 0) []
def sign (p r : Dg) : Option (Sig K) := let k := key (kL c) S p; let u := draw S (digest (kL c) k ak m r)
  (signL c k z S.d S.hs.reverse u.1 (kh (kL c) k (keyI c u.1 (roots c k z S.a u.1 S.k 0)))).map (⟨p, r, signF c k z S.a u.1 S.k 0 u.2, ·⟩)
def addrPairs (g : Sig K) : Pairs × Bool := let k := key (kL c) S g.p; let u := draw S (digest (kL c) k ak m g.r); let q := keyI c u.1 (roots c k z S.a u.1 S.k 0)
  let w := walkP c k z S.d g.lays u.1 (fors (kL c) k S.a u.1 u.2 g.fors) (kh (kL c) k q)
  ((keyI c u.1 (trees (kL c) k S.a ((kL c).n 0 u.1) 0 u.2 g.fors), q) :: (treesP c k z S.a u.1 0 u.2 g.fors ++ w.1), w.2)
/-- input of the verifier's last call -/
def last (g : Sig K) : List K := let k := key (kL c) S g.p; let u := draw S (digest (kL c) k ak m g.r)
  walkI c k g.lays u.1 (keyI c u.1 (trees (kL c) k S.a ((kL c).n 0 u.1) 0 u.2 g.fors))
/-! Secrets from a seed: output block t of keyed BLAKE3 on (64 bytes, the word 1). -/
def xof (q x y : Dg) (ts : List Nat) : List (Dg × Dg) := let s := cmpC c 64 17 q x y; ts.map fun t => c (n64 t) (n64 (8 + 2 ^ 32 * 26)) s ⟨1, 0, 0, 0⟩ Z
def four (y : Dg × Dg) : List (L K) := [(y.1.a, y.1.b), (y.1.c, y.1.d), (y.2.a, y.2.b), (y.2.c, y.2.d)]
def secOf (q : Dg) : Sec := ⟨fun l bs => (xof c q ⟨(kL c).n 0 bs, ad (kL c) 9 l 0, 0, 0⟩ Z (.range 16)).flatMap four,
   fun ib i b => ((xof c q ⟨(kL c).n 0 ib, ad (kL c) 10 0 (512 * i), 0, 0⟩ Z [LedgerRules.ChainCircuits.ofBits (b.drop 2)]).flatMap four).getD (LedgerRules.ChainCircuits.ofBits (b.take 2)) (0, 0)⟩
def sub (seed : Dg) (path : K) (r : Nat) : Dg × Dg := (xof c seed ⟨path, ad (kL c) 11 0 r, 0, 0⟩ S.id [0]).headD (Z, Z)
def keyOf (seed : Dg) (path : K) : Dg := root c (key (kL c) S (sub c S seed path 1).1) (secOf c (sub c S seed path 0).1) S
/-- the device: seed, path, 8 bytes of coin or 0, message -/
def signOf (seed : Dg) (path opt : K) : Option (Sig K) := let u := sub c S seed path 0
  sign c (secOf c u.1) S (keyOf c S seed path) m (sub c S seed path 1).1 ((xof c u.2 ⟨opt, 12, 0, 0⟩ m [0]).headD (Z, Z)).1
def Sig.words (g : Sig K) : List K := g.p.l ++ g.r.l ++ (g.fors.flatMap (fun u => flat (u.1 :: u.2)) ++ g.lays.flatMap fun u => u.ctr :: (flat u.vs ++ flat u.path))
end ChainSigSet
