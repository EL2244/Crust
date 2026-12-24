import LedgerRules.SigWordsFill
import LedgerRules.SigBytesPairs
/-! The signer, and what a valid signature is compared with: pairs (input of the verifier, honest input under the same address). -/
namespace WordSigSet
open TowerField RowChecker Leaf CompiledCircuits
open ChainSigSet (kL kh ad xof Pairs)
/-- secret values by address: layer, key -> chain starts; index, tree, leaf -/
structure Sec where
  w : Nat → List Bool → List (L K)
  f : List Bool → Nat → List Bool → L K
variable (c : Cf) (k : Dg) (z : Sec)
section
variable (adr : Nat → List Bool → K × K) (leaf : List Bool → List K)
/-- INPUT of the node of height h above the index bits bs -/
def node : Nat → List Bool → List K
  | 0, bs => leaf bs
  | h + 1, bs => (adr (h + 1) bs).1 :: (adr (h + 1) bs).2 :: flat [th (kL c) k (node h (false :: bs)), th (kL c) k (node h (true :: bs))]
def auth : Nat → Nat → List Bool → List (L K)
  | n + 1, j, b :: bs => th (kL c) k (node c k adr leaf j ((!b) :: bs)) :: auth n (j + 1) bs
  | _, _, _ => []
def climbP : Nat → List K → List Bool → List (L K) → Pairs
  | j, w, b :: bs, s :: ss => (w, node c k adr leaf j (b :: bs)) :: climbP (j + 1) (pair (kL c) (adr (j + 1) bs) b (th (kL c) k w) s) bs ss
  | _, _, _, _ => []
end
/-- value at position p of the chain that starts at x -/
def cval (g : Bool → Bool → L K → L K) (x : L K) : Nat → L K
  | 0 => g false false (g true false (g false true x))
  | 1 => g true false (g false true x)
  | 2 => g false true x
  | _ => x
/-- 2^32 t for the least t < 2^24 that passes -/
def grind (p : K → Bool) : Option K := (ChainSigSet.grind (fun t => p (t <<< (32 : Nat))) (2 ^ 24) 0).map fun t : K => t <<< (32 : Nat)
variable (v d : Nat)
section
variable (l : Nat) (bs : List Bool)
def vals (p : Nat → Nat) : List (L K) := (z.w l bs).zipIdx.map fun x => cval (step (kL c) k l bs · · (tg x.2)) x.1 (p x.2)
def adW (j : Nat) (b : List Bool) : K × K := ((kL c).n 0 b, ad (kL c) 3 l j)
def leafW (b : List Bool) : List K := two (kL c) k l b (vals c k z l b fun _ => 0)
/-- the least counter whose digits have sum d and are windowed -/
def ctr (x : List K) : Option K := grind fun t => let y := msg c k v d l bs x t; sumOk d y && win v d y 0 0 v
def stepI (p : Nat) (t : K × K) (x : L K) : List K := [(kL c).n 0 bs, ad (kL c) 1 l 0 ^^^ (kL c).n 14 [p == 1, p == 2], x.1, x.2.1, x.2.2, t.1, t.2]
def runP (t : K × K) (x : L K) : Nat → L K → Pairs
  | 0, _ => []
  | p + 1, u => (stepI c l bs p t u, stepI c l bs p t (cval (step (kL c) k l bs · · t) x (p + 1))) :: runP t x p (th (kL c) k (stepI c l bs p t u))
end
def signL : List Nat → List Bool → List K → Option (List (Lay K))
  | [], _, _ => some []
  | h :: r, bs, x => let l := r.length
      (ctr c k v d l bs x).bind fun t => (signL r (bs.drop h) (node c k (adW c l) (leafW c k z l) h (bs.drop h))).map
        (⟨t, vals c k z l bs (digit (msg c k v d l bs x t)), auth c k (adW c l) (leafW c k z l) h 0 bs⟩ :: ·)
/-- x = state of the verifier, x0 = the honest state (its pair is the one message that the honest key signs). Calls read by 24 bytes; calls read as digits;
    some chain is opened at its true value above the honest opening. -/
def walkP : List (Lay K) → List Bool → List K → List K → Pairs × Pairs × Bool
  | [], _, x, x0 => ([(x, x0)], [], false)
  | y :: r, bs, x, x0 => let l := r.length; let h := y.path.length; let m := msg c k v d l bs x y.ctr; let e := ends (step (kL c) k l bs) m y.vs
      let t := ctr c k v d l bs x0; let m0 := (t.map (msg c k v d l bs x0)).getD Z
      let u := walkP r (bs.drop h) (up (kL c) k l bs e y.path) (node c k (adW c l) (leafW c k z l) h (bs.drop h))
      ((one (kL c) l bs e, one (kL c) l bs (vals c k z l bs fun _ => 0)) :: (climbP c k (adW c l) (leafW c k z l) 0 (two (kL c) k l bs e) bs y.path ++
        (((y.vs.zip (z.w l bs)).zipIdx.flatMap fun x => runP c k l bs (tg x.2) x.1.2 (digit m x.2) x.1.1) ++ u.1)),
       (msgI (kL c) l bs x y.ctr, msgI (kL c) l bs x0 (t.getD 0)) :: u.2.1,
       y.vs == vals c k z l bs (digit m) && (List.range v).any (fun i => digit m0 i < digit m i) || u.2.2)
def walkI : List (Lay K) → List Bool → List K → List K
  | [], _, w => w
  | y :: r, bs, w => walkI r (bs.drop y.path.length) (up (kL c) k r.length bs (ends (step (kL c) k r.length bs) (msg c k v d r.length bs w y.ctr) y.vs) y.path)
section
variable (a : Nat) (ib : List Bool)
def adF (i j : Nat) (b : List Bool) : K × K := ((kL c).n 0 ib, ad (kL c) 6 j (1024 * i) ^^^ (kL c).n 14 b)
def secI (i : Nat) (b : List Bool) (x : L K) : List K := [(kL c).n 0 ib, ad (kL c) 5 0 (1024 * i) ^^^ (kL c).n 14 b, x.1, x.2.1, x.2.2]
def leafF (i : Nat) (b : List Bool) : List K := secI c ib i b (z.f ib i b)
def signF : Nat → Nat → List Bool → List (L K × List (L K))
  | 0, _, _ => []
  | n + 1, i, fb => (z.f ib i (fb.take a), auth c k (adF c ib i) (leafF c z ib i) a 0 (fb.take a)) :: signF n (i + 1) (fb.drop a)
def roots (n i : Nat) : List (List K) := (List.range' i n).map fun i => (node c k (adF c ib i) (leafF c z ib i) a []).drop 2
def treesP : Nat → List Bool → List (L K × List (L K)) → Pairs
  | _, _, [] => []
  | i, fb, t :: l => climbP c k (adF c ib i) (leafF c z ib i) 0 (secI c ib i (fb.take a) t.1) (fb.take a) t.2 ++ treesP (i + 1) (fb.drop a) l
end
variable (S : Set) (m : Dg)
def root : Dg := kh (kL c) k (node c k (adW c 0) (leafW c k z 0) (S.hs.headD 0) [])
def sign (p r : Dg) : Option (Sig K) := let k := key (kL c) S p; let u := draw S (digest c k m r)
  (signL c k z S.v S.d S.hs.reverse u.1 (halves (kL c) k u.1 (roots c k z S.a u.1 S.k 0))).map (⟨p, r, signF c k z S.a u.1 S.k 0 u.2, ·⟩)
def addrPairs (g : Sig K) : Pairs × Pairs × Bool := let k := key (kL c) S g.p; let u := draw S (digest c k m g.r); let t := trees (kL c) k S.a ((kL c).n 0 u.1) 0 u.2 g.fors; let q := roots c k z S.a u.1 S.k 0
  let w := walkP c k z S.v S.d g.lays u.1 (halves (kL c) k u.1 t) (halves (kL c) k u.1 q)
  ((keyI (kL c) u.1 0 (t.take 13), keyI (kL c) u.1 0 (q.take 13)) :: (keyI (kL c) u.1 1 (t.drop 13), keyI (kL c) u.1 1 (q.drop 13)) :: (treesP c k z S.a u.1 0 u.2 g.fors ++ w.1), w.2)
/-- input of the verifier's last call -/
def last (g : Sig K) : List K := let k := key (kL c) S g.p; let u := draw S (digest c k m g.r)
  walkI c k S.v S.d g.lays u.1 (fors (kL c) k S.a u.1 u.2 g.fors)
/-! Secrets from a seed: values cut in order from keyed BLAKE3's output on (64 bytes, the word 1). -/
def thr : Nat → List K → List (L K)
  | 0, _ => []
  | n + 1, l => (l.getD 0 0, l.getD 1 0, l.getD 2 0) :: thr n (l.drop 3)
def wds (q : Dg) (x y : K) (ts : List Nat) : List K := (xof c q ⟨x, y, 0, 0⟩ Z ts).flatMap fun u => u.1.l ++ u.2.l
def secOf (q : Dg) : Sec := ⟨fun l bs => thr v (wds c q ((kL c).n 0 bs) (ad (kL c) 9 l 0) (.range ((3 * v + 7) / 8))),
   fun ib i b => let j := 3 * LedgerRules.ChainCircuits.ofBits b; (thr 1 ((wds c q ((kL c).n 0 ib) (ad (kL c) 10 0 (1024 * i)) [j / 8, j / 8 + 1]).drop (j % 8))).headD (0, 0, 0)⟩
def sub (seed : Dg) (r : Nat) : Dg × Dg := ChainSigSet.sub c S.toSet seed 0 r
def keyOf (seed : Dg) : Dg := root c (key (kL c) S (sub c S seed 1).1) (secOf c S.v (sub c S seed 0).1) S
/-- try t: R from output block t / 256, counter t % 256 -/
def try' (q : Dg) (t : K) : Dg := let r := ((xof c q ⟨0, 12, 0, 0⟩ m [t.toNat / 256]).headD (Z, Z)).1; ⟨r.a, r.b, r.c, (t &&& 255) <<< (32 : Nat)⟩
/-- the device: seed and message, nothing else -/
def signOf (seed : Dg) : Option (Sig K) := let u := sub c S seed 0; let p := (sub c S seed 1).1; let k := key (kL c) S p
  (ChainSigSet.grind (fun t => (zb S (draw S (digest c k m (try' c m u.2 t))).2).all (!·)) (2 ^ 24) 0).bind fun t => sign c (secOf c S.v u.1) S m p (try' c m u.2 t)
def Sig.words (g : Sig K) : List K := g.p.l ++ g.r.l ++ (g.fors.flatMap (fun u => flat (u.1 :: u.2)) ++ g.lays.flatMap fun u => u.ctr :: (flat u.vs ++ flat u.path))
end WordSigSet
