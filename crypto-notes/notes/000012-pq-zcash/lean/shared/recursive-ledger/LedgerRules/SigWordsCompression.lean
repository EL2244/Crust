import LedgerRules.GroundSigSigner
/-! SC over any function O (first block, words) -> 64 bytes; on BLAKE3 it is the instance xo. The calls of the verifier. c only names the word operations. -/
namespace QuantumVerifier
open TowerField Leaf CompiledCircuits
open ChainSigSet (kL kh ad)
open WordSigSet (L Lay Sig Set Sec lo flat pair keyI msgI one tg digit cut slack sumOk ends draw zb win cval grind adW stepI adF secI leafF)
abbrev Out := Dg × Dg
variable (c : Cf) (k : List K → Dg) (z : Sec)
def th (l : List K) : L K := lo (k l)
section
variable (adr : Nat → List Bool → K × K) (leaf : List Bool → List K)
def climb : Nat → List K → List Bool → List (L K) → List K
  | j, w, b :: bs, s :: ss => climb (j + 1) (pair (kL c) (adr (j + 1) bs) b (th k w) s) bs ss
  | _, w, _, _ => w
def climbC : Nat → List K → List Bool → List (L K) → List (List K)
  | j, w, b :: bs, s :: ss => w :: climbC (j + 1) (pair (kL c) (adr (j + 1) bs) b (th k w) s) bs ss
  | _, _, _, _ => []
def node : Nat → List Bool → List K
  | 0, bs => leaf bs
  | h + 1, bs => (adr (h + 1) bs).1 :: (adr (h + 1) bs).2 :: flat [th k (node h (false :: bs)), th k (node h (true :: bs))]
def auth : Nat → Nat → List Bool → List (L K)
  | n + 1, j, b :: bs => th k (node k adr leaf j ((!b) :: bs)) :: auth n (j + 1) bs
  | _, _, _ => []
end
section
variable (a : Nat) (ib : List Bool)
def trees : Nat → List Bool → List (L K × List (L K)) → List (List K)
  | _, _, [] => []
  | i, fb, t :: l => (climb c k (adF c ib i) 0 (secI c ib i (fb.take a) t.1) (fb.take a) t.2).drop 2 :: trees (i + 1) (fb.drop a) l
def treesC : Nat → List Bool → List (L K × List (L K)) → List (List K)
  | _, _, [] => []
  | i, fb, t :: l => climbC c k (adF c ib i) 0 (secI c ib i (fb.take a) t.1) (fb.take a) t.2 ++ treesC (i + 1) (fb.drop a) l
def halves (t : List (List K)) : List K := 0 :: 0 :: flat [th k (keyI (kL c) ib 0 (t.take 13)), th k (keyI (kL c) ib 1 (t.drop 13))]
def signF : Nat → Nat → List Bool → List (L K × List (L K))
  | 0, _, _ => []
  | n + 1, i, fb => (z.f ib i (fb.take a), auth k (adF c ib i) (leafF c z ib i) a 0 (fb.take a)) :: signF n (i + 1) (fb.drop a)
def roots (n i : Nat) : List (List K) := (List.range' i n).map fun i => (node k (adF c ib i) (leafF c z ib i) a []).drop 2
end
variable (v d : Nat)
section
variable (l : Nat) (bs : List Bool)
def step (u t : Bool) (tag : K × K) (x : L K) : L K := th k [(kL c).n 0 bs, ad (kL c) 1 l 0 ^^^ (kL c).n 14 [u, t], x.1, x.2.1, x.2.2, tag.1, tag.2]
def runC (t : K × K) : Nat → L K → List (List K)
  | 0, _ => []
  | p + 1, u => stepI c l bs p t u :: runC t p (th k (stepI c l bs p t u))
def two (e : List (L K)) : List K := (kL c).n 0 bs :: ad (kL c) 2 l 1 :: (flat [th k (one (kL c) l bs e)] ++ (flat e).drop 117)
def msg (x : List K) (t : K) : Dg := slack v d (cut v (k (msgI (kL c) l bs x t)))
def vals (p : Nat → Nat) : List (L K) := (z.w l bs).zipIdx.map fun x => cval (step c k l bs · · (tg x.2)) x.1 (p x.2)
def leafW (b : List Bool) : List K := two c k l b (vals c k z l b fun _ => 0)
def ctr (x : List K) : Option K := grind fun t => let y := msg c k v d l bs x t; sumOk d y && win v d y 0 0 v
end
def walk : List (Lay K) → List Bool → List K → Option Dg
  | [], _, x => some (k x)
  | y :: r, bs, x => let m := msg c k v d r.length bs x y.ctr
      if sumOk d m then walk r (bs.drop y.path.length) (climb c k (adW c r.length) 0 (two c k r.length bs (ends (step c k r.length bs) m y.vs)) bs y.path) else none
def walkC : List (Lay K) → List Bool → List K → List (List K)
  | [], _, x => [x]
  | y :: r, bs, x => let l := r.length; let m := msg c k v d l bs x y.ctr; let e := ends (step c k l bs) m y.vs
      msgI (kL c) l bs x y.ctr :: ((y.vs.zipIdx.flatMap fun x => runC c k l bs (tg x.2) (digit m x.2) x.1) ++ one (kL c) l bs e ::
        (climbC c k (adW c l) 0 (two c k l bs e) bs y.path ++ walkC r (bs.drop y.path.length) (climb c k (adW c l) 0 (two c k l bs e) bs y.path)))
def signL : List Nat → List Bool → List K → Option (List (Lay K))
  | [], _, _ => some []
  | h :: r, bs, x => let l := r.length
      (ctr c k v d l bs x).bind fun t => (signL r (bs.drop h) (node k (adW c l) (leafW c k z l) h (bs.drop h))).map
        (⟨t, vals c k z l bs (digit (msg c k v d l bs x t)), auth k (adW c l) (leafW c k z l) h 0 bs⟩ :: ·)
variable (S : Set)
def zero (y : Out) : Bool := (zb S (draw S y).2).all (!·)
/-- y = the digest -/
def ver (ak : Dg) (y : Out) (g : Sig K) : Bool := let u := draw S y
  g.shape S && g.ctrs.all (· &&& 0xffffffff == 0) && zero S y && walk c k S.v S.d g.lays u.1 (halves c k u.1 (trees c k S.a u.1 0 u.2 g.fors)) == some ak
def verC (y : Out) (g : Sig K) : List (List K) := let u := draw S y; let t := trees c k S.a u.1 0 u.2 g.fors
  treesC c k S.a u.1 0 u.2 g.fors ++ keyI (kL c) u.1 0 (t.take 13) :: keyI (kL c) u.1 1 (t.drop 13) :: walkC c k S.v S.d g.lays u.1 (halves c k u.1 t)
def root : Dg := k (node k (adW c 0) (leafW c k z 0) (S.hs.headD 0) [])
def sgn (p : Dg) (x : Dg × Out) : Option (Sig K) := let u := draw S x.2
  (signL c k z S.v S.d S.hs.reverse u.1 (halves c k u.1 (roots c k z S.a u.1 S.k 0))).map (⟨p, x.1, signF c k z S.a u.1 S.k 0 u.2, ·⟩)
def digI (m r : Dg) : List K := [r.a, 8 ^^^ r.d, r.b, r.c, m.a, m.b, m.c, m.d]
def tr (R : Nat → L K) (t : K) : Dg := let r := R (t.toNat / 256); ⟨r.1, r.2.1, r.2.2, (t &&& 255) <<< (32 : Nat)⟩
/-- the first try whose digest f has the zero bits, and that digest -/
def first (R : Nat → L K) (f : Dg → Out) : Option (Dg × Out) := (ChainSigSet.grind (fun t => zero S (f (tr R t))) (2 ^ 24) 0).map fun t => (tr R t, f (tr R t))
variable (O : Dg → List K → Out)
def verify (ak m : Dg) (g : Sig K) : Bool := ver c (O g.p · |>.1) S ak (O g.p (digI m g.r)) g
/-- the words that the verifier hashes under g.p, in its order -/
def calls (m : Dg) (g : Sig K) : List (List K) := digI m g.r :: verC c (O g.p · |>.1) S (O g.p (digI m g.r)) g
def key (p : Dg) : Dg := root c (O p · |>.1) z S
def sign (p : Dg) (R : Nat → L K) (m : Dg) : Option (Sig K) := (first S R fun r => O p (digI m r)).bind (sgn c (O p · |>.1) z S p)
/-! The instance: 64 bytes of BLAKE3's output on (p, id, words). -/
def xN : Nat → Dg → List K → Out
  | 0, k, l => c 0 (n64 (8 * l.length + 2 ^ 32 * 10)) k (ChainSigSet.d4 (kL c) l 0) (ChainSigSet.d4 (kL c) l 4)
  | n + 1, k, l => xN n (cmpC c 64 0 k (ChainSigSet.d4 (kL c) l 0) (ChainSigSet.d4 (kL c) l 4)) (l.drop 8)
def xo (p : Dg) (l : List K) : Out := xN c ((l.length - 1) / 8) (WordSigSet.key (kL c) S p) l
variable {c z S} {q : Dg}
theorem xo_1 (p) : (xo c S p · |>.1) = kh (kL c) (WordSigSet.key (kL c) S p) := by
  have : ∀ n k l, (xN c n k l).1 = ChainSigSet.khN (kL c) n k l := fun n => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => exact fun _ _ => ih _ _
  exact funext fun _ => this ..
theorem b_climb {adr} : ∀ ss bs j w, climb c (kh (kL c) q) adr j w bs ss = WordSigSet.climb (kL c) q adr j w bs ss
  | [], [], _, _ | [], _ :: _, _, _ | _ :: _, [], _, _ => rfl
  | _ :: ss, _ :: _, _, _ => b_climb ss ..
theorem b_node {adr leaf} : ∀ h b, node (kh (kL c) q) adr leaf h b = WordSigSet.node c q adr leaf h b
  | 0, _ => rfl
  | h + 1, _ => by rw [node, b_node h, b_node h]; rfl
theorem b_auth {adr leaf} : ∀ n j b, auth (kh (kL c) q) adr leaf n j b = WordSigSet.auth c q adr leaf n j b
  | 0, _, _ | _ + 1, _, [] => rfl
  | n + 1, _, _ :: _ => by rw [auth, b_node, b_auth n]; rfl
theorem b_trees {a ib} : ∀ l i fb, trees c (kh (kL c) q) a ib i fb l = WordSigSet.trees (kL c) q a ((kL c).n 0 ib) i fb l
  | [], _, _ => rfl
  | _ :: l, _, _ => by rw [trees, b_climb, b_trees l]; rfl
theorem b_signF {a ib} : ∀ n i fb, signF c (kh (kL c) q) z a ib n i fb = WordSigSet.signF c q z a ib n i fb
  | 0, _, _ => rfl
  | n + 1, _, _ => by rw [signF, b_auth, b_signF n]; rfl
theorem b_walk {v d} : ∀ l b x, walk c (kh (kL c) q) v d l b x = WordSigSet.walk c q v d l b x
  | [], _, _ => rfl
  | _ :: l, _, _ => by simp only [walk, b_climb, b_walk l]; rfl
attribute [local irreducible] grind ChainSigSet.grind
theorem b_signL {v d} : ∀ l b x, signL c (kh (kL c) q) z v d l b x = WordSigSet.signL c q z v d l b x
  | [], _, _ => rfl
  | _ :: l, _, _ => by simp only [signL, b_node, b_auth, b_signL l]; rfl
/-- on BLAKE3, SC is the instance xo -/
theorem xo_d (p m r) : xo c S p (digI m r) = WordSigSet.digest c (WordSigSet.key (kL c) S p) m r := by simp only [xo, digI, List.length_cons, List.length_nil, xN]; rfl
theorem verify_xo (ak m g) : verify c S (xo c S) ak m g = WordSigSet.verify c S ak m g := by simp only [verify, ver, xo_1, xo_d, b_walk, b_trees]; rfl
theorem key_xo (sd) : key c (WordSigSet.secOf c S.v (WordSigSet.sub c S sd 0).1) S (xo c S) (WordSigSet.sub c S sd 1).1 = WordSigSet.keyOf c S sd := by rw [key, xo_1, root, b_node]; rfl
theorem sign_xo (sd m) : let u := WordSigSet.sub c S sd 0
    sign c (WordSigSet.secOf c S.v u.1) S (xo c S) (WordSigSet.sub c S sd 1).1 (fun j => lo ((ChainSigSet.xof c u.2 ⟨0, 12, 0, 0⟩ m [j]).headD (Z, Z)).1) m = WordSigSet.signOf c S m sd := by
  simp only [sign, first, Option.bind_map, Function.comp_def, sgn, roots, xo_1, xo_d, b_node, b_signL, b_signF]; rfl
end QuantumVerifier
#print axioms QuantumVerifier.verify_xo
#print axioms QuantumVerifier.sign_xo
