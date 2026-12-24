import LedgerRules.WholeCircuitCheck
/-! The recursive back end, the frame of a node: own header > public words, root = the app's or the trapdoor call, rank band; each child's header, key, rank and id. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf
section
variable {α : Type} (f : Nat → Nat → Nat → D α → D α → D α → D α) (z : α) (n : Nat) (m : Nat → α)
def q4 (o : Nat) : D α := let g := fun i => if i < n then m i else z; ⟨g o, g (o + 1), g (o + 2), g (o + 3)⟩
def go : Nat → Nat → D α → D α
  | _, 0, s => s
  | i, c + 1, s => go (i + 1) c (f (i / 16) (8 * min 8 (n - 8 * i)) (16 + (i % 16 == 0).toNat + 2 * (c == 0).toNat) s (q4 z n m (8 * i)) (q4 z n m (8 * i + 4)))
/-- keyed BLAKE3 of n words, 128 < n <= 256; f counter length flags cv m0 m1 -/
def kh (k : D α) : D α := f 0 64 28 k (go f z n m 0 16 k) (go f z n m 16 ((n + 7) / 8 - 16) k)
end
def fT (t l fl : Nat) (k p q : D Tm) : D Tm := outs (ap (.call l fl false) (cs (n64 t) :: (k.l ++ p.l ++ q.l)))
def fV (c : Cf) (t l fl : Nat) (k p q : Dg) : Dg := (c (n64 t) (n64 (l + 2 ^ 32 * fl)) k p q).1
def v (i : Nat) : Tm := ap (.var i) []
def v4 (i : Nat) : D Tm := ⟨v i, v (i + 1), v (i + 2), v (i + 3)⟩
def xr (x y : Tm) : Tm := ap .xor [x, y]
/-- vanishes iff x < y; ge x y vanishes iff y <= x -/
def lt (x y : Tm) : Tm := .out 1 (ap .alu [x, xr y (cs (.allOnes 64)), cs 1])
def ge (x y : Tm) : Tm := ap .not [lt x y]
structure Cfg where
  n : Nat
  ids : List (List K)      -- for each child the ids that it may have
  (tp low : Bool)      -- the trapdoor branch is there; children are strictly lower
  (id lo hi : K)
  (ka kt t0 t1 : Dg)
def Cfg.kids (g : Cfg) : Nat := g.ids.length
/-- after the first nonzero word all are 0, their sum is 1, and x is the id that it picks -/
def pick (x : Tm) : Tm → Tm → Nat → List K → List Tm
  | r, s, _, [] => [xr r (cs 1), xr x s]
  | r, s, j, i :: l => ap .dot [r, v j] :: pick x (xr r (v j)) (xr s (ap (.sc i) [v j])) (j + 1) l
def Cfg.ks (g : Cfg) : List Nat := (List.range g.kids).map (1000 * · + 1000)
/-- header words id, rank, key, root, acc at variables 0.. (child j: 1000 (j + 1)..); 300 the app's root, 304 the bit, 308 s.
    Ports: the app's root; for each child its root, then digest, id, rank as the verifier reads them -/
def stm (g : Cfg) : Stm := let b := ap (.bit 304) []; let y := ap (.call 33 27 true) (cs 0 :: ((v4 308).l ++ (mapD cs g.kt).l ++ [cs 255, cs 0, cs 0, cs 0]))
  ⟨xr (v 0) (cs g.id) :: ge (v 1) (cs g.lo) :: ge (cs g.hi) (v 1) :: (if g.tp then (zip (fun p q => ap .gate [xr p q, ap .not [b]]) (v4 6) (v4 300)).l ++
      (g.t0.l ++ g.t1.l).zipIdx.map (fun x => ap .gate [xr (.out x.2 y) (cs x.1), b]) else (zip xr (v4 6) (v4 300)).l) ++
      g.ks.flatMap fun o => (if g.low then lt (v (o + 1)) (v 1) else ge (v 1) (v (o + 1))) :: (zip xr (v4 (o + 2)) (v4 2)).l ++ pick (v o) (cs 0) (cs 0) (o + 500) (g.ids.getD (o / 1000 - 1) []),
    (kh fT (cs 0) g.n v (mapD cs g.ka)).l ++ [v 0, v 1, cs 0], (v4 300).l ++ g.ks.flatMap fun o => (v4 (o + 6)).l ++ (kh fT (cs 0) g.n (fun i => v (o + i)) (mapD cs g.ka)).l ++ [v o, v (o + 1)]⟩
def check (g : Cfg) (b : ByteArray) (cap : Nat) (p : Prog) (L : Lay) : Bool := let T := tableC b; CompiledCircuits.check T cap (stm g) (index T).find p L
end CompiledCircuits.FrameRows
