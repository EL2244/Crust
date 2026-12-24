import RecursiveVerifier.LayerVerifierText
/-! The plain hash layer: stock keyed BLAKE3, keys from one call of BLAKE3's key-derivation mode, classes = key xor cls, zero padding. All calls are logged under the owner o. -/
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField Leaf List
open CompiledCircuits.FrameRows (xr)
def cW (x : LedgerRules.ChainCircuits.W4) : D Tm := mapD cs (LedgerRules.ChainCircuits.encW x)
def kx (y : D Tm) (i : Nat) : D Tm := zip xr y (cW (LedgerRules.BackendDecider.cls .z i))
def ctx : LedgerRules.ChainCircuits.W4 := LedgerRules.BackendDecider.of4 (LedgerRules.BackendDecider.xof LedgerRules.ChainCircuits.ByteBridge.IV 32 "pq shielded test proof keys".toUTF8 4)
/-- state; keys of steps and of trees; inputs, length and flags of the last call; steps so far -/
structure Tp where
  (st key km x p q : D Tm)
  (ln fl n : Nat)
variable (o : Nat)
/-- tw = tweak xor rank << 12 -/
def startP (tw : Tm) (ky : D Tm) : M Tp := do let y ← call o (cs 0) 40 75 true (cW ctx) (q4 (tw :: ky.l) 0) (q4 (tw :: ky.l) 4); pure ⟨ky, q4 y 4, q4 y 0, ky, ky, ky, 0, 0, 0⟩
/-- blocks b.. of a keyed hash of n words m from the chaining value v; counter = chunk -/
def blkP (n : Nat) (m : List Tm) : Nat → Nat → D Tm → M (D Tm)
  | 0, _, v => pure v
  | c + 1, b, v => do let y ← call o (c64 (b / 16)) (lfk b n).1 (lfk b n).2 false v (q4 m (8 * b)) (q4 m (8 * b + 4)); blkP n m c (b + 1) (q4 y 0)
/-- inputs, length and flags of a call -/
abbrev Hd := D Tm × D Tm × D Tm × Nat × Nat
/-- one step: the state, then at most 124 words; the inputs of its last call are named -/
def khS (ky : D Tm) (m : List Tm) : M (D Tm × Hd) := do
  let n := m.length; let b := (n - 1) / 8; let c ← copy (q4 m 0); let z ← vars false (replicate (8 * b + 8 - n) (cs 0)); zeros z; let u := c.l ++ m.drop 4 ++ z
  let v ← blkP o n u b 0 ky; let x ← copy v; let y ← blkP o n u 1 b x; pure (y, x, q4 u (8 * b), q4 u (8 * b + 4), lfk b n)
def stepP (t : Tp) (m : List Tm) : M Tp := do let y ← khS o (kx t.key (t.n + 1)) (t.st.l ++ m); pure ⟨y.1, t.key, t.km, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2, t.n + 1⟩
def abP (t : Tp) (m : List Tm) : M Tp := do need (0 < m.length); fl (stepP o) t (cut 124 m)
def sqP (t : Tp) (n : Nat) (hi : Bool) : M (List Tm) := do need (n < 255); let l ← mp (fun j => call o (c64 (j + 1)) t.ln t.fl hi t.x t.p t.q) (range n); pure (t.st.l ++ l.flatten)
/-- parents over the chunk values v a, .., v (a + n - 1) -/
def parP (ky : D Tm) (v : Nat → D Tm) : Nat → Nat → Nat → Bool → M (D Tm)
  | 0, a, _, _ => pure (v a)
  | h + 1, a, n, f => if n ≤ 2 ^ h then parP ky v h a n f else do
    let p ← parP ky v h a (2 ^ h) false; let q ← parP ky v h (a + 2 ^ h) (n - 2 ^ h) false; let y ← call o (cs 0) 64 (20 + 8 * f.toNat) false ky p q; pure (q4 y 0)
/-- BLAKE3 keyed hash of at most 16 chunks -/
def khP (ky : D Tm) (m : List Tm) : M (D Tm) := do
  let n := (m.length + 7) / 8; let l ← mp (fun c => blkP o m.length m (min 16 (n - 16 * c)) (16 * c) ky) (range ((n + 15) / 16)); parP o ky (l.getD · ky) 4 0 ((n + 15) / 16) true
def ndP (km : D Tm) (b : List Tm) : Nat → D Tm → M (D Tm)
  | 0, u => pure u
  | h + 1, u => do let u ← ndP km b h u; node o (cs 0) 27 (kx km (h + 1)) u (gk b h)
def qsP {α} (km : D Tm) (l d t W m : Nat) (b : List Tm) (f : List Tm → List Tm → M α) : Nat → Nat → D Tm → M (List (α × D Tm))
  | 0, _, _ => pure []
  | n + 1, j, c => do
    let y := R d fun i => gk b (j * d + i); let x ← news W; let u ← blkP o (W + 1) (x ++ [lin (.ofNat 64 (l * 2 ^ 40 + j * 2 ^ d)) (R d fun i => (.twoPow 64 i, gk y i))]) (W / 8 + 1) 0 (kx km 0)
    let u ← ndP o km y (d - 1) u; let u ← node o (c64 (j / 16)) (lfk j (8 * t)).2 (if j % 16 = 0 then kx km 31 else c) u (gk y (d - 1))
    let a ← f x (R m fun s => lin (omK (j * 2 ^ d / 2 ^ s)) (R (d - s) fun i => (cbK i, gk y (s + i)))); let r ← qsP km l d t W m b f n (j + 1) u; pure ((a, u) :: r)
def opnP {α} (s : Tp) (l d t gr W m : Nat) (root : D Tm) (f : List Tm → List Tm → M α) : M (List α × E) := do
  let n := (gr + t * d + 63) / 64; need (0 < d ∧ gr < 64 ∧ t * 2 ^ d ≤ 2 ^ 24 ∧ W < 128 ∧ t ≤ 256); let u ← sqP o s ((n + 6) / 8) true; let b ← mp (fun i => bits (gk u i) (if i = 0 then gr else 0)) (range n)
  let r ← qsP o s.km l d t W m b.flatten f t 0 root; let y ← parP o (kx s.km 31) (fun a => (r.map (·.2)).getD (min (16 * a + 15) (t - 1)) root) 4 0 ((t + 15) / 16) true; eqs y.l root.l; pure (r.map (·.1), el u n)
def plain (tw : Tm) : Hl := ⟨Tp, startP o tw, fun t m _ => abP o t m, fun t n _ => do let m ← news n; let t ← abP o t m; pure (m, t), sqP o, (·.st), opnP o⟩
/-- the tweak of a proof of the shape s at the rank rk -/
def twP (s : Sp) (rk : Tm) : Tm := xr (c64 (2 ^ 54 + 2 ^ 40 + s.dm * 2 ^ 32)) (sc 4096 rk)
end RecursiveVerifier.NodeText.WideChildren
