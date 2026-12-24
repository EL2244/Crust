import RecursiveVerifier.LayerVerifierText
/-! The transcript and openings over primitives of a keyed hash on whole messages. -/
namespace RecursiveGate
open CompiledCircuits TowerField Leaf List RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren
/-- keys: the class keys of trees and of steps, from the registry key; kh: one step (at most 128 words) with a handle; xo: its output block j (hi: whole, else low half); lf: a message of at most 256 words;
    nd: a node over the digest and a fresh sibling, side by the bit; tp: pair j of t of the root message, likewise; te: the root -/
structure Hp where
  (Hd Tp : Type)
  h0 : Hd
  t0 : Tp
  keys : D Tm → M ((Nat → D Tm) × (Nat → D Tm))
  kh : D Tm → List Tm → M (D Tm × Hd)
  xo : Hd → Nat → Bool → M (List Tm)
  lf : D Tm → List Tm → M (D Tm)
  nd : D Tm → D Tm → Tm → M (D Tm)
  tp : D Tm → Nat → Nat → Tp → D Tm → Tm → M Tp
  te : D Tm → Nat → Tp → M (D Tm)
/-- first state, state, keys, last call, steps so far; words, end state and last call of each segment, oldest first -/
structure Tw (P : Hp) where
  (k0 st : D Tm)
  (km kt : Nat → D Tm)
  h : P.Hd
  n : Nat
  hs : List (List Tm × D Tm × P.Hd)
variable {P : Hp} (en cm : Nat → Bool) (z0 : List Tm → List Tm)
def abL : Nat → Tw P → List Tm → M (Tw P)
  | 0, t, _ => pure t
  | c + 1, t, m => do need (en t.n = (c == 0)); let y ← P.kh (t.kt (t.n + 1)) (t.st.l ++ m.take 124); abL c { t with st := y.1, h := y.2, n := t.n + 1 } (m.drop 124)
/-- z0 = terms that name the format in the first message -/
def abW (t : Tw P) (m : List Tm) (f : Bool) : M (Tw P) := do
  let c := (m.length + 123) / 124; need (0 < c ∧ cm (t.n + c - 1) = f); zeros (if t.n = 0 then z0 m else []); let u ← abL en c t m; pure { u with hs := t.hs ++ [(m, u.st, u.h)] }
def sqW (t : Tw P) (n : Nat) (hi : Bool) : M (List Tm) := do need (n < 255); let l ← mp (fun j => P.xo t.h (j + 1) hi) (range n); pure (t.st.l ++ l.flatten)
variable (P) (km : Nat → D Tm)
def ndW (b : List Tm) : Nat → D Tm → M (D Tm)
  | 0, u => pure u
  | h + 1, u => do let u ← ndW b h u; P.nd (km (h + 1)) u (gk b h)
def qsW {α} (l d t W m : Nat) (b : List Tm) (f : List Tm → List Tm → M α) : Nat → Nat → P.Tp → M (List α × P.Tp)
  | 0, _, c => pure ([], c)
  | n + 1, j, c => do
    let y := R d fun i => gk b (j * d + i); let x ← news W; let u ← P.lf (km 0) (x ++ [lin (.ofNat 64 (l * 2 ^ 40 + j * 2 ^ d)) (R d fun i => (.twoPow 64 i, gk y i))])
    let u ← ndW P km y (d - 1) u; let c ← P.tp (km 31) j t c u (gk y (d - 1))
    let a ← f x (R m fun s => lin (omK (j * 2 ^ d / 2 ^ s)) (R (d - s) fun i => (cbK i, gk y (s + i)))); let r ← qsW l d t W m b f n (j + 1) c; pure (a :: r.1, r.2)
variable {P}
def opnW {α} (s : Tw P) (l d t gr W m : Nat) (root : D Tm) (f : List Tm → List Tm → M α) : M (List α × E) := do
  let n := (gr + t * d + 63) / 64; need (0 < d ∧ gr < 64 ∧ t * 2 ^ d ≤ 2 ^ 24 ∧ 0 < t ∧ t ≤ 256 ∧ W < 128); let u ← sqW s ((n + 6) / 8) true; let b ← mp (fun i => bits (gk u i) (if i = 0 then gr else 0)) (range n)
  let r ← qsW P s.km l d t W m b.flatten f t 0 P.t0; let y ← P.te (s.km 31) t r.2; eqs y.l root.l; pure (r.1, el u n)
variable (P)
/-- The layer; en i: step i ends a segment, cm i: that segment starts with a root -/
def whole : Hl := ⟨Tw P, fun ky => do let y ← P.keys ky; pure ⟨ky, ky, y.1, y.2, P.h0, 0, []⟩, abW en cm z0, fun t n f => do let m ← news n; let t ← abW en cm z0 t m f; pure (m, t), sqW, (·.st), opnW⟩
end RecursiveGate
