import Sylvanite.Spec.Concrete
/-! The samplers of the executable reductions, as programs that read uniform words. -/
open Matrix
namespace Sylvanite.Cost
open Params Spec.Sample Sampler

/-! ### A Gaussian by rejection -/

/-- The candidate in `[-2^(b-1), 2^(b-1))` that a word names. -/
def cand (b : ℕ) (w : Word) : ℤ := (low b w : ℤ) - 2 ^ (b - 1)

/-- Word `i` is below `c_i` for every bit `i` set in `y`. -/
def pass : List ℕ → ℕ → List Word → Bool
  | c :: cs, y, w :: ws => (y % 2 = 0 || w.toNat < c) && pass cs (y / 2) ws
  | _, _, _ => true

/-- One try reads `1 + c.length` words. -/
def gaussTry (c : List ℕ) (b : ℕ) : Sampler (Option ℤ) :=
  .word fun w => (words c.length).bind fun ws =>
    .pure (if pass c ((cand b w).natAbs ^ 2) ws then some (cand b w) else none)

/-- The first success among `t` runs. -/
def retry {α} (p : Sampler (Option α)) : ℕ → Sampler (Option α)
  | 0 => .pure none
  | t + 1 => p.bind fun
    | some a => .pure (some a)
    | none => retry p t

def gaussTries : ℕ := 2048

/-- One sample; 0 if every try fails. It reads at most `2048 (1 + c.length)` words. -/
def gauss1 (c : List ℕ) (b : ℕ) : Sampler ℤ :=
  (retry (gaussTry c b) gaussTries).bind fun o => .pure (o.getD 0)

/-- `n` results in order. -/
def rep {α} (p : Sampler α) : ℕ → Sampler (List α)
  | 0 => .pure []
  | n + 1 => p.bind fun a => (rep p n).bind fun l => .pure (a :: l)

/-- The simulator's `z`. -/
def gaussZ (q J : ℕ) (c : List ℕ) (b : ℕ) : Sampler (Fin J → ZMod q) :=
  (rep (gauss1 c b) J).bind fun l => .pure fun i => (l.getD i 0 : ℤ)

/-! ### A stream that expands to given values -/

/-- The word with its low `bits` bits replaced by `v`. -/
def setLow (bits v : ℕ) (w : Word) : Word := BitVec.ofNat 64 (w.toNat - low bits w + v)

/-- Writes the values into the words that `uniform` accepts. `t` tries are left for the first
value; after a value runs out of tries nothing more is changed. -/
def repl (q bits : ℕ) : List ℕ → ℕ → List Word → List Word
  | v :: vs, t + 1, w :: ws =>
    if low bits w < q then setLow bits v w :: repl q bits vs cap ws
    else w :: repl q bits (v :: vs) t ws
  | _, _, ws => ws

variable {P : Params} (C : Consts P)

/-- The values that entry `a` of `A` has on the wire. -/
noncomputable def vals (a : P.Rq) : List ℕ := List.ofFn fun u => (C.intt.symm a u).val

noncomputable def replStrm (a : P.Rq) (s : Strm C.B) : Strm C.B := fun j i =>
  (repl P.q C.qb (vals C a) cap (s.take (C.B * 17))).getD (j * 17 + i) 0

/-! ### Keys -/

/-- A CBD(2) matrix, row-major, from `(r c N + 15) / 16` words. -/
noncomputable def cbdS (P : Params) (r : ℕ) {κ : Type} {c : ℕ} (ix : κ ≃ Fin c) :
    Sampler (Matrix (Fin r) κ P.Rz) :=
  (words ((r * c * P.N + 15) / 16)).bind fun ws =>
    .pure (Matrix.of fun i k => Consts.elt P (cbd2 (r * c * P.N) ws) (i * c + ix k))

/-- `n` elements of F_p from 12 words each. -/
def wideS (P : Params) (n : ℕ) : Sampler (Fin n → P.F) :=
  (words (n * 12)).bind fun ws => .pure fun b => Consts.wideP P fun i => ws.getD (b * 12 + i) 0

/-- `n` elements of Z_q, each five words read as an integer and reduced. -/
def modS (q n : ℕ) : Sampler (Fin n → ZMod q) :=
  (words (n * 5)).bind fun ws => .pure fun e => (wide ((ws.drop (e * 5)).take 5) : ℕ)

/-- `n` ring elements by their coefficients. Elements past `n` are zero. -/
noncomputable def unifS (P : Params) (n : ℕ) : Sampler (ℕ → P.Rq) :=
  (modS P.q (n * P.N)).bind fun v => .pure fun e =>
    if h : e < n then Neg.ofCoeff fun u => v (finProdFinEquiv (⟨e, h⟩, u)) else 0

/-- The matrix whose entries, row-major, start at element `o`. -/
def matAt {α κ : Type} (r : ℕ) {c : ℕ} (ix : κ ≃ Fin c) (f : ℕ → α) (o : ℕ) : Matrix (Fin r) κ α :=
  Matrix.of fun i k => f (o + (i * c + ix k))

/-- `t⁻¹ [k~₀ I | k~₁ I]`. -/
noncomputable def keyTerm (k : P.Blk → P.F) : Matrix (Fin P.m) P.Col P.Rq :=
  P.tinv • (⟨0, 0, 0, fun b => P.short (k b)⟩ : P.PkWit).diag.map P.red

/-- Column `i` is `b`, earlier ones come from `X` and later ones from `Y`. -/
def mix {ι κ α : Type} {c : ℕ} (ix : κ ≃ Fin c) (i : Fin c) (X : Matrix ι κ α) (b : ι → α)
    (Y : Matrix ι κ α) : Matrix ι κ α :=
  Matrix.of fun r k => if ix k < i then X r k else if ix k = i then b r else Y r k

abbrev colIx (P : Params) : P.Col ≃ Fin ((P.e + 1) * P.m) := finProdFinEquiv

/-- The key for the challenge `(A, b)` in column `i` of `B`. Words: S, E, Pr, Pu, Pv, k, then the
uniform columns as an `n × m` matrix. -/
noncomputable def colB (i : Fin P.m) (A : P.MatA) (b : Fin P.n → P.Rq) :
    Sampler ((P.Blk → P.F) × P.PubMat) := do
  let S ← cbdS P P.n (Equiv.refl _)
  let E ← cbdS P P.n (Equiv.refl _)
  let Pr ← cbdS P P.n (colIx P)
  let Pu ← cbdS P P.n (colIx P)
  let Pv ← cbdS P P.m (colIx P)
  let k ← wideS P (P.e + 1)
  let u ← unifS P (P.n * P.m)
  let B := mix (Equiv.refl _) i (matAt P.n (Equiv.refl _) u 0) b (A * S.map P.red + E.map P.red)
  .pure (k, ⟨B, Aᵀ * Pr.map P.red + Pu.map P.red, Bᵀ * Pr.map P.red + Pv.map P.red + keyTerm k⟩)

/-- The key for the challenge `([Aᵀ; Bᵀ], y)` in column `j` of `[U; V]`. Words: Pr, Pu, Pv, k, then
the uniform columns as an `n × τm` and an `m × τm` matrix. -/
noncomputable def colUV (j : Fin ((P.e + 1) * P.m)) (M : Matrix (Fin P.n ⊕ Fin P.m) (Fin P.n) P.Rq)
    (y : Fin P.n ⊕ Fin P.m → P.Rq) : Sampler ((P.Blk → P.F) × P.MatA × P.PubMat) := do
  let Pr ← cbdS P P.n (colIx P)
  let Pu ← cbdS P P.n (colIx P)
  let Pv ← cbdS P P.m (colIx P)
  let k ← wideS P (P.e + 1)
  let w := (P.e + 1) * P.m
  let u ← unifS P (P.n * w + P.m * w)
  let U := mix (colIx P) j (matAt P.n (colIx P) u 0) (fun r => y (.inl r))
    (M.toRows₁ * Pr.map P.red + Pu.map P.red)
  let V := mix (colIx P) j (matAt P.m (colIx P) u (P.n * w)) (fun r => y (.inr r))
    (M.toRows₂ * Pr.map P.red + Pv.map P.red)
  .pure (k, M.toRows₁ᵀ, ⟨M.toRows₂ᵀ, U, V + keyTerm k⟩)

/-- A uniform key and `k₁`. Words: k₁, then A, B, U, V. -/
noncomputable def uniKey (P : Params) : Sampler ((Fin P.e → P.F) × P.MatA × P.PubMat) := do
  let k ← wideS P P.e
  let w := (P.e + 1) * P.m
  let u ← unifS P (P.n * P.n + P.n * P.m + P.n * w + P.m * w)
  .pure (k, matAt P.n (Equiv.refl _) u 0, ⟨matAt P.n (Equiv.refl _) u (P.n * P.n),
    matAt P.n (colIx P) u (P.n * P.n + P.n * P.m),
    matAt P.m (colIx P) u (P.n * P.n + P.n * P.m + P.n * w)⟩)

/-! ### The reductions for a game `play k₁ A mat` that asks for `χ(k₀ + a)` at `a` -/

abbrev Play (P : Params) :=
  (Fin P.e → P.F) → P.MatA → P.PubMat → Comp P.F (fun _ => P.F) Bool

/-- The game with the symbols of key `k`. -/
noncomputable def Play.key (play : Play P) (k : P.Blk → P.F) (A : P.MatA) (mat : P.PubMat) :
    PMF Bool := (play (Fin.tail k) A mat).eval fun a => P.chi (k 0 + a)

noncomputable def redB (play : Play P) (i : Fin P.m) (A : P.MatA) (b : Fin P.n → P.Rq) : PMF Bool :=
  (colB i A b).dist.bind fun o => play.key o.1 A o.2

noncomputable def redUV (play : Play P) (j : Fin ((P.e + 1) * P.m))
    (M : Matrix (Fin P.n ⊕ Fin P.m) (Fin P.n) P.Rq) (y : Fin P.n ⊕ Fin P.m → P.Rq) : PMF Bool :=
  (colUV j M y).dist.bind fun o => play.key o.1 o.2.1 o.2.2

noncomputable def redPrf (play : Play P) : Comp P.F (fun _ => P.F) Bool :=
  Comp.coin (uniKey P).dist >>= fun o => play o.1 o.2.1 o.2.2

end Sylvanite.Cost
