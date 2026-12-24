import GyreHelped.Engine.Statement.Shares
/-! # The batch check of helped Gyre's engine

After the last round of a batch, the helpers test every show at once, by the distributed proof of Goyal and Song (2020). The
check reads the batch's shows and random sharings and nothing else. This file writes the check as a plan, builds the plan of a
whole batch from its circuit, and states the check's claims. It follows the protocol in section 2 of proofs/gyre-helped.md.

**Coins.** A coin lives in the field with `q^16` elements, `ℤ/q[Z]/(Z^16 - 5)`, written by its sixteen coordinates. It opens as
`⌈16/κ⌉` random sharings of the check, so that its lanes hold at least sixteen fresh values, and is then hashed from the batch,
the tag and the helper's inputs so far with the coins struck out (`Input.hashed`). The hash is a random oracle, so a coin is
uniform on its sixteen coordinates and fresh at each new input.

**Joining.** The first coin `γ` joins the relations of the `n_s` shows of the program into one claim in each lane. Show `t` with
pairs `(aᵢ, bᵢ)`, low part `c_t` and opened lanes `o_t` says `∑ᵢ aᵢ bᵢ + c_t = o_t`. With `uᵢ = γ^(t+1) aᵢ` and `vᵢ = bᵢ` for the
pairs of show `t`, and `z = ∑_t γ^(t+1) (pub o_t - c_t)`, the claim is `⟨u, v⟩ = z`; every helper holds its points of `u`, `v` and
`z`, which are linear in what it holds.

**Folds.** A fold of `K` chunks cuts `u` and `v` into `K` chunks (entry `p` of chunk `c` is entry `pK + c - 1`, and zero past the
end), puts the polynomials `f` and `g` of degree `K - 1` through them at the nodes `1, …, K`, and keeps `H(c) = ⟨f(c), g(c)⟩`
at the nodes `1, …, 2K - 1` but `K`, each of its sixteen coordinates as a kept show. Then `H(K) = z - ∑_{1 ≤ c < K} H(c)`, and
after the fold's coin `ρ`, which may not be a node, the claim is `⟨f(ρ), g(ρ)⟩ = H(ρ)`. Folds take 16 chunks while more than 16
entries are left; these are the *open* folds. The *last* fold takes the rest, adds a random chunk to each side at node 0, and
keeps `H` at the nodes `0, …, 2K` but `K`, which leaves one entry on each side. Each fold's kept values wait for an echo before
its coin opens.

**The last opening.** After an echo on the last coin, the helpers open `f(ρ)`, `g(ρ)` and `H(ρ)` of the last fold and the
*degree test*: a random mask plus `∑_u δ^(u+1) R_u` over the program's random sharings `R_u`, with the coin `δ` hashed after
that echo. All 64 coordinates open at degree `D₀`, the test `f(ρ) g(ρ) = H(ρ)` must hold in each lane apart, and the batch
ends with an echo.

**Dealings and caps.** A batch deals the program's sharings before its first round, on the counts that the program declares,
and refuses, as the design's implementation does, if these number more than `2^24`. The check's sharings are dealt with the
echo after the last round (`checkCounts`), and taken before a further echo. The check stops if the shows and the program's
random sharings number more than `2^24`, or its pairs more than `16^8`, so that at most eight folds are made. The test on the
shows of the run is the model's, and the design's implementation stops above `16^7` pairs.

**What is modelled.** The helpers' random sharings of the check fill a second tape, in the order of the design's
implementation: the sharings of the first coin, then for each fold its random chunks (the last fold alone), the masks of its
kept values and the sharings of its coin, and last the mask of the degree test. Covers are the game's: a helper sends each
show's value less the next cover of its phase. What a coin is, and the tests of a list's count, own points and fit, are the
game's too (`GyreHelped.Engine.Statement.Game`); a plan reads only their results. A circuit given to `batch` reads its tape
only below the declared count `n` and is the same program for every type of held values; each circuit's file owes these facts.

**What is claimed here.** The claims speak of lanes in the clear and of linear maps, not of corrupt helpers. `Check.Sound`
holds once every list of the check is true; the game's tests of count, own points and fit, and its echoes, give that, in the
game's invariant (`GyreHelped.Engine.Statement.Game`). `Check.Combination` bounds the degree test and the test of form,
`Check.Complete` says that true answers never stop a batch and can reach the pass (a witness that the premises of
`Check.Sound` can be met), and `Check.Natural` moves a plan along linear maps. These claims speak of lanes; that honest
helpers' points fit degree `D₀`, which the lists' test of fit needs, is part of the game's correctness of the batch
(`GyreHelped.Engine.Correct`, in `GyreHelped.Engine.Statement.Claims`). Each claim reads a batch's inputs from its
first node on: a batch that runs after earlier inputs, as key generation's second batch does, is read on the inputs from its
first node, and a batch followed by `Plan.bind` on the inputs up to its pass (`Plan.run_bind_pass` in the proofs). The bad
coins' chance and the count of calls of the coin's hash are the game's luck. `Check.Reads` says that the check reads the
program's tape below `n` and its own tape below its count of random sharings. The check's privacy is claimed in
`GyreHelped.Engine.Statement.Hides` (`Hide.CheckHalf`), which moves the check's tape and covers. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

/-! ## The field of coins -/

namespace Ext
variable {S : Type} [AddCommGroup S] [Module Fq S]
/-- A value as the first of sixteen coordinates. -/
def of (x : S) : Ext S := fun k => if k = 0 then x else 0
/-- A public element times a held one, modulo `Z^16 - 5`: coordinate `k` is `∑ᵢ rᵢ x_{k-i}`, with the factor 5 where `i > k`. -/
def act (r : Ext Fq) (x : Ext S) : Ext S := fun k => ∑ i, ((if i ≤ k then 1 else 5) * r i) • x (k - i)
/-- The product of the field with `q^16` elements. -/
def mul (a b : Ext Fq) : Ext Fq := act a b
/-- Powers. -/
def pow (a : Ext Fq) : ℕ → Ext Fq
  | 0 => of 1
  | n + 1 => (a.pow n).mul a
/-- A public element times a held value of `S`. -/
def scale (r : Ext Fq) (x : S) : Ext S := fun k => r k • x
/-- Sixteen values of a tape from place `i`. -/
def read (τ : ℕ → S) (i : ℕ) : Ext S := fun k => τ (i + k)
end Ext

/-! ## Nodes -/

variable {S α β : Type} [AddCommGroup S] [Module Fq S]

/-- The Lagrange weight of node `j` among the nodes `lo, …, lo + n - 1`, at the point `r`. -/
def nodeWeight (lo n j : ℕ) (r : Ext Fq) : Ext Fq :=
  ((List.range' lo n).filter (· ≠ j)).foldl (fun w i => ((j : Fq) - i)⁻¹ • w.mul (r - .of (i : Fq))) (.of 1)
/-- The value at `r` of the polynomial of degree below `n` that takes the value `v j` at each node `j` from `lo` to `lo + n - 1`. -/
def interp (lo n : ℕ) (v : ℕ → Ext S) (r : Ext Fq) : Ext S := ∑ j ∈ Ico lo (lo + n), (nodeWeight lo n j r).act (v j)
/-- `r` is one of the nodes `lo, …, lo + n - 1`. -/
def IsNode (lo n : ℕ) (r : Ext Fq) : Prop := ∃ j ∈ Ico lo (lo + n), r = Ext.of (j : Fq)

/-! ## The plan of the check -/

/-- The count of random sharings that open one coin: `⌈16/κ⌉`. -/
def coinShares (κ : ℕ) : ℕ := (16 + κ - 1) / κ
/-- The numbers of chunks of the folds of a vector of `len` entries: 16 while more than 16 entries are left, then the rest (at least
one). -/
def schedule (len : ℕ) : List ℕ := if 16 < len then 16 :: schedule ((len + 15) / 16) else [max len 1]
termination_by len
decreasing_by omega
/-- The check's counts for `pairs` pairs: random sharings (the coins, the masks of the folds' kept values, the two random chunks
and the mask of the degree test) and covers (one for each coordinate of a kept value of a fold). An open fold of `K` chunks keeps `2K - 2`
values, and the last fold `2K`, each of sixteen coordinates. The check stops above `16^8` pairs, and the counts there are those of
`16^8` pairs. -/
def checkCounts (κ pairs : ℕ) : ℕ × ℕ :=
  let s := schedule (min pairs (16 ^ 8))
  let kept := (s.dropLast.map fun K => 2 * K - 2).sum + (s.getLast?.map (2 * ·)).getD 0
  ((s.length + 1) * coinShares κ + 16 * kept + 32 + 16, 16 * kept)
/-- Coordinate `k` of `∑ₚ aₚ bₚ`, less the mask `l`, as a show: its pairs are the products of coordinates, with the factor 5
where `Z^16 = 5` wraps. -/
def prodShow (ab : List (Ext S × Ext S)) (l : S) (k : Fin 16) : Show S :=
  ⟨ab.flatMap fun p => (List.finRange 16).map fun i => ((if i ≤ k then 1 else 5 : Fq) • p.1 i, p.2 (k - i)), -l⟩
/-- Entry `p` of chunk `c` of a vector of `len` entries cut into `K` chunks: entry `pK + c - 1`, zero past the end, and the
random chunk `mask` at node 0. -/
def chunk (K len : ℕ) (w : ℕ → Ext S) (mask : Ext S) (c p : ℕ) : Ext S :=
  if c = 0 then mask else if p * K + c - 1 < len then w (p * K + c - 1) else 0
variable (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
/-- A coin: the helper opens the `⌈16/κ⌉` random sharings of the check from place `i` at degree `D₀`, then reads the coin of
the tag. -/
def coinPlan (τ' : ℕ → S) (i : ℕ) (tag : Tag) (k : Ext Fq → Plan g.κ S α) : Plan g.κ S α :=
  .list ((List.range (coinShares g.κ)).map fun j => (τ' (i + j), g.D₀)) fun _ => .coin tag k
/-- Fold number `f` of the claim `⟨u, v⟩ = z` on vectors of `len` entries, into `K` chunks, with the base nodes from `lo` to
`K`: `lo = 1` for an open fold, and `lo = 0` for the last fold, whose random chunks `a` and `b` stand at node 0. The masks of the
kept values start at place `i` of the check's tape. The continuation reads the next free place of the tape, the coin `ρ`, the
new vectors `f(ρ)` and `g(ρ)`, and the new right side `H(ρ)`. -/
def fold (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α) : Plan g.κ S α :=
  let m := if lo = 0 then 1 else (len + K - 1) / K
  let nB := K + 1 - lo
  let nH := 2 * K + 1 - 2 * lo
  let at' (w : ℕ → Ext S) (mask : Ext S) (x : Ext Fq) (p : ℕ) : Ext S := interp lo nB (fun c => chunk K len w mask c p) x
  let shown := (List.range' lo nH).filter (· ≠ K)
  let pos (c : ℕ) : ℕ := if c < K then c - lo else c - lo - 1
  .show (shown.flatMap fun (c : ℕ) => List.ofFn fun kk : Fin 16 =>
      prodShow ((List.range m).map fun p => (at' u a (.of ((c : ℕ) : Fq)) p, at' v b (.of ((c : ℕ) : Fq)) p))
        (τ' (i + 16 * pos c + kk)) kk)
    fun o =>
      let Hs (c : ℕ) : Ext S := fun kk => kept pub (τ' (i + 16 * pos c + kk)) (o.getD (16 * pos c + kk) 0)
      let Hv (c : ℕ) : Ext S := if c = K then z - ∑ c' ∈ Ico 1 K, Hs c' else Hs c
      let i' := i + 16 * shown.length
      .echo <| coinPlan g τ' i' (.coin (f + 1)) fun r =>
        if IsNode lo nH r then .stop else k (i' + coinShares g.κ) r (at' u a r) (at' v b r) (interp lo nH Hv r)
/-- The folds from number `f` on, on vectors of `len` entries, the check's tape from place `i` on. After
the last fold, `last` reads the next free place, `f(ρ)`, `g(ρ)` and `H(ρ)`. -/
def folds (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) (f i len : ℕ) (u v : ℕ → Ext S) (z : Ext S) :
    Plan g.κ S α :=
  if 16 < len then
    fold g pub τ' f 16 1 0 0 i len u v z fun i' _ u' v' z' => folds τ' last (f + 1) i' ((len + 15) / 16) u' v' z'
  else
    fold g pub τ' f (max len 1) 0 (Ext.read τ' i) (Ext.read τ' (i + 16)) (i + 32) len u v z
      fun i' _ u' v' z' => last i' (u' 0) (v' 0) z'
termination_by len
decreasing_by omega
/-- The lanes at lane `s` of sixteen opened polynomials from place `o`. -/
def laneExt {κ : ℕ} (ps : List Fq[X]) (o : ℕ) (s : Fin κ) : Ext Fq := fun c => (ps.getD (o + c) 0).eval (lanePt s)
/-- The degree test's sum: a mask plus `∑ δ^(u+1) R_u` over the first `n` values `R_u`. -/
def combine (mask : Ext S) (R : ℕ → S) (n : ℕ) (δ : Ext Fq) : Ext S := mask + ∑ u ∈ range n, (δ.pow (u + 1)).scale (R u)
/-- The last opening: an echo, the degree test's coin `δ`, then `f(ρ)`, `g(ρ)`, `H(ρ)` and the degree test at degree `D₀`, the test
`f(ρ) g(ρ) = H(ρ)` in each lane, and the last echo. The degree test covers the program's first `n` random sharings `τ`, and its
mask is at place `i` of the check's tape. -/
def lastOpen (n : ℕ) (τ τ' : ℕ → S) (i : ℕ) (F G H : Ext S) (k : Plan g.κ S α) : Plan g.κ S α :=
  .echo <| .coin .degree fun δ =>
    .list ((List.ofFn F ++ List.ofFn G ++ List.ofFn H ++ List.ofFn (combine (Ext.read τ' i) τ n δ)).map (·, g.D₀)) fun ps =>
      if ∀ s : Fin g.κ, (laneExt ps 0 s).mul (laneExt ps 16 s) = laneExt ps 32 s then .echo k else .stop
/-- The check, after the program's shows `log` (each with its opened lanes), on the program's `n` random sharings `τ` and the
check's tape `τ'`: the caps, the check's dealing, the echo that carries it, its take, a further echo, the joining coin, the folds
and the last opening. Then `k`. -/
def check (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) : Plan g.κ S α :=
  let pairs := (log.map (·.1.pairs.length)).sum
  if 2 ^ 24 < n + log.length ∨ 16 ^ 8 < pairs then .stop else
  .deal (checkCounts g.κ pairs).1 (checkCounts g.κ pairs).2 <| .echo <| .take <| .echo <| coinPlan g τ' 0 (.coin 0) fun γ =>
    let us := (log.mapIdx fun t x => x.1.pairs.map fun p => (γ.pow (t + 1)).scale p.1).flatten
    let vs := (log.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten
    let z := (log.mapIdx fun t x => (γ.pow (t + 1)).scale (pub x.2 - x.1.lin)).sum
    folds g pub τ' (fun i F G H => lastOpen g n τ τ' i F G H k) 0 (coinShares g.κ) pairs (us.getD · 0) (vs.getD · 0) z

/-- A circuit as a plan: its rounds as shows, with the log of each show and its opened lanes, which `k` reads at the end. -/
def Circ.plan {κ : ℕ} (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β) :
    Circ κ S α → List (Show S × (Fin κ → Fq)) → Plan κ S β
  | .ret a, log => k a log
  | .ask v c, log => .show v fun o => (c o).plan k (log ++ v.zip o)
/-- The plan of a batch for one helper. The program declares `n` random sharings (its fresh values, then the masks of its kept
shows, which it reads from its tape `τ` and no further) and `nC` shows, one cover each. The helper refuses if these number more
than `2^24`, deals its part of them, takes the others' dealings, runs the circuit, runs the check with the check's tape `τ'`, and passes with
the circuit's result after the last echo. Key generation goes on after a pass by `Plan.bind`. -/
def batch (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) : Plan g.κ S α :=
  if 2 ^ 24 < n + nC then .stop else
  .deal n nC <| .take (c.plan (fun a log => check g pub n τ τ' log (.pass a)) [])

/-! ## The claims -/

/-- The count of shows opened along the inputs. -/
def showCount {κ : ℕ} (V : List (Input κ)) : ℕ := (V.map fun | .shown o => o.length | _ => 0).sum
/-- The lanes of the polynomials `ps` are the held values `v` on lanes. -/
def LanesOf {κ : ℕ} (v : List ((Fin κ → Fq) × ℕ)) (ps : List Fq[X]) : Prop :=
  ps.length = v.length ∧ ∀ i < v.length, ∀ s, (ps.getD i 0).eval (lanePt s) = (v.getD i (0, 0)).1 s
/-- The shows of a circuit's run in the clear. -/
def Circ.log {κ : ℕ} (c : Circ κ (Fin κ → Fq) α) : List (Show (Fin κ → Fq)) := c.run.1.flatten
namespace Plan
variable {κ : ℕ}
/-- The most values that a bad set of coins may hold at a node, after `shows` shows: the count of shows for the check's joining
coin, 32 for a fold's coin (at most 16 chunks), and none for other coins, which `Check.Combination` covers. -/
def budget (shows : ℕ) : Plan κ S α → ℕ
  | .coin (.coin 0) _ => shows
  | .coin (.coin (_ + 1)) _ => 32
  | _ => 0
/-- On lanes, in the clear: the input answers the node truly. A show is answered by its values, a list or a sealed list by
polynomials with the listed lanes, and a dealing, an echo, a take or a coin by any input of its kind. -/
def Answers : Plan κ (Fin κ → Fq) α → Input κ → Prop
  | .deal .., .dealt => True
  | .show v _, .shown o => o = v.map Show.value
  | .echo _, .echoed => True
  | .take _, .taken => True
  | .list v _, .listed ps => LanesOf v ps
  | .coin _ _, .coin _ => True
  | .sealed v _, .sealed ps => LanesOf v ps
  | _, _ => False
/-- A show is answered by its values, if the node is a show. -/
def ShowTrue : Plan κ (Fin κ → Fq) α → List (Fin κ → Fq) → Prop
  | .show v _, o => o = v.map Show.value
  | _, _ => True
/-- A list is answered by polynomials with its lanes, if the node is a list. -/
def ListTrue : Plan κ (Fin κ → Fq) α → List Fq[X] → Prop
  | .list v _, ps => LanesOf v ps
  | _, _ => True
end Plan

namespace Check
/-- **Soundness**, in the clear on lanes, for any circuit and tapes. There are bad sets of coins, at each coin node at most the
count of shows for the joining coin and 32 for a fold's coin, such that along any inputs that reach the pass, whose lists are
true and whose coins are not bad, every show of the program (each show before the first echo) opened its true lanes, and the
result is that of the circuit run in the clear. So once the lists are true, a coordinator that makes one lane false has to hit a
bad coin in that lane; the bad sets are those of the first false lane, so there is no factor for the lanes. -/
def Sound : Prop := ∀ (g : Geometry) (n nC : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) {α : Type} (c : Circ g.κ (Fin g.κ → Fq) α),
  ∃ bad : List (Input g.κ) → Finset (Ext Fq),
    (∀ V, #(bad V) ≤ ((batch g LinearMap.id n nC τ τ' c).run V).budget (showCount V)) ∧
    ∀ V a, (batch g LinearMap.id n nC τ τ' c).run V = .pass a →
      (∀ V₀ ps, V₀ ++ [.listed ps] <+: V → ((batch g LinearMap.id n nC τ τ' c).run V₀).ListTrue ps) →
      (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ bad V₀) →
      a = c.run.2 ∧
        ∀ V₀ o, V₀ ++ [.shown o] <+: V → Input.echoed ∉ V₀ → ((batch g LinearMap.id n nC τ τ' c).run V₀).ShowTrue o
/-- **Combination.** Let a linear functional be nonzero on one of `n` values or on a coordinate of the mask. Then at most `n`
coins `δ` make it vanish on every coordinate of `mask + ∑_u δ^(u+1) R_u`. With a coordinate of the residue on honest helpers
(`residue`) as the functional, which honest points fix before `δ` is drawn, this is the degree test: a false point of a random
sharing, or of the mask, survives it with chance at most `n/q^16`. Key generation's test of form is a combination of the same
kind. -/
def Combination : Prop := ∀ {V : Type} [AddCommGroup V] [Module Fq V] (L : V →ₗ[Fq] Fq) (mask : Ext V) (R : ℕ → V) (n : ℕ),
  ((∃ u < n, L (R u) ≠ 0) ∨ ∃ k, L (mask k) ≠ 0) → #{δ : Ext Fq | ∀ k, L (combine mask R n δ k) = 0} ≤ n
/-- **Completeness**, in the clear on lanes. Let the program's shows and random sharings number at most `2^24` and its pairs at
most `16^8`. Inputs that answer each node truly never stop the batch, unless a coin falls on a node. And some inputs that
answer each node truly reach the pass, with the result of the circuit run in the clear. -/
def Complete : Prop := ∀ (g : Geometry) (n nC : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) {α : Type} (c : Circ g.κ (Fin g.κ → Fq) α),
  n + nC ≤ 2 ^ 24 → n + c.log.length ≤ 2 ^ 24 → (c.log.map (·.pairs.length)).sum ≤ 16 ^ 8 →
  (∀ V : List (Input g.κ), (∀ V₀ e, V₀ ++ [e] <+: V → ((batch g LinearMap.id n nC τ τ' c).run V₀).Answers e) →
    (∀ r, Input.coin r ∈ V → ∀ j : ℕ, j ≤ 32 → r ≠ Ext.of (j : Fq)) → ¬ ((batch g LinearMap.id n nC τ τ' c).run V).Stopped) ∧
  (g.κ ≤ q → ∃ V : List (Input g.κ), (∀ V₀ e, V₀ ++ [e] <+: V → ((batch g LinearMap.id n nC τ τ' c).run V₀).Answers e) ∧
    (batch g LinearMap.id n nC τ τ' c).run V = .pass c.run.2)
/-- **Natural** for plans. A linear map of held values, with any map of results, sends the plan of a batch to the plan of the
same batch on the mapped tapes and circuit, with the mapped public map. So each lane of the check runs as in the clear on the
values that the lanes' interpolation gives (`throughLanes`), and a residue sees the check on residues alone. -/
def Natural : Prop := ∀ (g : Geometry) {S S' α α' : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S']
    (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (f : S →ₗ[Fq] S') (gα : α → α') (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α),
  (batch g pub n nC τ τ' c).map f gα = batch g (f ∘ₗ pub) n nC (f ∘ τ) (f ∘ τ') (c.map f gα)
/-- **Reads.** The check reads the program's tape below its count `n` and the check's tape below its count of random
sharings, `(checkCounts κ pairs).1`: two tapes that agree there give the same plan. So a change of either tape beyond these
counts, or of a stream that fills it there, changes nothing that the check does. -/
def Reads : Prop := ∀ (g : Geometry) {S α : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (n : ℕ)
    (τ₁ τ₂ τ'₁ τ'₂ : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α),
  (∀ u < n, τ₁ u = τ₂ u) → (∀ u < (checkCounts g.κ (log.map (·.1.pairs.length)).sum).1, τ'₁ u = τ'₂ u) →
  check g pub n τ₁ τ'₁ log k = check g pub n τ₂ τ'₂ log k
end Check
end GyreHelped.Engine
