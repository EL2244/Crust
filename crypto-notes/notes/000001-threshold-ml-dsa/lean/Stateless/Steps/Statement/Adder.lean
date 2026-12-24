import Nunatak.Statement.Adder
/-! # The adder of the stateless signer, on a plan

Steps 1 to 3 of a session compute, for each coordinate, the top `κ` bits of `I_A + I_B + r` modulo `2^(b + κ)`. The *dealer* `D`
knows `I_A` and `I_B`. The first *evaluator* `E₁` knows `I_A` and `r`, and the second, `E₂`, knows `I_B` and `r`. This file holds
that adder for one coordinate (section 7 of the specification `specs/nunatak-stateless.md`, whose sections, tables and algorithms this file cites by number). It
is Nunatak's dealt adder with its carries joined in a tree, so
it has a definition of its own; the distributed proof on its relations is Nunatak's (`Nunatak.Engine.Check`).

**Wires.** A *wire* is a bit in two halves, the first at `E₁` and the second at `E₂`, and `D` knows both. Wires are numbered in the
order in which they are made, each in a *round*. Stream A of a round is read by `D` and `E₁`, and stream B by `D` and `E₂`. A
*mask* takes its first half from stream A and its second from stream B. A *dealt* wire `x = y z + l` takes its first half from
stream A, and `D` sends `E₂` the second half. To *open* a sum of wires with public coefficients, each evaluator sends the other its
share plus its half of a fresh mask. The coefficients read `r` and the values opened in earlier rounds.

**Rounds.** Round 0 is the deal, rounds 1 to `E` are the exchanges, and round `E + 1` opens the `κ` top bits under masks `η`,
which come off only in step 5.

**Choices of the model.** A wire reads its streams at the place of its own number, where the specification reads them in order.
Both give each half a place of its own. The bits of `I_A` and `I_B` are wires with one half zero, and the bits of `a = I_A + I_B`
are sums of wires; none of these is sent. -/
namespace Stateless.Steps
open Nunatak.Adder (Bit bit)

/-! ## Circuits -/

/-- A public coefficient: a function of `r` and of the opened values, by the number of their opening. -/
abbrev Coef := ℕ → (ℕ → Bit) → Bit
/-- How a wire is made: bit `i` of `I_A` or of `I_B`, a sum of wires, a mask, or a dealt value `y z + l` on three sums of wires. -/
inductive Gate | inA (i : ℕ) | inB (i : ℕ) | sum (ws : List ℕ) | mask | deal (y z l : List ℕ)
/-- A constant plus a sum of wires, each times a coefficient. -/
structure Lin where (const : Coef) (terms : List (ℕ × Coef))
/-- An opening: its round, the value and the wire of its mask. -/
structure Opening where (round : ℕ) (val : Lin) (mask : ℕ)
/-- An adder for `b` low and `κ` top places with `E` exchanges: its wires, each with its round, and its openings in order. The last
`κ` openings are the top bits. -/
structure Circuit where (b κ E : ℕ) (gates : List (ℕ × Gate)) (opens : List Opening)

/-- The sum of the listed entries of a list of bits. -/
def sumAt (h : List Bit) (ws : List ℕ) : Bit := (ws.map (h.getD · 0)).sum

namespace Circuit
variable (C : Circuit)
/-- The halves of `E₁`, from `I_A` and stream A of each round. -/
def first (iA : ℕ) (stA : ℕ → ℕ → Bit) : List Bit := C.gates.foldl (fun h g => h ++ [match g.2 with
  | .inA i => bit iA i | .inB _ => 0 | .sum ws => sumAt h ws | .mask => stA g.1 h.length | .deal .. => stA g.1 h.length]) []
/-- The halves of `E₂`, from `I_B`, stream B of each round and the halves `got` that it took from `D`, by wire. -/
def second (iB : ℕ) (stB : ℕ → ℕ → Bit) (got : ℕ → Bit) : List Bit := C.gates.foldl (fun h g => h ++ [match g.2 with
  | .inA _ => 0 | .inB i => bit iB i | .sum ws => sumAt h ws | .mask => stB g.1 h.length | .deal .. => got h.length]) []
/-- The halves of `E₂` as `D` forms them: at a dealt wire, `y z + l` plus the first half. `h₁` holds the halves of `E₁`. -/
def dealt (h₁ : List Bit) (iB : ℕ) (stB : ℕ → ℕ → Bit) : List Bit := C.gates.foldl (fun h g => h ++ [match g.2 with
  | .inA _ => 0 | .inB i => bit iB i | .sum ws => sumAt h ws | .mask => stB g.1 h.length
  | .deal y z l => (sumAt h₁ y + sumAt h y) * (sumAt h₁ z + sumAt h z) + (sumAt h₁ l + sumAt h l) + h₁.getD h.length 0]) []
/-- Wire `w` is dealt in round `n`. -/
def dealtIn (n w : ℕ) : Bool := match C.gates[w]? with | some (m, .deal ..) => m = n | _ => false
/-- Opening `j` belongs to round `n`. -/
def opensIn (n j : ℕ) : Bool := match C.opens[j]? with | some o => o.round = n | none => false
/-- The opened values `e` that an opening of round `n` reads: those of earlier rounds, and 0 for the others. -/
def before (n : ℕ) (e : ℕ → Bit) : ℕ → Bit := fun j => match C.opens[j]? with
  | some o => if o.round < n then e j else 0 | none => 0
/-- The share of opening `o` that an evaluator with halves `h` sends. `one` is 1 for `E₁`, which adds the constant, and 0 for `E₂`. -/
def share (one : Bit) (h : List Bit) (r : ℕ) (e : ℕ → Bit) (o : Opening) : Bit :=
  let e := C.before o.round e
  one * o.val.const r e + (o.val.terms.map fun t => t.2 r e * h.getD t.1 0).sum + h.getD o.mask 0
/-- The number of the opening of top bit `i`. -/
def topAt (i : ℕ) : ℕ := C.opens.length - C.κ + i
/-- An evaluator's half of the mask `η_i` of top bit `i`. -/
def eta (h : List Bit) (i : ℕ) : Bit := match C.opens[C.topAt i]? with | some o => h.getD o.mask 0 | none => 0
/-- The output: the top bits with both halves of their masks taken off, plus the top of `r`, modulo `2^κ`. -/
def output (r : ℕ) (e η₁ η₂ : ℕ → Bit) : ℕ :=
  (((List.range C.κ).map fun i => (e (C.topAt i) + η₁ i + η₂ i).val * 2 ^ i).sum + r / 2 ^ C.b) % 2 ^ C.κ

/-! ## Relations (Table 9)

A relation is `Σ_t u_t v_t + l₁ + l₂ = 0`. The first verifier holds the list of `u_t` with `l₁`, and the second the list of `v_t`
with `l₂`. -/
/-- One verifier's side of the relations of the dealer's proof, from its halves: `E₁` holds `(y, z)` and `E₂` holds `(z, y)`. -/
def dealerRel (isFirst : Bool) (h : List Bit) : List (List Bit × Bit) := C.gates.zipIdx.filterMap fun g => match g.1.2 with
  | .deal y z l => some (if isFirst then [sumAt h y, sumAt h z] else [sumAt h z, sumAt h y],
      sumAt h y * sumAt h z + sumAt h l + h.getD g.2 0)
  | _ => none
/-- The dealer's side of the relations of an evaluator's proof: the prover's halves `h` of each term's wire and of the mask. -/
def openerRel₁ (h : List Bit) : List (List Bit × Bit) :=
  C.opens.map fun o => (o.val.terms.map fun t => h.getD t.1 0, h.getD o.mask 0)
/-- The other evaluator's side: the coefficients, and the share `sent j` that the prover sent, plus the constant if the prover is `E₁`. -/
def openerRel₂ (one : Bit) (r : ℕ) (e sent : ℕ → Bit) : List (List Bit × Bit) := C.opens.zipIdx.map fun o =>
  let e := C.before o.1.round e
  (o.1.val.terms.map fun t => t.2 r e, sent o.2 + one * o.1.val.const r e)
/-- Two lists of sides of relations hold together. -/
def Hold (a b : List (List Bit × Bit)) : Prop :=
  ∀ x ∈ a.zip b, ((x.1.1.zip x.2.1).map fun y => y.1 * y.2).sum + x.1.2 + x.2.2 = 0

/-- The opened values after round `n` of a run in which both evaluators follow the steps on halves `h₁` and `h₂`. -/
def opened (h₁ h₂ : List Bit) (r : ℕ) : ℕ → ℕ → Bit
  | 0 => fun _ => 0
  | n + 1 => fun j => match C.opens[j]? with
    | some o => if o.round = n + 1 then C.share 1 h₁ r (opened h₁ h₂ r n) o + C.share 0 h₂ r (opened h₁ h₂ r n) o
      else opened h₁ h₂ r n j
    | none => 0
end Circuit

/-! ## From a plan to its circuit (Algorithms 9 and 10, section 7.3) -/

/-- A plan (Table 4): the widths of the digits of the low `b` places, low first, and the nodes. A node lists its children from
low to high. Child `c` is digit `c` below the count of digits, and else a node. The last node is the root. -/
structure Plan where (b κ : ℕ) (digits : List ℕ) (nodes : List (List ℕ))
/-- The circuit so far, with the products of masks that were dealt. -/
structure Build where (gates : List (ℕ × Gate)) (opens : List Opening) (prods : List (List ℕ × ℕ))
/-- Makes a wire in round `n` and gives its number. -/
def wire (n : ℕ) (g : Gate) : StateM Build ℕ := modifyGet fun s => (s.gates.length, { s with gates := s.gates ++ [(n, g)] })
/-- Opens a value in round `n` under a fresh mask, and gives the number of the opening and the wire of the mask. -/
def openUp (n : ℕ) (v : Lin) : StateM Build (ℕ × ℕ) := do
  let m ← wire n .mask
  modifyGet fun s => ((s.opens.length, m), { s with opens := s.opens ++ [⟨n, v, m⟩] })
/-- The wire of a product of masks, in the order drawn. Each longer product is dealt as the one before times the next mask,
unless it was dealt before. The empty product is never asked for. -/
def product (n : ℕ) : List ℕ → StateM Build ℕ
  | [] => pure 0
  | m :: ms => (·.2) <$> ms.foldlM (fun (p : List ℕ × ℕ) z => do
      let key := p.1 ++ [z]
      match (← get).prods.lookup key with
      | some x => pure (key, x)
      | none => do
        let x ← wire n (.deal [p.2] [z] [])
        modify fun s => { s with prods := (key, x) :: s.prods }
        pure (key, x)) ([m], m)
/-- The entries of a list at the set bits of `s`, or at its clear bits. -/
def pick {α : Type} (l : List α) (s : ℕ) (set : Bool) : List α := (l.zipIdx.filter fun x => s.testBit x.2 = set).map (·.1)
/-- The product `∏ (e_t + m_t)` over a list of openings with their masks, as a sum over the sets `S` of masks: the product of
the masks in `S` times the product of the other opened values. -/
def expand (n : ℕ) (T : List (ℕ × ℕ)) : StateM Build Lin := do
  let terms ← ((List.range (2 ^ T.length)).drop 1).mapM fun s => do
    let x ← product n ((pick T s true).map (·.2))
    pure (x, (fun _ e => ((pick T s false).map fun t => e t.1).prod : Coef))
  pure ⟨fun _ e => (T.map fun t => e t.1).prod, terms⟩
/-- The sum of two values. -/
def Lin.add (u v : Lin) : Lin := ⟨fun r e => u.const r e + v.const r e, u.terms ++ v.terms⟩
/-- A function `f` of the digit of `a` and the digit of `r` at place `pos`, as a sum of the monomials `mono s` of the digit's bits of
`a`. The coefficient of a set `s` is the sum of `f` over its subsets. -/
def digitValue (pos u : ℕ) (mono : List ℕ) (f : ℕ → ℕ → Bool) : Lin :=
  let co (s : ℕ) : Coef := fun r _ =>
    (((List.range (2 ^ u)).filter fun t => t &&& s = t).map fun t => if f t (r / 2 ^ pos % 2 ^ u) then (1 : Bit) else 0).sum
  ⟨co 0, ((List.range (2 ^ u)).drop 1).map fun s => (mono.getD s 0, co s)⟩

namespace Plan
variable (P : Plan)
/-- The exchange at which each node opens: one after the latest of its child nodes. -/
def exchanges : List ℕ := P.nodes.foldl (fun x nd =>
  x ++ [1 + (nd.map fun c => if c < P.digits.length then 0 else x.getD (c - P.digits.length) 0).foldl max 0]) []
/-- The count `E` of exchanges: that of the root, and one more for the carry into place `b`. -/
def E : ℕ := P.exchanges.getLastD 0 + 1
/-- Whether child `c` needs its bit `P` (it passes a carry on): if it is not the first child of its node, or if its node needs
it. The root does not. The first argument bounds the depth. It starts at the count of nodes, and on the plans of Table 4 the case 0 is never reached. -/
def needsP : ℕ → ℕ → Bool
  | 0, _ => false
  | d + 1, c => P.nodes.zipIdx.any fun nd => nd.1.contains c && (nd.1.head? != some c || needsP d (P.digits.length + nd.2))
/-- Round 0 (Algorithm 9): the bits `a_i` with their dealt carries, the monomials of each digit with its values `G` (it makes a
carry) and `P`, and the products `pre_i` of the top bits. The lists of monomials and of the `pre_i` start with a placeholder at index 0,
which nothing reads, and `pre_1` is `a_b`. -/
def deal : StateM Build (List ℕ × List (Lin × Lin) × List ℕ) := do
  let w := P.b + P.κ
  let (a, _) ← (List.range w).foldlM (fun (s : List ℕ × List ℕ) i => do
    let x ← wire 0 (.inA i); let y ← wire 0 (.inB i)
    let ai ← wire 0 (.sum (x :: y :: s.2))
    if i + 1 < w then do
      let k ← wire 0 (.deal (x :: s.2) (y :: s.2) s.2)
      pure (s.1 ++ [ai], [k])
    else pure (s.1 ++ [ai], [])) ([], [])
  let (vals, _) ← P.digits.foldlM (fun (s : List (Lin × Lin) × ℕ) u => do
    let mono ← ((List.range (2 ^ u)).drop 1).foldlM (fun (m : List ℕ) t => do
      let j := ((List.range u).find? t.testBit).getD 0
      if t = 2 ^ j then pure (m ++ [a.getD (s.2 + j) 0])
      else do
        let x ← wire 0 (.deal [m.getD (2 ^ j) 0] [m.getD (t - 2 ^ j) 0] [])
        pure (m ++ [x])) [0]
    pure (s.1 ++ [(digitValue s.2 u mono fun x y => 2 ^ u ≤ x + y, digitValue s.2 u mono fun x y => x + y + 1 = 2 ^ u)],
      s.2 + u)) ([], 0)
  let pre ← ((List.range P.κ).drop 2).foldlM (fun (p : List ℕ) i => do
    let x ← wire 0 (.deal [a.getD (P.b + i - 1) 0] [p.getD (i - 1) 0] [])
    pure (p ++ [x])) [0, a.getD P.b 0]
  pure (a, vals, pre)
/-- Exchange `n` below `E`: its nodes open `G` of all children but the last and the needed `P`, the dealer deals the products
of their masks, and each node gets `G = G_last + Σ_i G_i ∏_{j > i} P_j` and `P = ∏_j P_j`. The values of digits and of
earlier nodes are in `vals`. -/
def exchange (vals : List (Lin × Lin)) (n : ℕ) : StateM Build (List (Lin × Lin)) := do
  let none' : Lin × Lin := (⟨fun _ _ => 0, []⟩, ⟨fun _ _ => 0, []⟩)
  let here := P.nodes.zipIdx.filter fun nd => P.exchanges.getD nd.2 0 = n
  let shown ← here.mapM fun nd => do
    let needs := P.needsP P.nodes.length (P.digits.length + nd.2)
    let gs ← nd.1.dropLast.mapM fun c => openUp n (vals.getD c none').1
    let ps ← (if needs then nd.1 else nd.1.drop 1).mapM fun c => openUp n (vals.getD c none').2
    pure (nd.1, needs, gs, ps)
  let new ← shown.mapM fun (nd, needs, gs, ps) => do
    let later := if needs then ps.drop 1 else ps
    let ts ← gs.zipIdx.mapM fun g => expand n (g.1 :: later.drop g.2)
    let p ← if needs then expand n ps else pure none'.2
    pure (ts.foldl Lin.add (vals.getD (nd.getLastD 0) none').1, p)
  pure (vals ++ new)
/-- The circuit of a plan whose nodes are listed in the order of their exchanges. At exchange `E` the root's `G`, the carry `c`
into place `b`, opens under a mask `m_c`, and `D` deals `t_i = pre_i m_c`. Then the top bits open (Algorithm 10). -/
def circuit : Circuit :=
  let one : Coef := fun _ _ => 1
  let build : StateM Build Unit := do
    let (a, vals, pre) ← P.deal
    let vals ← ((List.range P.E).drop 1).foldlM P.exchange vals
    let (j, m) ← openUp P.E (vals.getLastD (⟨one, []⟩, ⟨one, []⟩)).1
    let t ← ((List.range P.κ).drop 1).mapM fun i => wire P.E (.deal [pre.getD i 0] [m] [])
    let _ ← openUp (P.E + 1) ⟨fun _ e => e j, [(a.getD P.b 0, one), (m, one)]⟩
    let _ ← ((List.range P.κ).drop 1).mapM fun i =>
      openUp (P.E + 1) ⟨fun _ _ => 0, [(a.getD (P.b + i) 0, one), (pre.getD i 0, fun _ e => e j), (t.getD (i - 1) 0, one)]⟩
  let s := (build.run ⟨[], [], []⟩).2
  ⟨P.b, P.κ, P.E, s.gates, s.opens⟩
end Plan

/-- The kind of a session: it rounds nonces, or the commitments of attempts. -/
inductive Kind | nonces | attempts deriving DecidableEq
/-- The plans of Table 4, by the kind of the session and its plan byte (`false` for 0). -/
def planOf : Kind → Bool → Plan
  | .nonces, false => ⟨17, 3, [2, 3, 3, 3, 3, 3], [[0, 1], [6, 2], [7, 3], [8, 4], [9, 5]]⟩
  | .attempts, false => ⟨15, 4, [3, 3, 3, 3, 3], [[0, 1], [5, 2], [6, 3], [7, 4]]⟩
  | .nonces, true => ⟨17, 3, [2, 3, 3, 3, 3, 3], [[0, 1], [2, 3], [4, 5], [6, 7, 8]]⟩
  | .attempts, true => ⟨15, 4, [3, 3, 3, 3, 3], [[0, 1, 2], [5, 3, 4]]⟩
/-- The circuit of a session. -/
def circuitOf (k : Kind) (plan : Bool) : Circuit := (planOf k plan).circuit

/-! ## The claims -/

/-- The order that hiding rests on. A wire reads earlier wires of no later round. An opening lies in a round from 1 to `E + 1`,
reads wires of earlier rounds, and has a mask of its own round that no other opening has. Nothing is dealt after round `E`, the
top openings are those of round `E + 1`, and there are at most 256 wires. -/
def Circuit.ordered (C : Circuit) : Bool :=
  let round (w : ℕ) := (C.gates[w]?.map (·.1)).getD (C.E + 2)
  (C.gates.zipIdx.all fun g => match g.1.2 with
    | .sum ws => ws.all fun w => w < g.2 && round w ≤ g.1.1
    | .deal y z l => g.1.1 ≤ C.E && (y ++ z ++ l).all fun w => w < g.2 && round w ≤ g.1.1
    | _ => true) &&
  (C.opens.zipIdx.all fun o => 1 ≤ o.1.round && o.1.round ≤ C.E + 1 && (o.1.val.terms.all fun t => round t.1 < o.1.round) &&
    (match C.gates[o.1.mask]? with | some (n, .mask) => n == o.1.round | _ => false) &&
    (decide (o.1.round = C.E + 1) == decide (C.opens.length - C.κ ≤ o.2))) &&
  (C.opens.map (·.mask)).Nodup && C.gates.length ≤ 256 && C.κ ≤ 4
/-- **Ordered.** Each of the four circuits has this order. -/
def Ordered : Prop := ∀ k plan, (circuitOf k plan).ordered = true
/-- **Computes.** If all three follow the steps, then for all inputs and streams the output is the top `κ` bits of
`I_A + I_B + r` modulo `2^(b + κ)`. -/
def Computes : Prop := ∀ k plan (iA iB r : ℕ) (stA stB : ℕ → ℕ → Bit),
  let C := circuitOf k plan
  let h₁ := C.first iA stA
  let h₂ := C.dealt h₁ iB stB
  C.output r (C.opened h₁ h₂ r (C.E + 1)) (C.eta h₁) (C.eta h₂) = (iA + iB + r) / 2 ^ C.b % 2 ^ C.κ
/-- **The dealer's relations fix its messages.** They hold between the halves of `E₁` and those of `E₂` on the halves `got` that it
took exactly if these are the halves that the dealer's steps give. -/
def DealerFixed : Prop := ∀ k plan (iA iB : ℕ) (stA stB : ℕ → ℕ → Bit) (got : ℕ → Bit),
  let C := circuitOf k plan
  Circuit.Hold (C.dealerRel true (C.first iA stA)) (C.dealerRel false (C.second iB stB got)) ↔
    C.second iB stB got = C.dealt (C.first iA stA) iB stB
/-- **An evaluator's relations fix its messages.** They hold exactly if each share that it sent is the share of its halves on the
values `e` opened before, whatever the other evaluator sent. -/
def OpenerFixed : Prop := ∀ k plan (one : Bit) (h : List Bit) (r : ℕ) (e sent : ℕ → Bit),
  let C := circuitOf k plan
  Circuit.Hold (C.openerRel₁ h) (C.openerRel₂ one r e sent) ↔ ∀ j o, C.opens[j]? = some o → sent j = C.share one h r e o
/-- The counts of one coordinate: dealt wires and openings in each round from 0 to `E + 1`. -/
def Circuit.counts (C : Circuit) : List ℕ × List ℕ :=
  ((List.range (C.E + 2)).map fun n => ((List.range C.gates.length).filter (C.dealtIn n)).length,
    (List.range (C.E + 2)).map fun n => ((List.range C.opens.length).filter (C.opensIn n)).length)
/-- **Counts** (Table 5), and at most 170 products for a coordinate in each proof, so that a lane of at most 6144 coordinates has
at most `2^20` products and each level has degree at most 64. -/
def Counts : Prop :=
  (circuitOf .nonces false).counts = ([41, 1, 1, 1, 1, 1, 2, 0], [0, 2, 2, 2, 2, 2, 1, 3]) ∧
  (circuitOf .attempts false).counts = ([40, 1, 1, 1, 1, 3, 0], [0, 2, 2, 2, 2, 1, 4]) ∧
  (circuitOf .nonces true).counts = ([41, 5, 5, 2, 0], [0, 8, 4, 1, 3]) ∧
  (circuitOf .attempts true).counts = ([40, 5, 5, 3, 0], [0, 4, 4, 1, 4]) ∧
  ∀ k plan, 2 * (circuitOf k plan).counts.1.sum ≤ 170 ∧ ((circuitOf k plan).opens.map (·.val.terms.length)).sum ≤ 170
end Stateless.Steps
