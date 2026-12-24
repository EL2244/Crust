import Refine.GlazeKeygen.Statement
import Refine.Pingo.Proof.Keys
import Refine.Pingo.Proof.Bodies
import Refine.Gauss.Main
/-! # What the proofs share -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)


instance : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
abbrev Digest := Std.Array U8 64#usize
abbrev Z := zeroize.Zeroizing
instance {T : Type} [Inhabited T] : Inhabited (Z T) := ⟨⟨default⟩⟩
abbrev Poly := Std.Array U32 256#usize
abbrev Short := Std.Array I32 256#usize

/-! ## Numbers of a class -/
/-- What each class meets. -/
structure Facts (c : Class) : Prop where
  sizes : 5 ≤ c.T ∧ c.T < c.N ∧ c.N ≤ 25 ∧ c.m ≤ 9 ∧ 1 ≤ c.D ∧ c.D ≤ 2520 ∧ (c.par.l = 5 ∧ c.par.k = 6 ∨ c.par.l = 7 ∧ c.par.k = 8)
  counts : (∀ a < c.m, (c.N - 1).choose a ≤ 2 ^ 20) ∧ c.rows.length < 256 ∧ c.sets.length ≤ 2 ^ 25 ∧ c.sets.Nodup
  first : c.rows.head?.map (·.1) = some c.first ∧ c.numbers.Nodup
  rows : ∀ r ∈ c.rows, IsListed r.1 ∧ glaze.params.derive r.1 = ok r.2 ∧ r.1.format = c.first.format ∧ r.1.t = c.first.t ∧
    r.1.n = c.first.n ∧ r.1.widths = c.first.widths ∧ r.1.signers.val ∈ c.sizes
  listed : c.sizes.Pairwise (· < ·) ∧ c.sizes ≠ [] ∧ c.sizes.length ≤ 9 ∧ (∀ s ∈ c.sizes, c.T ≤ s ∧ s ≤ c.N) ∧
    ∀ S ∈ c.sets, S < 2 ^ c.N ∧ (Run.members c.N S).card ∈ c.sizes
  tables : (alphas (c.T, c.N)).length = c.m ∧ ∀ s ∈ c.sizes, (weights (c.T, c.N, s)).length = ∑ g ∈ Finset.Ico 1 c.m, min g (c.N - s + 1)
  fits : (∀ s ∈ Finset.Icc 1 c.m, Gauss.Fits ((c.level s).1, 2 ^ 16) ((c.level s).2, 2 ^ 16) c.par.l c.par.k ∧ (c.level s).1 < 2 ^ 60) ∧
    Gauss.Fits (c.own.1, 2 ^ 16) (c.own.2, 2 ^ 16) c.par.l c.par.k ∧ c.own.1 < 2 ^ 60

/-! ## Sets as words over the other parties -/
def pop (w : ℕ) : ℕ := ((range 32).filter w.testBit).length
/-- The party at place p among the others of i, and the word with i and the others in w. -/
def other (i p : ℕ) : ℕ := if p < i then p else p + 1
def up (i w : ℕ) : ℕ := w % 2 ^ i + 2 ^ i + w / 2 ^ i * 2 ^ (i + 1)
namespace Held
variable (k : Held)
def grp (w : ℕ) : Finset ℕ := Run.members k.c.N (up k.i w)
/-- The sets of a other parties, in order. -/
def level (a : ℕ) : List ℕ := lex (range (k.c.N - 1)) a
def levels : List ℕ := (range k.c.m).flatMap k.level
/-- The others that are not in S. -/
def idle (S : Finset ℕ) : ℕ := ∑ p ∈ (Finset.range (k.c.N - 1)).filter (other k.i · ∉ S), 2 ^ p
def val (w : ℕ) : V := k.value (k.grp w)
def Fine (L : List ℕ) : Prop := ∀ w ∈ L, (k.draw (k.grp w)).isSome
/-- Part w of parts, of level a and of all levels below a. -/
def cut (parts w a : ℕ) : List ℕ := let n := (k.level a).length
  ((k.level a).drop (n * w / parts)).take (n * (w + 1) / parts - n * w / parts)
def upTo (parts w a : ℕ) : List ℕ := (range a).flatMap (k.cut parts w)
/-- The sums over the draws of a list. -/
def dealtOf (L : List ℕ) : V := (L.map fun w => if pop w + 1 = k.c.m ∧ k.c.dealer (up k.i w) = k.i then k.val w else 0).sum
def weighedOf (L : List ℕ) (e : ℕ) : Fq := (L.map fun w => if pop w + 1 = k.c.m then k.c.lagrange (k.grp w) (k.i + 1) * k.val w e else 0).sum
def commonOf (L : List ℕ) (x : ℕ) : V := (L.map fun w => if (if x = k.c.N - 1 then w = 0 else w.testBit x) then k.val w else 0).sum
end Held
/-- W(a, j) of section 3, for signer sets of this size. -/
def Class.W (c : Class) (size a j : ℕ) : ℤ := if a + 1 < c.m then -c.D * c.beta size (a + 1) (a - j) else
  2 ^ 30 * (c.D / (c.m - j) : ℕ) - c.D * ∑ s ∈ Finset.Ico 1 c.m, ∑ b ∈ Finset.range s, c.beta size s b * ((c.m - j - 1).choose b * j.choose (s - 1 - b) : ℕ)
/-- The sum of the values f under the weights W, for the idle parties I. -/
def Held.under (k : Held) (size I : ℕ) (f : ℕ → ℤ) (L : List ℕ) : ℤ := (L.map fun w => k.c.W size (pop w) (pop (w &&& I)) * f w).sum

/-! ## Tables of polynomials -/
def at' {T : Type} [Inhabited T] (v : List (Std.Array T 256#usize)) (e : ℕ) : T := (v[e / 256]!).val[e % 256]!
/-- v holds n polynomials with the values f, exactly or modulo 2^b. -/
def Holds {ty} (v : List (Std.Array (IScalar ty) 256#usize)) (n : ℕ) (f : V) : Prop := v.length = n ∧ ∀ e < 256 * n, (at' v e).val = f e
def Wraps {ty} (b : ℕ) (v : List (Std.Array (IScalar ty) 256#usize)) (n : ℕ) (f : V) : Prop :=
  v.length = n ∧ ∀ e < 256 * n, (at' v e).val ≡ f e [ZMOD 2 ^ b]
/-- Vectors of p polynomials, one after the other. -/
def stack (p : ℕ) (F : ℕ → V) : V := fun e => F (e / (256 * p)) (e % (256 * p))

/-! ## Draws and sums -/
structure IsSource (s : draws.Source) (k : Held) : Prop where
  cls : IsClass s.class k.c
  i : s.i.val = k.i ∧ k.i < k.c.N
  names : bytes s.sid.val = k.sid ∧ bytes s.salt.val = k.salt
  shapes : s.shapes.length = k.c.m ∧ ∀ a < k.c.m, ∃ x ∈ s.shapes.val[a]?,
    Gauss.IsShape x ((k.c.level (a + 1)).1, 2 ^ 16) ((k.c.level (a + 1)).2, 2 ^ 16) k.c.par.l k.c.par.k
  labels : ∃ a b, s.labels.val = [a, b] ∧ Pingo.Four.Labels a "glaze/key-noise" ∧ Pingo.Four.Labels b "glaze/key-piece"
def Seeded (seeds : List U8) (k : Held) : Prop := bytes seeds = k.seeds ∧ ∀ H ∈ k.held, (k.seed H).length = 32
def IsRoom (r : draws.Room) (c : Class) : Prop := r.blocks.val.length = 4 * (64 * (c.polys / 2))
/-- t holds the sums over the list L. The values of f are sums of at most n values below q. -/
structure Summed (t : rests.Totals) (k : Held) (L : List ℕ) (n : ℕ) : Prop where
  carried : t.carried.val.length = 2 * k.c.polys ∧ ∀ e < 256 * k.c.polys, (at' t.carried.val.val e).val ≡ k.dealtOf L e [ZMOD 2 ^ 64] ∧
    let f := (at' t.carried.val.val (256 * k.c.polys + e)).val; 0 ≤ f ∧ f ≤ n * q ∧ (f : Fq) = k.weighedOf L e
  common : Wraps 32 t.common.val.val (k.c.N * k.c.polys) (stack k.c.polys (k.commonOf L))
structure IsPlan (p : rests.Plan) (k : Held) : Prop where
  levels : p.levels.val.map (nats ·.val) = (range k.c.m).map k.level
  factors : p.factors.length = k.c.N ∧ ∀ u < k.c.N, (p.factors.val[u]!).val < q ∧
    ((p.factors.val[u]!).val : Fq) = ((u + 1 : Fq) - (k.i + 1)) * (u + 1 : Fq)⁻¹
  parts : 1 ≤ p.parts.val ∧ p.parts.val ≤ 2 ^ 20
structure IsWorker (x : rests.Worker) (k : Held) (L : List ℕ) : Prop where
  room : x.batch.val.length = 16 * k.c.polys ∧ IsRoom x.scratch k.c
  totals : Summed x.totals k L 1
/-- What the first program gives for these sets. -/
structure IsDirect (d : rests.Direct) (k : Held) (sets : List (Finset ℕ)) : Prop where
  totals : IsTotals d.totals k
  polys : d.polys.val = k.c.polys
  sums : Holds d.sums.val.val (2 * sets.length * k.c.polys)
    (stack k.c.polys fun x => if x % 2 = 0 then k.share sets[x / 2]! else k.rest sets[x / 2]!)
/-- The set whose idle parties stand at place h among the sets of N - size others. -/
def Held.busy (k : Held) (size h : ℕ) : Finset ℕ := (Finset.range k.c.N).filter fun u => ¬ (lex k.others (k.c.N - size))[h]!.testBit u
/-- What the second program gives. -/
structure IsAll (a : rests.All) (k : Held) : Prop where
  totals : IsTotals a.totals k
  slices : a.slices.length = 16 * k.c.polys ∧ ∀ s < 16 * k.c.polys, (a.slices.val[s]!).length = k.c.sizes.length ∧
    ∀ x < k.c.sizes.length, let v := ((a.slices.val[s]!).val[x]!).val.val; v.length = (k.level (k.c.N - k.c.sizes[x]!)).length ∧
      ∀ h < v.length, ∀ c < 16, ((v[h]!).val[c]!).val = k.rest (k.busy k.c.sizes[x]! h) (16 * s + c)
structure IsTables (t : rests.Tables) (k : Held) : Prop where
  n : t.n.val = k.c.N - 1
  lines : t.lines.val.map (nats ·.val) = (range k.c.N).map fun r => (range k.c.m).map fun a => ∑ b ∈ Finset.range (a + 1), r.choose b
  made : ∃ x levels, IsClass x k.c ∧ levels.val.map (nats ·.val) = (range k.c.m).map k.level ∧
    ∃ (_ : pingo.Keys), rests.Tables.new x levels = ok t
def IsMemory (y : rests.Memory) (k : Held) : Prop := let lines (a : ℕ) := ∑ b ∈ Finset.range (a + 1), (k.c.N - 1).choose b
  y.level.val.length = lines (k.c.m - 1) ∧ y.sums.val.map (·.val.length) = k.c.sizes.map fun s => lines (k.c.N - s)

/-! ## Runs, records and stores -/
structure IsSetup (x : store.Setup) (s : Setup) : Prop where
  cls : IsClass x.class s.c
  did : bytes x.did.val = s.did
  few : x.few.val = 256
  proof : Glaze.Dealer.Proved x.proof ∧ x.proof.lambda.val = s.level
  keys : text x.keys = s.keys ∧ s.keys.length = 4160 * s.c.N
/-- What the store keeps beside pair keys and seeds. -/
def Run.entries (r : Run) : Bytes := if r.k.c.sets = [] then r.k.drawn else (r.k.c.sets.filter (·.testBit r.k.i)).flatMap fun S =>
  pack r.k.c.polys (r.k.share (Run.members r.k.c.N S) ·) ++ pack r.k.c.polys (r.k.rest (Run.members r.k.c.N S) ·)
/-- What a run holds in each round. -/
structure Fixed (x : run.KeyGen) (r : Run) : Prop where
  setup : IsSetup x.s r.s ∧ r.k.c = r.s.c
  i : x.i.val = r.k.i ∧ r.k.i < r.k.c.N
  signer : strs x.signer.val.val = [hashed "glaze/enrol-identity" r.lasting 32, r.draw 4 0 32]
  held : x.held.val.map (fun y => (y.1.val, y.2.val)) = r.k.held.map fun H => (H, r.k.c.dealer H)
  lengths : ∀ H ∈ r.k.held, (r.k.seed H).length = 32
structure Stands (x : run.KeyGen) (r : Run) : Prop extends Fixed x r where
  round : x.round.val = r.round ∧ 1 ≤ r.round ∧ r.round ≤ 4
  own : bytes x.own.val = r.own
  first : r.round = 1 → bytes x.kem.val.val = hashed "glaze/enrol-kem" r.lasting 64 ∧ x.roots.val.val = []
  early : r.round ≤ 2 → bytes x.run.val.val = r.run ∧ links x.sent.val = r.sent ∧ r.sent.length = r.k.c.N - 1 ∧ x.expected.val.val = []
  seeds : text x.seeds.val = if r.round ≤ 2 ∨ r.k.c.sets = [] then r.k.seeds else []
  known : 2 ≤ r.round → text x.listed = r.listed ∧ r.listed.length = 64 * r.k.c.N ∧ bytes x.sid.val = r.k.sid ∧
    strs x.roots.val.val = r.k.others.map r.pairRoot
  tossed : 3 ≤ r.round → bytes x.salt.val = r.k.salt ∧ bytes x.rho.val = r.rho ∧ text x.opening.val = r.opening ∧
    r.opening.length = r.s.opening ∧ text x.expected.val = (r.k.others.flatMap fun j => r.agree j r.k.i j) ∧ text x.entries.val = r.entries ∧
    bytes x.guard.val.val = hashed "glaze/key-guard" ((r.k.others.map r.pairRoot).flatten ++ text x.seeds.val ++ r.entries) 32
structure IsRelay (x : run.Relay) (s : Setup) (seen : List Bytes) : Prop where
  setup : IsSetup x.s s
  seen : x.seen.val.map text = seen ∧ seen.length ≤ 5 ∧ ∀ n < seen.length, seen[n]!.length = s.c.N * s.common n
  common : nats x.common.val = (range 5).map s.common
  parcels : x.parcels.length = s.c.N ∧ ∀ i < s.c.N, (x.parcels.val[i]!).length = s.c.N ∧
    ∀ j < s.c.N, j ≠ i → ((x.parcels.val[i]!).val[j]!).val = s.width 0 i j
structure IsRecord (r : store.Record) (x : Record) : Prop where
  setup : IsSetup r.s x.s
  names : bytes r.kid.val = x.kid ∧ bytes r.rho.val = x.rho ∧ x.bytes.length = 256 + x.s.opening
  values : Has r.t.val x.s.c.par.k x.t ∧ r.centre.map (·.val.map ip) = x.centre
structure IsStore (s : store.Store) (st : Store) : Prop where
  record : IsRecord s.record st.x
  i : s.i.val = st.i ∧ st.i < st.c.N
  kept : text s.kept.val = st.x.bytes ++ st.body ++ tagOf st.x.kid st.i st.body ∧ st.body.length = st.c.body st.i
/-- The result of a step that changes the run. -/
def Stepped (x : run.KeyGen) (r : Run) (a : core.result.Result (Vec U8) Abort × run.KeyGen) : Except Abort ((Run × Bytes) × Bytes) → Prop
  | .ok y => ∃ out, a.1 = .Ok out ∧ text out = y.1.2 ∧ a.2.round = x.round ∧
      ∀ n : U8, n.val = r.round + 1 → Stands { a.2 with round := n } { y.1.1 with round := r.round + 1 }
  | .error e => a.1 = .Err e

end Refine.GlazeKeygen
