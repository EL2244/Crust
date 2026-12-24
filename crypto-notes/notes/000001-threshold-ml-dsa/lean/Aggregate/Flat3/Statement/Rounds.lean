import Aggregate.Flat.Statement.DigestRing
import Aggregate.Flat3.Statement.Words
open Aggregate.Flat Aggregate.Iop.Fields

/-!
# Flat Moraine at category 3: the rounds before the opening

A sample of the committed table comes first. It pins one table of the list near the committed word. Then the rounds
follow those of the smaller form, with all coins and values in `E4` outside the rounds over the two primes.
-/

noncomputable section
namespace Aggregate.Flat3
export Aggregate.Iop.Inner.Open (ext)
export Aggregate.Bottom (bottom)
export Aggregate.Flat (OnBlock Sampled)
export Aggregate.Flat.Pub (onMu)
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Flat
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K E4)

/-! ## The fields over the two primes -/

/-- The fields of `q^9` and of `p^5` elements. -/
abbrev F9 : Type := AdjoinRoot (X ^ 9 - C 2 : (ZMod 8380417)[X])
@[inherit_doc F9]
abbrev G5 : Type := AdjoinRoot (X ^ 5 - C 2 : (ZMod p)[X])
/-- Over `q`, a message takes 23 bits of each half word and a draw 46 bits of each word. Over `p`, each word is one
coordinate. -/
def nine : Flat.Ext F9 := ⟨9, 5, 9, AdjoinRoot.root _,
  fun f t => ((AdjoinRoot.modByMonicHom (monic_X_pow_sub_C 2 (by norm_num)) f).coeff t).val,
  fun w => ∑ t ∈ range 9, (((point w (t / 2)).val / 2 ^ (32 * (t % 2)) % 2 ^ 23 : ℕ) : F9) * AdjoinRoot.root _ ^ t,
  fun w => ∑ t : Fin 9, (((w t).val % 2 ^ 23 + 8191 * ((w t).val / 2 ^ 32 % 2 ^ 23) : ℕ) : F9) * AdjoinRoot.root _ ^ t.val,
  (8396808 / 2 ^ 46) ^ 9⟩
@[inherit_doc nine]
def five : Flat.Ext G5 :=
  let read (w : Fin 5 → Word) : G5 := ∑ t : Fin 5, ((w t).val : G5) * AdjoinRoot.root _ ^ t.val
  ⟨5, 5, 5, AdjoinRoot.root _,
    fun f t => ((AdjoinRoot.modByMonicHom (monic_X_pow_sub_C 2 (by norm_num)) f).coeff t).val, read, read,
    ((2 ^ 64 / p + 1 : ℕ) / 2 ^ 64) ^ 5⟩

/-! ## The link from bits to integers -/

/-- The rounds on the leaves, which are products of the tables `H₁` and `H₂`. The next draws, from `C`, share the run of
the last round. -/
def leaves (w : ℕ) (H₁ H₂ : ℕ → E4) (C : Type) [Fintype C] [Nonempty C] (o : BotOut E4) : Prot C :=
  check (∀ k < w + 4, 1 + o.tp k + o.rt k ≠ 0) <|
  (overCoords (eqRound 4) (List.range (w + 4)) (o.dv / ∏ k ∈ range (w + 4), (1 + o.tp k + o.rt k),
    fun k => o.tp k * o.rt k / (1 + o.tp k + o.rt k))).bind fun s =>
  send (Fin 4 → E4) fun h => check (∏ b : Fin 4, (1 + o.rb b * h b) = s.1) <| draw (Fin 2 → E4) fun y =>
  (overCoords (eqRound 2) (List.range (w + 5)) (∑ b : Fin 4, eqv 2 (point y) b * h b, cat 2 (point y) s.2)).bind fun t =>
  send (Fin 2 → E4) fun c => draw (E4 × C) fun x =>
  let q := Function.update t.2 (w + 5) x.1
  check (t.1 + t.2 (w + 5) * ∑ i, c i + ∑ i, c i * x.1 ^ ((i : ℕ) + 1) = ext (w + 6) H₁ q * ext (w + 6) H₂ q) (ret x.2)

/-- `c` rounds with one message `d` and one draw each, and the steps of the layers of the product trees. -/
abbrev many {M : Type} (c : ℕ) (d : Decode M) : List Step := Bottom.many el c d
@[inherit_doc many]
abbrev denseSteps : ℕ → List ℕ → ℕ → List Step := Bottom.denseSteps el

variable {F G : Type} [CommRing F] [CommRing G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Flat.Ext F) (B : Flat.Ext G)
  (S : Digested)

/-- The link: each row's sums are the exponents of random bases, and product trees check them bit by bit. It leaves a
claim on the planes and the claim on the message representatives. -/
def link (o : Sums F G) : Prot (Link E4 × Link E4) :=
  ground 12 ((Fin (A.d + B.d) → E4) × (Fin S.r → E4)) fun d =>
  let power (c n : ℕ) (f : ℕ → ℕ) : E4 := ∏ t ∈ range n, point d.1 (c + t) ^ f (c + t)
  (dense S.r 0 (S.wide + 4) (ext S.r (fun y => power 0 (A.d + B.d) (o.V y)) (point d.2), point d.2)).bind fun c =>
  (bottom S.r S.wide c).bind fun b =>
  (leaves S.wide (fun l => power 0 A.d (S.power A B o l)) (fun l => power A.d B.d (S.power A B o l))
    ((Fin S.n → E4) × (Fin 4 → E4)) b).map fun x =>
  (⟨cat (S.r - 4) (drop 4 b.row) b.word, fun bit i => eqv 10 (cat 4 b.row (drop S.high b.word)) i * eqv 6 b.bit bit,
    b.value⟩, onMu S.toPub (point x.1) (point x.2))
@[inherit_doc link]
def linkSteps : List Step :=
  let k := S.r + S.wide
  .draw (Decode.word.pair ((els (A.d + B.d)).pair (els S.r))) :: denseSteps S.r (layers (S.wide + 4)) 0 ++
    many (S.wide + 8) two4 ++ many 1 (two4.pair two4) ++ many (k + 3) two4 ++ many 1 two4 ++ many (k + 4) two4 ++
    [.msg (els 4), .draw (els 2)] ++ many (S.wide + 4) (els 4) ++ [.msg (els 4), .draw (els 2)] ++
    many (S.wide + 5) (els 2) ++ [.msg (els 2), .draw (el.pair ((els S.n).pair (els 4)))]

/-- The two claims on the last words of the slots, and the sample's point and value. -/
structure Carried where
  (planes mu : Link E4)
  point : ℕ → E4
  value : E4

/-- The rounds up to the two links. -/
def first : Prot Carried :=
  draw (Fin (S.n + 13) → E4) fun pt => send E4 fun v =>
  (S.ringOne A B 11 none).bind fun o => (link A B S o).map fun l => ⟨l.1, l.2, point pt, v⟩
@[inherit_doc first]
def firstSteps : List Step :=
  let f := Decode.pi A.draws Decode.word
  [.draw (els (S.n + 13)), .msg el,
    .draw (Decode.word.pair ((Decode.pi S.n f).pair ((Decode.pi 8 f).pair (Decode.pi B.draws Decode.word))))] ++
    S.roundSteps A B none ++ linkSteps A B S
@[inherit_doc first]
def firstGrinds : List ℕ :=
  [0, 11] ++ List.replicate (S.n + 12) 0 ++ 12 :: List.replicate (rounds (linkSteps A B S) - 1) 0
/-- The words of both links, which the verifier absorbs: the first word, log2 of the length, the value and the point. -/
def absorbed (n : ℕ) (c : Carried) : List Word :=
  [(7168, 10, c.planes), (8176, 4, c.mu)].flatMap fun x : Word × Word × Link E4 =>
    x.1 :: x.2.1 :: (x.2.2.val :: (List.range n).map x.2.2.pl).flatMap fun e => List.ofFn (Reader.e4.symm e)

/-! ## The circuit -/

variable (P : Pub) (lo : ℕ)
/-- The constants of the zerocheck. -/
def bool8 : Bool8 K E4 :=
  ⟨Fields.word 2, Fields.word 0x033ce8beddc8a656, Fields.cb 8, Fields.cb 16, Fields.cb 32, Y, P.s, circuit, 0⟩

/-- The closing rounds. The last run also draws the first coin of the opening, which one claim leaves unused. -/
def closing (c : Carried) (z : E4) (rt zo zt zy : ℕ → E4) (f : Fin 4 → E4) (cb : E4) (moved : Fin 3 → E4) :
    Prot (PointClaim E4) :=
  draw (Fin 8 → E4) fun a => ending (bool8 P) P.n ⟨(bool8 P).lag z, point a, rt, zt, zy⟩ zo
    (a 0 * f 0 + a 1 * f 1 + a 2 * f 2 + a 3 * f 3 + a 4 * cb + a 5 * moved 2 + (a 6 * moved 0 + a 7 * moved 1))
    (fun p => a 6 * Bool8.linkWeight 10 c.planes p + a 7 * Bool8.linkWeight 10 c.mu p +
      a 5 * (bool8 P).sampleWeight (drop P.n c.point) p)
    (fun _ x => x) (Prod.fst : E4 × E4 → E4) fun p v => ⟨drop lo zo, drop 13 p, cat lo zo p, v⟩

/-- The zerocheck of the circuit in all slots, which carries the three claims. It leaves one claim on the table. -/
def second (c : Carried) : Prot (PointClaim E4) :=
  draw (Fin (P.n + 7) → E4) fun r => send (Fin 63 → E4) fun gs => draw (E4 × (Fin 3 → E4)) fun zu =>
  middle (bool8 P) P.n (point r) ((bool8 P).skip gs zu.1) (zu.2 0 * c.planes.val + zu.2 1 * c.mu.val + zu.2 2 * c.value)
    (fun q (m : Fin 3 → E4) => zu.2 0 * eqPt P.n c.planes.pl q * m 0 + zu.2 1 * eqPt P.n c.mu.pl q * m 1 +
      zu.2 2 * eqPt P.n c.point q * m 2) (closing P lo c zu.1)
@[inherit_doc second]
def secondSteps : List Step :=
  [.draw (els (P.n + 7)), .msg (list4 63), .draw (el.pair (els 3))] ++ many P.n (two4.pair two4) ++
    many 1 ((el.pair (els 3)).pair two4) ++ many 7 two4 ++ many 5 three4 ++ [.msg (els 4), .draw (els 8)] ++
    many 19 two4 ++ many 1 three4 ++ many 19 two4 ++ [.msg two4, .draw two4]
@[inherit_doc second]
def secondGrinds : List ℕ := List.replicate (rounds (secondSteps P)) 0

/-! ## The claims -/

/-- The slots `z` are a witness: each signer's slot verifies, and the digest opens. -/
def Witness (z : ℕ → ℕ → W) : Prop :=
  (∀ j < S.s, circuit.check (z j) ∧ S.Mu j (z j) ∧ S.Ring j (z j)) ∧ S.Opens z
/-- The statement fits the system. -/
def Fits (y : Sys) : Prop := S.Ok ∧ S.n = y.n ∧ y.lo ≤ y.n ∧ S.slots = S.s + y.spare
/-- **Round-by-round knowledge soundness of the rounds before the opening.** If no table of a short list is a witness,
the rounds leave a claim that is false on each table of the list. -/
def FrontSound : Prop := ∀ (S : Digested) (y : Sys) (f : Tab K), Fits S y → (y.near S.s f).encard ≤ 2 ^ 20 →
  (∀ a ∈ y.near S.s f, ¬ Witness S (y.slot a)) →
  Doomed κ (fun c => ∃ a ∈ y.near S.s f, c.Holds Fields.β y.group a) ((first nine five S).bind (second S.toPub y.lo))
/-- Both trees take their steps. -/
def FrontShaped : Prop := ∀ (S : Digested) (lo : ℕ), S.Ok →
  Follows (first nine five S) (firstSteps nine five S) ∧ ∀ c, Follows (second S.toPub lo c) (secondSteps S.toPub)

end Aggregate.Flat3
