import Aggregate.Flat3.Statement.Levels
import Aggregate.Flat3.Statement.Rounds
open Aggregate.Flat3 Aggregate.Iop.Fields

/-!
# The half aggregate: the relation, the rounds and the opening

The statement shows each signer's `w₁`, so the verifier computes the challenges itself and no circuit is left. A slot is
the block of planes alone. It holds `z` and the remainder `r = A z - c t₁ 2^13 - 2 γ₂ w₁`. Fields, coins and errors are
those of the whole form at category 3.
-/

noncomputable section
namespace Aggregate.Half
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Flat
open Aggregate.Flat3 (Sys Word' el els two4 list4 many denseSteps bindSteps boundarySteps nine five)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.Fields (K E4)

/-! ## The relation -/

/-- A statement: beside keys and digest, coefficient `u` of the challenge of signer `j` and of row `k` of its `w₁`. -/
structure Data extends Digested where
  c : ℕ → ℕ → ℤ
  w₁ : ℕ → ℕ → ℕ → ℤ
/-- The weight of plane `e` in segment `m`. The segments are `z_0` to `z_4` and `r_0` to `r_5`, with 20 planes each. -/
def place (m e : ℕ) : ℕ := if e < 19 then 2 ^ e else if m < 5 then 523895 else 523267
/-- Coefficient `u` of segment `m`, before its offset. -/
def seg (L : ℕ → W) (m u : ℕ) : ℤ := ∑ e ∈ range 20, place m e * Decode.plane L (20 * m + e) u
/-- The planes of `z` alone, which are the first 400 words of the block. They make the digits of the digest. -/
def low (z : ℕ → W) (i : ℕ) : W := if i < 7568 then z i else 0
/-- The values in the slot of signer `j` meet `A z - c t = 2 γ₂ w₁ + r` in each row. The block starts at word 7168, as in
the whole form. -/
def Data.Ring (H : Data) (j : ℕ) (z : ℕ → W) : Prop := ∀ (k : Fin 6) (i : Fin 256), let L := Decode.blk z
  ∑ m : Fin 5, H.A j k m i * transform (fun u => seg L m u - 524091) i - H.t j k i * transform (H.c j) i =
    transform (fun u => 523776 * H.w₁ j k u + (seg L (5 + k) u - 523777)) i
/-- The slots are a witness. -/
def Data.Witness (H : Data) (z : ℕ → ℕ → W) : Prop := (∀ j < H.s, H.Ring j (z j)) ∧ H.Opens fun j => low (z j)

/-! ## The table -/

/-- The four systems by byte. The check reads no agreement and no list parameter. The first agreement fixes the
extractor's list. -/
def systems : List (ℕ × Flat3.Sys) := [
  (150, ⟨6, 2, 10, 12, 31, 33248, 32, [], [18]⟩),
  (152, ⟨8, 5, 10, 10, 37, 132080, 64, [⟨4, 12, 31, 16460, 76⟩], [19, 18]⟩),
  (154, ⟨10, 6, 10, 9, 41, 186801, 64, [⟨4, 13, 28, 46875, 40⟩], [19, 22]⟩),
  (186, ⟨10, 6, 0, 9, 41, 186801, 64, [⟨4, 13, 28, 46875, 40⟩], [19, 22]⟩)]
variable (y : Flat3.Sys)
/-- The code of the table. The top three bits of a word's place are column bits. -/
def group : Inner.Group := ⟨3 + (y.n - y.lo), y.lo + 7, y.rate, y.agree⟩
@[inherit_doc group]
def code : Open.Code := ⟨y.lo + 7, y.rate, y.queries, y.agree, y.mp⟩
/-- The committed columns, seven for each group of slots in use, and the place of a column in a row. -/
def listed (s : ℕ) : Finset ℕ := {c ∈ range (8 * y.cols s) | c % 8 < 7}
@[inherit_doc listed]
def stored (c : ℕ) : ℕ := c % 8 + 7 * (c / 8)
/-- Word `i` of slot `j`. -/
def slot (a : Tab K) (j i : ℕ) : W := if 7168 ≤ i ∧ i < 8192 then BitVec.ofNat 64 (wordNat Fields.β
  (a ((i - 7168) / 128 + 8 * (j / 2 ^ y.lo)) (j % 2 ^ y.lo + 2 ^ y.lo * (i % 128)))) else 0
/-- The tables near the committed word `f`. -/
def near (s : ℕ) (f : Tab K) : Set (Tab K) := Inner.listAt cm (group y) (listed y s) fun x c => f x (stored c)
/-- A claim at a point on slots and a point on words, with weights on bits. -/
def claim (sp wp wbit : ℕ → E4) (v : E4) : Claim E4 :=
  ⟨eqv (group y).kappa (cat 3 (drop 7 wp) (drop y.lo sp)), wbit, cat y.lo sp wp, v⟩

/-! ## The rounds over the two primes -/

variable {F G : Type} [CommRing F] [CommRing G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Flat.Ext F) (B : Flat.Ext G)
  (H : Data)
namespace Data
/-- The rounds of the whole form, with the weights of the eleven segments and the public part of the ring rows. -/
def rounds (tf ρ : ℕ → F) (ρ' : G) : Prot (Sums F G) :=
  (bothRounds A B none (fun k c m₁ m₂ x => c - tf k * (m₁ + m₂) + x * (m₁ + x * m₂)) (List.range H.n).reverse ((0, 0),
    ∑ v ∈ range 4096, ρ' ^ v * (algebraMap _ G (H.shown 0 v) + B.x * algebraMap _ G (H.shown 1 v)), 0)).bind fun a =>
  (bothRounds A B none (fun _ => after) (List.range 8).reverse ((a.1.1, 0), a.2.1, 0)).bind fun b =>
  (digitRounds B (List.range 4).reverse (b.2.1, 0)).bind fun c =>
  send (Fin (2 ^ H.r) → Fin (A.d + B.d) → Word) fun v =>
  let V (y t : ℕ) : ℕ := (point (point v y) t).val
  let w₀ := H.weight A ρ a.1.2 b.1.2
  let w (m : ℕ) := if m < 5 then w₀ m else 32 * w₀ (m + 1)
  let set := ∑ j ∈ range H.s, eqR H.n a.1.2 j
  let shown (f : ℕ → ℕ → ℤ) : F := ∑ j ∈ range H.s, eqR H.n a.1.2 j * ∑ u ∈ range 256, eqR 8 b.1.2 u * f j u
  check (∑ y ∈ range (2 ^ H.r), eqR H.r (cat 4 (fun k => b.1.2 (4 + k)) a.1.2) y * A.of (V y) =
    b.1.1 + 524091 * set * ∑ m ∈ range 5, w m - (w₀ 5 * shown H.c +
      ∑ k ∈ range 6, w (5 + k) * (523776 * shown (H.w₁ · k) - 523777 * set))) <|
  check ((∑ j ∈ range (2 ^ H.n), ∑ u ∈ range 256, ∑ g ∈ range 16,
      eqR H.n a.2.2 j * eqR 8 b.2.2 u * eqR 4 c.2 g * H.factor B ρ' j u g) *
    ∑ y ∈ range (2 ^ H.r), eqR H.r (cat 4 (fun k => b.2.2 (4 + k)) a.2.2) y * B.of (fun t => V y (A.d + t)) = c.1) <|
  ret ⟨V, w, a.1.2, b.1.2, a.2.2, b.2.2, c.2⟩
/-- The integers that a set bit at leaf `l` adds to coordinate `t` of its row's sums over the two fields. -/
def power (o : Sums F G) (l t : ℕ) : ℕ :=
  let x := l / 4 % 2 ^ (H.high + 4)
  let π := l % 4 + 4 * (l / 2 ^ H.wide)
  if x < 16 * ((H.slots + 2 ^ (H.r - 4) - 1) / 2 ^ (H.r - 4)) then
    if t < A.d then if π < 220 then place (π / 20) (π % 20) *
      A.coord (o.weight (π / 20) * eqR (H.high + 4) (cat 4 o.xu fun k => o.xs (H.r - 4 + k)) x) t else 0
    else if π < 100 then 2 ^ (π % 7) *
      B.coord (eqR 4 o.yg (π / 7) * eqR (H.high + 4) (cat 4 o.yu fun k => o.ys (H.r - 4 + k)) x) (t - A.d) else 0
  else 0

/-! ## The link -/

/-- The link of the whole form. It leaves the points on slots, words and bits with the value there, and the coin that
batches the two claims of the opening. -/
def link (o : Sums F G) : Prot (Link E4 × (ℕ → E4) × (ℕ → E4) × E4) :=
  ground 12 ((Fin (A.d + B.d) → E4) × (Fin H.r → E4)) fun d =>
  let power (c n : ℕ) (f : ℕ → ℕ) : E4 := ∏ t ∈ range n, point d.1 (c + t) ^ f (c + t)
  (dense H.r 0 (H.wide + 4) (Open.ext H.r (fun y => power 0 (A.d + B.d) (o.V y)) (point d.2), point d.2)).bind fun c =>
  (Flat3.bottom H.r H.wide c).bind fun b =>
  (Flat3.leaves H.wide (fun l => power 0 A.d (H.power A B o l)) (fun l => power A.d B.d (H.power A B o l)) E4 b).map fun u =>
  let wp := cat 4 b.row (drop H.high b.word)
  (⟨cat (H.r - 4) (drop 4 b.row) b.word, fun bit i => eqv 10 wp i * eqv 6 b.bit bit, b.value⟩, wp, b.bit, u)
/-- The rounds before the opening: the sample, the rounds over the primes and the link. They leave two claims and a coin. -/
def front (y : Flat3.Sys) : Prot ((Fin 2 → Claim E4) × E4) :=
  draw (Fin (H.n + 10) → E4) fun pt => send E4 fun v =>
  ground 11 ((Fin H.n → Fin A.draws → Word) × (Fin 8 → Fin A.draws → Word) × (Fin B.draws → Word)) fun d =>
  (H.rounds A B (point (A.draw ∘ d.1)) (point (A.draw ∘ d.2.1)) (B.draw d.2.2)).bind fun o => (H.link A B o).map fun l =>
  (![claim y (point pt) (drop H.n (point pt)) (fun b => algebraMap K E4 (Fields.word (2 ^ b))) v,
    claim y l.1.pl l.2.1 (eqv 6 l.2.2.1) l.1.val], l.2.2.2)
@[inherit_doc front]
def steps : List Step :=
  let f := Decode.pi A.draws Decode.word
  [.draw (els (H.n + 10)), .msg el,
    .draw (Decode.word.pair ((Decode.pi H.n f).pair ((Decode.pi 8 f).pair (Decode.pi B.draws Decode.word))))] ++
    H.roundSteps A B none ++ (Flat3.linkSteps A B H.toDigested).dropLast ++ [.draw two4]
@[inherit_doc front]
def grinds : List ℕ := Flat3.firstGrinds A B H.toDigested
end Data

/-! ## The opening -/

/-- The two claims are batched by `u` and brought to one point, with the bits lowest, the columns above them and the rows
on top. The slices at that point go through the ring switch, the column rounds and the boundaries. -/
def opening (y : Flat3.Sys) (s : ℕ) (x : (Fin 2 → Claim E4) × E4) : Iop (ℕ → E4) Unit :=
  let g := group y
  .after (Flat3.bind 0 (6 + g.kappa + g.logMsg) ((x.1 0).val + x.2 * (x.1 1).val) 0) fun o =>
  let pc := drop 6 o.2
  let pr := drop (6 + g.kappa) o.2
  .send (Fin 64 → E4) fun sl =>
  .after (check (o.1 = (∑ t : Fin 2, x.2 ^ t.val * eqPt g.logMsg (x.1 t).prow pr * Open.ext g.kappa (x.1 t).wcol pc *
    Open.ext 6 (x.1 t).wbit o.2) * ∑ b : Fin 64, eqv 6 o.2 b * sl b) (draw (E4 × E4) ret)) fun ch =>
  .after (Flat3.bind g.logMsg g.kappa (Open.ringClaim Fields.β ch sl) 0) fun o' =>
  Flat3.boundaries cm 0 y.pow y.levels ⟨o'.1,
    fun r => Open.ringWeight (g.logMsg + g.kappa) ch (Open.mix g.logMsg pr fun b => pc (b - g.logMsg))
      (Open.mix g.logMsg r o'.2),
    fun row => ∑ col ∈ listed y s, eqv g.kappa (drop g.logMsg o'.2) col * row (stored col), code y⟩
@[inherit_doc opening]
def openSteps (y : Flat3.Sys) : List Step := let g := group y
  bindSteps el (6 + g.kappa + g.logMsg) ++
    Flat3.openingSteps el list4 (WordReading.map (Decode.pi 6 Decode.word) fun _ => ()) g y.queries y.mp y.levels
@[inherit_doc opening]
def openGrinds (y : Flat3.Sys) : List ℕ := let g := group y
  List.replicate (6 + g.kappa + g.logMsg + 1 + g.kappa) 0 ++ Flat3.boundaryGrinds y.pow y.levels g.logMsg
/-- The trees of the opening, after `r₀` rounds. -/
def plan (y : Flat3.Sys) (s r₀ : ℕ) : Flat3.Plan where
  trees := y.levels.length + 1
  depth i := (Flat3.codes (code y) y.levels)[i]?.elim 0 fun c => c.n + c.rate
  width i := if i = 0 then 7 * y.cols s else y.levels[i - 1]?.elim 0 fun lv => 4 * 2 ^ lv.fold
  queries i := (Flat3.codes (code y) y.levels)[i]?.elim 0 Open.Code.queries
  round i := let g := group y
    if i = 0 then 0 else (Flat3.starts (r₀ + (6 + g.kappa + g.logMsg) + 1 + g.kappa) y.levels).getD (i - 1) 0

/-- **Round-by-round knowledge soundness.** If no table near the committed word is a witness, each round leaves doom with
2^-203 at most, and a doomed end refuses. -/
def Sound : Prop := ∀ x ∈ systems, ∀ (H : Data) (f : Tab K) (ws : ℕ → ℕ → ℕ → E4), H.Ok → H.n = x.2.n →
  H.slots = H.s + x.2.spare → (∀ r t, ws 0 r t = algebraMap K E4 (f r t)) →
  (∀ a ∈ near x.2 H.s f, ¬ H.Witness (slot x.2 a)) →
  Doomed Flat3.κ (fun _ => True) ((Iop.after (H.front nine five x.2) (opening x.2 H.s)).tree ws)

end Aggregate.Half
