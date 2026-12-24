import Rime.Mldsa87.Masked.Proof.Box.StartSpec
import Rime.Mldsa87.Masked.Proof.SumsSpec
/-! # The masked form at ML-DSA-87: from the box of attempts to the ideal box

The games of this module answer the calls of the box of attempts. Those named stage hold the honest signers' nonces,
and those named images hold only their images. The steps replace the samplers by exact laws, reprogram the hash at the
challenge inputs, replace the accept test by coins of chance 1/M and accepted nonces by shifted Gaussians, and join
the honest nonces of an attempt into one draw. The layer toIdeal then plays the last game over the ideal box. C' is
the set of T - 1 parties that contains the corrupt ones, and its piece is the hidden piece. The term bound nests the
costs of all steps around endBound. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.MaskedForm.Constants (Table flagLaw acceptCut)
open Rime.Mldsa87.Constants (wide onCoset centre)
open Rime.Constants (coin after)
namespace Many
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W))
/-- A piece for each set of T - 1 parties. -/
abbrev Pieces (ρ : Row) (W : World ρ.n) := PieceSet (Masked.setting ρ W) → Pair
/-- The values drawn at the start, whether tries was asked, the images, the pieces of the loaded parties, whether the game
is lost, the sessions, of a type κ, and the values written over the hash. -/
structure State (ρ : Row) (W : World ρ.n) (κ : Type) where
  (k : Start) (asked : Bool) (img : Option (PieceSet (Masked.setting ρ W) → Vec 8 Fq)) (shares : Fin ρ.n → Option (Pieces ρ W))
  (lost : Bool) (contents : List κ) (set : Cover)
variable {κ : Type}
/-- It shows the image of the hidden piece, once and after tries, and keeps all images. -/
def deal (img : PieceSet (Masked.setting ρ W) → Vec 8 Fq) (s : State ρ W κ) : Option (Vec 8 Fq) × State ρ W κ :=
  if s.asked ∧ s.img = none then (some (image s.k.A s.k.s), { s with img := some (update img C' (image s.k.A s.k.s)) })
  else (none, s)
/-- It takes the pieces of an honest party, puts in the hidden piece if the party holds it, and tests the images and the
key check on each share. A failed test loses the game. -/
def load (i : Fin ρ.n) (E : Pieces ρ W) (s : State ρ W κ) : Bool × State ρ W κ := match s.img with
  | some img => if i ∉ W.C ∧ s.shares i = none then
      let E := if i ∈ C'.1 then E else update E C' s.k.s
      if (∀ C ∈ Mldsa87.held (G := Masked.setting ρ W) i, image s.k.A (E C) = img C) ∧
          ∀ S : SignerSet (Masked.setting ρ W), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf E i S) then
        (true, { s with shares := update s.shares i (some E) }) else (false, { s with lost := true })
    else (false, s)
  | none => (false, s)
/-- It opens a session if fewer than qS exist and all honest parties are loaded. -/
def start (c : κ) (s : State ρ W κ) : Bool × State ρ W κ :=
  if s.contents.length < W.qS ∧ ∀ i ∉ W.C, (s.shares i).isSome then (true, { s with contents := s.contents ++ [c] }) else (false, s)
/-- The first step. With guard the game is lost unless A is good and the table is even. -/
def first (φ : Figures) (exact guard : Bool) : P ((Key × Mat) × State ρ W κ) := do
  let k ← sample (startLaw (Masked.setting ρ W) exact)
  pure ((k.rho, k.A), ⟨k, false, none, fun _ => none, guard && decide (¬ (φ.Good k.A ∧ φ.Even k.g)), [], fun _ => none⟩)
/-- The verdict: the game is not lost, the signature verifies under the sum of the images, with the hash as written over,
and wins holds of each session and the forgery's challenge input. -/
def ending (wins : κ → Bytes → Prop) (o : Bytes × Bytes) (s : State ρ W κ) : P Bool := s.img.elim (pure false) fun img =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, ∀ c ∈ s.contents, wins c x)) <$>
    pointOf (read s.k.g s.set) ⟨s.k.rho, s.k.A, high (∑ C, img C)⟩ o.1 o.2
/-- The challenge of attempt k from the caller's stream, if it passes the filter. -/
def steered (c : Fin ρ.K → Option Out) (k : Fin ρ.K) : Option Challenge := ((c k).map sampleInBall).filter admissible

/-- The answers of the box of attempts with the values of the start, the table at 64 bytes and the cut accept test. A bind
is refused after a loss. Nonces follow the sampler at the stage early and the exact law after it. At the stage fresh
the last bind draws new values at the challenge inputs and writes them. -/
def held (st : Stage) : (x : Sums.Call ρ W) → State ρ W (Sums.Content ρ W) → P (x.Reply × State ρ W (Sums.Content ρ W))
  | .f y, s => (·, s) <$> read s.k.g s.set y
  | .tries, s => pure (if s.asked then none else some s.k.r, { s with asked := true })
  | .deal img, s => pure (deal C' img s)
  | .load i E, s => pure (load C' i E s)
  | .start S mu, s => pure (start ⟨S, mu, fun _ => none, none, false, fun _ => none⟩ s)
  | .bind m i off, s => match s.img, s.contents[m]? with
    | some img, some c => if ¬ s.lost ∧ i ∈ c.honest ∧ c.x i = none then do
        let x ← sample (each ρ.K fun _ => if st = .early then sampLaw (32 * ρ.V, 1) (ρ.V, 1) else wide 1 ρ.V 0)
        let w (k : Fin ρ.K) := image s.k.A (x k); let c := { c with x := update c.x i (some x) }
        if ¬ c.spoilt ∧ ∀ j ∈ c.honest, (c.x j).isSome then do
          let C (k : Fin ρ.K) := cellsAt s.k.A ρ.t ρ.hidden (off k) (w k)
          let o ← if st = .fresh then sample (unif _) else each ρ.K fun k => each 8 fun j => call (points c.mu (C k) j)
          pure (some fun k => cellOf (w k), { s with
            contents := s.contents.set m { c with picks := some fun k => pickOn s.k.g ρ.hidden (∑ C, img C) c.mu (C k) (o k) }
            set := if st = .fresh then s.set.puts (fun k => points c.mu (C k)) o else s.set })
        else pure (some fun k => cellOf (w k), { s with contents := s.contents.set m c })
      else pure (none, s)
    | _, _ => pure (none, s)
  | .sign m i c₀, s => match s.contents[m]? with
    | some c => match c.x i, s.shares i, c.flags i with
      | some x, some E, none => do
        let ch (k : Fin ρ.K) : Option Challenge := c.picks.elim (steered c₀ k) fun p => (p k).map (·.c)
        let u ← sample (unif (Fin ρ.K → Fin 64 → B 8))
        let f (k : Fin ρ.K) : Bool := (ch k).any fun ch => acceptCut ρ ch (shareOf E i c.S) (x k) (u k)
        let c := { c with flags := update c.flags i (some f), spoilt := c.picks.isNone }
        pure (some fun k => (c.picks.bind (· k), f k, if c.picks.isSome ∧ c.Released k then (ch k).map fun ch =>
          ∑ j ∈ c.honest, (modq ((c.x j).elim 0 (· k)).1 + scale ch ((ρ.L : Fq)⁻¹ • modq (shareOf ((s.shares j).getD 0) j c.S).1))
          else none), { s with contents := s.contents.set m c })
      | _, _, _ => pure (none, s)
    | none => pure (none, s)
/-- The game at a stage, for the weak or the released win. -/
def stage (φ : Figures) (st : Stage) (guard weak : Bool) : Game (Key × Mat) (Sums.Call.Reply (ρ := ρ) (W := W)) (Bytes × Bytes) :=
  .on (fun _ : Bytes => unif Out) (first φ (st ≠ .early) guard) (held C' st) (ending fun c x =>
    if weak then x.take 64 ≠ c.mu.bytes else ∀ p ∈ c.picks, ∀ k, c.Released k → ∀ y ∈ p k, y.point ≠ x)

/-- A session with the images of the honest signers' nonces. At the last bind each attempt gets a plan: its pick, the
flags of the honest signers in increasing order, and the sum of their unmasked responses if all flags are set. signed
holds the signers that took Sign, and spoilt says that a Sign came before the plan. -/
structure Content (ρ : Row) (W : World ρ.n) where
  (S : SignerSet (Masked.setting ρ W)) (mu : Dig) (w : Fin ρ.n → Option (Fin ρ.K → Vec 8 Fq))
  (plan : Option (Fin ρ.K → Option Pick × List Bool × Option (Vec 7 Fq))) (spoilt : Bool) (signed : Finset (Fin ρ.n))
/-- The honest signers of the session. -/
def Content.honest (c : Content ρ W) : Finset (Fin ρ.n) := c.S.1 \ W.C
/-- The honest signers in increasing order. -/
def Content.member (c : Content ρ W) : Fin #c.honest ↪o Fin ρ.n := c.honest.orderEmbOfFin rfl
/-- The place of i among the honest signers. -/
def Content.rank (c : Content ρ W) (i : Fin ρ.n) : ℕ := #(c.honest.filter (· < i))
/-- real draws each value by its true law given the values before it. ideal has uniform images, coins of chance 1/M and a
shifted Gaussian for each honest signer. peeled draws one sum in place of these Gaussians. -/
inductive Law | real | ideal | peeled deriving DecidableEq
/-- The law of a flag, given the image w: the accept test on a nonce of that image, or a coin of chance 1/M. -/
def flag (l : Law) (A : Mat) (c : Challenge) (N : Pair) (w : Vec 8 Fq) : PMF Bool :=
  if l = .real then (onCoset A (wide 1 ρ.V 0) w).bind (flagLaw ρ c N) else coin (1 / rowM ρ)
/-- The law of the sum of the honest signers' nonces, given their images and that all flags are set. -/
def sumLaw (l : Law) (A : Mat) (c : Challenge) {h : ℕ} (N : Fin h → Pair) (w : Fin h → Vec 8 Fq) : PMF Pair := match l with
  | .real => (each h fun i => after (onCoset A (wide 1 ρ.V 0) (w i)) (flagLaw ρ c (N i)) (· = true)).map fun x => ∑ i, x i
  | .ideal => (each h fun i => onCoset A (wide 1 ρ.V (centre ρ.L c (N i))) (w i)).map fun x => ∑ i, x i
  | .peeled => onCoset A (wide h ρ.V (∑ i, centre ρ.L c (N i))) (∑ i, w i)
/-- The law of the flags of an attempt, with the sum of the unmasked responses if all flags are set. -/
def planLaw (l : Law) (A : Mat) (c : Challenge) {h : ℕ} (N : Fin h → Pair) (w : Fin h → Vec 8 Fq) : PMF (List Bool × Option (Vec 7 Fq)) := do
  let f ← each h fun i => flag (ρ := ρ) l A c (N i) (w i)
  if ∀ i, f i then (fun x => (List.ofFn f, some (modq x.1 + scale c ((ρ.L : Fq)⁻¹ • modq (∑ i, N i).1)))) <$> sumLaw (ρ := ρ) l A c N w
  else pure (List.ofFn f, none)
/-- All honest signers took Sign, and the plan has a sum for attempt k. -/
def Content.Released (c : Content ρ W) (k : Fin ρ.K) : Prop := c.honest ⊆ c.signed ∧ ∃ p ∈ c.plan, (p k).2.2.isSome
/-- The answers of the games that hold images. A bind draws the images alone. The last bind writes new values at the
challenge inputs and draws the plan, from which Sign then reads. A Sign with no plan draws flags on the caller's
challenges. -/
def staged (l : Law) : (x : Sums.Call ρ W) → State ρ W (Content ρ W) → P (x.Reply × State ρ W (Content ρ W))
  | .f y, s => (·, s) <$> read s.k.g s.set y
  | .tries, s => pure (if s.asked then none else some s.k.r, { s with asked := true })
  | .deal img, s => pure (deal C' img s)
  | .load i E, s => pure (load C' i E s)
  | .start S mu, s => pure (start ⟨S, mu, fun _ => none, none, false, ∅⟩ s)
  | .bind m i off, s => match s.img, s.contents[m]? with
    | some img, some c => if ¬ s.lost ∧ i ∈ c.honest ∧ c.w i = none then do
        let w ← sample (each ρ.K fun _ => if l = .real then (wide 1 ρ.V 0).map (image s.k.A) else unif _)
        let c := { c with w := update c.w i (some w) }
        if ¬ c.spoilt ∧ ∀ j ∈ c.honest, (c.w j).isSome then do
          let C (k : Fin ρ.K) := cellsAt s.k.A ρ.t ρ.hidden (off k) (w k)
          let o ← sample (unif (Fin ρ.K → Fin 8 → Out))
          let plan ← sample (each ρ.K fun k => (pickOn s.k.g ρ.hidden (∑ C, img C) c.mu (C k) (o k)).elim (pure (none, [], none))
            fun p => (some p, ·) <$> planLaw (ρ := ρ) l s.k.A p.c (fun j => shareOf ((s.shares (c.member j)).getD 0) (c.member j) c.S)
              fun j => (c.w (c.member j)).elim 0 (· k))
          pure (some fun k => cellOf (w k), { s with
            contents := s.contents.set m { c with plan := some plan }, set := s.set.puts (fun k => points c.mu (C k)) o })
        else pure (some fun k => cellOf (w k), { s with contents := s.contents.set m c })
      else pure (none, s)
    | _, _ => pure (none, s)
  | .sign m i c₀, s => match s.contents[m]? with
    | some c => match c.w i, s.shares i, decide (i ∈ c.signed) with
      | some w, some E, false =>
        let c := { c with signed := insert i c.signed, spoilt := c.plan.isNone }
        (·, { s with contents := s.contents.set m c }) <$> match c.plan with
        | some p => pure (some fun k => ((p k).1, (p k).2.1.getD (c.rank i) false, if c.Released k then (p k).2.2 else none))
        | none => (fun f => some fun k => (none, f k, none)) <$> sample (each ρ.K fun k =>
            (steered c₀ k).elim (pure false) fun ch => flag (ρ := ρ) l s.k.A ch (shareOf E i c.S) (w k))
      | _, _, _ => pure (none, s)
    | none => pure (none, s)
/-- The game under a law, with the exact law of the hidden piece and the guard. -/
def images (φ : Figures) (l : Law) (weak : Bool) : Game (Key × Mat) (Sums.Call.Reply (ρ := ρ) (W := W)) (Bytes × Bytes) :=
  .on (fun _ : Bytes => unif Out) (first φ true true) (staged C' l) (ending fun c x =>
    if weak then x.take 64 ≠ c.mu.bytes else ∀ p ∈ c.plan, ∀ k, c.Released k → ∀ y ∈ (p k).1, y.point ≠ x)

variable (ρ W) in
/-- The frame of the ideal box for a row and a world, with the cap qS K on attempts and the given cap on tries. -/
def frame (tries : ℕ) : Frame := ⟨ρ.t, ρ.hidden, W.qS * ρ.K, tries, ρ.dist, {ρ.V}, rowM ρ⟩
/-- The state of toIdeal: A, the number of the kept draw and whether it was asked, whether deal was sent, the pieces that
the caller named, the sessions, each with the number of its first attempt in the ideal box, and the count of attempts.
A plan here holds picks alone. -/
structure Relay (ρ : Row) (W : World ρ.n) where
  (A : Mat) (r : Fin 64) (asked dealt : Bool) (shares : Fin ρ.n → Option (Pieces ρ W)) (contents : List (Content ρ W × ℕ)) (next : ℕ)
/-- The part of the sum of the honest signers' integer shares that the hidden piece does not give. -/
def rest (c : Content ρ W) (shares : Fin ρ.n → Option (Pieces ρ W)) : Pair :=
  ∑ j ∈ c.honest, shareOf (update ((shares j).getD 0) C' 0) j c.S
/-- The layer that plays the box of attempts over the ideal box. It passes calls of the hash on. It runs no check of Load.
It gives each honest signer but the last a uniform image, asks the ideal box for K attempts at the last bind, and
answers Sign by one coin of each attempt, with the sum of the responses made from Z. On a session with no plan it
draws the flags itself, as coins of chance 1/M. -/
def toIdeal : Layer (Key × Mat) (Sums.Call.Reply (ρ := ρ) (W := W)) (Bytes × Bytes) (Key × Mat) (Call.Reply (t := ρ.t)) (Bytes × Bytes) where
  σ := Relay ρ W
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := do pure (i, ⟨i.2, ← sample (count (Masked.setting ρ W)), false, false, fun _ => none, [], 0⟩)
  host
    | .f y, s => (·, s) <$> call (Sum.inl (Call.f y))
    | .tries, s => pure (if s.asked then none else some s.r, { s with asked := true })
    | .deal img, s => if s.asked then (·, { s with dealt := true }) <$> call (Sum.inl (Call.deal (∑ C ∈ univ.erase C', img C)))
      else pure (none, s)
    | .load i E, s => pure (if s.dealt ∧ i ∉ W.C ∧ s.shares i = none then (true, { s with shares := update s.shares i (some E) }) else (false, s))
    | .start S mu, s => pure (if s.contents.length < W.qS ∧ ∀ i ∉ W.C, (s.shares i).isSome then
        (true, { s with contents := s.contents ++ [(⟨S, mu, fun _ => none, none, false, ∅⟩, 0)] }) else (false, s))
    | .bind m i off, s => match s.contents[m]? with
      | some (c, _) => if i ∈ c.honest ∧ c.w i = none then
          if ¬ c.spoilt ∧ ∀ j ∈ c.honest.erase i, (c.w j).isSome then do
            let d ← each ρ.K fun k => call (Sum.inl (Call.draw ⟨c.mu, off k, #c.honest, ρ.V, ρ.L, rowM ρ, rest C' c s.shares, 0,
              ∑ j ∈ c.honest.erase i, (c.w j).elim 0 (· k)⟩))
            pure (some fun k => ((d k).map (·.1)).getD 0, { s with
              contents := s.contents.set m ({ c with w := update c.w i (some 0), plan := some fun k => ((d k).bind (·.2), [], none) }, s.next)
              next := s.next + ρ.K })
          else (fun w => (some fun k => cellOf (w k), { s with contents := s.contents.set m ({ c with w := update c.w i (some w) }, 0) }))
            <$> sample (unif (Fin ρ.K → Vec 8 Fq))
        else pure (none, s)
      | none => pure (none, s)
    | .sign m i c₀, s => match s.contents[m]? with
      | some (c, n) => if (c.w i).isSome ∧ i ∉ c.signed then
          (·, { s with contents := s.contents.set m ({ c with signed := insert i c.signed, spoilt := c.plan.isNone }, n) }) <$>
          match c.plan with
          | some p => (fun r => some fun k => ((p k).1, ((r k).map (·.1)).getD false, (p k).1.bind fun y => ((r k).bind (·.2)).map
              fun Z => modq Z.1 + scale y.c ((ρ.L : Fq)⁻¹ • modq (rest C' c s.shares).1))) <$>
              each ρ.K fun k => call (Sum.inl (Call.peek (n + k) (c.rank i)))
          | none => (fun f => some fun k => (none, f k, none)) <$> sample (each ρ.K fun k =>
              (steered c₀ k).elim (pure false) fun _ => coin (1 / rowM ρ))
        else pure (none, s)
      | none => pure (none, s)
  last o _ := pure o
/-- A program that gets ρ and A, calls the box of attempts, and hands in a formatted message and a signature. -/
abbrev Caller (ρ : Row) (W : World ρ.n) := Key × Mat → Prog (Sums.Call ρ W) Sums.Call.Reply (Bytes × Bytes)
/-- A claim on each row, world, set C' that contains the corrupt parties, figures that hold at the row, caller and win. -/
def Each (claim : ∀ (ρ : Row) (W : World ρ.n) (_ : PieceSet (Masked.setting ρ W)) (_ : Figures) (_y _top : ℝ) (_ : Caller ρ W)
    (_weak : Bool), Prop) : Prop :=
  ∀ ρ W C' φ y top B weak, 1 ≤ ρ.t → W.C ⊆ C'.1 → φ.HoldsMasked ρ y top → claim ρ W C' φ y top B weak
variable (ρ W)
/-- The largest number of honest parties in a signer set. -/
def most : ℕ := min ρ.t (ρ.n - #W.C)
/-- The largest h / M^h over the numbers h of honest parties that a signer set can have. -/
def gamma : ℝ := ⨆ h : Finset.Icc (ρ.t - #W.C) (most ρ W), (h : ℝ) / rowM ρ ^ (h : ℕ)
/-- The sum of the samplers' divergences, over all nonces of qS sessions and the hidden piece. -/
def lamS (φ : Figures) : ℝ := W.qS * most ρ W * ρ.K * φ.nonce + φ.piece
/-- The exponent Λ of the step to ideal rejection, over the qS K attempts: the mean cost of accepted nonces, weighted by
gamma, and the cost of flags and images. -/
def lam (φ : Figures) (y top : ℝ) : ℝ := W.qS * ρ.K * (gamma ρ W * (1 + y) ^ (φ.a * most ρ W) * Real.exp (most ρ W * top) * φ.mean
  + most ρ W * (φ.fF + φ.a * Real.log φ.e))

/-- The values of the start are drawn early, the table is drawn whole and the accept test is cut, at the factor 1 /
passRate. -/
def Early : Prop := Each fun ρ W C' φ _ _ B weak =>
  (triesMasked ρ W C' weak).chance B ≤ 1 / passRate (Masked.setting ρ W) * (stage C' φ .early false weak).chance B
/-- The guard comes in at dA + dE. -/
def Guards : Prop := Each fun _ _ C' φ _ _ B weak =>
  (stage C' φ .early false weak).chance B ≤ (stage C' φ .early true weak).chance B + φ.dA + φ.dE
/-- The samplers give way to exact laws, by Rényi divergence at the order 16,384. -/
def Samples : Prop := Each fun ρ W C' φ _ _ B weak => (stage C' φ .early true weak).chance B ≤
  Real.exp (lamS ρ W φ) * (stage C' φ .exact true weak).chance B ^ (1 - 1 / 16384 : ℝ)
/-- The values at the challenge inputs are drawn anew, at one step of reprogramming. -/
def Freshens : Prop := Each fun ρ W C' φ _ _ B weak => ∀ v : Gains, v.Bounds Sums.Call.isOra B → let m := W.qS * ρ.K
  Near ((stage C' φ .exact true weak).chance B) ((stage C' φ .fresh true weak).chance B)
    (v.freshX 1 (8 * m + 8) m (φ.e * φ.cell)) (v.freshE 1 (8 * m + 8) m (φ.e * φ.cell))
/-- Nonces are drawn late, given their images, at no cost. -/
def Stages : Prop := Each fun _ _ C' φ _ _ B weak => (stage C' φ .fresh true weak).chance B ≤ (images C' φ .real weak).chance B
/-- The step to ideal rejection, by Rényi divergence at the order a. -/
def Rejects : Prop := Each fun ρ W C' φ y top B weak => (images C' φ .real weak).chance B ≤
  Real.exp (lam ρ W φ y top / φ.a) * (images C' φ .ideal weak).chance B ^ (1 - 1 / φ.a)
/-- The honest nonces of an attempt are joined into one draw, at a factor e for each nonce. -/
def Peels : Prop := Each fun ρ W C' φ _ _ B weak =>
  (images C' φ .ideal weak).chance B ≤ φ.e ^ (most ρ W * (W.qS * ρ.K)) * (images C' φ .peeled weak).chance B
/-- The last game is at most the ideal box under toIdeal, which keeps the caller's gains. -/
def Joins : Prop := Each fun ρ W C' φ _ _ B weak => (∀ tries, (images C' φ .peeled weak).chance B ≤
    (ideal (frame ρ W tries) φ true true .plain (.claim weak)).chance ((toIdeal C').run B)) ∧
  ∀ v : Gains, v.Bounds Sums.Call.isOra B → v.Bounds Call.isOra ((toIdeal C').run B)
variable {ρ W}
/-- The bound on the box of attempts. From the inside: endBound, the factor of Peels, the power and factor of Rejects, the
terms of Freshens, the power and factor of Samples, dA + dE, and 1 / passRate. -/
def bound (φ : Figures) (y top : ℝ) (tries : ℕ) (v : Gains) (B : Caller ρ W) (weak : Bool) : ℝ :=
  let m := W.qS * ρ.K; let ε := φ.e * φ.cell
  1 / passRate (Masked.setting ρ W) * (φ.dA + φ.dE + Real.exp (lamS ρ W φ) *
    ((√(Real.exp (lam ρ W φ y top / φ.a) *
        (φ.e ^ (most ρ W * m) * endBound (frame ρ W tries) φ v ((toIdeal C').run B) weak) ^ (1 - 1 / φ.a)
      + v.freshE 1 (8 * m + 8) m ε) + v.freshX 1 (8 * m + 8) m ε) ^ 2) ^ (1 - 1 / 16384 : ℝ))
/-- The chance in the box of attempts is at most bound, for each cap on tries from 1 on. -/
def BoundMasked : Prop := Each fun ρ W C' φ y top B weak => ∀ (tries : ℕ) (v : Gains), 1 ≤ tries →
  v.Bounds Sums.Call.isOra B → (triesMasked ρ W C' weak).chance B ≤ bound C' φ y top tries v B weak
end Many
end Rime.Mldsa87.MaskedForm.Core
