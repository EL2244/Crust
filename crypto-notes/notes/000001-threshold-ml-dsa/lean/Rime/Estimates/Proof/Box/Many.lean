import Rime.Estimates.Proof.Box.One
import Rime.Estimates.Proof.Sums
/-! # Suites 7 and 11: from the box of attempts to the ideal box

The games between the box of attempts (Proof.Sums) and the ideal box (Proof.Box.Ideal), the steps between them, and
the layer toIdeal. The steps set a bad matrix or a bad table of the hash aside, pass to exact laws, and draw the
values of the hash at the eight challenge inputs of each attempt afresh. They then draw the nonces late on the cosets
of their images, pass to ideal rejection at a Rényi order, and join the nonces of the honest signers into one sum.
bound nests the costs of these steps around endBound. -/
open Common
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Finset Function Shared.Games Common
open Rime.Constants (Table wide onCoset centre coin after flagLaw acceptCut)
namespace Many
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W))
/-- The pieces of a party, with the values to subtract. -/
abbrev Pieces (ρ : Row) (W : World ρ.n) := Slot (Masked.setting ρ W) → Pair
structure State (ρ : Row) (W : World ρ.n) (κ : Type) where
  (k : Start) (asked : Bool) (img : Option (PieceSet (Masked.setting ρ W) → Vec 6 Fq)) (shares : Fin ρ.n → Option (Pieces ρ W))
  (lost : Bool) (contents : List κ) (set : Cover)
variable {κ : Type}
def deal (img : PieceSet (Masked.setting ρ W) → Vec 6 Fq) (s : State ρ W κ) : Option (Vec 6 Fq) × State ρ W κ :=
  if s.asked ∧ s.img = none then (some (Common.image s.k.A s.k.s), { s with img := some (update img C' (Common.image s.k.A s.k.s)) })
  else (none, s)
def load (i : Fin ρ.n) (E : Pieces ρ W) (s : State ρ W κ) : Bool × State ρ W κ := match s.img with
  | some img => if i ∉ W.C ∧ s.shares i = none then
      let E := if i ∈ C'.1 then E else update E C' s.k.s
      if (∀ C ∈ _root_.Rime.held (G := Masked.setting ρ W) i, Common.image s.k.A (E C) = img C) ∧
          ∀ S : SignerSet (Masked.setting ρ W), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf E i S) then
        (true, { s with shares := update s.shares i (some E) }) else (false, { s with lost := true })
    else (false, s)
  | none => (false, s)
def start (c : κ) (s : State ρ W κ) : Bool × State ρ W κ :=
  if s.contents.length < W.qS ∧ ∀ i ∉ W.C, (s.shares i).isSome then (true, { s with contents := s.contents ++ [c] }) else (false, s)
def first (φ : Figures) (exact guard : Bool) : P ((Key × Mat) × State ρ W κ) := do
  let k ← sample (startLaw ρ exact)
  pure ((k.rho, k.A), ⟨k, false, none, fun _ => none, guard && decide (¬ (φ.Good k.A ∧ φ.Even k.g)), [], fun _ => none⟩)
def ending (wins : κ → Bytes → Prop) (o : Bytes × Bytes) (s : State ρ W κ) : P Bool := s.img.elim (pure false) fun img =>
  (fun r => decide (¬ s.lost ∧ ∃ x ∈ r, ∀ c ∈ s.contents, wins c x)) <$>
    pointOf (read s.k.g s.set) ⟨s.k.rho, s.k.A, high (∑ C, img C)⟩ o.1 o.2
/-- The challenge that the caller's stream gives for attempt k, if it is admissible. It serves a session that is signed
before all honest members have bound it. -/
def steered (c : Fin ρ.K → Option Out) (k : Fin ρ.K) : Option Challenge := ((c k).map sampleInBall).filter admissible

def held (st : Stage) : (x : Sums.Call ρ W) → State ρ W (Sums.Content ρ W) → P (x.Reply × State ρ W (Sums.Content ρ W))
  | .f y, s => (·, s) <$> read s.k.g s.set y
  | .tries, s => pure (if s.asked then none else some s.k.y, { s with asked := true })
  | .deal img, s => pure (deal C' img s)
  | .load i E, s => pure (load C' i E s)
  | .start S mu, s => pure (start ⟨S, mu, fun _ => none, none, false, fun _ => none⟩ s)
  | .bind m i off, s => match s.img, s.contents[m]? with
    | some img, some c => if ¬ s.lost ∧ i ∈ c.honest ∧ c.x i = none then do
        let x ← sample (each ρ.K fun _ => if st = .early then sampLaw (32 * ρ.V, 1) (ρ.V, 1) else wide 1 ρ.V 0)
        let w (k : Fin ρ.K) := Common.image s.k.A (x k); let c := { c with x := update c.x i (some x) }
        if ¬ c.spoilt ∧ ∀ j ∈ c.honest, (c.x j).isSome then do
          let C (k : Fin ρ.K) := cellsAt s.k.A ρ.t ρ.hidden (off k) (w k)
          let o ← if st = .fresh then sample (unif _) else each ρ.K fun k => each 8 fun j => call (points c.mu (C k) j)
          pure (some fun k => encodeHigh (w k), { s with
            contents := s.contents.set m { c with picks := some fun k => pickOn s.k.g ρ.hidden (∑ C, img C) c.mu (C k) (o k) }
            set := if st = .fresh then s.set.puts (fun k => points c.mu (C k)) o else s.set })
        else pure (some fun k => encodeHigh (w k), { s with contents := s.contents.set m c })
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
def stage (φ : Figures) (st : Stage) (guard weak : Bool) : Game (Key × Mat) (Sums.Call.Reply (ρ := ρ) (W := W)) (Bytes × Bytes) :=
  .on (fun _ : Bytes => unif Out) (first φ (st ≠ .early) guard) (held C' st) (ending fun c x =>
    if weak then x.take 64 ≠ c.mu.bytes else ∀ p ∈ c.picks, ∀ k, c.Released k → ∀ y ∈ p k, y.point ≠ x)

/-- A session with the images of its honest members' nonces. When the last honest member binds it, plan gets for each
attempt the pick and, if there is one, the flags of the honest members in increasing order and the sum of their
responses if all flags are set. A session that was signed before that is spoilt and gets no plan. signed holds the
members that have signed. -/
structure Content (ρ : Row) (W : World ρ.n) where
  (S : SignerSet (Masked.setting ρ W)) (mu : Dig) (w : Fin ρ.n → Option (Fin ρ.K → Vec 6 Fq))
  (plan : Option (Fin ρ.K → Option Pick × List Bool × Option (Vec 5 Fq))) (spoilt : Bool) (signed : Finset (Fin ρ.n))
/-- The honest members of the signer set. -/
def Content.honest (c : Content ρ W) : Finset (Fin ρ.n) := c.S.1 \ W.C
def Content.member (c : Content ρ W) : Fin #c.honest ↪o Fin ρ.n := c.honest.orderEmbOfFin rfl
/-- The place of party i among the honest members. -/
def Content.rank (c : Content ρ W) (i : Fin ρ.n) : ℕ := #(c.honest.filter (· < i))
inductive Law | real | ideal | peeled deriving DecidableEq
def flag (l : Law) (A : Mat) (c : Challenge) (N : Pair) (w : Vec 6 Fq) : PMF Bool :=
  if l = .real then (onCoset A (wide 1 ρ.V 0) w).bind (flagLaw ρ c N) else coin (1 / rowM ρ)
def sumLaw (l : Law) (A : Mat) (c : Challenge) {h : ℕ} (N : Fin h → Pair) (w : Fin h → Vec 6 Fq) : PMF Pair := match l with
  | .real => (each h fun i => after (onCoset A (wide 1 ρ.V 0) (w i)) (flagLaw ρ c (N i)) (· = true)).map fun x => ∑ i, x i
  | .ideal => (each h fun i => onCoset A (wide 1 ρ.V (centre ρ.L c (N i))) (w i)).map fun x => ∑ i, x i
  | .peeled => onCoset A (wide h ρ.V (∑ i, centre ρ.L c (N i))) (∑ i, w i)
def planLaw (l : Law) (A : Mat) (c : Challenge) {h : ℕ} (N : Fin h → Pair) (w : Fin h → Vec 6 Fq) : PMF (List Bool × Option (Vec 5 Fq)) := do
  let f ← each h fun i => flag (ρ := ρ) l A c (N i) (w i)
  if ∀ i, f i then (fun x => (List.ofFn f, some (modq x.1 + scale c ((ρ.L : Fq)⁻¹ • modq (∑ i, N i).1)))) <$> sumLaw (ρ := ρ) l A c N w
  else pure (List.ofFn f, none)
def Content.Released (c : Content ρ W) (k : Fin ρ.K) : Prop := c.honest ⊆ c.signed ∧ ∃ p ∈ c.plan, (p k).2.2.isSome
def staged (l : Law) : (x : Sums.Call ρ W) → State ρ W (Content ρ W) → P (x.Reply × State ρ W (Content ρ W))
  | .f y, s => (·, s) <$> read s.k.g s.set y
  | .tries, s => pure (if s.asked then none else some s.k.y, { s with asked := true })
  | .deal img, s => pure (deal C' img s)
  | .load i E, s => pure (load C' i E s)
  | .start S mu, s => pure (start ⟨S, mu, fun _ => none, none, false, ∅⟩ s)
  | .bind m i off, s => match s.img, s.contents[m]? with
    | some img, some c => if ¬ s.lost ∧ i ∈ c.honest ∧ c.w i = none then do
        let w ← sample (each ρ.K fun _ => if l = .real then (wide 1 ρ.V 0).map (Common.image s.k.A) else unif _)
        let c := { c with w := update c.w i (some w) }
        if ¬ c.spoilt ∧ ∀ j ∈ c.honest, (c.w j).isSome then do
          let C (k : Fin ρ.K) := cellsAt s.k.A ρ.t ρ.hidden (off k) (w k)
          let o ← sample (unif (Fin ρ.K → Fin 8 → Out))
          let plan ← sample (each ρ.K fun k => (pickOn s.k.g ρ.hidden (∑ C, img C) c.mu (C k) (o k)).elim (pure (none, [], none))
            fun p => (some p, ·) <$> planLaw (ρ := ρ) l s.k.A p.c (fun j => shareOf ((s.shares (c.member j)).getD 0) (c.member j) c.S)
              fun j => (c.w (c.member j)).elim 0 (· k))
          pure (some fun k => encodeHigh (w k), { s with
            contents := s.contents.set m { c with plan := some plan }, set := s.set.puts (fun k => points c.mu (C k)) o })
        else pure (some fun k => encodeHigh (w k), { s with contents := s.contents.set m c })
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
def images (φ : Figures) (l : Law) (weak : Bool) : Game (Key × Mat) (Sums.Call.Reply (ρ := ρ) (W := W)) (Bytes × Bytes) :=
  .on (fun _ : Bytes => unif Out) (first φ true true) (staged C' l) (ending fun c x =>
    if weak then x.take 64 ≠ c.mu.bytes else ∀ p ∈ c.plan, ∀ k, c.Released k → ∀ y ∈ (p k).1, y.point ≠ x)

variable (ρ W) in
/-- The parameters of the ideal box at a row: at most Q_s K attempts, the given cap on tries, and the row's law of a
piece, estimates, variance of nonces and M. -/
def frame (tries : ℕ) : Frame := ⟨ρ.t, ρ.hidden, W.qS * ρ.K, tries, ρ.dist, ρ.family, {ρ.V}, rowM ρ⟩
/-- The state of the layer: the bare estimates, whether they were asked and the key dealt, the pieces that were loaded,
the sessions with the number of their first attempt in the ideal box, and the count of attempts. A plan holds picks
alone here. -/
structure Relay (ρ : Row) (W : World ρ.n) where
  (y : List Pair) (asked dealt : Bool) (shares : Fin ρ.n → Option (Pieces ρ W)) (contents : List (Content ρ W × ℕ)) (next : ℕ)
/-- The part of the sum of the honest members' residuals that the hidden piece does not give. -/
def rest (c : Content ρ W) (shares : Fin ρ.n → Option (Pieces ρ W)) : Pair :=
  ∑ j ∈ c.honest, shareOf (update ((shares j).getD 0) C' 0) j c.S
/-- The layer from the box of attempts to the ideal box. It draws uniform images for all honest members but the last to
bind, and makes K attempts in the ideal box for the last. At Sign it reads the flags from there, and makes the sum of
the responses from Z and rest. In a session that was signed before all had bound it, all images are uniform and there
is no pick or sum. A flag is then a coin of chance 1/M if steered gives a challenge, and is not set otherwise. The
layer runs no test of Load. -/
def toIdeal : Layer (Key × Mat) (Sums.Call.Reply (ρ := ρ) (W := W)) (Bytes × Bytes) Shown (Call.Reply (t := ρ.t)) (Bytes × Bytes) where
  σ := Relay ρ W
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first i := pure (i.1, ⟨i.2, false, false, fun _ => none, [], 0⟩)
  host
    | .f y, s => (·, s) <$> call (Sum.inl (Call.f y))
    | .tries, s => pure (if s.asked then none else some s.y, { s with asked := true })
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
          else (fun w => (some fun k => encodeHigh (w k), { s with contents := s.contents.set m ({ c with w := update c.w i (some w) }, 0) }))
            <$> sample (unif (Fin ρ.K → Vec 6 Fq))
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
def Each (claim : ∀ (ρ : Row) (W : World ρ.n) (_ : PieceSet (Masked.setting ρ W)) (_ : Figures) (_y _top : ℝ) (_ : Caller ρ W)
    (_weak : Bool), Prop) : Prop :=
  ∀ ρ W C' φ y top B weak, 1 ≤ ρ.t → W.C ⊆ C'.1 → φ.HoldsFlags ρ y top → claim ρ W C' φ y top B weak
variable (ρ W)
/-- The largest number of honest members of a signer set. -/
def most : ℕ := min ρ.t (ρ.n - #W.C)
/-- The largest h / M^h over the numbers h of honest members that a signer set can have. -/
def gamma : ℝ := ⨆ h : Finset.Icc (ρ.t - #W.C) (most ρ W), (h : ℝ) / rowM ρ ^ (h : ℕ)
/-- The exponent of the step to exact laws: the divergences of all nonces of honest members, and that of the hidden piece
with its estimates. -/
def lamS (φ : Figures) : ℝ := W.qS * most ρ W * ρ.K * φ.nonce + φ.piece
/-- The cost of accepted nonces, of flags and of smoothing in the step to ideal rejection, over Q_s K attempts. At the
order a the step has the factor exp(lam / a). -/
def lam (φ : Figures) (y top : ℝ) : ℝ := W.qS * ρ.K * (gamma ρ W * (1 + y) ^ (φ.a * most ρ W) * Real.exp (most ρ W * top) * φ.mean
  + most ρ W * (φ.fF + φ.a * Real.log φ.e))

def Early : Prop := Each fun ρ W C' φ _ _ B weak =>
  (triesMasked ρ W C' weak).chance B ≤ (stage C' φ .early false weak).chance B
def Guards : Prop := Each fun _ _ C' φ _ _ B weak =>
  (stage C' φ .early false weak).chance B ≤ (stage C' φ .early true weak).chance B + φ.dA + φ.dE
def Samples : Prop := Each fun ρ W C' φ _ _ B weak => (stage C' φ .early true weak).chance B ≤
  Real.exp (lamS ρ W φ) * (stage C' φ .exact true weak).chance B ^ (1 - 1 / 16384 : ℝ)
def Freshens : Prop := Each fun ρ W C' φ _ _ B weak => ∀ v : Gains, v.Bounds Sums.Call.isOra B → let m := W.qS * ρ.K
  Near ((stage C' φ .exact true weak).chance B) ((stage C' φ .fresh true weak).chance B)
    (v.freshX 1 (8 * m + 8) m (φ.e * φ.cell)) (v.freshE 1 (8 * m + 8) m (φ.e * φ.cell))
def Stages : Prop := Each fun _ _ C' φ _ _ B weak => (stage C' φ .fresh true weak).chance B ≤ (images C' φ .real weak).chance B
def Rejects : Prop := Each fun ρ W C' φ y top B weak => (images C' φ .real weak).chance B ≤
  Real.exp (lam ρ W φ y top / φ.a) * (images C' φ .ideal weak).chance B ^ (1 - 1 / φ.a)
def Peels : Prop := Each fun ρ W C' φ _ _ B weak =>
  (images C' φ .ideal weak).chance B ≤ φ.e ^ (most ρ W * (W.qS * ρ.K)) * (images C' φ .peeled weak).chance B
def Joins : Prop := Each fun ρ W C' φ _ _ B weak => (∀ tries, (images C' φ .peeled weak).chance B ≤
    (hinted (frame ρ W tries) φ true .plain (.claim weak)).chance ((toIdeal C').run B)) ∧
  ∀ v : Gains, v.Bounds Sums.Call.isOra B → v.Bounds Call.isOra ((toIdeal C').run B)
variable {ρ W}
/-- The bound on the box of attempts: the chances of a bad matrix or table, and the steps to exact laws, to fresh values,
to ideal rejection and to one sum, over endBound at the program that toIdeal makes. -/
def bound (φ : Figures) (y top : ℝ) (tries : ℕ) (v : Gains) (B : Caller ρ W) (weak : Bool) : ℝ :=
  let m := W.qS * ρ.K; let ε := φ.e * φ.cell
  φ.dA + φ.dE + Real.exp (lamS ρ W φ) *
    ((√(Real.exp (lam ρ W φ y top / φ.a) *
        (φ.e ^ (most ρ W * m) * endBound (frame ρ W tries) φ v ((toIdeal C').run B) weak) ^ (1 - 1 / φ.a)
      + v.freshE 1 (8 * m + 8) m ε) + v.freshX 1 (8 * m + 8) m ε) ^ 2) ^ (1 - 1 / 16384 : ℝ)
def BoundFlags : Prop := Each fun ρ W C' φ y top B weak => ∀ (tries : ℕ) (v : Gains), 1 ≤ tries →
  v.Bounds Sums.Call.isOra B → (triesMasked ρ W C' weak).chance B ≤ bound C' φ y top tries v B weak
end Many
end Rime.Estimates.Rest.Core
