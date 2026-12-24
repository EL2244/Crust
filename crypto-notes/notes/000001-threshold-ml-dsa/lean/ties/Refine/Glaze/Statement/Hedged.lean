import Refine.Glaze.Statement.AsCode
import Refine.Glaze.Statement.Public
/-! # The game with hedged seeds

In Statement/Crate the host gives each call 32 uniform bytes. Here the adversary chooses these bytes, and at Prove they are zero. A signer
reads the hash of the hedge on them, on the request and on a uniform secret of its own. The hash at this label is a table of its own, with uniform cells that
are drawn on first use, and the adversary calls it on any bytes. The claims price n such calls at n/2^256. Adversaries are classical.

* **Repeats.** The host refuses a request that the party has taken with the same bytes in the same step, at any of its sets, also if the
  signer refused it then. At Prove it refuses a pool, block and attempt on which the party's reply was no early refusal. An early refusal
  reads no seed (Unseeded), so the host draws no cell for it, and the request may come again. The code refuses no repeat as such. The proof of Corollary 4 in
  proofs/glaze.md shows that they draw once from single use, from distinct pool
  ids and from a term for equal secrets, and no claim here does. At Prove no source plays a part, and a coordinator leaves this game by naming such an attempt again, which no duty of the caller bars.
  Elsewhere a source that sticks leaves this game at its second equal request,
  and uniform bytes repeat with a chance near M^2/2^257 in M moves, which no claim counts. This passes the figure of
  ClosedHedged above about 2^97 moves. A hashed part of 2^61 bytes is refused too.
* **Own keys** are drawn apart from the deal and stay secret. The crate's come from the dealer's stream, from fresh bytes or from key
  generation, and the guesses of these sources are not priced. Nor are calls at the labels of the entry's digest and
  the store's tag, which read the own key too. No claim covers own keys that show beside a sound source, and such a key gives the seed of Prove.
* **Left out:** the tests on the own key and the share at Pool1 (as the test on pair keys), the engine's draw, and copies of a state.

The bounds refine no code, and HedgedAsCode is the one link to it. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Prog Two Pair fixed lawWith call sample)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

/-- The number of the step and the part of the message that is hashed, if the request draws. -/
def Request.step : Request → Option (ℕ × Bytes)
  | .start m => some (1, m) | .check m => some (2, m) | .commit m => some (3, m) | .score m => some (4, m)
  | .prove m => some (5, m.take 36) | _ => none
/-- The party, the step and the hashed part of a move that draws at an honest signer. -/
def Asked.draws : Asked Y → Option (Party Y.ρ × ℕ × Bytes)
  | .inr (.send i S x) => if HasSigner i S then x.step.map (i, ·) else none
  | _ => none
/-- The bytes that the hedge reads: those of the caller, or zeros at Prove. -/
def Request.fresh {α : Type} (zero u : α) : Request → α | .prove _ => zero | _ => u
def Asked.fresh (u : B32) : Asked Y → B32 | .inr (.send _ _ x) => x.fresh 0 u | _ => u
/-- The reply refuses a Prove for its form, its turn, a void attempt or its scores, before the prover runs. -/
def Asked.Early : (y : Asked Y) → Shown₆ Y y → Prop
  | .inr (.send _ _ (.prove _)), some (.error e) => e ≠ .nobody
  | _, _ => False
section
variable (K : Funs Y) (h : Spot → Flow) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G)
/-- hostWhole on the given bytes. -/
def wholeAt : (y : Asked Y) → B32 → Hosted Y → PMF (Shown₆ Y y × Hosted Y)
  | .inr (.send i S (.start m)), seed, s => if ¬ HasSigner i S then .pure (none, s) else
    let σ := s.signers i S; let K := K.over h
    match opening₁ S m with
    | some (id, B) => if ∑ p ∈ insert (id, B) s.asked.toFinset, p.2 * Y.ρ.K ≤ Y.n.Qa ∧ s.asked.length < Y.Qr then
        (if B = 0 then .pure (none, s.ideal) else ideal₂ (Γ := Y.G) (· ∈ Y.C) (some i) (.take id S B) s.ideal).bind fun r =>
          runsTold K g dealt i S (.start m) seed B { σ with coins := r.1.map (delivered g dealt (K.X g B) i S id B) }
            { s with ideal := r.2, asked := (id, B) :: s.asked }
      else .pure (none, s)
    | none => runsTold K g dealt i S (.start m) seed 0 σ s
  | .inr (.send i S (.commit m)), seed, s => if ¬ HasSigner i S then .pure (none, s) else
    let X := (K.over h).X g 0
    .pure <| match (s.signers i S).step { programsFor X (dealt i) i S fun _ => 0 with H := X.H } (Y.numbers X (dealt i).1)
      (keyFor X (dealt i) i S) (.commit m (str seed)) with
    | some (y, σ) => (some y, { s with signers := update s.signers i (update (s.signers i) S σ) })
    | none => (none, { s with broke := true })
  | .inr (.send i S x), seed, s => if HasSigner i S ∧ x.step.isSome then runsTold (K.over h) g dealt i S x seed 0 (s.signers i S) s
    else hostWhole K h g dealt (.inr (.send i S x)) s
  | y, _, s => hostWhole K h g dealt y s
/-- The reply to a move that the host refuses. -/
def Asked.refused : (y : Asked Y) → Option (Shown₆ Y y) | .inr (.send ..) => some none | _ => none
/-- The cells of the hash that are drawn, and the bytes that parties have taken. -/
abbrev HedgeCells (Y : Setup) := (Bytes → Option B32) × Finset ((Party Y.ρ × ℕ × Bytes) × B32)
def cell (e : Bytes → Option B32) (x : Bytes) : PMF (B32 × (Bytes → Option B32)) :=
  ((e x).elim (Common.unif B32) .pure).map fun v => (v, update e x (some v))
/-- The host, under the secrets own. -/
def hostHedged (own : Party Y.ρ → B32) : (y : Bytes ⊕ Asked Y × B32) → Hosted Y × HedgeCells Y →
    PMF (Two (fun _ => B32) (fun y : Asked Y × B32 => Shown₆ Y y.1) y × Hosted Y × HedgeCells Y)
  | .inl x, (s, e, used) => (cell e x).map fun r => (r.1, s, r.2, used)
  | .inr (y, u), (s, e, used) => match y.draws, y.refused with
    | some (i, n, m), some no => if ((i, n, m), y.fresh u) ∈ used ∨ 2 ^ 61 ≤ m.length then .pure (no, s, e, used) else
      if ∀ z ∈ (hostWhole K h g dealt y s).support, y.Early z.1 then (hostWhole K h g dealt y s).map fun z => (z.1, z.2, e, used) else
      (cell e (Glaze.strings (hedgeParts (str (own i)) (keyFor ((K.over h).X g 0) (dealt i) i ∅).group i n m (str (y.fresh u))))).bind fun r =>
        (wholeAt K h g dealt y r.1 s).map fun z => (z.1, z.2, r.2, insert ((i, n, m), y.fresh u) used)
    | _, _ => (hostWhole K h g dealt y s).map fun z => (z.1, z.2, e, used)
end

/-- An adversary that also calls the hash of the hedge, and names 32 bytes with each other call. -/
abbrev Hedger (Y : Setup) (Q : Type) (R : Q → Type) := (Public × Pair) × (Party Y.ρ → Option Y.S.State) →
  Prog (Bytes ⊕ Q × B32) (Two (fun _ => B32) fun y : Q × B32 => R y.1) (Bytes × Bytes)
variable (K : Funs Y)
def winsHedged (A : Hedger Y (Asked Y) (Shown₆ Y)) (t : (Spot → Flow) × Y.Tables) : ENNReal :=
  ((Common.unif (Party Y.ρ → B32)).bind fun own => (fixed t.2 Y.S.setup).bind fun d =>
    (lawWith (hostHedged K t.1 t.2 (fun i => (d.2.1 i).1.1.1) own) (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none))
      ({}, fun _ => none, ∅)).map fun z => Wins t.2 d.1.1 z.1 z.2.1) True
def chanceHedged (A : Hedger Y (Asked Y) (Shown₆ Y)) : ℝ :=
  (⨅ (u : (Spot → Flow) × Y.Tables → ENNReal) (_ : Measurable u) (_ : winsHedged K A ≤ u),
    ∫⁻ t, u t ∂streams.prod (Measure.infinitePi fun z => (Streams.oracles Y.N z).toMeasure)).toReal
/-- The cells of the hash are drawn here, repeated bytes are refused here, and the bytes are dropped. -/
def hedging {Q : Type} {R : Q → Type} (draws : Q → Option (Party Y.ρ × ℕ × Bytes)) (refused : (y : Q) → Option (R y))
    (fresh : B32 → Q → B32) (Early : (y : Q) → R y → Prop) :
    (y : Bytes ⊕ Q × B32) → HedgeCells Y → Prog Q R (Two (fun _ => B32) (fun y : Q × B32 => R y.1) y × HedgeCells Y)
  | .inl x, t => (fun r => (r.1, r.2, t.2)) <$> sample (cell t.1 x)
  | .inr (y, u), t => match draws y, refused y with
    | some p, some no => if (p, fresh u y) ∈ t.2 ∨ 2 ^ 61 ≤ p.2.2.length then pure (no, t) else
      (fun r => (r, t.1, if Early y r then t.2 else insert (p, fresh u y) t.2)) <$> call (R := R) y
    | _, _ => (·, t) <$> call (R := R) y
/-- The same adversary alone. -/
def Hedger.alone {Q : Type} {R : Q → Type} (draws : Q → Option (Party Y.ρ × ℕ × Bytes)) (refused : (y : Q) → Option (R y))
    (fresh : B32 → Q → B32) (Early : (y : Q) → R y → Prop) (A : Hedger Y Q R)
    (x : (Public × Pair) × (Party Y.ρ → Option Y.S.State)) : Prog Q R (Bytes × Bytes) :=
  Prod.fst <$> (A x).serve (hedging draws refused fresh Early) (fun _ => none, ∅)
abbrev Hedger.reader (A : Hedger Y (Asked Y) (Shown₆ Y)) : Reader Y := A.alone Asked.draws Asked.refused Asked.fresh Asked.Early
/-- An adversary that reads chunks, in the game with hedged seeds and alone. -/
def Hedger.wide (A : Hedger Y (Asked₈ Y) (Shown₈ Y)) : Hedger Y (Asked Y) (Shown₆ Y) := fun x => (A x).via fun
  | .inl z => call (R := Two (fun _ => B32) fun y : Asked Y × B32 => Shown₆ Y y.1) (.inl z)
  | .inr (.inl y, u) => call (R := Two (fun _ => B32) fun y : Asked Y × B32 => Shown₆ Y y.1) (.inr (y.1, u))
  | .inr (.inr (s, c), u) => upTo c <$> call (R := Two (fun _ => B32) fun y : Asked Y × B32 => Shown₆ Y y.1) (.inr (.inl (.inr (coefficientsAt s)), u))
def Hedger.chunker (A : Hedger Y (Asked₈ Y) (Shown₈ Y)) : Chunker Y :=
  A.alone (Sum.elim (·.1.draws) fun _ => none) (fun | .inl y => y.1.refused | .inr _ => none)
    (fun u => Sum.elim (·.1.fresh u) fun _ => u) fun | .inl y => y.1.Early | .inr _ => fun _ => False

/-- **On uniform bytes the host is that of whole streams.** -/
def Seeded : Prop := ∀ (Y : Setup) (K : Funs Y) h g dealt y s,
  hostWhole K h g dealt y s = (Common.unif B32).bind (wholeAt K h g dealt y · s)
/-- **An early refusal reads no seed.** If one seed gives it, each seed gives the same reply and state. -/
def Unseeded : Prop := ∀ (Y : Setup) (K : Funs Y) h g dealt y s seed, ∀ z ∈ (wholeAt K h g dealt y seed s).support, y.Early z.1 →
  ∀ seed', wholeAt K h g dealt y seed' s = .pure z
/-- **Chosen bytes gain n/2^256** for n calls of the hash of the hedge, and the counts of other calls stay. -/
def Unhedged : Prop := ∀ (Y : Setup) (K : Funs Y) (A : Hedger Y (Asked Y) (Shown₆ Y)) (n : ℕ), Y.ρ ∈ rows →
  (∀ x, Common.Law.Calls Sum.isLeft (A x) n) →
  (∀ t, winsHedged K A t ≤ winsWhole K A.reader t + n / 2 ^ 256) ∧ chanceHedged K A ≤ chanceWhole K A.reader + n / 2 ^ 256 ∧
  ∀ (o : Asked Y → Bool) q x, Common.Law.Calls (Sum.elim (fun _ => false) (o ·.1)) (A x) q → Common.Law.Calls o (A.reader x) q
/-- **The same for adversaries that read chunks**, with the counts that SecureCrate and ClosedCrate take of the adversary alone. -/
def SecureHedged : Prop := ∀ (Y : Setup) (K : Funs Y) (A : Hedger Y (Asked₈ Y) (Shown₈ Y)) (n : ℕ), Y.ρ ∈ rows →
  (∀ x, Common.Law.Calls Sum.isLeft (A x) n) →
  chanceHedged K A.wide ≤ chanceWhole K A.chunker.wide + n / 2 ^ 256 ∧
  ∀ q M, (∀ x, CostsAtMost (Sum.elim (fun _ => 0) (·.1.cost)) (A x) q ∧ Common.Law.Calls (Sum.elim (fun _ => false) (·.1.isMove)) (A x) M) →
    A.chunker.Counted q M
/-- **The figure of ClosedCrate**, with up to 2^128 calls of the hash of the hedge. -/
def ClosedHedged : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ listed L C Qa Qs Qr q M, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  Qr ≤ 2 ^ 64 → let Y := Setup.written ρ listed reciprocal root L C Qa Qs Qr (q + (2 ^ 23 + 38) * M) (2 * M)
  Y.n.total ≤ 2 ^ 128 → ∀ (K : Calls Y) (A : Hedger Y (Asked₈ Y) (Shown₈ Y)) (U : PieceSet Y.ρ) j (n : ℕ), Y.C ⊆ U.1 →
  A.chunker.Counted q M → (∀ x, Common.Law.Calls Sum.isLeft (A x) n) → n ≤ 2 ^ 128 →
  chanceHedged K.toFuns.crate A.wide ≤ 1.01 / 2 ^ 63 + 1 / 2 ^ 128 + 2 ^ (1.21 : ℝ) * max (2⁻¹ ^ 192)
    (hardness (Γ := Y.G) U (solving₅ (unmask (K.toFuns.thin A.chunker)) U j) + 2⁻¹ ^ 199) ^ (1 - 1 / 16384 : ℝ)
/-- **The seed reaches the step.** At Pool1 the host gives no reply past its caps, or runs the step on the coins that it sets. -/
def HostsHedged : Prop := ∀ (Y : Setup) (K : Funs Y) h g dealt i S (x : Request) seed (s : Hosted Y), HasSigner i S →
  (x.step.isSome → ¬ (x matches .start _) → (wholeAt K h g dealt (.inr (.send i S x)) seed s).map (fun z => (z.1, z.2.signers i S)) =
    .pure (seen (s.signers i S) (wholeStep ((K.over h).X g 0) (dealt i) i S (s.signers i S) (x.call (str seed))))) ∧
  ∀ m, ∀ z ∈ (wholeAt K h g dealt (.inr (.send i S (.start m))) seed s).support, z = (none, s) ∨ ∃ B c, (z.1, z.2.signers i S) =
    seen (s.signers i S) (wholeStep ((K.over h).X g B) (dealt i) i S { s.signers i S with coins := c } (.start m (str seed)))
/-- **The code hashes the input of this game.** Under the premises of AsCode and a key that passes both tests, each public call gives
the step of the game's signer on the first 32 bytes of cSHAKE256 at the input that the host reads, with the key's own entry as the secret. -/
def HedgedAsCode : Prop := ∀ [glaze.Ext] g A K Z a, Words64 → Made g A Argument.level192 → (keyOf K).Ok →
  Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K.tested) → Proves g.proof Z → glaze.params.ROWS = .ok a → g.row ∈ a.val →
  g.per_block = g.row.per_block → (keyOf K).Fits (own g A Argument.level192 K Z) (setting g) → Opens g K →
  ∀ ρ ∈ rows, ρ.T = (setting g).signers → ρ.N = (setting g).n → ∀ A', HEq A A' → ∀ Δ rules heavy shape L C n Qr,
    let Y : Setup := ⟨ρ, Δ, rules, heavy, shape, L, C, n, Qr⟩
    ∀ (F : Funs Y) T B s i S, let X := (F.crate.over (Function.uncurry cshake)).X T B
    Holds₅ (Y := Y) g A' K Z X s i S → ∀ σ, Reached g K σ → ∀ c : Glaze.Ask, c.Ok → ∀ (x : Request) u, c.call = x.call u →
      let seed := (x.step.map fun (n, m) => Mldsa.read (cshake "glaze/hedge"
        (Glaze.strings (hedgeParts (str (s.2.2.pair i)) (keyFor (Y := Y) X s i ∅).group i n m (x.fresh (str (0 : B32)) u)))) 0 32).getD u
      Runs (c.offer σ) (wholeStep (Y := Y) X s i S (signerOf σ) (x.call seed)) fun r y => r.1 = y.1 ∧ signerOf r.2 = y.2
/-- Witness: the premises of HedgedAsCode hold together. The proof takes the group and key of AsCodeMet. -/
def HedgedMet : Prop := Words64 → ∃ (_ : glaze.Ext) (g : glaze.session.Group) (A : MatrixOf g) (K : glaze.session.Key) (Z : Prover), ∃ a,
  Opens g K ∧
  Made g A Argument.level192 ∧ (keyOf K).Ok ∧ Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K.tested) ∧ Proves g.proof Z ∧
  glaze.params.ROWS = .ok a ∧ g.row ∈ a.val ∧ g.per_block = g.row.per_block ∧ (keyOf K).Fits (own g A Argument.level192 K Z) (setting g) ∧
  ∃ ρ ∈ rows, ρ.T = (setting g).signers ∧ ρ.N = (setting g).n ∧ ∃ A', HEq A A' ∧ ∃ Δ rules heavy shape L C n Qr,
    let Y : Setup := ⟨ρ, Δ, rules, heavy, shape, L, C, n, Qr⟩
    ∃ (F : Funs Y) (T : Y.Tables), ∃ B s i S, HasSigner (Y := Y) i S ∧ Holds₅ (Y := Y) g A' K Z ((F.crate.over (Function.uncurry cshake)).X T B) s i S
/-- Witness: at each honest signer some adversary calls the hash once, shows the answer and sends an empty request for Pool1.
Alone it makes one move. -/
def HedgerCounts : Prop := ∀ (Y : Setup) i S, HasSigner (Y := Y) i S → ∃ A : Hedger Y (Asked Y) (Shown₆ Y),
  (∀ x, Common.Law.Calls Sum.isLeft (A x) 1 ∧ ¬ Common.Law.Calls Sum.isLeft (A x) 0 ∧ ¬ Common.Law.Calls Sum.isRight (A.reader x) 0 ∧
    ∃ z u, A x = .ask (.inl z) fun v => .ask (.inr (.inr (.send i S (.start [])), u)) fun _ => .ret (str v, [])) ∧ A.reader.Counted 0 0 1
/-- Witness: a signer with no pool refuses each Prove early, and the host draws no cell and marks nothing. -/
def EarlyMet : Prop := ∀ (Y : Setup) (K : Funs Y) h g dealt own i S m u e, HasSigner i S →
  ∀ z ∈ (hostHedged K h g dealt own (.inr (.inr (.send i S (.prove m)), u)) ({}, e, ∅)).support,
    z.1 = some (.error .coordinator) ∧ z.2.2 = (e, ∅)
/-- Witness: if one score lies in the window, some state and request take the host past its early branch at Prove, and it marks the request. -/
def LateMet : Prop := ∀ (Y : Setup) (K : Funs Y) h g dealt own i S u e, HasSigner i S → 0 < Y.ρ.K → ∀ (lv : F) (_ : Pick),
  InWindow (Y.numbers ((K.over h).X g 0) (dealt i).1) [lv] →
  ∃ s m, ∀ z ∈ (hostHedged K h g dealt own (.inr (.inr (.send i S (.prove m)), u)) (s, e, ∅)).support, z.2.2.2 ≠ ∅
/-- Control: under a dealer that passes the key zero alone, three calls and no move win this game with chance one. -/
def WonHedged : Prop := ∀ Y : Setup, (Y.Δ.pass = fun d => d.secret = 0) → ∃ A : Hedger Y (Asked Y) (Shown₆ Y),
  (∀ x, Common.Law.Calls Sum.isLeft (A x) 0) ∧ A.reader.Counted 3 0 0 ∧ ∀ K, chanceHedged K A = 1
/-- Control: one who knows the own secret learns the seed by one call of the hash, and the host then runs the step on this seed. -/
def KnownOwn : Prop := ∀ (Y : Setup) (K : Funs Y) h g dealt own i S (x : Request) n m u s e used, HasSigner i S → x.step = some (n, m) →
  m.length < 2 ^ 61 → ((i, n, m), x.fresh 0 u) ∉ used →
  let z := Glaze.strings (hedgeParts (str (own i)) (keyFor ((K.over h).X g 0) (dealt i) i ∅).group i n m (str (x.fresh 0 u)))
  ∀ r ∈ (hostHedged K h g dealt own (.inl z) (s, e, used)).support,
    (hostHedged K h g dealt own (.inr (.inr (.send i S x), u)) r.2).map (fun y => (y.1, y.2.1)) = wholeAt K h g dealt (.inr (.send i S x)) r.1 s
end Refine.Glaze.Play
