import RangeKeys.Witness.Statement
import Nilas.Statement.Coordinator
/-! # Range keys: progress beside `f` faulty parties

The coordinator is honest here, and each honest reply arrives. Decoding gives the dealt value whatever `f` parties send. Key
generation goes through if the key lots in use are well formed, a signing request goes through if the lots of its nonce
are and the ledgers have room, and small noise then gives a signature that FIPS 204's verifier takes. The test of degree
and the choice of spares catch lots that are not well formed, with the chances stated, and never an honest dealer.

The runs hold for all fixed functions and coins. The two chances are over uniform weights and uniform values modulo `q`,
which the specification reads from hashes after a dealing is fixed, so they carry no factor for a dealer that tries many
dealings. No claim joins these chances to the runs. The spares do not make the kept lots well formed: one false nonce lot
of a dealer escapes them with chance `ny/(ny + ξ)`, which is 512/560 at `N = 4`. An index whose openings fail is never charged,
and it holds 2,402 units of each ledger for good, so 95 such indexes end a key at `N = 4` and 12 at `N = 128`. Left out are
channels, complaints as messages, the count of nonces and of rounds, the naming of a false dealer, the failure of an
identity key to sign, and the chance that the noise of a sum of honest vectors misses the verifier's bounds, which is
computed outside Lean. -/
noncomputable section
namespace RangeKeys.Progress
open Common ShortLived Witness Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α : Type} {M : Type} [AddCommGroup M] [Module Fq M]

/-! ## Decoding -/
/-- The value at party `l` of the polynomial of degree `f` with the value `v` at 0 and the further coefficients `coef`. -/
def poly (v : M) (coef : Fin G.f → M) (l : Party G) : M := v + ∑ k, ((l.val + 1 : ℕ) : Fq) ^ (k.val + 1) • coef k
/-- What arrives: the honest parties send `u`, and the corrupt ones send `lie`. -/
def sent (u lie : Party G → α) (l : Party G) : α := if l ∈ G.C then lie l else u l
/-- A polynomial of degree `f` with the value `v` at 0 agrees with `2f + 1` senders. -/
def Fits (u : Party G → M) (v : M) : Prop :=
  ∃ (coef : Fin G.f → M) (T : Finset (Party G)), 2 * G.f + 1 ≤ #T ∧ ∀ l ∈ T, u l = poly v coef l
/-- Whatever the corrupt parties send, decoding finds `v` and nothing else. -/
def Yields (u : Party G → M) (v : M) : Prop := ∀ lie, Fits (sent u lie) v ∧ ∀ v', Fits (sent u lie) v' → v' = v
/-- **Robust decoding.** The honest parties are `2f + 1` or more, their points yield the dealt value, and a polynomial that
agrees with `2f + 1` senders agrees with all honest ones, so no honest sender is named as false. -/
def Robust : Prop := ∀ (G : Setting) E w, G.Fit E w → 2 * G.f + 1 ≤ #G.Cᶜ ∧
  ∀ (M : Type) [AddCommGroup M] [Module Fq M] (v : M) (coef : Fin G.f → M), Yields (poly v coef) v ∧
    ∀ lie v' coef' (T : Finset (Party G)), 2 * G.f + 1 ≤ #T → (∀ l ∈ T, sent (poly v coef) lie l = poly v' coef' l) →
      ∀ l, poly v' coef' l = poly v coef l

/-! ## Runs with corrupt dealers -/
variable (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U)
/-- The coins of a lot. For a corrupt dealer they describe a well-formed lot: points on polynomials of degree `f`, a true
opening and a true body, for any vector `x`. The claims read them at the places in use alone. -/
def lot (e : Party G × Lot G) : Coins G := g (.coins (κ, e))
/-- Its digest and body. -/
def cover (e : Party G × Lot G) : Dig × Cover G :=
  let o : Dig × Cover G := g (.g (κ, e) (lot g κ e).op); (o.1, content a.2 e.2 (lot g κ e).x + o.2)
/-- The points that party `l` holds from the corrupt dealers at the places of the key or of a nonce. Replies of the model
leave them out, so a party's message is its reply plus these. -/
def theirs (π : Plan G) (w : Option ℕ) (l : Party G) (i : Fin G.D) : Dealt :=
  if (π.place w i).1 ∈ G.C then (lot g κ (π.place w i)).share l else 0
def openings (π : Plan G) (w : Option ℕ) (i : Fin G.D) : Op := (lot g κ (π.place w i)).op
/-- The plan is well formed, and its deal names the true digests at the places of the key or of a nonce. Other lots of
corrupt dealers may have any digests. -/
def Sound (π : Plan G) (w : Option ℕ) : Prop :=
  π.Ok ∧ π.deal.Ok ∧ ∀ i, π.deal.cm (π.place w i).1 (π.place w i).2 = (cover g a κ (π.place w i)).1
/-- All honest parties have echoed the plan and hold the key of its summed key lots. -/
def Ready (π : Plan G) (s : State G) : Prop :=
  ∀ l ∉ G.C, (s.proc κ l).plan = some π ∧ (s.proc κ l).t = some (image a.2 (total g κ π none))
/-- How a party takes a dealing. A corrupt dealer names the digests of the deal. -/
def taking (d : Deal G) (x : Party G × Party G) : Turn G :=
  if x.2 ∈ G.C then ⟨x.1, .give x.2 (d.cm x.2), ()⟩ else ⟨x.1, .take x.2, ()⟩
/-- **Key generation.** Any set of dealers is counted, corrupt ones among them, and the key and the nonces may use their lots.
No honest party refuses a step, the shares yield the openings, all vouch for one key, and `D` identity keys may sign the card. -/
def MakesKey : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) (π : Plan G)
  (terms : Bytes), Sound g a κ π none → (∀ i ∈ π.deal.counted, i ∉ G.C → ∀ b, π.deal.cm i b = (cover g a κ (i, b)).1) →
  π.sum = ∑ i, (cover g a κ (π.place none i)).2.1 → let hs := G.Cᶜ.toList
  ∃ (dealt : Party G → (Ask.deal (G := G)).Value) (spare : Party G → (Ask.spares (G := G)).Value)
    (ko : Party G → Fin G.D → Op) (s : State G),
    Runs g a κ (hs.map (fun l => ⟨l, .deal, dealt l⟩) ++ (hs ×ˢ π.deal.counted.toList).map (taking π.deal) ++
      hs.map (fun l => ⟨l, .echoDeal π.deal, ()⟩) ++ hs.map (fun l => ⟨l, .spares, spare l⟩) ++
      hs.map (fun l => ⟨l, .echoPlan π, ()⟩) ++ hs.map (fun l => ⟨l, .openKey, ko l⟩) ++
      hs.map (fun l => ⟨l, .vouch (openings g κ π none) terms, ()⟩)) .empty s ∧
    (∀ l b, (dealt l).1 b = cover g a κ (l, b)) ∧
    Yields (fun l i => ko l i + (theirs g κ π none l i).1) (openings g κ π none) ∧ Ready g a κ π s ∧
    (∃ who : Fin G.D ↪ Party G, ∀ i, s.MaySign (who i) (G.str (PK.of a (image a.2 (total g κ π none))) terms)) ∧
    ∀ l ∉ G.C, (l, G.str (PK.of a (image a.2 (total g κ π none))) terms) ∈ s.vouched ∧
      (s.proc κ l).req = (fun _ => none) ∧ (s.proc κ l).known = fun _ => none
/-- The sum of the rounded images of a nonce's lots. -/
def rounded (π : Plan G) (v : ℕ) : Pad G.b := ∑ i, enc G.b (image a.2 (lot g κ (π.place (some v) i)).x)
/-- **Signing.** From any state in which the key is ready and index `v` is unused, whatever was signed or skipped before, all
honest parties echo, open and answer if their ledgers have room for the challenge. The shares yield the openings and the
response `y₁ + c s₁`, and the key stays ready. -/
def Answers : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) (π : Plan G)
  (s : State G) (v : ℕ) (msg mu ct : Bytes) (c : Fin 256 → ℤ), Sound g a κ π (some v) → Ready g a κ π s → v < π.size →
  Gives g (digest hash (PK.of a (image a.2 (total g κ π none))) msg) mu →
  Gives g (challengeOf hash mu (steered G.R a.2 (dec (rounded g a κ π v)))) (ct, c) →
  let after (p : Process G) : Process G := { p with known := update p.known v (some c) }
  (∀ l ∉ G.C, (s.proc κ l).req v = none ∧ (s.proc κ l).known v = none ∧ ∀ j, (after (s.proc κ l)).load v j ≤ G.B * 2 ^ 32) →
  let hs := G.Cᶜ.toList; let sum := ∑ i, (cover g a κ (π.place (some v) i)).2.2
  ∃ (no : Party G → Fin G.D → Op) (z : Party G → Vec 5 Fq) (s' : State G),
    Runs g a κ (hs.map (fun l => ⟨l, .request v msg sum, ()⟩) ++ hs.map (fun l => ⟨l, .open v, no l⟩) ++
      hs.map (fun l => ⟨l, .answer v (openings g κ π (some v)), z l⟩)) s s' ∧
    Yields (fun l i => no l i + (theirs g κ π (some v) l i).1) (openings g κ π (some v)) ∧
    Yields (fun l => z l + (∑ i, (theirs g κ π (some v) l i).2 + scale c (∑ i, (theirs g κ π none l i).2)))
      (modq ((total g κ π (some v)).1 + scale c (total g κ π none).1)) ∧
    Ready g a κ π s' ∧ ∀ l ∉ G.C, s'.proc κ l =
      after { s.proc κ l with req := update (s.proc κ l).req v (some ⟨msg, mu, sum⟩) }

/-! ## The signature -/
/-- The noise between the steered commitment and the verifier's point: the error of `W` against the nonce's image, the second
parts of the nonce and of `c` times the key, and `-c t₀`. -/
def noise (A : Mat) (c : Fin 256 → ℤ) (s y : Pair) (W : Vec 6 Fq) : Vec 6 Fq :=
  (W - image A y) + modq (y.2 + scale c s.2) - scale c (modq (low (image A s)))
/-- **Small noise gives a signature.** The coordinator adds `X^κ` to the decoded response and sets the hints. If the noise is
under `γ₂`, `z` is short and at most 55 hints are needed, FIPS 204's verifier takes the signature under the vouched key. The
rounding of `D` commitments adds at most `D q/2^(b + 1) + 1/2` to the noise. -/
def Signs : Prop := ∀ (G : Setting) (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) (π : Plan G) (v : ℕ) (msg mu ct : Bytes)
  (c : Fin 256 → ℤ), let s := total g κ π none; let y := total g κ π (some v); let W := dec (rounded g a κ π v)
  let z := modq (y.1 + scale c s.1) + modq (Nilas.unit (pick G.R a.2 W))
  let h := Nilas.hintsFor (a.2.app z - scale c (scaleUp (high (image a.2 s)))) (steered G.R a.2 W)
  2 ^ (G.b + 1) * size (centred (W - image a.2 y)) ≤ G.D * q + 2 ^ G.b ∧
  (Gives g (digest hash (PK.of a (image a.2 s)) msg) mu → Gives g (challengeOf hash mu (steered G.R a.2 W)) (ct, c) →
    size (centred (noise a.2 c s y W)) < 261888 → size (centred z) < 524288 - 196 → weight h ≤ 55 →
    Gives g (accepts hash 55 (PK.of a (image a.2 s)) msg ⟨ct, z, h⟩) True)
/-- The three conditions can be met: they hold if all short vectors are 0. -/
def Quietly : Prop := ∀ (G : Setting) (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) (π : Plan G) (v : ℕ) (c : Fin 256 → ℤ),
  (∀ e, (lot g κ e).x = 0) → let s := total g κ π none; let y := total g κ π (some v); let W := dec (rounded g a κ π v)
  let z := modq (y.1 + scale c s.1) + modq (Nilas.unit (pick G.R a.2 W))
  size (centred (noise a.2 c s y W)) < 261888 ∧ size (centred z) < 524288 - 196 ∧
    weight (Nilas.hintsFor (a.2.app z - scale c (scaleUp (high (image a.2 s)))) (steered G.R a.2 W)) ≤ 55

/-- **A whole run.** Under the premises of the three claims above, with identity keys that sign well and room for one index, a
run of the game ends in a card and a signature that the verifier takes, on a message whose request is held. The run is
the schedule of `MakesKey` and `Answers`, then `D` signatures on the vouch. The premise on identity keys fails for ML-DSA-65 with a cap on passes (`Witness.GivesUp`) and holds for `Witness.steady`. -/
def Reaches : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) (π : Plan G) (v : ℕ)
  (terms msg mu ct : Bytes) (c : Fin 256 → ℤ), SignsWell g → Sound g a κ π none → Sound g a κ π (some v) →
  (∀ i ∈ π.deal.counted, i ∉ G.C → ∀ b, π.deal.cm i b = (cover g a κ (i, b)).1) →
  π.sum = ∑ i, (cover g a κ (π.place none i)).2.1 → v < π.size → (v + 1) * 2402 ≤ G.B →
  let s := total g κ π none; let y := total g κ π (some v); let W := dec (rounded g a κ π v)
  let z := modq (y.1 + scale c s.1) + modq (Nilas.unit (pick G.R a.2 W))
  let h := Nilas.hintsFor (a.2.app z - scale c (scaleUp (high (image a.2 s)))) (steered G.R a.2 W)
  Gives g (digest hash (PK.of a (image a.2 s)) msg) mu → Gives g (challengeOf hash mu (steered G.R a.2 W)) (ct, c) →
  size (centred (noise a.2 c s y W)) < 261888 → size (centred z) < 524288 - 196 → weight h ≤ 55 →
  ∃ 𝒜 : Adversary G, ∀ e ∈ (fixed g (play a 𝒜)).support, e.ok ∧ e.f.pk = PK.of a (image a.2 s) ∧ e.f.terms = terms ∧
    e.f.msg = msg ∧ e.f.sigs = [⟨ct, z, h⟩] ∧ (κ, v) ∈ e.s.heldOn a e.f.pk msg ∧ ¬ e.Forged

/-! ## The test of degree -/
/-- The values `u` at the parties of `H` lie on a polynomial of degree `f`. -/
def OnPoly (H : Finset (Party G)) (u : Party G → Fq) : Prop := ∃ v coef, ∀ l ∈ H, u l = poly v coef l
variable {A K : Type} [Fintype A] [Fintype K]
/-- The score of a holding, with a mask `m`, values `u` by lot and coordinate, and the weights `α` and `β`. -/
def score (w : (A → Fq) × (K → Fq)) (m : Fq) (u : A → K → Fq) : Fq := m + ∑ a, w.1 a * ∑ k, w.2 k * u a k
/-- **A false sharing is caught.** If some dealt value does not lie on a polynomial of degree `f` over the parties `H`, then all `R`
scores of these parties lie on such polynomials with chance at most `(2/q)^R`, for any masks. With no mask and one party's
differences in place of values, the second part is the test on spares: false values pass `R` sums with the same chance. -/
def Catches : Prop := ∀ (A K : Type) [Fintype A] [Fintype K] (R : ℕ),
  (∀ (G : Setting) (H : Finset (Party G)) (m : Fin R → Party G → Fq) (u : Party G → A → K → Fq),
    (∃ a k, ¬ OnPoly H fun l => u l a k) → (unif (Fin R → (A → Fq) × (K → Fq))).toOuterMeasure
      {w | ∀ r, OnPoly H fun l => score (w r) (m r l) (u l)} ≤ (2 / q) ^ R) ∧
  ∀ u u' : A → K → Fq, u ≠ u' → (unif (Fin R → (A → Fq) × (K → Fq))).toOuterMeasure
    {w | ∀ r, score (w r) 0 u = score (w r) 0 u'} ≤ (2 / q) ^ R
/-- **An honest dealer passes.** The polynomial that it publishes, by its scores at 0 and at any `f` parties, gives each party's
own score, and the sums over spare lots yield the sum of the true values. -/
def HonestPasses : Prop := ∀ (G : Setting) E n, G.Fit E n → ∀ (A K : Type) [Fintype A] [Fintype K] (w : (A → Fq) × (K → Fq))
  (m : Fq) (mc : Fin G.f → Fq) (u : A → K → Fq) (uc : A → K → Fin G.f → Fq),
  let own (m : Party G → Fq) (l : Party G) := score w (m l) fun a k => poly (u a k) (uc a k) l
  (∀ (S : Fin G.f ↪ Party G) l, through S (score w m u) (fun k => own (poly m mc) (S k)) l = own (poly m mc) l) ∧
  Yields (own 0) (score w 0 u)

/-! ## Cut and choose -/
/-- The spares and the lots that stay. At each value `u` the lot at place `u` modulo the length of the row is spare, and the first
lot takes its place. -/
def sort : List α → List ℕ → List α × List α
  | x :: row, u :: us => let i := u % (row.length + 1); let r := sort ((x :: row).set i x).tail us
    ((x :: row).getD i x :: r.1, r.2)
  | row, _ => ([], row)
/-- **The spares.** They split the row. A dealer with `j` false lots among `n` has none among `ξ` spares with chance at most
`∏ (n - j - i)/(n - i)`, which is `C(n - j, ξ)/C(n, ξ)`, times `(1 + n/q)^ξ` for values modulo `q`. A given key lot among `n` is the kept one
with chance at most `1/n + 1/q`. -/
def Chooses : Prop :=
  (∀ (α : Type) (row : List α) (us : List ℕ), us.length ≤ row.length →
    ((sort row us).1 ++ (sort row us).2).Perm row ∧ (sort row us).1.length = us.length) ∧
  (∀ (α : Type) (row : List α) (bad : α → Bool) (ξ : ℕ), ξ ≤ row.length → let n := row.length; let j := row.countP bad
    (unif (Fin ξ → Fq)).toOuterMeasure {u | ∀ x ∈ (sort row (List.ofFn fun i => (u i).val)).1, ¬ bad x} ≤
      ((n - j).choose ξ : ℝ≥0∞) / n.choose ξ * (1 + n / q) ^ ξ) ∧
  ∀ n i : ℕ, 0 < n → (unif Fq).toOuterMeasure {u | u.val % n = i} ≤ 1 / n + 1 / q
end RangeKeys.Progress
