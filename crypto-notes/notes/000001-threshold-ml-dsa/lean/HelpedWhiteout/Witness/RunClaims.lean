import HelpedWhiteout.Statement.Rows
/-! # An honest run of helped Whiteout: the claims

The responses and corrections sum to the response of one signer, an honest coordinator gets through a whole session of the game, and
what it combines passes the verifier when it is short. The stock verifier also has a limit of 55 hint bits, which steering serves. No claim
here says how often a run on the rows meets this limit or the peak test, and the setting in which a run always signs is not a secure one. -/
noncomputable section
namespace HelpedWhiteout.Wit
open Common Common.Hop Classical Finset Function
variable {G : Setting}

/-! ## Responses and corrections -/
/-- On the oracles `g` and the secrets `s`, the parties' code can answer `x` by `r`. -/
def Gives (g : (x : Point G) → x.Ans) (x : Hook G) (s : Secrets G) (r : x.Ans) : Prop := ∃ s', (r, s') ∈ (fixed g (real x s)).support
/-- **Responses and corrections sum to `c s₁ + y` modulo `p`.** Each maker `i` acts at its own time, with its own tokens. A signer's piece
`y i` lies in its token, and a helper draws its piece from its key. `z i` is a signer's response or a helper's correction. -/
def Recombines : Prop := ∀ G : Setting, G.N < G.p → 0 < G.T → ∀ (g : (x : Point G) → x.Ans) A (s₁ : Vec 5 ℤ) a key
  (tok : Party G → ℕ × Label G → Share G × Seed) (β : Shape G) (rq : Request G) sd (p : Party G → ℕ) c (y : Party G → Vec 5 ℤ)
  (z : Party G → Share G), G.T ≤ #β.S → β.S ⊆ β.M → rq.rid = β.rid → G.Peak c →
  let s i : Secrets G := ⟨A, shares (modp s₁) a, key, tok i⟩
  (∀ i ∈ β.S, (tok i (p i, rq.rid, rq.k, i)).1 = modp (y i) ∧ Gives g (.answer (p i) i β rq sd) (s i) (some (c, z i))) →
  (∀ j ∈ β.M \ β.S, (G.draw (g (.keyed (key (j, j)) (.piece (rq.rid, rq.k, j))))).1 = y j ∧ ∃ v, Gives g (.lend j β rq.k) (s j) (v, z j)) →
  ∑ i ∈ β.M, z i = modp (scale c s₁ + ∑ i ∈ β.M, y i)

/-! ## Combine -/
/-- The shift `(X^a, X^b, 0, 0, 0)`. -/
def offset (a : ZMod 512 × Fin 16) : Vec 5 ℤ := rot a.1 (Pi.single 0 1) + rot a.2.val (Pi.single 256 1)
/-- The response `z`: the centred sum `u` of responses and corrections, plus the shift that steered the lifted sum `w`. -/
def total (A : Mat) (w : Vec 6 Fq) (u : Share G) : Vec 5 ℤ := (fun i => (u i).valMinAbs) + offset (G.pick A w)
/-- The verifier's point `A z - c 2^d t₁`. -/
def point (pk : PK) (c : Challenge) (w : Vec 6 Fq) (u : Share G) : Vec 6 Fq := pk.A.app (modq (total pk.A w u)) - scale c (scaleUp pk.t1)
/-- The steered sum less the verifier's point. -/
def gap (pk : PK) (c : Challenge) (w : Vec 6 Fq) (u : Share G) : Vec 6 Fq := w + shift pk.A (G.pick pk.A w) - point pk c w u
/-- The signature from `c~`, `c`, `w` and `u`. -/
def combine (pk : PK) (ct : Bytes) (c : Challenge) (w : Vec 6 Fq) (u : Share G) : Sig :=
  ⟨ct, modq (total pk.A w u), makeHint (gap pk c w u) (point pk c w u)⟩

/-! ## The honest coordinator -/
abbrev Lead (G : Setting) := Prog (Move G) Move.Reply
/-- Sends a request to each party of `J` and collects the replies. A refusal reads as the empty reply. -/
def round (J : Finset (Party G)) (x : Party G → Lead G (Option (Reply G))) : Lead G (Party G → Reply G) :=
  each G.N fun i => if i ∈ J then (·.getD {}) <$> x i else pure {}
/-- One batch of one place for the makers `M` and the signers `S`, one session on `msg`, Close and Settle. Party `i` runs the process
`i`. The output holds the combined signature if all responses came, with no test, and no signature otherwise. -/
def honest (M S : Finset (Party G)) (msg : Bytes) : Adversary G 1 := fun I => do
  let _ ← round M fun i => call (Move.start i i)
  let _ ← round M fun i => call (Move.hello i)
  let s ← call Move.peek
  let r : Order G := ⟨M, S, 1, fun i => ((s.procs i).bind (·.nonce)).getD 0, .empty⟩
  let rid ← call (Move.ask (.order r))
  let d ← round M fun i => call (Move.deal i r false)
  let _ ← round S fun i => call (Move.admit i rid true fun j => (d j).tag i)
  let sum := ∑ j ∈ M, ((d j).place 0).2.1
  let o ← round S fun i => call (Move.reveal i msg rid 0 (fun j => ((d j).place 0).1) sum)
  let z ← round S fun i => call (Move.answer i rid 0 fun j => (o j).opening)
  let s ← call Move.peek
  let rep (j : Party G) := ((s.procs j).bind (·.held rid)).elim 0 (·.closing G.board Book.all)
  let t ← round S fun i => call (Move.close i rid)
  let _ ← round M fun i => call (Move.settle i ⟨rid, S, 1⟩ (some (S, rep)) fun j => (t j).tag i)
  let got ← row S fun j => call (Move.ask (.com (rid, 0, j) (o j).opening))
  let w := dec (sum - ∑ j ∈ S, (got j).2)
  let hash (y : Bytes) : Lead G Out := call (Move.ask (.h y))
  let x ← challengeOf hash (← digest hash (.of I.a I.t) msg) (G.steer I.a.2 w)
  let u := ∑ i ∈ S, (z i).response.getD 0 + ∑ j ∈ M \ S, ((d j).place 0).2.2
  pure (if ∀ i ∈ S, (z i).response ≠ none then ⟨msg, 1, le_rfl, fun _ => combine (.of I.a I.t) x.1 x.2 w u⟩
    else ⟨msg, 0, zero_le_one, Fin.elim0⟩)
/-- Honest makers and signers in the right numbers, and room in an empty ledger for one session. -/
def Ready (G : Setting) (M S : Finset (Party G)) : Prop :=
  (G.N < G.p ∧ G.f < G.T ∧ 1 ≤ G.most ∧ G.P ≤ (G.m - G.f) * G.B) ∧ #M = G.m ∧ G.T ≤ #S ∧ S ⊆ M ∧ Disjoint M G.C
/-- One request is complete and the premise on disks holds. All signers answer the request with the load of a challenge `c`, which is 0 only above
the peak. All responses come, and so a signature, exactly if `c` passes the peak test, and the verifier reads the request's `μ` and this `c`
from it. Each maker's ledger ends with that load, rounded up, and no ledger holds an open triple. -/
def Played (M S : Finset (Party G)) : Event G 1 := fun f _ read s => ∃ rq, ∃ c ∈ Set.range sampleInBall,
  complete s f.msg = {rq} ∧ Premise s ∧ (∀ i ∈ S, .answered i rq (G.load c) ∈ s.log) ∧ (f.n = 1 ↔ G.Peak c) ∧
  (∀ k, (read k).1 = rq.rest.1 ∧ (read k).2.2 = c) ∧
  ∀ i, (s.disk i).head? = some ⟨if i ∈ M then fun j => 2 ^ 16 * (G.load c j ⌈/⌉ 2 ^ 16) else 0, ∅⟩
/-- **The game can be played.** The honest run plays through with probability 1 in each setting that is ready. Each row is ready for all honest
sets of the right sizes, and so is the row for 2 of 3. -/
def Plays : Prop :=
  (∀ (G : Setting) M S msg, Ready G M S → odds (honest M S msg) (Played M S) = 1) ∧
  (∀ N T f m most C pick (M S : Finset (Fin N)), f < T → N ≤ 128 → 2 ≤ m → m ≤ 100 → 1 ≤ most →
    #M = m → T ≤ #S → S ⊆ M → Disjoint M C → Ready (Rows.setting N T f m most C pick) M S) ∧
  ∀ most pick, 1 ≤ most → Ready (Rows.setting 3 2 1 3 most ∅ pick) univ ({0, 1} : Finset (Fin 3))

/-! ## The verifier -/
/-- If `z` is short and the gap is under `γ₂`, the combined signature passes the verifier without its limit on hint bits, and with at most 55 of
them it passes the stock verifier. -/
def Passes : Prop := ∀ (G : Setting) (H : Bytes → Out) (pk : PK) (msg : Bytes) (w : Vec 6 Fq) (u : Share G),
  let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ msg)) ++ w1Encode (G.steer pk.A w)))
  let c := sampleInBall (H ct)
  size (total pk.A w u) < 524288 - 196 → size (centred (gap pk c w u)) < 261888 →
  verify (fun x => (pure (H x) : Closed Out)) pk msg (combine pk ct c w u) = pure True ∧
    (weight (combine pk ct c w u).h ≤ 55 → accepts (fun x => (pure (H x) : Closed Out)) 55 pk msg (combine pk ct c w u) = pure True)
/-- With the sums that honest parties give, and `c s₁ + y` within `p/2`, the response is `c s₁ + y` plus the shift. The gap is then the error
of rounding plus `c s₂ + y' - c t₀`, and that error is at most `m q/2^(b + 1) + 1/2`. -/
def Gaps : Prop := ∀ (G : Setting) (a : Rho × Mat) (s : Pair) (c : Challenge) (M : Finset (Party G)) (y : Party G → Pair),
  let Y := ∑ i ∈ M, y i
  let t := image a.2 s
  let w := dec (∑ i ∈ M, enc G.b (image a.2 (y i)))
  let u : Share G := modp (scale c s.1 + Y.1)
  2 * size (scale c s.1 + Y.1) < G.p →
  total a.2 w u = scale c s.1 + Y.1 + offset (G.pick a.2 w) ∧
  a.2.app (modq (total a.2 w u)) - scale c t = image a.2 Y + shift a.2 (G.pick a.2 w) - modq (scale c s.2 + Y.2) ∧
  gap (.of a t) c w u = w - image a.2 Y + modq (scale c s.2 + Y.2 - scale c (low t)) ∧
  2 ^ (G.b + 1) * size (centred (w - image a.2 Y)) ≤ #M * q + 2 ^ G.b
/-- The key lies within `η` and each piece within `γ`, and these are so small that no test can fail: `61184 = γ₂ - 49 · 2^12`. -/
def Small (G : Setting) (η γ : ℕ) : Prop :=
  (∀ s ∈ G.key.support, size s.1 ≤ η ∧ size s.2 ≤ η) ∧ (∀ v, size (G.draw v).1 ≤ γ ∧ size (G.draw v).2 ≤ γ) ∧
  2 * (49 * η + G.m * γ) < G.p ∧ 2 ^ (G.b + 1) * (49 * η + G.m * γ) + G.m * q + 2 ^ G.b < 2 ^ (G.b + 1) * 61184
/-- Two of three with three makers, the stock key, one byte for each coefficient of a piece, and a peak that each challenge passes. -/
def narrow (pick : Mat → Vec 6 Fq → ZMod 512 × Fin 16) : Setting := { Rows.setting 3 2 1 3 1 ∅ pick with
  P := 2402, key := Stock.key, coins := 5 * 256 + 6 * 256, draw v := (fun i => (v (.castAdd _ i)).val, fun i => (v (.natAdd _ i)).val) }
/-- In the game, with draws that small, each signature of the honest run passes the verifier without its limit on hint bits, and one comes if the peak is 2,402 or more. The setting
`narrow` is ready and small with two signers and one helper. The pieces of the rows are wider and their peak is lower, so there a test can fail. -/
def Completes : Prop :=
  (∀ (G : Setting) M S msg η γ, Ready G M S → Small G η γ →
    odds (honest M S msg) (fun f ok read s => Played M S f ok read s ∧ ok ∧ (2402 ≤ G.P → f.n = 1)) = 1) ∧
  ∀ pick, Ready (narrow pick) univ ({0, 1} : Finset (Fin 3)) ∧ Small (narrow pick) 4 255
/-- **The protocol signs,** up to the limit on hint bits. -/
def Signs : Prop := Passes ∧ Gaps ∧ Completes
end HelpedWhiteout.Wit
