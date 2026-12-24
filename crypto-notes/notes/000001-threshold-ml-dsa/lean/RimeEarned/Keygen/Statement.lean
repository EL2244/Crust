import RimeEarned.Statement.NoCheck
import RimeCapped.Statement.Keygen.Claim
/-! # Earned responses for one signer set, with key generation on messages

The game, the premises, the terms and the reductions are those of RimeCapped/Statement/Keygen, which is read first. Only the signing form is new: a signing process runs
the party of Statement/Game, and the names of callers are strings. No honest party keeps or tests a count of attempts or responses. The game still caps the runs of
key generation at Q_run and Q_g, a duty of the host, and the bound sums over Q_g. A win at the party i reads the counts of i under the forged key alone: it holds only
on runs with at most cp copied credits and at most Q_a opened attempts there, which no party enforces and which need no approval (Counts and Rationed below). The price
carries the remarks on no credit and on a copied credit.

*The bound* rests on the identity scheme, IND-CCA, F, MLWE (ML-DSA-65's own on stock pieces, an assumption of its own on grid pieces, rung 3) and SelfTargetMSIS.
By ToIdealKey and Hosts the solver of the last makes at most stageCalls + 2 cap (N + 4) + Q_a + 3 calls of H. These limits of the base carry over: static corruption,
classical calls, typed random oracles, uniform and unseen bytes, whole steps, samplers with a stated law, one row for each description, no copy of a state, and work
that is not counted. So do four checks on zero outputs that the specification lacks, Q_g for one fixed honest party and T² Q_run terms of IND-CCA in each run. Claim there
lists the rest, which hold here but for its true books and its figure.

*What the types give.* One record for each group identifier and party serves all processes of the party. So a credit serves one key, a state lies in one place, and
test and charge are one act across processes. Recover reads and writes no record, so no credit is loaded and a second Recover resets nothing. A name may go on in
another process of its party. We argue, with no claim, that this only helps the adversary, since a real caller takes the name of its process and account.

*Left out,* beside what Statement.lean lists: the suite byte and labels of this form, adaptive corruption and any signer set. No row has a figure, no witness takes
stock pieces, and no witness recovers, opens or signs under a generated key. -/
noncomputable section
namespace RimeEarned.Keys
open Classical Finset Function Common Shared.Games RimeCapped
open RimeCapped.Keygen RimeCapped.Keygen.Hops
variable {ρ : Row} (pr : Price) (S : Samplers ρ) (W : World ρ.T) (D : Draws ρ)

/-! ## The signing form and the wins -/
abbrev form : Signer (setting S W) where
  P := Cell ρ
  A := Cell.Ans D
  law := Cell.law D
  Req := Request ρ Bytes
  Rep := Request.Reply D
  Record := RimeCapped.State ρ × Purse ρ.K Bytes
  empty := RimeEarned.start
  step g a m s := (party pr D a.i (g.rho, g.A) (a.E (rest S W a.i)) m ({ s.1 with key := g.key, gid := g.gid }, s.2)).via (reach S W D)
/-- At most Q_a attempts passed Open, and at most cp credits were copied. -/
def Kept (cp : ℕ) (v : RimeCapped.State ρ × Purse ρ.K Bytes) : Prop := v.1.books.att ≤ ρ.Qa ∧ v.2.copies ≤ cp
/-- The two wins at the party i. -/
def wonAt (cp : ℕ) (w : RimeCapped.Win) (i : Fin ρ.T) : Keygen.Win (form pr S W D) := fun l msg input =>
  Kept cp (l i) ∧ if w = .approval then msg ∉ (l i).1.approved else input ∉ (l i).1.flagged
/-- Rime's weak win, with the counts read at the party i. -/
def weakAt (cp : ℕ) (i : Fin ρ.T) : Keygen.Win (form pr S W D) := fun l msg _ => Kept cp (l i) ∧ ∀ j ∉ W.C, msg ∉ (l j).1.approved
/-- A win at some honest party, with the counts read at this party. -/
def wonAtSome (cp : ℕ) (w : RimeCapped.Win) : Keygen.Win (form pr S W D) := fun l msg input => ∃ i ∉ W.C, wonAt pr S W D cp w i l msg input

/-! ## The layer to the game with an ideal key

It is the layer of the base, with the caller [] on calls of the hashes, deal and name. The other honest parties run inside it. -/
namespace Layer
variable (i : Fin ρ.T)
abbrev Code := Prog (Request ρ Bytes ⊕ Dealt.Ora (form pr S W D)) (Two (Request.Reply D) Dealt.Ora.Ans)
def down (m : Request ρ Bytes) : Code pr S W D (m.Reply D) := call (Sum.inl m)
def route : (z : Dealt.Ora (form pr S W D)) → Code pr S W D z.Ans
  | .s c => down pr S W D (.base [] (.ask c)) | .f y => down pr S W D (.base [] (.hash y)) | z => call (Sum.inr z)
abbrev State := Dealt.State (form pr S W D) × Tried (setting S W)
def inside (x : Dealt.Call (form pr S W D)) (s : State pr S W D) : Code pr S W D (x.Reply × State pr S W D) :=
  (fun r => (r.1, r.2, s.2)) <$> (Dealt.answer (rest S W i) x s.1).via (route pr S W D)
def host : (x : Dealt.Call (form pr S W D)) → State pr S W D → Code pr S W D (x.Reply × State pr S W D)
  | .tries, s => pure (if s.1.star = none then (some s.2, { s.1 with star := some (some (s.2, 0)) }, s.2) else (none, s))
  | .deal img, s => if s.1.star.isSome ∧ s.1.img = none then
      (fun t => (t, { s.1 with img := some (update img (rest S W i) (t.getD 0)) }, s.2)) <$>
        down pr S W D (.base [] (.deal (∑ C with C ≠ rest S W i, img C)))
    else pure (none, s)
  | .load j E k, s => if j = i then pure (if s.1.img.isSome ∧ s.1.shares i = none then
      (true, { s.1 with shares := update s.1.shares i (some (E, k)) }, s.2) else (false, s)) else inside pr S W D i (.load j E k) s
  | .name gid vs, s => do
    let r ← inside pr S W D i (.name gid vs) s
    if r.2.1.group.isSome then down pr S W D (.base [] (.name gid))
    pure r
  | .request j m, s => if j = i then (if s.1.group.isSome then (fun r => (some r, s)) <$> down pr S W D m else pure (none, s))
    else inside pr S W D i (.request j m) s
  | x, s => inside pr S W D i x s
end Layer
def toIdeal (i : Fin ρ.T) : Layer (Dealt.Input (setting S W)) (Dealt.Call.Reply (T := form pr S W D)) Dealt.Output
    ((Rho × Mat) × List ρ.Samples) (Request.Reply (U := Bytes) D) RimeCapped.Forgery where
  σ := Layer.State pr S W D
  Z := Dealt.Ora (form pr S W D)
  V := Dealt.Ora.Ans
  ν := Dealt.Ora.law
  first x := (fun ks => ((x.1.1, x.1.2, fun j => (W.identity.gen (ks j)).1),
    ⟨x.1.1, x.1.2, ks, none, none, fun _ => none, false, none, fun _ => (form pr S W D).empty⟩, .ofNat _ (x.2.length - 1), x.2)) <$>
    sample (unif (Fin ρ.T → Key))
  host := Layer.host pr S W D i
  last o _ := pure (format o.1 o.2.1, (Strong.sigDecode o.2.2).getD ⟨[], 0, fun _ => false⟩)

/-! ## The reductions and the bound, for the hidden piece of the party i and run r of the party h

They are those of the base, at this form and its wins. -/
variable {pr S W D}
def Bounded (A : Keygen.Attacker (form pr S W D)) (q N : ℕ) : Prop := (∀ vk, Law.Calls Call.isOra (A vk) q) ∧ Sends Call.isOra A N
section
variable (cp : ℕ) (w : RimeCapped.Win) (i : Fin ρ.T) (r : ℕ) (A : Keygen.Attacker (form pr S W D))
def runStage := (upper (rest S W i) i (form pr S W D) r).run A
/-- The adversary of Statement/Game. -/
def stage : RimeEarned.Attacker D Bytes := (toIdeal pr S W D i).run ((bottom (form pr S W D) (rest S W i) i).run (runStage i r A))
def identityTerms : ℝ := ∑ l, euf W.identity ((toSigner W.identity l).run ((Shell.toEuf (form pr S W D)).run A))
def kemTerms : ℝ := ∑ j ∈ range (ρ.T ^ 2), ∑ l, cca W.kem ((toPair W.kem (ρ.T ^ 2) j l).run
  ((toKem (form pr S W D) (wonAt pr S W D cp w i) (rest S W i) i).run (runStage i r A)))
def prfTerms : ℝ := ∑ l, prf W.prf ((toKey W.prf l).run ((toPrf (form pr S W D) (wonAt pr S W D cp w i) (rest S W i) i).run (runStage i r A)) ())
/-- The right side, where x r bounds the game with an ideal key in run r. -/
def total (q N : ℕ) (x : ℕ → ℝ) : ℝ := let u := unit W q N
  ρ.T * u + u ^ 2 + identityTerms A + ∑ r ∈ range W.qG,
    ((ρ.T + 2) * u + (ρ.T + 1) ^ 3 * u ^ 2 + kemTerms cp w i r A + prfTerms cp w i r A + x r)
/-- The right side with the bound of Theorem 1 in each run, where key gives the term of MLWE. -/
def full (κ : Choice) (key : Core.Caller ρ → ℝ) (q N : ℕ) : ℝ := total cp w i A q N fun r => let B := front D i (toCounts pr D (stage i r A))
  bound κ D w (stageCalls ρ q N) (pr.cap * (N + 4)) (key B) (Common.World.rom.stmsis65 (toTarget D B))
end

/-! ## The claims -/
def isOpen : Call (form pr S W D) → Bool | .request _ m => m.isOpen | _ => false
def isCopy : Call (form pr S W D) → Bool | .request _ m => m.isCopy | _ => false
/-- **The counting lemma under each identifier at each party,** from empty records, against any caller and on any answers of the oracles. -/
def Counts : Prop := ∀ (ρ : Row) pr S W (D : Draws ρ) (B : Prog (Call (form pr S W D)) Call.Reply (Keygen.Forgery (setting S W))) (s : Keygen.State (form pr S W D)),
  s.records = (fun _ => RimeEarned.start) → Leaves (fun r => ∀ k, let v := r.2.records k
    pr.D * v.1.books.res ≤ v.1.books.att + v.2.copies * pr.C ∧ v.1.books.res ≤ pr.cap * (v.1.books.att / ρ.K)) (B.serve Keygen.answer s)
/-- **A rationed adversary keeps the counts.** It sends at most o requests for Open and cp copies, over all parties and identifiers. Plain uses this. -/
def Rationed : Prop := ∀ (ρ : Row) pr S W (D : Draws ρ) (B : Prog (Call (form pr S W D)) Call.Reply (Keygen.Forgery (setting S W))) (s : Keygen.State (form pr S W D))
  o cp, s.records = (fun _ => RimeEarned.start) → Law.Calls isOpen B o → Law.Calls isCopy B cp → ∀ (σ : Type) oracles (t : σ),
    ∀ r ∈ (lawWith oracles (B.serve Keygen.answer s) t).support, ∀ k, (r.1.2.records k).1.books.att ≤ ρ.K * o ∧ (r.1.2.records k).2.copies ≤ cp
/-- **From key generation to the ideal key,** for any price and any row with at most 2^30 samples in a key check. -/
def ToIdealKey : Prop := ∀ (ρ : Row) pr cp S W (D : Draws ρ), Premises S W D → ∀ i ∉ W.C, ∀ w (A : Keygen.Attacker (form pr S W D)) q N, Bounded A q N →
  (game _ (wonAt pr S W D cp w i)).chance A ≤ total cp w i A q N (fun r => RimeEarned.chance pr D i cp w (stage i r A)) ∧
    ∀ r, RimeEarned.Counted D (stage i r A) (stageCalls ρ q N) (N + 4)
/-- **Theorem 1 and Corollary 1,** under static corruption. A win at an honest party and the weak win have the bound at this party, and a win at some honest party has
the sum over the honest parties. The term of MLWE is that of the base, or on grid pieces that from continuous errors. -/
def WithKeys : Prop := ∀ ρ κ, RimeCapped.Fit ρ κ → ∀ pr cp, Earned ρ pr cp → ∀ D : Draws ρ, D.Near κ → ∀ S W, Premises S W D →
  ∀ (A : Keygen.Attacker (form pr S W D)) q N, Bounded A q N → ∀ key : RimeCapped.Win → Core.Caller ρ → ℝ,
    key = keyTerm D ∨ (¬ ρ.stock ∧ key = fun w B => (1 + 1 / 2 ^ 14) * continuousTerm D w B) →
    (∀ w, ∀ i ∉ W.C, (game _ (wonAt pr S W D cp w i)).chance A ≤ full cp w i A κ (key w) q N) ∧
    (∀ i ∉ W.C, (game _ (weakAt pr S W D cp i)).chance A ≤ full cp .approval i A κ (key .approval) q N) ∧
    ∀ w, (game _ (wonAtSome pr S W D cp w)).chance A ≤ ∑ i ∈ univ \ W.C, full cp w i A κ (key w) q N
/-- The two wins at the party i with no condition on counts. -/
def plainAt (pr : Price) (S : Samplers ρ) (W : World ρ.T) (D : Draws ρ) (w : RimeCapped.Win) (i : Fin ρ.T) : Keygen.Win (form pr S W D) := fun l msg input =>
  if w = .approval then msg ∉ (l i).1.approved else input ∉ (l i).1.flagged
/-- **For a rationed adversary the condition is idle.** With K o ≤ Q_a, a win with no condition on counts is no more likely than the win that the bounds read.
No party enforces o or cp, and Open needs no approval. The weak win and the win at some party are not covered. -/
def Plain : Prop := ∀ (ρ : Row) pr cp S W (D : Draws ρ) w i (A : Keygen.Attacker (form pr S W D)) o, (∀ vk, Law.Calls isOpen (A vk) o) →
  (∀ vk, Law.Calls isCopy (A vk) cp) → ρ.K * o ≤ ρ.Qa → (game _ (plainAt pr S W D w i)).chance A ≤ (game _ (wonAt pr S W D cp w i)).chance A
/-- **Rows with no key check,** for a win at an honest party, with the bound of NoCheck in each run and both of its endings. -/
def NoCheckWithKeys : Prop := ∀ ρ κ, Unchecked ρ → RimeCapped.Fit (RimeEarned.above ρ ρ.Z) κ → (∀ z, κ.p z = rate ρ 130 z) → ∀ pr cp, Earned ρ pr cp →
  ∀ D : Draws (RimeEarned.above ρ (cut ρ 130)), D.Near κ → ∀ S W, Premises S W D → ∀ i ∉ W.C, ∀ w (A : Keygen.Attacker (form pr S W D)) q N, Bounded A q N →
    ∀ key, key = keyTerm D w ∨ (¬ ρ.stock ∧ key = fun B => (1 + 1 / 2 ^ 14) * continuousTerm D w B) →
    (game _ (wonAt pr S W D cp w i)).chance A ≤ total cp w i A q N fun r =>
      let B := front D i (toCounts pr D (stage i r A)); let n := pr.cap * (N + 4); let Qh := hashes ρ (stageCalls ρ q N) n
      onceTerm Qh n + guessTerm ρ Qh n + coreBound κ ρ w Qh (key B) (Common.World.rom.stmsis65 (toTarget D B)) / D.passRate
/-- The form meets the premises under which the base counts the calls of its reductions to the three primitives (RimeCapped.Keygen.Shapes). -/
def Fits : Prop := ∀ (ρ : Row) pr S W (D : Draws ρ), Premises S W D → ∀ i ∉ W.C, Hops.Fit (form pr S W D) (rest S W i) i (stepCalls ρ)
end RimeEarned.Keys
