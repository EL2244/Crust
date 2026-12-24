import Common.Threshold.Statement.Rounds.Votes
/-! # Blame that rests on a signature

A list of votes in which a statement names the run. An honest party signs for a run of this coordinator only the message
that the coordinator asked for. A *charge* is a signature of a party for this run on another message. Anyone may hand a
party a charge, and the party passes it on with its next vote. The coordinator checks each charge and names the signer as
guilty. One such signature is evidence to the honest coordinator alone, which knows what it asked. No judge is claimed.

This check holds only against cheaters that cannot forge. So the chance to frame a party is bounded by the advantages of a
written reduction, which runs coordinator and cheaters once, and no constant below 1 bounds it for all cheaters. If
statements do not name the run, an old vote from another coordinator's session is a valid charge, and a cheater frames a
party with no forgery.

*Limits.* All keys come from an honest set-up. Replies need not be authentic, but requests are: nobody else starts a run
under the coordinator's name, and one forged request would give a valid charge. The run number names the session, so the
claims do not hold for machines that are restored from a backup, where a run can start again. A party that signs twice is
named only if a reply brings the charge in that session (`Caught`), and silence alone explains each failure. The bounds are
for the last of `n` sessions, so all `n` cost a factor `n`. In `Meet` the reduction decides the model's rule, so its cost
includes that rule, which a reader must check. `InForm` and `Mldsa` take a model with no rule. -/
noncomputable section
namespace Common.Threshold.Rounds.Evidence
open Classical Finset Function Common Common.Threshold.Witness

variable {Q α : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R}
/-- As for the votes, but each vote in a signature comes with the name of its run. -/
abbrev types (N : ℕ) (Γ : SigScheme Q R) : Types :=
  { VoteTypes N Γ with Sig := Fin N → Option (ℕ × Γ.Sig), Aux := Unit }
/-- A charge: the accused party, a message and a signature. -/
abbrev Charge (N : ℕ) (Γ : SigScheme Q R) := Fin N × Bytes × Γ.Sig
/-- The holding names the committee of its key. -/
def Named (h : Holding (types N Γ)) : Prop := h.com = ⟨h.key.1, h.key.2, ()⟩
variable (code : ℕ × Ballot N → Bytes) (tag : ℕ → ℕ)
/-- The string that party `i` signs on a command in a run, if any. `tag` is the name of the run in the statement. -/
def job (i : Fin N) (run : ℕ) : Command (types N Γ) → Option Bytes
  | .sign r => if i ∈ r.signers ∧ Named r.share then some (code (tag run, r.share.key, r.msg)) else none
  | _ => none
/-- The scheme. A machine keeps its secret key and the last charge that it was handed. -/
abbrev scheme : Scheme (types N Γ) Q R where
  In := Charge N Γ
  Out := Option Γ.Sig × Option (Charge N Γ)
  State := Γ.SK × Option (Charge N Γ)
  setup := (fun ks => (fun i => (ks i).1, fun i => ((ks i).2, none), ())) <$> each N fun _ => Γ.keygen
  card _ i := i
  given _ h := Named h
  coins := .pure ()
  step i run x _ d := match x with
    | .inl y => match job code tag i run y with
      | some m => (fun s => (((s, d.2), [.release ()]), d)) <$> onOracles (Γ.sign d.1 m)
      | none => pure (((none, none), []), d)
    | .inr x => pure (((none, none), []), d.1, some x)
  ideal _ _ x _ := x.elim
  verify pub k m sig := do
    let ok ← each N fun c => (sig c).elim (pure False) fun v => Γ.verify (pub c) (code (v.1, k, m)) v.2
    pure (k.1 ≤ #{c ∈ k.2 | ok c})
def names (P : Finset (Fin N)) (silence : Bool) : List (Finding (types N Γ)) := P.toList.map fun c => ⟨{c}, silence⟩
/-- The coordinator asks the pool once, in its next run. It names a party with no valid vote as silent, and a party of the
pool as guilty if a reply brings its valid signature on another message for this run. `auth` says if links are authentic. -/
abbrev coordinator (auth : Prop) : Coordinator (scheme (Γ := Γ) code tag) where
  Mem := ℕ
  fresh := 0
  authentic := auth
  lead pub s t k := (·, k + 1) <$> match t with
    | .sign h P m => if Named h then do
        let run := Nat.pair s k; let P := P ∩ h.key.2
        let o ← call (Act.round (S := scheme code tag) fun c : Fin N =>
          if c ∈ P then some (run, .inl (.sign ⟨h, P, m, ()⟩)) else none)
        let vote c := (o c).bind (·.1)
        let charge c := ((o c).bind (·.2)).filter fun x => x.1 ∈ P ∧ x.2.1 ≠ m
        let check (c : Fin N) (m : Bytes) := Γ.verify (pub c) (code (tag run, h.key, m))
        let ok ← (each N fun c => (vote c).elim (pure False) (check c m)).via fun x => call (Act.oracle x)
        let bad ← (each N fun c => (charge c).elim (pure False) fun x => check x.1 x.2.1 x.2.2).via fun x => call (Act.oracle x)
        pure { sig := some fun c => if ok c then (vote c).map (tag run, ·) else none
               found := names {c ∈ P | ¬ ok c} true ++ names {j | ∃ c, bad c ∧ ∃ x ∈ charge c, x.1 = j} false }
      else pure { found := names P true }
    | _ => pure {}

/-! ## The reduction -/
variable {code tag}
/-- How the reduction answers a move. When party `j` is to sign, it calls the signing oracle. Else it answers as the game
does. It holds another secret key in the place of that of `j`, and its run is of no use once `j` is corrupted. -/
def answerAt (M : Model (scheme (Γ := Γ) code tag)) (j : Fin N) : (x : Move (scheme (Γ := Γ) code tag)) → Config (scheme (Γ := Γ) code tag) →
    Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (x.Reply × Config (scheme (Γ := Γ) code tag))
  | .step i run (.inl y), g => match job code tag i run y with
    | some m => if i = j ∧ ¬ g.log.Corrupt i ∧ M.allows g.log i run (.inl y) ∧ ∀ t, ¬ g.log.Started i run t then do
        let o := (← call (R := Two R fun _ => Option Γ.Sig) (.inr m), (g.state i).2)
        pure (some (o, [.release ()]), { g with log := g.log.add (.step i run (.inl y) o [.release ()]) })
      else beside (M.answer (.step i run (.inl y)) g)
    | none => beside (M.answer (.step i run (.inl y)) g)
  | x, g => beside (M.answer x g)
/-- The strings and signatures with which the replies of the last session charge party `j`. -/
def charges (j : Fin N) : List (Record (scheme (Γ := Γ) code tag)) → List (Bytes × Γ.Sig)
  | ⟨.sign h _ m, rs, _⟩ :: _ => rs.flatten.filterMap fun f => ((f.heard.bind (·.2)).filter fun x => x.1 = j ∧ x.2.1 ≠ m).map
      fun x => (code (tag f.input.1, h.key, x.2.1), x.2.2)
  | _ => []
/-- The reduction to EUF-CMA of `Γ` at party `j`. It draws a pair of keys for each machine, puts the challenge key in the place
of the public key of `j`, runs the adversary once, and outputs the first charge against `j` that verifies, among `N` at most. -/
def toEuf [Nonempty Γ.Sig] (M : Model (scheme (Γ := Γ) code tag)) (C : Finset (Fin N))
    (A : Adversary (scheme (Γ := Γ) code tag) (List (Record (scheme (Γ := Γ) code tag)))) (j : Fin N) :
    Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  let ks ← beside (each N fun _ => Γ.keygen)
  let pub := update (fun i => (ks i).1) j pk
  let (l, _) ← (A (pub, fun i => if i ∈ C then some ((ks i).2, none) else none)).serve (answerAt M j)
    ⟨⟨pub, C.toList.map .corrupt⟩, fun i => ((ks i).2, none), ()⟩
  let good ← beside (((charges j l).take N).mapM fun x => (fun ok : Prop => if ok then some x else none) <$> Γ.verify pk x.1 x.2)
  pure (good.reduceOption.headD ([], Classical.arbitrary _))

/-! ## Claims -/
open Votes (Open Spends)
/-- The cheaters frame a party with chance at most `e` more than the advantages of the reduction at the parties outside `C`. They
stall the session or leave a failure unexplained with chance at most `e`. -/
def Within [Nonempty Γ.Sig] (K : Coordinator (scheme (Γ := Γ) code tag)) (B : Cheaters (scheme (Γ := Γ) code tag))
    (M : Model (scheme (Γ := Γ) code tag)) (E : Env Q R) (C : Finset (Fin N)) (n : ℕ) (e : ℝ) : Prop :=
  K.adv B M E C n (K.framed M 1) ≤ ∑ j ∈ univ \ C, Γ.euf E (toEuf M C (K.beside B n) j) + e ∧
    K.adv B M E C n (K.stalled M {}) ≤ e ∧ K.adv B M E C n (K.unexplained M {} 1) ≤ e
/-- **Blame from unforgeability.** Let statements name the run, in a one-to-one code. Let a fresh key be bad with chance `ε`,
and one signature under a good key fail with chance `δ`. Then the goals are met within `N (ε + δ)` and, for framing, the
advantages of the reduction. Corruption may be adaptive, and replies need not be authentic. -/
def Meet : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) [Nonempty Γ.Sig] (code : ℕ × Ballot N → Bytes) auth
  (G : Γ.PK × Γ.SK → Prop) (ε δ : ℝ) B M C n, Injective code → DetVerifier Γ → 0 ≤ δ → Open M B.name →
  let K := coordinator (Γ := Γ) code id auth
  (∀ g, RareOutside Γ (.fixed g) G ε → SignsUnder Γ g G δ → Within K B M (.fixed g) C n (N * (ε + δ))) ∧
  ∀ [∀ x, Countable (R x)] ν s h c, Costs Γ c → RareOutside Γ (.random ν) G ε → SignsUnderRandom Γ ν G (h + c * (N + 2 * s)) δ →
    Spends (K.beside B n) s h → Within K B M (.random ν) C n (N * (ε + δ))
/-- **The same in the form of a claim**, under adaptive corruption of `T - 1` members and no rule on steps. One error bounds all
goals. In the random oracle model it is for cheaters within the counts. -/
def InForm : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) [Nonempty Γ.Sig] (code : ℕ × Ballot N → Bytes) auth
  (G : Γ.PK × Γ.SK → Prop) (ε δ : ℝ) keep, Injective code → DetVerifier Γ → 0 ≤ δ →
  let K := coordinator (Γ := Γ) code id auth; let M : Model (scheme (Γ := Γ) code id) := .adaptive fun c => c.T - 1
  let aims := [.stalled {}, .framed 1, .unexplained {} 1]
  let err E B C n := ∑ j ∈ univ \ C, Γ.euf E (toEuf M C (K.beside B n) j) + N * (ε + δ)
  (∀ g, RareOutside Γ (.fixed g) G ε → SignsUnder Γ g G δ → K.Claims M keep (.fixed g) aims (err (.fixed g))) ∧
  ∀ [∀ x, Countable (R x)] ν s h c, Costs Γ c → RareOutside Γ (.random ν) G ε → SignsUnderRandom Γ ν G (h + c * (N + 2 * s)) δ →
    K.Claims M keep (.random ν) aims fun B C n => if Spends (K.beside B n) s h then err (.random ν) B C n else 1
/-- **The cost of the reduction**: at most `q` calls of the signing oracle and `h + c (2 N + s)` calls of the other oracles. It
decides the model's rule from its own log, and no count covers that work. A session has one round. -/
def Cost : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) [Nonempty Γ.Sig] (code : ℕ × Ballot N → Bytes) tag,
  (∀ M C A j (q s h c : ℕ), Costs Γ c → Counted A q s h → ∀ pk, (toEuf (Γ := Γ) (code := code) (tag := tag) M C A j pk).Calls Sum.isRight q ∧
    (toEuf M C A j pk).Calls Sum.isLeft (h + c * (2 * N + s))) ∧
  ∀ auth pub s t k, ((coordinator (Γ := Γ) code tag auth).lead pub s t k).Calls Act.isRound 1
/-- A reply of the last session brought a valid charge against a party of the pool, and the verdict does not name it as guilty. -/
def overlooked (K : Coordinator (scheme (Γ := Γ) code tag)) (M : Model (scheme (Γ := Γ) code tag)) (s : ℕ) :=
  K.goal s M fun w r _ _ => match r.task with
    | .sign h P m => (∃ x ∈ ·, x) <$> r.frames.mapM fun f => (f.heard.bind (·.2)).elim (pure False) fun y =>
        (· ∧ Named h ∧ y.1 ∈ P ∩ h.key.2 ∧ y.2.1 ≠ m ∧ ⟨{y.1}, false⟩ ∉ r.verdict.found) <$>
          Γ.verify (w.pub y.1) (code (tag f.input.1, h.key, y.2.1)) y.2.2
    | _ => pure False
/-- **A charge that comes is acted on.** The coordinator names each party against which a reply brings a valid charge. This
restates its code. The two controls below are runs in which such a charge comes against an honest party, and no run here
names a corrupt party that signed twice. -/
def Caught : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : ℕ × Ballot N → Bytes) tag auth B M C n,
  DetVerifier Γ → Open M B.name → let K := coordinator (Γ := Γ) code tag auth
  FixedAndRandom fun E => K.adv B M E C n (overlooked K M) = 0

/-- The key of two parties that must both sign. -/
def both : Holding (types 2 Γ) := ⟨(2, univ), 2, univ, ()⟩
/-- Cheaters with the name 0 that corrupt nobody. They get a signature by `find`, hand party 0 a charge against party 1 on the
message `m'`, and then obey in a session on the message `m`. -/
def plant {code : ℕ × Ballot 2 → Bytes} (m m' : Bytes)
    (find : (Fin 2 → Γ.PK) → Prog (Move (scheme (Γ := Γ) code tag)) Move.Reply (Option Γ.Sig)) : Cheaters (scheme (Γ := Γ) code tag) :=
  { obedient 0 fun _ _ => .sign both univ m with
    pick := fun _ b => do
      if let some s ← find b.1 then discard (call (Move.step (S := scheme code tag) 0 (Nat.pair 1 1) (.inr (1, m', s))))
      pure (.sign both univ m, b.1, b.2.1, univ.toList) }
/-- **A control: no constant below 1 bounds framing.** At a fixed oracle, let each public key have a valid signature on each
string. Cheaters that search for it, with no call and one step of their own, frame party 1 on authentic links for certain. -/
def SearchFrames : Prop := ∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R) (code : ℕ × Ballot 2 → Bytes) (g : (x : Q) → R x)
  (m m' : Bytes) (found : Γ.PK → Γ.Sig), m' ≠ m → DetVerifier Γ →
  (∀ k ∈ (fixed g Γ.keygen).support, fixed g (Γ.verify k.1 (code (Nat.pair 0 0, (2, univ), m')) (found k.1)) True = 1) →
  let K := coordinator (Γ := Γ) code id True; let M := Model.static (S := scheme code id) fun c => c.T - 1
  K.adv (plant m m' fun pub => pure (some (found (pub 1)))) M (.fixed g) ∅ 1 (K.framed M 1) = 1
/-- Party 1 approves the message `m'` for another coordinator, and the cheaters keep its vote. -/
def earlier {code : ℕ × Ballot 2 → Bytes} (m' : Bytes) : Prog (Move (scheme (Γ := Γ) code tag)) Move.Reply (Option Γ.Sig) :=
  (·.bind (·.1.1)) <$> call (Move.step (S := scheme code tag) 1 (Nat.pair 1 0) (.inl (.sign ⟨both, univ, m', ()⟩)))
/-- **A control: a statement must name the session.** If statements do not name the run, cheaters with two steps of their own
and no forgery frame party 1 on authentic links, except where its one signature fails. -/
def StaleFrames : Prop := ∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R) (code : ℕ × Ballot 2 → Bytes) (g : (x : Q) → R x)
  (m m' : Bytes) (G : Γ.PK × Γ.SK → Prop) (ε δ : ℝ), m' ≠ m → DetVerifier Γ → 0 ≤ δ → RareOutside Γ (.fixed g) G ε →
  SignsUnder Γ g G δ →
  let K := coordinator (Γ := Γ) code (fun _ => 0) True; let M := Model.static (S := scheme code fun _ => 0) fun c => c.T - 1
  1 - (ε + δ) ≤ K.adv (plant m m' fun _ => earlier m') M (.fixed g) ∅ 1 (K.framed M 1)
/-- The rule picks tasks to sign by a whole committee that bears `C` and has at least `T` members. -/
def Picks (C : Finset (Fin N)) (next : (Fin N → Γ.PK) → List (Record (scheme (Γ := Γ) code tag)) → Task (types N Γ)) : Prop :=
  ∀ pub l, ∃ (k : ℕ × Finset (Fin N)) (m : Bytes), next pub l = .sign ⟨k, k.1, k.2, ()⟩ k.2 m ∧ #(k.2 ∩ C) < k.1 ∧ k.1 ≤ #k.2
/-- **The scheme signs beside obedient cheaters**, under static corruption of `T - 1` members. If the signer always signs, `n`
sessions are served for certain. If it may give up, and the rule reads only what the coordinator saw, they are served except
with chance `n N (ε + δ)`. They take at most `n N` steps and `3 c n N` oracle calls. -/
def Serve : Prop := ∀ (Q : Type) (R : Q → Type) (N : ℕ) (Γ : SigScheme Q R) (code : ℕ × Ballot N → Bytes) tag auth C name next n,
  DetVerifier Γ → 0 < n → Picks C next →
  let K := coordinator (Γ := Γ) code tag auth; let M := Model.static (S := scheme code tag) fun c => c.T - 1
  let B := obedient name next
  (∀ g, Signs Γ g → K.adv B M (.fixed g) C n (K.served M {}) = 1) ∧
  (∀ G ε δ, 0 ≤ δ → Outward (S := scheme code tag) next →
    (∀ g, RareOutside Γ (.fixed g) G ε → SignsUnder Γ g G δ → 1 - n * (N * (ε + δ)) ≤ K.adv B M (.fixed g) C n (K.served M {})) ∧
    ∀ [∀ x, Countable (R x)] ν s h c, Costs Γ c → RareOutside Γ (.random ν) G ε →
      SignsUnderRandom Γ ν G (h + c * (N + 2 * s)) δ → Spends (K.beside B n) s h →
      1 - n * (N * (ε + δ)) ≤ K.adv B M (.random ν) C n (K.served M {})) ∧
  ∀ c, Costs Γ c → Spends (K.beside B n) (n * N) (n * (3 * c * N))
/-- **The claims over ML-DSA-65** on ideal draws, in the random oracle model, with at most `p` passes of the signer's loop and
`h + (2 p + 4) (N + 2 s + 1) ≤ 2^80`. Under adaptive corruption with no rule, framing is bounded by EUF-CMA of ML-DSA-65 at the
reduction and `e = N (2^-204 + 0.98^p)`, and the other goals by `e`. Beside obedient cheaters `n` sessions are served except
with chance `n e`. At 814 passes and 100 parties `e` lies between `2^-18` and `2^-17`, since a session has one round. -/
def Mldsa : Prop := (∀ (full : Bool) (p N : ℕ) (code : ℕ × Ballot N → Bytes) auth C n (s h : ℕ),
    let K := coordinator (Γ := World.rom.mldsa full Stock.key p 55) code id auth
    let e : ℝ := N * (1 / 2 ^ 204 + 0.98 ^ p)
    h + (2 * p + 4) * (N + 2 * s + 1) ≤ 2 ^ 80 →
    (∀ B, Injective code → Spends (K.beside B n) s h → Within K B (.adaptive fun c => c.T - 1) World.rom.env C n e) ∧
    ∀ name next, 0 < n → Picks C next → Outward (S := scheme code id) next → Spends (K.beside (obedient name next) n) s h →
      let M := Model.static fun c => c.T - 1
      1 - n * e ≤ K.adv (obedient name next) M World.rom.env C n (K.served M {})) ∧
  (1 / 2 ^ 18 : ℝ) < 100 * (1 / 2 ^ 204 + 0.98 ^ 814) ∧ (100 * (1 / 2 ^ 204 + 0.98 ^ 814) : ℝ) < 1 / 2 ^ 17
/-- **The premises can be met.** A one-to-one code exists. Adaptive corruption of `T - 1` members is an open model. One toy
always signs, and under the other each string has a valid signature. Rules that pick tasks exist at 2 of 2 with one corrupt
member, and at 2 of 3 with two honest members, and a rule that reads no record reads only what the coordinator saw. -/
def Premises : Prop := (∀ N, ∃ code : ℕ × Ballot N → Bytes, Injective code) ∧
  (∀ (τ : Types) (Q : Type) (R : Q → Type) (S : Scheme τ Q R) s, Open (Model.adaptive (S := S) fun c => c.T - 1) s) ∧
  (DetVerifier alwaysSigns ∧ Signs alwaysSigns fun _ => ()) ∧
  (DetVerifier moody ∧ ∀ pk m, fixed (fun _ => ()) (moody.verify pk m m) True = 1) ∧
  (∀ code π, Votes.Picks (Γ := alwaysSigns) (code := code) (π := π) {0} ∅ fun _ _ => .sign ⟨(2, univ), 2, (univ : Finset (Fin 2)), ()⟩ univ []) ∧
  (∀ code π, Votes.Picks (Γ := moody) (code := code) (π := π) {0} {0} fun _ _ => .sign ⟨(2, univ), 2, (univ : Finset (Fin 3)), ()⟩ univ []) ∧
  (∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R) code tag, Picks (Γ := Γ) (code := code) (tag := tag) {0} fun _ _ => .sign both univ []) ∧
  ∀ (τ : Types) (Q : Type) (R : Q → Type) (S : Scheme τ Q R) (t : τ.Pub → Task τ), Outward (S := S) fun pub _ => t pub
end Common.Threshold.Rounds.Evidence
