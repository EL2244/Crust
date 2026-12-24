import Common.Threshold.Statement.Rounds.Frost
/-! # A toy of signers with honest rejection meets the goals of blame

A lattice signer often rejects its own response, and an attempt signs only if all signers accept. So an honest rejection
looks like a refusal to sign. This file puts a rejection coin on the signer of `Rounds/Frost`. An attempt has two rounds:
the signers send tokens, then each sends a share or rejects. The coordinator makes up to `K` attempts in one session with
`T` signers, each of which rejects with chance `r`.

**Two forms.** With *excuses*, a signer commits to a coin in the first round, the coordinator adds a fresh value, and a
signer that rejects opens its coin. Nobody is framed, and a session is unexplained with chance at most
`(1 - (1 - r)^T)^K`, which is the chance that honest signers fail. With *counts*, the coin is private, and the coordinator
names each signer that rejected `m` times. Both errors are then at most `T · choose(K, m) · r^m`. Completeness needs `m` at most about
`K / T`, so this bound is small only if `r` is well below `1 / T`.

**Controls.** Blame at the first rejection frames honest signers. A coordinator that accepts each rejection and names
nobody is blocked by one cheater, and so is one that accepts excuses under a commitment that does not bind.

**Limits.** The coin does not depend on the key, the nonce or the challenge, as a lattice rejection does. A lattice signer's
excuse would open a rejected nonce beside its challenge, which tells about its share, so the form with excuses does not carry
over as it stands. The toy signs once all shares pass, so it has no rejection on the sum of the responses, for which nobody
is to blame. The small rates in `Numbers` belong to no design: at the rate of ML-DSA-65, about four rejections in five, three
signers and 300 attempts, the bound for excuses is near 1/10 and the bound for counts shows nothing. The commitment binds
perfectly, and its hiding is not used. Unforgeability is not shown. One silent signer ends a session with its name, so no
robustness is claimed. The bounds are for the last of `n` sessions, so all `n` cost a factor `n`. The bound for counts is an
upper bound: where it passes 1 it shows nothing. -/
noncomputable section
namespace Common.Threshold.Rounds.Reject
open Classical Finset Function Common Common.Threshold.Witness Frost

variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] {N : ℕ}
/-- What a signer replies: a token with a commitment to a coin, a share, a rejection with its excuse if it has one, or
nothing of use. -/
inductive Reply (F G : Type) | token (D : G × G) (U : G) | share (z : F) | reject (excuse : Option F) | idle
/-- A party's key and share, and for each open run the request, the nonces and the committed coin. -/
structure Store (F G : Type) (N : ℕ) where (key : G) (share : F) (slot : ℕ → Option (Request (types F G N) × (F × F) × F))
variable (Φ : Setting F G N) (bad : Finset F) (excuses : Bool)

/-- The scheme. The command to sign opens an attempt, and a message with all tokens and a value `v` for each party closes it.
With `excuses`, a signer rejects if its committed coin plus its `v` lies in `bad`, and opens the coin. Without, it rejects if
a fresh private coin lies in `bad`, and shows nothing. -/
abbrev scheme : Scheme (types F G N) (Hash F G N) fun _ => F where
  In := (Fin N → G × G) × (Fin N → F)
  Out := Reply F G
  State := Store F G N
  Coins := (F × F) × F
  setup := (fun p => ((p.eval 0 • Φ.b, fun j => p.eval (Φ.point j) • Φ.b),
    fun j => ⟨p.eval 0 • Φ.b, p.eval (Φ.point j), fun _ => none⟩, ())) <$> sample Φ.deal
  card _ i := i
  given pub h := h = Φ.holding pub.1
  coins := Φ.nonces.bind fun n => (unif F).map (n, ·)
  step i run x n s := match x, s.slot run with
    | .inl (.sign r), _ => pure <| if r.share = Φ.holding s.key ∧ i ∈ r.signers then
        ((.token (Φ.token n.1) (n.2 • Φ.b), []), { s with slot := update s.slot run (some (r, n)) }) else ((.idle, []), s)
    | .inr y, some (r, d, u) =>
      let s' := { s with slot := update s.slot run none }; let r := { r with aux := y.1 }
      if y.1 i ≠ Φ.token d then pure ((.idle, []), s')
      else if (if excuses then u + y.2 i else n.2) ∈ bad then pure ((.reject (if excuses then some u else none), []), s')
      else (fun x => ((.share (d.1 + x.1 i * d.2 + Φ.weight r i * x.2.2 * s.share), [.release ()]), s')) <$>
        onOracles (challenge r)
    | _, _ => pure ((.idle, []), s)
  ideal _ _ x _ := x.elim
  verify _ X m s := (fun c => s.2 • Φ.b = s.1 + c • X) <$> call (Sum.inr (s.1, X, m))

abbrev Lead := Prog (Act (scheme Φ bad excuses)) Act.Reply
/-- One round: the input `x` goes to each party of `Q` in the run `run`. -/
def round (Q : Finset (Fin N)) (run : ℕ) (x : Command (types F G N) ⊕ (scheme Φ bad excuses).In) :
    Lead Φ bad excuses (Fin N → Option (Reply F G)) :=
  call (Act.round (S := scheme Φ bad excuses) fun c : Fin N => if c ∈ Q then some (run, x) else none)
def tokenOf : Option (Reply F G) → Option ((G × G) × G) | some (.token D U) => some (D, U) | _ => none
def shareOf : Option (Reply F G) → F | some (.share z) => z | _ => 0
/-- The reply is a rejection that the coordinator accepts: one with a true excuse, or any if there are no excuses. -/
def Excused (U : G) (v : F) : Option (Reply F G) → Prop
  | some (.reject e) => excuses → ∃ u ∈ e, u • Φ.b = U ∧ u + v ∈ bad
  | _ => False
/-- How an attempt ends, on the commitments `U`, the values `v`, the replies `o` and the challenge `x`. A signer whose reply is
neither an accepted rejection nor a share that passes is named. If there is none, the attempt signs or was rejected. -/
def outcome (pub : G × (Fin N → G)) (r : Request (types F G N)) (U : Fin N → G) (v : Fin N → F) (o : Fin N → Option (Reply F G))
    (x : (Fin N → F) × G × F) : Verdict (types F G N) ⊕ Finset (Fin N) :=
  let out := {c ∈ r.signers | Excused Φ bad excuses (U c) (v c) (o c)}
  let wrong := {c ∈ r.signers \ out | ¬ ∃ z, o c = some (.share z) ∧ Φ.Passes r x c (pub.2 c) z}
  if wrong ≠ ∅ then .inl { found := silent {c ∈ wrong | o c = none} ++ guilty {c ∈ wrong | o c ≠ none} }
  else if out = ∅ then .inl { sig := some (x.2.1, ∑ c ∈ r.signers, shareOf (o c)) } else .inr out
/-- One attempt in the run `run`. It ends the session with a verdict, or gives the signers that rejected. -/
def attempt (pub : G × (Fin N → G)) (r : Request (types F G N)) (run : ℕ) :
    Lead Φ bad excuses (Verdict (types F G N) ⊕ Finset (Fin N)) := do
  let o ← round Φ bad excuses r.signers run (.inl (.sign r))
  if ∃ c ∈ r.signers, tokenOf (o c) = none then return .inl { found := silent {c ∈ r.signers | tokenOf (o c) = none} }
  let D c := (tokenOf (o c)).getD 0; let r' := { r with aux := fun c => (D c).1 }
  let v ← sample (unif (Fin N → F))
  let o' ← round Φ bad excuses r.signers run (.inr (r'.aux, v))
  outcome Φ bad excuses pub r' (fun c => (D c).2) v o' <$> (challenge r').via fun x => call (Act.oracle x)
/-- At most `a` more attempts, from the run number `k` on. `past` lists the signers that rejected in each earlier attempt, and
`name` says whom to name as guilty once all attempts are rejected. -/
def attempts (name : List (Finset (Fin N)) → Finset (Fin N)) (pub : G × (Fin N → G)) (s : ℕ) (r : Request (types F G N)) :
    ℕ → ℕ → List (Finset (Fin N)) → Lead Φ bad excuses (Verdict (types F G N) × ℕ)
  | 0, k, past => pure ({ found := guilty (name past) }, k)
  | a + 1, k, past => do
    match ← attempt Φ bad excuses pub r (Nat.pair s k) with
    | .inl v => pure (v, k + 1)
    | .inr out => attempts name pub s r a (k + 1) (out :: past)
/-- The coordinator takes `T` signers from the pool and makes at most `K` attempts. It counts its runs. If the task names
another holding than the dealt one, nobody holds it, and the pool counts as silent. -/
abbrev coordinator (K : ℕ) (name : List (Finset (Fin N)) → Finset (Fin N)) : Coordinator (scheme Φ bad excuses) where
  Mem := ℕ
  fresh := 0
  lead pub s t k := match t with
    | .sign h P m => if h ≠ Φ.holding pub.1 then pure ({ found := silent P }, k) else if #P < Φ.T then pure ({}, k) else
      attempts Φ bad excuses name pub s ⟨h, (P.toList.take Φ.T).toFinset, m, 0⟩ K k []
    | _ => pure ({}, k)
/-- Names nobody. -/
def nobody (_ : List (Finset (Fin N))) : Finset (Fin N) := ∅
/-- Names each party that rejected in `m` attempts or more. -/
def often (m : ℕ) (past : List (Finset (Fin N))) : Finset (Fin N) := {c | m ≤ past.countP (c ∈ ·)}
/-- Adaptive corruption of `T - 1` parties, with any rule on steps in runs of coordinators other than `s`. -/
def model (s : ℕ) (rule : Log (scheme Φ bad excuses) → Fin N → ℕ → Command (types F G N) ⊕ (scheme Φ bad excuses).In → Prop) :
    Model (scheme Φ bad excuses) :=
  { Model.adaptive (fun c => c.T - 1) with allows w i run x := run.unpair.1 = s ∨ rule w i run x }
/-- The chance that one signer rejects. -/
def rate : ℝ := #bad / Fintype.card F
/-- The commitment to a coin binds. -/
def Binds : Prop := Injective fun u : F => u • Φ.b
/-- The rule by which cheaters pick tasks to sign under the dealt key with the pool `P`, for messages by any rule. -/
def signing (P : Finset (Fin N)) (msg : G × (Fin N → G) → List (Record (scheme Φ bad excuses)) → ℕ) (pub : G × (Fin N → G))
    (l : List (Record (scheme Φ bad excuses))) : Task (types F G N) := .sign (Φ.holding pub.1) P (msg pub l)
/-- The replies, with a share of party `j` turned into a rejection with the excuse `e`. -/
def turned (j : Fin N) (e : Option F) (o : Fin N → Option (Reply F G)) : Fin N → Option (Reply F G) :=
  update o j ((o j).map fun | .share _ => .reject e | o => o)
/-- A cheater that runs the code of the corrupt parties honestly, but turns each share of party `j` into a rejection. As its
excuse it shows the coin that adds up to `a` with the value `v` of the request. -/
def refuser (j : Fin N) (a : F) (name : ℕ) (P : Finset (Fin N))
    (msg : G × (Fin N → G) → List (Record (scheme Φ bad excuses)) → ℕ) : Cheaters (scheme Φ bad excuses) :=
  { obedient name (signing Φ bad excuses P msg) with
    answer := fun ask b => (fun y => (turned j ((ask j).bind fun x => x.2.getRight?.map fun v => a - v.2 j) y.1, y.2)) <$>
      (obedient name (signing Φ bad excuses P msg)).answer ask b }

/-! ## Claims -/
/-- The claims range over all finite fields, modules, settings and sets of rejecting coins. -/
def All (P : ∀ (F G : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] (N : ℕ), Setting F G N → Finset F → Prop) : Prop :=
  ∀ (F G : Type) [Field F] [Fintype F] [AddCommGroup G] [Module F G] (N : ℕ) (Φ : Setting F G N) (bad : Finset F), P F G N Φ bad
/-- The chance that each of `K` attempts of `T` signers has a rejection. -/
def allRejected (r : ℝ) (T K : ℕ) : ℝ := (1 - (1 - r) ^ T) ^ K
/-- A bound on the chance that one of `T` honest signers rejects in `m` of `K` attempts. -/
def oftenRejects (r : ℝ) (T K m : ℕ) : ℝ := T * K.choose m * r ^ m

/-- **Excuses that can be checked.** No cheaters frame a party. If the commitment to the coin binds, they leave a session
unexplained only as often as all `K` attempts of honest signers are rejected, since `v` is drawn after the coins are fixed. -/
def ExcusesBlame : Prop := All fun _ _ _ _ _ _ _ Φ bad => ∀ K rule (B : Cheaters (scheme Φ bad true)) C n,
  let L := coordinator Φ bad true K nobody; let M := model Φ bad true B.name rule
  FixedAndRandom fun E => L.adv B M E C n (L.framed M 1) = 0 ∧
    (Binds Φ → L.adv B M E C n (L.unexplained M {} 1) ≤ allRejected (rate bad) Φ.T K)
/-- **Counted rejections.** With no excuses, the coordinator names each signer that rejected `m` times. It frames a party
only if an honest signer rejects that often. If `T (m - 1) < K`, some signer has rejected `m` times once all attempts are
rejected, so a session is unexplained only in the same event. -/
def CountsBlame : Prop := All fun _ _ _ _ _ _ _ Φ bad => ∀ K m rule (B : Cheaters (scheme Φ bad false)) C n, 0 < m →
  let L := coordinator Φ bad false K (often m); let M := model Φ bad false B.name rule
  FixedAndRandom fun E => L.adv B M E C n (L.framed M 1) ≤ oftenRejects (rate bad) Φ.T K m ∧
    (Φ.T * (m - 1) < K → L.adv B M E C n (L.unexplained M {} 1) ≤ oftenRejects (rate bad) Φ.T K m)
/-- **Both in the form of a claim**, with no rule on steps. So the committee can meet the need, no request is refused and no
key is announced. -/
def InForm : Prop := All fun _ _ _ _ _ _ _ Φ bad => ∀ K keep,
  (Binds Φ → let L := coordinator Φ bad true K nobody; let M : Model (scheme Φ bad true) := .adaptive fun c => c.T - 1
    FixedAndRandom fun E => L.Claims M keep E [.framed 1, .unexplained {} 1] fun _ _ _ => allRejected (rate bad) Φ.T K) ∧
  ∀ m, 0 < m → Φ.T * (m - 1) < K →
    let L := coordinator Φ bad false K (often m); let M : Model (scheme Φ bad false) := .adaptive fun c => c.T - 1
    FixedAndRandom fun E => L.Claims M keep E [.framed 1, .unexplained {} 1] fun _ _ _ => oftenRejects (rate bad) Φ.T K m
/-- **Rounds.** A session takes at most two rounds for each attempt. -/
def TwoRoundsEach : Prop := All fun _ _ _ _ _ _ _ Φ bad => ∀ excuses K name pub s t k,
  ((coordinator Φ bad excuses K name).lead pub s t k).Calls Act.isRound (2 * K)
/-- **The sessions sign.** In both forms, beside fewer than `T` corrupt parties that run their code honestly, `n + 1` sessions
have no finding and the last one signs, unless all `K` attempts of one of them are rejected. -/
def Serves : Prop := All fun _ _ _ _ _ _ N Φ bad => ∀ excuses K name rule s msg C n, #C < Φ.T → Φ.T ≤ N →
  let L := coordinator Φ bad excuses K name; let M := model Φ bad excuses s rule
  FixedAndRandom fun E => 1 - (n + 1) * allRejected (rate bad) Φ.T K ≤
    L.adv (obedient s (signing Φ bad excuses univ msg)) M E C (n + 1) (L.served M {})
/-- **A control.** With nobody corrupt, a coordinator that blames at the first rejection frames a party as often as an
attempt of honest signers is rejected, which is at least the chance that one signer rejects. -/
def FirstRejectionFrames : Prop := All fun _ _ _ _ _ _ _ Φ bad => ∀ rule s P msg n, 0 < Φ.T → Φ.T ≤ #P →
  let L := coordinator Φ bad false 1 (often 1); let M := model Φ bad false s rule
  rate bad ≤ allRejected (rate bad) Φ.T 1 ∧ FixedAndRandom fun E =>
    allRejected (rate bad) Φ.T 1 ≤ L.adv (obedient s (signing Φ bad false P msg)) M E ∅ (n + 1) (L.framed M 1)
/-- **A control.** A coordinator that accepts each rejection and names nobody leaves its session unexplained with chance 1,
beside one corrupt signer that always rejects, for any number of attempts. -/
def NamelessLoses : Prop := All fun _ _ _ _ _ _ _ Φ bad => ∀ K rule s P msg j a n k, #P = Φ.T → 1 < Φ.T → j ∈ P →
  let L := coordinator Φ bad false K nobody; let M := model Φ bad false s rule
  FixedAndRandom fun E => L.adv (refuser Φ bad false j a s P msg) M E {j} (n + 1) (L.unexplained M {} k) = 1
/-- **A control.** Excuses need a commitment that binds. If the generator is 0, each coin opens each commitment, and one
corrupt signer excuses itself in each attempt. -/
def LooseExcusesLose : Prop := All fun _ _ _ _ _ _ _ Φ bad => ∀ K rule s P msg j a n k, #P = Φ.T → 1 < Φ.T → j ∈ P → Φ.b = 0 →
  a ∈ bad → let L := coordinator Φ bad true K nobody; let M := model Φ bad true s rule
  FixedAndRandom fun E => L.adv (refuser Φ bad true j a s P msg) M E {j} (n + 1) (L.unexplained M {} k) = 1
/-- **Numbers** at three signers and 300 attempts, where `m = 100` is the largest count that some signer must reach. If a signer
rejects with chance 1/16, the bound for counts is below `2^-127`. At chance 1/4 it passes 1, while the bound for excuses is
below `2^-237`. The bound for counts passes 1 at chance 1/6 already. At chance 4/5, near the rate of ML-DSA-65, the bound for
excuses lies between 1/12 and 1/11. -/
def Numbers : Prop := 3 * (100 - 1) < 300 ∧ ¬ 3 * (101 - 1) < 300 ∧ oftenRejects (1 / 16) 3 300 100 < 1 / 2 ^ 127 ∧
  1 < oftenRejects (1 / 4) 3 300 100 ∧ allRejected (1 / 4) 3 300 < 1 / 2 ^ 237 ∧ 1 < oftenRejects (1 / 6) 3 300 100 ∧
  1 / 12 < allRejected (4 / 5) 3 300 ∧ allRejected (4 / 5) 3 300 < 1 / 11
/-- The premises can be met: at 2 of 3 over the field of five elements, the commitment binds and a signer rejects with
chance 1/5. -/
def PremisesMet : Prop := ∃ (_ : Fact (Nat.Prime 5)) (Φ : Setting (ZMod 5) (ZMod 5) 3) (bad : Finset (ZMod 5)),
  Φ.T = 2 ∧ Binds Φ ∧ rate bad = 1 / 5
end Common.Threshold.Rounds.Reject
