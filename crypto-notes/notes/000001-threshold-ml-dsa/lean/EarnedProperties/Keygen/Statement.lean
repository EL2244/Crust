import RimeEarned.Keygen.Statement
/-! # Adaptive corruption for one signer set, with key generation on messages

This is Theorem A1 of proofs/rime-earned-properties.md in kind 1, over the static game of RimeEarned/Keygen/Statement, which is read first. All T parties sign. Each starts honest on a seed
of its own and runs the code of RimeCapped/Statement/Keygen with the signing form of RimeEarned/Keygen. A win has size e if all but at most e parties are clear, f₀ parties are named corrupt
at the start, and R₀ bounds the runs of key generation of a clear party. **All bounds are void at e ≥ T.**

*What is covered.* Parts (a) and (b) with their case of part (c). A fall may come between any two steps, also inside a run of key generation. It shows the seed, the runs, the signing
processes with their keys and pieces, the records, and the input of each call of a hash that the party made since it drew its identity key. These inputs hold the fresh bytes of its runs
and Commits, and to ask them again counts as calls. A place of the description that holds any key but that of its seed has fallen, also an honest key of another place, so an order or a
committee that is chosen after the keys show is not covered. A party also counts as fallen after more than R₀ runs, or with more than Q_a passed attempts or cp copied credits under the
forged key. **No party enforces these counts, and starts, Opens and copies need no approval, so any caller can use up e with no fall, and nothing is claimed on such runs** (Rationed, Plain).

*The bound* is the sum of the static bounds at the T - f₀ worlds in which one party is honest, with R₀ for Q_g and Q_run, over T - e. So the terms for identity keys pay the factor
(T - f₀)/(T - e), and those inside the sum over runs (hash calls, F, MLWE and SelfTargetMSIS) pay R₀ times this factor: at e = T - 1 and f₀ = 0, 1.6 and 2.3 bits for T = 3 and 5 with one run, and 25.6
and 26.3 with 2^24 runs. MLWE is ML-DSA-65's own on stock pieces and an assumption of its own on grid pieces (rung 3). The T² R₀² terms of IND-CCA in each world are 0 (NoKem). The counts of calls
of the static reductions are read at q + T + layerCalls N, where layerCalls is 2^13.8 to 2^18.5 for T = 3 to 17. The bound divides by the pass rate and, at a positive pass rate, stays above the factor times
R₀ (Z + 1) 2^-130.

*What the model assumes.* The limits of the static game stay, among them classical calls, typed random oracles, whole steps, samplers with a stated law, one record for each identifier and
party, rnd named by the forger, Recover on the named description, one row and one description in a game, and work that is not counted. RimeEarned/Keygen/Statement lists the rest. Seeds and
fresh bytes of different parties are independent. A copied, restored or changed state, run or store, and chosen or shown bytes, are no moves. The game of
proofs/rime-earned-properties.md counts them as falls, and no claim here covers them. The game here still serves requests to a fallen party. Moves are counted in
all, so Q_c is not read, and counts are read at the end of the run, so C is never larger than in that file.

*What is left out.* Kinds 2 and 3, a dealer, the levers, ML-DSA-87, the forms under two counts, the lower bound (Theorem A3), and figures. No row of
proofs/rime-earned-properties.md is a row here, since those take
levers, and the premises are shown at three, three and five parties on grid pieces alone. No claim says that the factor is needed. -/
noncomputable section
namespace EarnedProperties.Seeds
open Classical Finset Function Common Common.Hop RimeCapped
open RimeCapped.Keygen RimeEarned RimeEarned.Keys

/-! ## The game, for any setting and signing form. It reads no role of the world (C, h, Q_g, Q_run). -/
section
variable {G : Setting} {T : Signer G}
/-- A request to one party. Runs and signing processes have their numbers at this party. -/
inductive Act (T : Signer G) | start | step (m : ℕ) (r : Reply G) | recover (r : RecoveryData G) | request (n : ℕ) (x : T.Req) | away (x : Away G)
abbrev Act.Reply : Act T → Type
  | start | step .. => Option (Message G) | recover _ => Bool × Bytes | request _ x => Option (T.Rep x) | away x => Option x.Reply
/-- What a party holds beside its seed: runs, signing processes, a record for each identifier, and the descriptions of its other work. -/
structure Seat (T : Signer G) where
  (runs : List (Option (Run G))) (signers : List (Group G × Held G)) (records : Rime.Dig → T.Record) (away : List (Description G))
/-- The steps of RimeCapped.Keygen.answer at the party i, under the description d, with no cap on runs. -/
def act (d : Option (Description G)) (seed : Key) (i : Party G) : (x : Act T) → Seat T → X T (x.Reply × Seat T)
  | .start, v => d.elim (pure (none, v)) fun p => (fun r => (r.map (·.1), { v with runs := v.runs ++ [r.map (·.2)] })) <$> (start p seed i).run
  | .step m r, v => match d, v.runs[m]? with
    | some p, some (some a) => (a.step p seed i r).run >>= fun o => (·, { v with runs := v.runs.set m (o.bind (·.2)) }) <$>
        o.elim (a.spill i r).run fun x => pure (some x.1)
    | _, _ => pure (none, v)
  | .recover r, v => d.elim (pure ((false, []), v)) fun p => (recover p seed i r).run >>= fun o =>
      (fun b => ((o.isSome, b.getD []), { v with signers := v.signers ++ o.toList })) <$> o.elim (unboxed p seed i r).run fun _ => pure none
  | .request n x, v => v.signers[n]?.elim (pure (none, v)) fun (g, a) =>
      (fun r => (some r.1, { v with records := update v.records g.gid r.2 })) <$> (T.step g a.toShare x (v.records g.gid)).via a.answer
  | .away x, v => if ∀ p ∈ d, x.root ≠ some (.inl p) then (·, { v with away := (x.root.bind Sum.getLeft?).toList ++ v.away }) <$> (x.answer seed).run
    else pure (none, v)
inductive Move (T : Signer G) | ora (z : Ora T) | name (p : Description G) | act (i : Party G) (x : Act T) | corrupt (i : Party G)
abbrev Move.Reply : Move T → Type | ora z => z.Ans | name _ => Unit | act _ x => x.Reply | corrupt _ => Key × Seat T × List (Ora T)
def Move.isOra : Move T → Bool | ora _ => true | _ => false
abbrev Attacker (T : Signer G) := (Party G → G.W.identity.VK) → Prog (Move T) Move.Reply (Keygen.Forgery G)
structure State (T : Signer G) where
  (seed : Party G → Key) (vk : Party G → G.W.identity.VK) (description : Option (Description G)) (seats : Party G → Seat T) (calls : Party G → List (Ora T))
  (fallen : Finset (Party G))
/-- The description is new, its keys differ, and no seed has worked on it as on another group's. -/
def State.Admits (s : State T) (p : Description G) : Prop := s.description = none ∧ (∀ i, p ∉ (s.seats i).away) ∧ Injective p.keys
def answer : (m : Move T) → State T → X T (m.Reply × State T)
  | .ora z, s => (·, s) <$> call z
  | .name p, s => pure ((), if s.Admits p then { s with description := p, fallen := s.fallen ∪ univ.filter fun i => p.keys i ≠ s.vk i } else s)
  | .act i x, s => (fun r => (r.1.1, { s with seats := update s.seats i r.1.2, calls := update s.calls i r.2 })) <$>
    (act s.description (s.seed i) i x (s.seats i)).serve (fun c k => (·, c :: k) <$> call c) (s.calls i)
  | .corrupt i, s => pure ((s.seed i, s.seats i, s.calls i), { s with fallen := insert i s.fallen })
/-- The identity key of a seed, and the state at the start, with the parties of C₀ named corrupt. -/
def keyOf (seed : Key) : X T G.W.identity.VK := (fun x => (G.W.identity.gen x).1) <$> call (Ora.h (.identity seed))
def fresh (C₀ : Finset (Party G)) (seed : Party G → Key) (vk : Party G → G.W.identity.VK) : State T :=
  ⟨seed, vk, none, fun _ => ⟨[], [], fun _ => T.empty, []⟩, fun _ => [], C₀⟩
/-- The parties at which the static win c can be read under the identifier g: they did not fall, made at most R₀ runs, and their record meets c. -/
def State.clear (s : State T) (R₀ : ℕ) (c : T.Record → Bytes → Bytes → Prop) (g : Rime.Dig) (msg input : Bytes) : Finset (Party G) :=
  {i | i ∉ s.fallen ∧ (s.seats i).runs.length ≤ R₀ ∧ c ((s.seats i).records g) msg input}
/-- The adversary wins if Check accepts its recovery data for the description that it named, the stock verifier accepts, and all but at most e parties are clear. -/
def game (T : Signer G) (R₀ : ℕ) (c : T.Record → Bytes → Bytes → Prop) (C₀ : Finset (Party G)) (e : ℕ) :
    Game (Party G → G.W.identity.VK) (Move.Reply (T := T)) (Keygen.Forgery G) := .on Ora.law
  (do let seed ← sample (unif (Party G → Key)); let vk ← each G.n fun i => keyOf (seed i); pure (vk, fresh C₀ seed vk)) answer
  fun f s => s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g => verdict T (fun _ msg input => #(s.clear R₀ c g.gid msg input)ᶜ ≤ e) (fun y => call (Ora.f y)) g.pk
      (fun i => (s.seats i).records g.gid) f.ctx f.msg f.sig
/-- The adversary makes at most q calls of the four oracles and at most N moves. -/
def Bounded (A : Attacker T) (q N : ℕ) : Prop := (∀ vk, Law.Calls Move.isOra (A vk) q) ∧ Sends Move.isOra A N
end

/-! ## Two worlds with the same primitives. The maps only change the type. -/
variable {ρ : Row} {pr : Price} {S : Samplers ρ} {W : World ρ.T} {D : Draws ρ}
/-- The roles of c on the primitives of W, with its setting and form. -/
abbrev world (W c : World ρ.T) : World ρ.T := { c with identity := W.identity, kem := W.kem, prf := W.prf }
abbrev At (S : Samplers ρ) (W c : World ρ.T) := setting S (world W c)
abbrev Form (pr : Price) (S : Samplers ρ) (W : World ρ.T) (D : Draws ρ) (c : World ρ.T) := form pr S (world W c) D
section
variable {c : World ρ.T} (c' : World ρ.T)
def descAt (p : Description (At S W c)) : Description (At S W c') := ⟨p.name, p.keys⟩
def secondAt (e : SecondEntry (At S W c)) : SecondEntry (At S W c') := ⟨e.ek, e.coin⟩
def thirdAt (e : ThirdEntry (At S W c)) : ThirdEntry (At S W c') := ⟨e.tags, e.rootId, e.pairIds, e.sessionKey, e.images⟩
def publicAt (P : Public (At S W c)) : Public (At S W c') := ⟨P.rho, P.sid, P.ids, P.img⟩
def dataAt (r : RecoveryData (At S W c)) : RecoveryData (At S W c') := ⟨r.view, publicAt c' r.publicValues, r.certifications⟩
def entryAt : Entry (At S W c) → Entry (At S W c') | .one e => .one e | .two e => .two (secondAt c' e) | .three e => .three (thirdAt c' e) | .four e => .four e
def drawAt : DrawName (At S W c) → DrawName (At S W c') | .nonce => .nonce | .role => .role | .kem => .kem | .sig => .sig | .m j k => .m j k
def dealAt : Deal (At S W c) → Deal (At S W c') | .coin => .coin | .root => .root | .seed U => .seed U | .opening V => .opening V
def pointAt : Point (At S W c) → Point (At S W c')
  | .identity x => .identity x | .description p => .description (descAt c' p) | .other x => .other x | .run x y z => .run x y z
  | .draw x y z => .draw x y (drawAt c' z) | .entry e => .entry (entryAt c' e) | .round x y z u => .round x y z u | .view x y z u => .view x y z u
  | .pair x y z u v => .pair x y z u v | .pad x => .pad x | .tag x y => .tag x y | .give x => .give x | .group x y z => .group x y z
  | .publicValues P => .publicValues (publicAt c' P) | .mac x y z u => .mac x y z u | .box x y => .box x y | .certify x y z => .certify x y z | .id x => .id x
  | .piece x y z => .piece x y z | .check x y z => .check x y z | .pieceKey x y z => .pieceKey x y z | .dealDraw x y => .dealDraw x (dealAt c' y)
  | .rootKey x => .rootKey x | .coin x y z => .coin x y z | .dealDigest x y z u => .dealDigest x y z u | .rho x y => .rho x y | .pairKey x => .pairKey x
  | .image x y z => .image x y z
def oraAt : Ora (Form pr S W D c) → Ora (Form pr S W D c') | .h x => .h (pointAt c' x) | .a x => .a x | .s x => .s x | .f x => .f x
theorem ora_ans (z : Ora (Form pr S W D c)) : (oraAt c' z).Ans = z.Ans := by
  rcases z with x | _ | _ | _ <;> try rfl
  cases x <;> first | rfl | (rename_i y; cases y <;> rfl)
def replyAt : Reply (At S W c) → Reply (At S W c')
  | .one e => .one e | .two e => .two fun j => (secondAt c' (e j).1, (e j).2) | .three e x => .three (fun j => thirdAt c' (e j)) x | .four e => .four e
def messageAt : Message (At S W c) → Message (At S W c')
  | .one e => .one e | .two e => .two (secondAt c' e.1, e.2) | .three e x y => .three (thirdAt c' e) x y | .four e => .four e
  | .certification V P x => .certification V (publicAt c' P) x | .failed x y z => .failed x y z
def trailAt : Trail (At S W c) → Trail (At S W c') | .root z => .root (z.map (descAt c') id) | .near z x => .near (z.map (descAt c') id) x | .far x y z => .far x y z
def awayAt : Away (At S W c) → Away (At S W c')
  | .run z r => .run (z.map (descAt c') id) r | .round V x y z u => .round (trailAt c' V) x y z u | .ack x y => .ack x y
  | .certify z x y j u v w => .certify (z.map (descAt c') id) x y j u v w | .reopen z x y j u v => .reopen (z.map (descAt c') id) x y j u v
theorem away_reply (x : Away (At S W c)) : (awayAt c' x).Reply = x.Reply := by cases x <;> rfl
end

/-! ## The reduction for one party i -/
variable (R₀ : ℕ) (i : Fin ρ.T)
/-- The world of the static game at i: all other parties are corrupt, and both caps on runs are R₀. -/
abbrev alone (W : World ρ.T) (R₀ : ℕ) (i : Fin ρ.T) : World ρ.T := { W with C := univ.erase i, h := i, qG := R₀, qRun := R₀ }
abbrev Above (pr : Price) (S : Samplers ρ) (W : World ρ.T) (D : Draws ρ) (R₀ : ℕ) (i : Fin ρ.T) := Prog (Call (Form pr S W D (alone W R₀ i))) Call.Reply
def route (z : Ora (Form pr S W D W)) : Above pr S W D R₀ i z.Ans := cast (ora_ans _ z) <$> call (Call.ora (oraAt (alone W R₀ i) z))
/-- A request to i goes down. -/
def down : (x : Act (Form pr S W D W)) → Above pr S W D R₀ i x.Reply
  | .start => Option.map (messageAt W) <$> call (Call.start i)
  | .step m r => Option.map (messageAt W) <$> call (Call.step m (replyAt _ r))
  | .recover r => call (Call.recover i (dataAt _ r))
  | .request n x => call (Call.request (T := Form pr S W D (alone W R₀ i)) n x)
  | .away x => Option.map (cast (away_reply _ x)) <$> call (Call.away i (awayAt _ x))
/-- The layer keeps the list of other work of i, since the name reads it. -/
def noted (d : Option (Description (At S W W))) (v : Seat (Form pr S W D W)) : Act (Form pr S W D W) → Seat (Form pr S W D W)
  | .away x => if ∀ p ∈ d, x.root ≠ some (.inl p) then { v with away := (x.root.bind Sum.getLeft?).toList ++ v.away } else v
  | _ => v
/-- All other parties run inside the layer. A fall of i gets a false answer, and then i does not serve. -/
def layer : (m : Move (Form pr S W D W)) → State (Form pr S W D W) → Above pr S W D R₀ i (m.Reply × State (Form pr S W D W))
  | .name p, s => do
    if s.Admits p then call (Call.name (descAt _ p))
    (answer (.name p) s).via (route R₀ i)
  | .act l x, s => if l = i then (·, { s with seats := update s.seats i (noted s.description (s.seats i) x) }) <$> down R₀ i x
    else (answer (.act l x) s).via (route R₀ i)
  | m, s => (answer m s).via (route R₀ i)
/-- **The adversary of the static game at i.** It draws the seeds of all other parties. -/
def toStatic (C₀ : Finset (Fin ρ.T)) (A : Attacker (Form pr S W D W)) : Keygen.Attacker (Form pr S W D (alone W R₀ i)) := fun known => do
  let seed ← sample (unif (Fin ρ.T → Key))
  let vk ← each ρ.T fun l => (known l).elim ((keyOf (seed l)).via (route R₀ i)) pure
  (fun r => ⟨dataAt _ r.1.recoveryData, r.1.ctx, r.1.msg, r.1.sig⟩) <$> (A vk).serve (layer R₀ i) (fresh C₀ seed vk)

/-! ## The claims -/
/-- The record keeps the counts, and holds no approval of the message (or no flag at the input). This is RimeEarned.Keys.wonAt at one party. -/
def won (cp : ℕ) (w : RimeCapped.Win) (v : RimeCapped.State ρ × Purse ρ.K Bytes) (msg input : Bytes) : Prop :=
  Kept cp v ∧ if w = .approval then msg ∉ v.1.approved else input ∉ v.1.flagged
/-- **The wins.** With w = approval this is the approval win of size e, and with w = released and e = T - 1 the released win of kind 1. -/
def chance (cp : ℕ) (w : RimeCapped.Win) (C₀ : Finset (Fin ρ.T)) (e : ℕ) (A : Attacker (Form pr S W D W)) : ℝ := (game _ R₀ (won cp w) C₀ e).chance A
/-- The chance of the reduction at i in the static game. -/
def static (cp : ℕ) (w : RimeCapped.Win) (C₀ : Finset (Fin ρ.T)) (A : Attacker (Form pr S W D W)) (i : Fin ρ.T) : ℝ :=
  (Keygen.game _ (wonAt pr S _ D cp w i)).chance (toStatic R₀ i C₀ A)
/-- The calls of the oracles that the layer makes: those of the adversary, T for the identity keys, and in each move those of a party. -/
def calls (ρ : Row) (q N : ℕ) : ℕ := q + ρ.T + layerCalls ρ * N
/-- A start at the party i, a request for Open to it, and a copy of one of its credits. -/
def starts : Move (Form pr S W D W) → Bool | .act l .start => l = i | _ => false
def opens : Move (Form pr S W D W) → Bool | .act l (.request _ x) => l = i ∧ x.isOpen | _ => false
def copies : Move (Form pr S W D W) → Bool | .act l (.request _ x) => l = i ∧ x.isCopy | _ => false
/-- **A rationed party keeps the counts,** whatever falls. It gets at most R₀ starts, o requests for Open and cp copies. -/
def Rationed : Prop := ∀ (ρ : Row) pr S W (D : Draws ρ) C₀ seed vk (B : Prog (Move (Form pr S W D W)) Move.Reply (Keygen.Forgery (At S W W))) i R₀ o cp,
  Law.Calls (starts i) B R₀ → Law.Calls (opens i) B o → Law.Calls (copies i) B cp → ∀ (σ : Type) oracles (t : σ),
    ∀ r ∈ (lawWith oracles (B.serve answer (fresh C₀ seed vk)) t).support, (r.1.2.seats i).runs.length ≤ R₀ ∧
      ∀ g, ((r.1.2.seats i).records g).1.books.att ≤ ρ.K * o ∧ ((r.1.2.seats i).records g).2.copies ≤ cp
/-- **For a rationed adversary the counts in the win are idle.** It is rationed at each party, also at parties that fall, with K o ≤ Q_a, and makes parties fall at will. The win that reads falls, places and approvals
(or flags) alone, at any cap R on runs, is no more likely than the win that the bounds read. No party enforces the ration. -/
def Plain : Prop := ∀ (ρ : Row) pr S W (D : Draws ρ) R R₀ o cp w C₀ e (A : Attacker (Form pr S W D W)), ρ.K * o ≤ ρ.Qa →
  (∀ vk i, Law.Calls (starts i) (A vk) R₀ ∧ Law.Calls (opens i) (A vk) o ∧ Law.Calls (copies i) (A vk) cp) →
  (game (Form pr S W D W) R (fun v msg input => if w = .approval then msg ∉ v.1.approved else input ∉ v.1.flagged) C₀ e).chance A ≤ chance R₀ cp w C₀ e A
/-- **The union over parties.** Each win has at least T - e clear parties, and each of them serves. It reads no premise, and says nothing at e ≥ T. -/
def ToStatic : Prop := ∀ (ρ : Row) pr S W (D : Draws ρ) R₀ cp w C₀ e (A : Attacker (Form pr S W D W)),
  (ρ.T - e : ℕ) * chance R₀ cp w C₀ e A ≤ ∑ i ∉ C₀, static R₀ cp w C₀ A i ∧
    ∀ q N, Bounded A q N → ∀ i, Keys.Bounded (toStatic R₀ i C₀ A) (calls ρ q N) N
/-- **Theorem A1 in kind 1.** If B bounds the static win of each reduction, the factor is (T - f₀)/(T - e) for f₀ parties that are named at the start. At f₀ = 0 it is that of
part (a) at N = T, and at e = T - 1 it is the T of part (b). -/
def Guess : Prop := ∀ (ρ : Row) pr S W (D : Draws ρ) R₀ cp w C₀ e (A : Attacker (Form pr S W D W)) (B : ℝ), e < ρ.T → (∀ i ∉ C₀, static R₀ cp w C₀ A i ≤ B) →
  chance R₀ cp w C₀ e A ≤ (ρ.T - #C₀ : ℕ) / (ρ.T - e : ℕ) * B ∧ (C₀ = ∅ → chance R₀ cp w C₀ e A ≤ ρ.T.choose e / (ρ.T - 1).choose e * B)
/-- **The same on the bound with key generation** (RimeEarned.Keys.WithKeys). The premises are those of the static game at W, whose Q_run bounds R₀. It is void at e ≥ T. -/
def WithKeys : Prop := ∀ ρ κ, RimeCapped.Fit ρ κ → ∀ pr cp, Earned ρ pr cp → ∀ D : Draws ρ, D.Near κ → ∀ S W, Premises S W D → ∀ R₀ ≤ W.qRun,
  ∀ w C₀ e (A : Attacker (Form pr S W D W)) q N, Bounded A q N → ∀ key : Core.Caller ρ → ℝ,
    key = keyTerm D w ∨ (¬ ρ.stock ∧ key = fun B => (1 + 1 / 2 ^ 14) * continuousTerm D w B) →
    (ρ.T - e : ℕ) * chance R₀ cp w C₀ e A ≤ ∑ i ∉ C₀, Keys.full cp w i (toStatic R₀ i C₀ A) κ key (calls ρ q N) N
/-- **The same for rows with no key check** (RimeEarned.Keys.NoCheckWithKeys). It is void at e ≥ T. -/
def NoCheck : Prop := ∀ ρ κ, Unchecked ρ → RimeCapped.Fit (RimeEarned.above ρ ρ.Z) κ → (∀ z, κ.p z = rate ρ 130 z) → ∀ pr cp, Earned ρ pr cp →
  ∀ D : Draws (RimeEarned.above ρ (cut ρ 130)), D.Near κ → ∀ S W, Premises S W D → ∀ R₀ ≤ W.qRun, ∀ w C₀ e (A : Attacker (Form pr S W D W)) q N, Bounded A q N →
    ∀ key, key = keyTerm D w ∨ (¬ ρ.stock ∧ key = fun B => (1 + 1 / 2 ^ 14) * continuousTerm D w B) →
    (ρ.T - e : ℕ) * chance R₀ cp w C₀ e A ≤ ∑ i ∉ C₀, Keys.total cp w i (toStatic R₀ i C₀ A) (calls ρ q N) N fun r =>
      let B := front D i (toCounts pr D (Keys.stage i r (toStatic R₀ i C₀ A))); let n := pr.cap * (N + 4); let Qh := hashes ρ (stageCalls ρ (calls ρ q N) N) n
      onceTerm Qh n + guessTerm ρ Qh n + coreBound κ ρ w Qh (key B) (Common.World.rom.stmsis65 (toTarget D B)) / D.passRate
/-- **The terms of IND-CCA are 0.** With one honest party no parcel goes between honest parties, so the distinguisher asks for no challenge. -/
def NoKem : Prop := ∀ (ρ : Row) pr S W (D : Draws ρ) R₀ cp w i r (A : Keygen.Attacker (Form pr S W D (alone W R₀ i))), Keys.kemTerms cp w i r A = 0
end EarnedProperties.Seeds
