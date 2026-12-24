import Rime.Estimates.Repair.Proof.KeyGeneration.Box
import Rime.Estimates.Repair.Proof.Still
/-! # Suites 7 and 11: the layer that plays the protocol around one counted run

The layer upper stands between the adversary and the box of secrets. The counted run is the run number r of the party
h, and the attacked key generation consists of it and of the honest runs whose entries its reply 1 lists. The layer
holds 0 in place of secrets and asks the box by name. Runs outside the attacked key generation follow the game's code.
Runs inside it lose the game at each failed test and at replies that a certified key generation excludes.

They skip some tests: those of messages between honest parties at reply 3, the checks on zero outputs, and at reply 4
the reopening of the party's own box and Load's tests of identifiers and of estimates. The box of secrets runs the
test of estimates when it takes the name of the group. Recover and adopt on their data run no Load. The proof shows
that the chance in the game seeded is at most a sum of such chances over r, with terms for collisions and for forged
signatures under honest identity keys (Shell of KeyGeneration.Plan). -/
open Common
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {α : Type}
/-- Code on the calls of the box. -/
abbrev Mid (T : Signer G) := Prog (Op T) Op.Reply
/-- Code on the calls of the box that may fail. -/
abbrev W (T : Signer G) := OptionT (Mid T)
/-- A call of a public oracle through the box. -/
def pub (z : Ora T) : Mid T z.Ans := call (Op.pub z)
/-- How the code of party i in run m reads the oracles. A call that holds the party's seed or the value from which a
dealer draws goes to the box by name, and so do the draws sig and m from the run value. Every other call is a public
one. After a refused call the game is lost or already won, so the answer 0 does not matter. -/
def route (i : Party G) (m : ℕ) : (z : Ora T) → Mid T z.Ans
  | .h (.identity _) => (·.getD 0) <$> call (Op.own i .host)
  | .h (.run _ V r) => (·.getD 0) <$> call (Op.own i (.run V r))
  | .h (.mac _ gid j x) => (·.getD 0) <$> call (Op.own i (.mac gid j x))
  | .h (.box _ mac) => (·.getD 0) <$> call (Op.own i (.box mac))
  | .h (.draw _ V .sig) => (·.getD 0) <$> call (Op.draw m V .sig)
  | .h (.draw _ V (.m j ek)) => (·.getD 0) <$> call (Op.draw m V (.m j ek))
  | .h (.dealDraw _ .coin) => (·.getD 0) <$> call (Op.deal m .coin)
  | .h (.dealDraw _ .root) => (·.getD 0) <$> call (Op.deal m .root)
  | .h (.dealDraw _ (.seed C)) => (·.getD 0) <$> call (Op.deal m (.seed C))
  | .h (.dealDraw _ (.opening V)) => (·.getD 0) <$> call (Op.deal m (.opening V))
  | z => pub z
/-- The game's own code p for party i in run m, run through route. Callers write 0 in p for the secrets that route leaves
out. -/
def text (i : Party G) (m : ℕ) (p : Y T α) : W T α := OptionT.mk (p.run.via (route i m))
/-- It loses the game at the box, unless the game is already won, and fails. -/
def quit : W T α := OptionT.mk ((fun _ => none) <$> call (Op.quit (T := T)))
/-- It loses the game unless p holds. -/
def keep (p : Prop) : W T Unit := if p then pure () else quit
/-- What the runs of the attacked key generation have sent and taken. rest a j is what a deals to j with 0 for the seeds
of the cover, more a holds the tries of a's pieces and the values that a shares with corrupt parties above it, and
kept a the seeds that a holds outside the cover. -/
structure Run (G : Setting) where
  (ms : Party G → ℕ) (e₁ : Party G → FirstEntry) (two : Party G → Option (SecondEntry G)) (e₂ : Option (Party G → SecondEntry G))
  (three : Party G → Option (ThirdEntry G × List (Parcel G))) (rest : Party G → Party G → List Key) (e₃ : Option (Party G → ThirdEntry G))
  (shown : Bool) (e₄ : Option (Party G → Option Seed)) (sealed : Party G → Option (Dig × Dig × Public G × Box)) (named : Bool)
  (more : Party G → List (Fin 64) × (Party G → Dig)) (kept : Party G → PieceSet G → Key)
/-- The state of the layer: the game's records without the parties' seeds and with 0 for each run value and each value
from which a dealer draws, the first entries sent, the number of the counted run of h, the record of the attacked key
generation, and the signers, each with its secrets or as a name at the box. -/
structure Up (T : Signer G) where
  (vk : Party G → Option G.W.identity.VK) (params : Option (Description G)) (away : List (Description G))
  (insts : List (Party G × Option (Repair.Run G))) (firsts : List (Party G × FirstEntry)) (mine : Option ℕ) (run : Option (Run G))
  (signers : List ((Group G × Held G) ⊕ Dig × Party G)) (links : ℕ × ℕ → T.Link) (log : List (Dig × Party G × Note G))
variable (C' : PieceSet G) (ld : Party G) (p : Description G) (i : Party G) (m : ℕ)
/-- What i deals to j, with 0 for the seeds of the cover. -/
def restOf (j : Party G) : W T (List Key) := (sent i j).mapM fun C => if C ∈ cover C' then pure 0 else text i m (H (.dealDraw 0 (.seed C)))
/-- Start for party i as run m. The box makes the run and gives its nonce, the digest of the coin for the counted run of
h, and each digest that holds a seed of the cover. -/
def start (mine : Bool) : W T FirstEntry := do
  let pid ← text i m (H (.description p)); let nonce ← OptionT.mk (call (Op.make m i pid mine))
  let coin ← if mine then OptionT.mk (call Op.coinDig) else text i m do H (.coin pid i (← H (.dealDraw 0 .coin)))
  let deals ← (above i).mapM fun j => do
    let x ← restOf C' i m j
    if ∃ C ∈ sent i j, C ∈ cover C' then OptionT.mk (call (Op.dealt m j x)) else text i m (H (.dealDigest pid i j x))
  pure ⟨nonce, coin, deals⟩
/-- At its reply 1, the counted run of h names the attacked key generation if the entry of each honest party is one that a
run of that party sent. It then loses the game if one of these runs has ended, took another reply 1 or has taken reply
2. Otherwise it watches the listed nonces, so that a later run with one of them counts as a repeat. In both cases it
returns the coin of h. -/
def found (s : Up T) (V : Dig) (e : Party G → FirstEntry) : W T (Key × Option (Run G)) := do
  let ms (j : Party G) := if j = i then m else s.firsts.idxOf (j, e j)
  if ∀ j, Honest j → (j, e j) ∈ s.firsts then do
    keep (∀ j, Honest j → j ≠ i → ∃ a, s.insts[ms j]? = some (j, some a) ∧
      match a with | .one .. => True | .two _ _ _ e' _ => e' = e | _ => False)
    OptionT.mk (call (Op.star ms))
    let cs ← (parties G).mapM fun j => if Honest j ∧ j ≠ i then text j (ms j) (H (.dealDraw 0 .coin)) else pure 0
    let c ← OptionT.mk (call (Op.toss V (fun j => cs.getD j 0) fun j => (e j).coin))
    pure (c, some ⟨ms, e, fun j => match s.insts[ms j]? with | some (_, some (.two _ _ _ _ x)) => some x.1 | _ => none,
      none, fun _ => none, fun _ _ => [], none, false, none, fun _ => none, false, fun _ => ([], 0), fun _ _ => 0⟩)
  else do
    (parties G).forM fun j => OptionT.mk (call (Op.watch (e j).nonce))
    pure (← OptionT.mk (call (Op.toss V 0 0)), none)
/-- Reply 1 as in the game, with the ML-KEM key from the box. The counted run of h takes its coin from found. -/
def replyOne (s : Up T) (mine : FirstEntry) (e : Party G → FirstEntry) : W T (SecondEntry G × G.W.identity.Sig × Dig × Option (Run G)) := do
  let V₁ ← text i m do
    let pid ← H (.description p)
    test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
    all (parties G) fun j => all ((above j).filter (sent j · = [])) fun k => do test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
    view pid 1 fun j => .one (e j)
  let ek ← OptionT.mk (call (Op.ek m V₁))
  let (c, run) ← if s.mine = some m then found i m s V₁ e else (·, s.run) <$> text i m (H (.dealDraw 0 .coin))
  let x : SecondEntry G := ⟨ek, c⟩
  let sig ← text i m do identitySign 0 "round" (← H (.round V₁ 2 (number i) (← H (.entry (.two x))))) (← H (.draw 0 V₁ .sig))
  pure (x, sig, V₁, run.map fun R => if R.ms i = m then { R with two := update R.two i (some x) } else R)
/-- Reply 3 of a run outside the attacked key generation: the game's step, with decapsulation in the box. -/
def replyThree (V₂ : Dig) (e₁ : Party G → FirstEntry) (rho : Key) (sid : Dig) (mine₀ : Party G → Dig) (mine : ThirdEntry G)
    (e : Party G → ThirdEntry G) (parcel : Party G → Parcel G) : W T (Message G × Option (Repair.Run G)) := do
  let pid ← text i m (H (.description p))
  text i m (test ((∀ j, (e j).tags.length = (above j).length) ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧ e i = mine))
  let got ← (below i).mapM fun j => do
    let key ← OptionT.mk (call (Op.dec m (parcel j).1))
    text i m do
      let s ← H (.pair key V₂ (number j) (number i) (parcel j).1)
      test ((e j).tags[(above j).idxOf i]? = some (← H (.tag s (parcel j).2)))
      pure (hide (parcel j).2 (← H (.pad s)), ← H (.give s))
  text i m do
    test (∀ j, Listed j (e j).pairIds ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
    all ((below i).zip got) fun (j, x) => do test ((e₁ j).deal j i = some (← H (.dealDigest pid j i x.1)))
    let V₃ ← view V₂ 3 fun j => .three (e j)
    let si ← if dealtBy i = [] then pure none else some <$> H (.dealDraw 0 (.opening V₂))
    pure (.four si, some (.four 0 0 V₂ V₃ rho sid e (fun j => (got[j.val]?.map (·.2)).getD (mine₀ j))
      (fun j => (got[j.val]?.map (·.1)).getD []) si))
/-- The entry of round 3 and the private messages of party i, noted in the record. The box makes the messages to honest
parties, the identifiers of hidden seeds, the tries of the piece of C' and the images of ld. -/
def third (V₂ : Dig) (e : Party G → SecondEntry G) (sid : Dig) (A : Mat) (R : Run G) : W T (Run G) := do
  let rest ← (above i).mapM (restOf C' i m)
  let out ← ((above i).zip rest).mapM fun (j, y) => if Honest j then
      (fun r : Parcel G × Dig => (r.1, r.2, (0 : Dig))) <$> OptionT.mk (call (Op.send i j V₂ y))
    else text i m do
      let (ct, key) := G.W.kem.enc (e j).ek (← H (.draw 0 V₂ (.m (number j) (e j).ek)))
      let s ← H (.pair key V₂ (number i) (number j) ct); let x := hide y (← H (.pad s))
      pure ((ct, x), ← H (.tag s x), ← H (.give s))
  let xs ← (dealtBy i).mapM fun C => (if C ∈ cover C' then OptionT.mk (call (Op.ident C))
    else text i m (do H (.pieceKey (← H (.dealDraw 0 (.seed C))) sid C)) : W T (Key × Dig))
  let E ← ((dealtBy i).zip xs).mapM fun (C, x) => if C = C' then do
      let r ← OptionT.mk (call Op.tries); r.elim quit fun r => pure (r, (0 : Pair))
    else text i m (pieceTries x.1 sid C (List.finRange 64))
  let img ← if i = ld then some <$> OptionT.mk (call (Op.image V₂ (E.map fun x => Common.image A x.2)))
    else if dealtBy i = [] then pure none else text i m do
      let (di, pad) ← H (.image V₂ i (← H (.dealDraw 0 (.opening V₂))))
      pure (some (di, List.zipWith Wide.xor (E.map fun x => Wide.of (Common.image A x.2)) (List.ofFn pad)))
  pure { R with three := update R.three i (some (⟨out.map (·.2.1), xs.map (·.2), img⟩, out.map (·.1)))
                more := update R.more i (E.map (·.1), fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0)
                rest := update R.rest i fun j => rest.getD ((above i).idxOf j) [] }
/-- The steps of a run of the attacked key generation from reply 2 on. The first reply 2 makes the entries of round 3 of
all honest parties, and later ones send what it made. A reply 2 or 3 that differs from these runs' own entries or
messages loses the game, and so does a reply whose entries differ from those that another of these runs took. A reply
4 before ld has shown its opening is a guess of it. -/
def onRun (R : Run G) : Repair.Run G → Reply G → W T (Message G × Option (Repair.Run G) × Run G)
  | .two _ _ V₁ e₁ mine, .two e => do
    let V₂ ← text i m do
      let pid ← H (.description p); test (e i = mine)
      all (others i) fun j => do test (G.W.identity.verify (p.keys j) (context "round")
        (← H (.round V₁ 2 (number j) (← H (.entry (.two (e j).1))))).bytes (e j).2)
      test (∀ j, G.W.kem.valid (e j).1.ek)
      all (parties G) fun j => do test ((← H (.coin pid j (e j).1.coin)) = (e₁ j).coin)
      view V₁ 2 fun j => .two (e j).1
    keep ((∀ j, Honest j → R.two j = some (e j).1) ∧ ∀ e' ∈ R.e₂, e' = fun j => (e j).1)
    let (rho, sid, A) ← OptionT.mk (call (Op.seen fun j => (e j).1.coin))
    let R ← if R.e₂.isSome then pure R else (parties G).foldlM (fun R a =>
      if Honest a then third C' ld a (R.ms a) V₂ (fun j => (e j).1) sid A R else pure R) { R with e₂ := some fun j => (e j).1 }
    let x ← OptionT.mk (pure (R.three i))
    pure (.three x.1 x.2 (R.more i).1, some (.three 0 0 V₁ V₂ e₁ rho sid (R.more i).2 x.1), R)
  | .three _ _ _ V₂ e₁ rho sid mine₀ mine, .three e parcel => do
    let pid ← text i m (H (.description p))
    text i m (test ((∀ j, (e j).tags.length = (above j).length) ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧ e i = mine))
    keep ((∀ a, Honest a → ∀ x ∈ R.three a, x.1 = e a ∧ (a < i → x.2[(above a).idxOf i]? = some (parcel a))) ∧ ∀ e' ∈ R.e₃, e' = e)
    let got ← (below i).mapM fun j => if Honest j then pure (R.rest j i, (0 : Dig)) else do
      let s ← OptionT.mk (call (Op.take i j V₂ (parcel j).1))
      text i m do
        test ((e j).tags[(above j).idxOf i]? = some (← H (.tag s (parcel j).2)))
        let x := hide (parcel j).2 (← H (.pad s)); test ((e₁ j).deal j i = some (← H (.dealDigest pid j i x))); pure (x, ← H (.give s))
    let V₃ ← text i m do
      test (∀ j, Listed j (e j).pairIds ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
      view V₂ 3 fun j => .three (e j)
    let si ← if i = ld then some <$> OptionT.mk (call (Op.showSi fun j => (e j).images))
      else if dealtBy i = [] then pure none else text i m (some <$> H (.dealDraw 0 (.opening V₂)))
    pure (.four si, some (.four 0 0 V₂ V₃ rho sid e (fun j => (got[j.val]?.map (·.2)).getD (mine₀ j))
      (fun j => (got[j.val]?.map (·.1)).getD []) si), { R with e₃ := e, shown := R.shown || i = ld })
  | .four _ _ _ V₃ rho sid e₃ _ got mine, .four e => do
    text i m (test (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ []))
    if ¬ R.shown then do OptionT.mk (call (Op.guessSi ((e ld).getD 0))); failure
    keep (∀ e' ∈ R.e₄, e' = e)
    let img ← OptionT.mk (call (Op.opened fun j => (e j).getD 0))
    let P : Public G := ⟨rho, sid, fun j => (e₃ j).pairIds, img⟩
    let V₄ ← text i m (view V₃ 4 fun j => .four (e j))
    let gid ← text i m do H (.group (← H (.description p)) V₄ (← H (.publicValues P)))
    let xs ← (held i).mapM fun C => if C = C' then pure (0, 0) else if C ∈ cover C' then do
      let k : Key × Dig ← OptionT.mk (call (Op.ident C)); (fun E => (0, E.2)) <$> text i m (pieceTries k.1 sid C (List.finRange 64))
    else text i m do
      let x ← match dealer C with
        | some j => if j = i then H (.dealDraw 0 (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
        | none => failure
      pure (x, (← piece x sid C).2)
    let x (C : PieceSet G) : Key × Pair := xs.getD ((held i).idxOf C) 0
    let k ← (parties G).mapM fun j => if Honest j then pure 0 else text i m (H (.partyKey sid {i, j} ((common i j).map fun C => (x C).1)))
    discard (OptionT.mk (call (Op.load i (fun C => (x C).2) (fun j => k.getD j 0) fun C => (x C).1)))
    let b ← OptionT.mk (call (Op.close i gid fun C => (x C).1))
    let sig ← text i m do identitySign 0 "certify" (← H (.certify gid (number i) b)) (← H (.draw 0 V₄ .sig))
    pure (.certification V₄ P (b, sig), none, { R with
      e₄ := e, sealed := update R.sealed i (some (gid, V₄, P, b)), kept := update R.kept i fun C => (x C).1 })
  | _, _ => failure
/-- One step of run m. A run of the attacked key generation follows onRun from reply 2 on, and it loses the game where it
fails, as does the counted run of h. Other runs follow the game's code. -/
def step (s : Up T) (a : Repair.Run G) (r : Reply G) : W T (Message G × Option (Repair.Run G) × Option (Run G)) :=
  let ours : Option (Run G) := s.run.filter fun R => R.ms i = m
  let go : W T (Message G × Option (Repair.Run G) × Option (Run G)) := match a, r, ours with
    | .one _ _ mine, .one e, _ => do
      keep (∀ R ∈ ours, R.e₁ = e); let x ← replyOne p i m s mine e
      pure (.two (x.1, x.2.1), some (.two 0 0 x.2.2.1 e (x.1, x.2.1)), x.2.2.2)
    | a, r, some R => (fun x => (x.1, x.2.1, some x.2.2)) <$> onRun C' ld p i m R a r
    | .three _ _ _ V₂ e₁ rho sid k mine, .three e parcel, none =>
      (fun x => (x.1, x.2, s.run)) <$> replyThree p i m V₂ e₁ rho sid k mine e parcel
    | a, r, none => (fun x => (x.1, x.2, s.run)) <$> text i m (a.step p 0 i r)
  if ours.isSome ∨ s.mine = some m then go <|> quit else go
/-- What a failed step shows, as in the game, with decapsulation in the box. -/
def spill : Repair.Run G → Reply G → W T (Message G)
  | .three .., .three _ parcel => (.failed · 0 []) <$> (below i).mapM fun j => OptionT.mk (call (Op.dec m (parcel j).1))
  | a, r => text i m (a.spill i r)
/-- If a run of the attacked key generation certified the identifier of this group, it loses the game unless each honest
party certified these data with the box that they list. The box of secrets then takes the name of the group once, and
the record is returned. Otherwise it returns none. -/
def claim (s : Up T) (r : RecoveryData G) (g : Group G) : W T (Option (Run G)) :=
  match s.run.filter fun R => ∃ j, (R.sealed j).map (·.1) = some g.gid with
  | some R => do
    keep (∀ j, Honest j → R.sealed j = some (g.gid, r.view, r.publicValues, (r.certifications j).1))
    if ¬ R.named then OptionT.mk (call (Op.name g.gid g.vs))
    pure (some { R with named := true })
  | none => pure none
/-- Recover for party i. On the data of the attacked key generation it runs no Load and notes a signer of the box. On
other data it follows the game, and loses unless h has a run beside the counted one. -/
def recover (s : Up T) (r : RecoveryData G) : W T (Up T) := do
  let g ← text i 0 (check p r)
  match ← claim s r g with
  | some R => pure { s with run := R, signers := s.signers ++ [.inr (g.gid, i)] }
  | none => do
    keep (∃ n, s.insts[n]?.map (·.1) = some G.W.h ∧ s.mine ≠ some n)
    (fun x => { s with signers := s.signers ++ [.inl x] }) <$> text i 0 (Repair.recover p 0 i r)
/-- The answer to spare. For a signer of the box it gives the kept seeds that it shares with a corrupt party, and two
signers of one party there differ by 0. -/
def spared (s : Up T) (n : ℕ) (o : Option ℕ) (q : Party G) : Option (List Key) := do
  match ← s.signers[n]?, o with
  | .inl a, none => if Honest q then none else some ((common a.2.i q).map a.2.seed)
  | .inr a, none => if Honest q then none else s.run.map fun R => (common a.2 q).map (R.kept a.2)
  | .inl a, some n' => do
    let b ← (← s.signers[n']?).getLeft?
    if b.1.gid = a.1.gid ∧ b.2.i = a.2.i then some ((common a.2.i q).map fun C => xor (a.2.seed C) (b.2.seed C)) else none
  | .inr a, some n' => if s.signers[n']? = some (.inr a) then some ((common a.2 q).map fun _ => 0) else none
/-- The value of an offered seed on data outside the attacked key generation. -/
def valueOff (s : Up T) (gid : Dig) (x : Offer G) : Option (PieceSet G × Key) := match x.2 with
  | .inl y => some (x.1, y)
  | .inr (n, d) => ((s.signers[n]?.bind Sum.getLeft?).filter (·.1.gid = gid)).map fun a => (x.1, xor (a.2.seed x.1) d)
/-- Whether an offered seed meets its identifier on the data of the attacked key generation. An offer by offset to a seed
that a signer of the box holds is taken to meet it exactly at the offset 0. -/
def meets (s : Up T) (P : Public G) (x : Offer G) : W T (Option Bool) :=
  let plain (y : Key) : W T (Option Bool) := text i 0 do pure (some (decide (P.id x.1 = some (← seedId y P.sid x.1))))
  match x.2 with
  | .inl y => plain y
  | .inr (n, d) => match s.signers[n]?.bind Sum.getRight? with
    | some a => if a.2 ∈ x.1.1 then plain d else pure (some (decide (d = 0)))
    | none => pure none
/-- The call adopt. On the data of the attacked key generation it runs no Load, and notes a signer of the box if each set
whose piece i holds has an offered seed that meets its identifier. On other data it follows the game, and loses unless
h has a run beside the counted one. -/
def adopt (s : Up T) (r : RecoveryData G) (l : List (Offer G)) : W T ((Bool × List Bool × List Key) × Up T) := do
  let g ← text i 0 (check p r)
  match ← claim s r g with
  | some R => do
    let ok ← l.mapM (meets i s r.publicValues); let all := decide (∀ C ∈ held i, ∃ x ∈ l.zip ok, x.1.1 = C ∧ x.2 = some true)
    pure ((all, ok.filterMap id, []), { s with run := R, signers := s.signers ++ if all then [.inr (g.gid, i)] else [] })
  | none => do
    keep (∃ n, s.insts[n]?.map (·.1) = some G.W.h ∧ s.mine ≠ some n)
    (fun x => ((x.1.isSome, x.2), { s with signers := s.signers ++ x.1.toList.map fun a => .inl (g, a) })) <$>
      OptionT.lift ((install i r.publicValues (l.filterMap (valueOff s g.gid))).via (route i 0))
/-- The layer's answer to each call of the game below repair, where r numbers the counted run among the runs of h.
Requests to a signer of the attacked group go to the box. -/
def serve (r : ℕ) : (x : Call T) → Up T → Mid T (x.Reply × Up T)
  | .ora z, s => (·, s) <$> pub z
  | .name p, s => pure ((), if s.params = none ∧ p ∉ s.away ∧ Injective p.keys ∧ ∀ i, Honest i → s.vk i = some (p.keys i)
      then { s with params := p } else s)
  | .start i, s => match s.params with
    | some p => if Honest i ∧ s.insts.length < G.W.qRun ∧ (i = G.W.h → s.insts.countP (·.1 = i) < G.W.qG) then
        let mine := i = G.W.h ∧ s.insts.countP (·.1 = i) = r
        (fun e => (e.map .one, { s with
          insts := s.insts ++ [(i, e.map (.one 0 0))], firsts := s.firsts ++ [(i, e.getD ⟨0, 0, []⟩)]
          mine := if mine then some s.insts.length else s.mine })) <$> (start C' p i s.insts.length mine).run
      else pure (none, s)
    | none => pure (none, s)
  | .step m x, s => match s.params, s.insts[m]? with
    | some p, some (i, some a) => (step C' ld p i m s a x).run >>= fun o => (·, { s with
        insts := s.insts.set m (i, o.bind (·.2.1)), run := (o.map (·.2.2)).getD s.run }) <$>
        o.elim (spill i m a x).run fun y => pure (some y.1)
    | _, _ => pure (none, s)
  | .recover i x, s => match s.params with
    | some p => if Honest i then (recover p i s x).run >>= fun o => (fun b => ((o.isSome, b.getD []), o.getD s)) <$>
        o.elim (text i 0 (unboxed p 0 i x)).run fun _ => pure none
      else pure ((false, []), s)
    | none => pure ((false, []), s)
  | .request n l x, s => match s.signers[n]? with
    | some (.inl (g, a)) => (fun o => (o.1, { s with
        links := update s.links (n, l) o.2.1, log := o.2.2.map (g.gid, a.i, ·) ++ s.log })) <$>
        ((T.step g a.toShare (room s.log g.gid) x (s.links (n, l))).via a.answer).via pub
    | some (.inr (gid, i)) => (fun o : Option (Option (T.Rep x) × List (Note G)) =>
        (o.bind (·.1), { s with log := ((o.map (·.2)).getD []).map (gid, i, ·) ++ s.log })) <$>
        call (Op.request i (n, l) (room s.log gid).offer x)
    | none => pure (none, s)
  | .away i x, s => if Honest i ∧ ∀ p ∈ s.params, x.root ≠ some (.inl p) then
      (·, { s with away := (x.root.bind Sum.getLeft?).toList ++ s.away }) <$> (text i 0 (x.answer 0)).run
    else pure (none, s)
  | .spare n o q, s => pure (spared s n o q, s)
  | .adopt x q l, s => match s.params with
    | some p => if Honest q ∧ l.length ≤ G.n * G.width then (·.getD ((false, [], []), s)) <$> (adopt p q s x l).run
      else pure ((false, [], []), s)
    | none => pure ((false, [], []), s)
/-- A program on the calls below, read as code of a layer with no private oracle. -/
def alone {Q : Type} {R : Q → Type} (p : Prog Q R α) : Prog (Q ⊕ Empty) (Two R Nothing) α := p.via fun z => call (Sum.inl z)
/-- The layer for run r of h. It gets the identity keys from the box, answers each call by serve, and at the end hands the
forgery to the box if Check accepts its data and they are those of the attacked key generation. -/
def upper (T : Signer G) (r : ℕ) : Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) Unit (Op.Reply (T := T))
    (Option Dealt.Output) where
  σ := Up T
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone do
    let xi ← each G.n fun i => if Honest i then (text (T := T) i 0 (H (.identity 0))).run else pure none
    let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
    pure (vk, ⟨vk, none, [], [], [], none, none, [], fun _ => T.empty, []⟩)
  host x s := alone (serve C' ld r x s)
  last f s := alone <| OptionT.run do
    let p ← OptionT.mk (pure s.params); let g ← text G.W.h 0 (check p f.recoveryData)
    discard (OptionT.mk (pure (← claim s f.recoveryData g))); pure (f.ctx, f.msg, f.first, f.second)
end Rime.Estimates.Repair.Still.Keygen
