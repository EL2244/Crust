import Common.Hops.Statement.Boxes
import Rime.Mldsa87.Masked.Proof.SumsSpec
/-! # The masked form at ML-DSA-87: sessions, from the game after key generation to the box of attempts

The steps go in this order. Digests of the signers' calls in sessions do not collide, so nonces, pad seeds and coins
become fresh draws. A pad seed stays hidden until Reveal, and the nonces are drawn there. The digests of all honest
calls do not collide, and the pad of a commitment depends on its group, party and digest alone. Masks of honest pairs
become uniform, and responses become uniform but for their sum. The layer toSums plays this last game over the box of
attempts. The term terms adds the costs around the chance in that box. The steps cover the weak and the released win.
The strong win splits off before them (Sess.Twice). -/
open Common.Hop Rime.Mldsa87.MaskedForm.Masked
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Share
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.MaskedForm.Masked (Wraps Req)
variable {ρ : Row} {W : World ρ.n} {Q α : Type} {R : Q → Type}
/-- The setting of the masked form at a row and a world. -/
abbrev Gs (ρ : Row) (W : World ρ.n) : Setting := Masked.setting ρ W
/-- The masked signer at a row and a world. -/
abbrev Sg (ρ : Row) (W : World ρ.n) : Signer (Gs ρ W) := Masked.signer ρ W
/-- The inputs of the hash in sessions. -/
abbrev Pt := Masked.Point
/-- A caller of the game after key generation. -/
abbrev Player (ρ : Row) (W : World ρ.n) :=
  Dealt.Input (Gs ρ W) → Prog (Dealt.Call (Sg ρ W)) Dealt.Call.Reply Dealt.Output
/-- A game with the calls of the game after key generation. -/
abbrev Play (ρ : Row) (W : World ρ.n) := Game (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output
/-- The weak or the released win. -/
def claim (weak : Bool) : Win := if weak then .weak else .released
/-- The digest of 64 bytes in an answer of the hash. For a commitment it is the part before the pad. -/
def mark : (x : Pt ρ W) → x.Ans → Dig
  | .commit .., v => v.1 | .handle _, v | .token .., v | .nonce .., v | .coin .., v | .mask .., v | .session .., v | .challenges .., v => v
/-- The first 64 bytes of an answer of FIPS 204's hash. -/
def head (o : Out) : Dig := fun i => o (i.castLE (by decide))
/-- The first step of the game after key generation. -/
def start : Prog Q R (Dealt.Input (Gs ρ W) × Dealt.State (Sg ρ W)) := do
  let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Fin ρ.n → Key))
  pure ((rho, A, fun i => (W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩)
/-- What the caps on offers, commitments and sessions still allow. free says whether the cap on offers, which counts all
keys, leaves room. -/
def roomOf (s : Dealt.State (Sg ρ W)) (gid : Dig) (free : Bool) : Room :=
  let r := room (s.log.map (gid, ·)) gid; { r with offer := free && r.offer }

/-- A log of the honest signers' calls of the hash in sessions, with their digests. -/
abbrev Calls (ρ : Row) (W : World ρ.n) := List (Pt ρ W × Dig)
/-- Unequal inputs have unequal digests, and no two offers drew the same 48 bytes. -/
def Calls.Apart (l : Calls ρ W) : Prop :=
  (∀ a ∈ l, ∀ b ∈ l, a.2 = b.2 → a.1 = b.1) ∧ (l.filterMap fun | (.handle r, _) => some r | _ => none).Nodup
/-- It serves the calls of signer i as the game after key generation does, and logs those of the hash in sessions. -/
def noting (i : Fin ρ.n) (k : Fin ρ.n → Key) : (x : Ask (Gs ρ W) (Pt ρ W)) → Calls ρ W →
    Prog (Dealt.Ora (Sg ρ W)) Dealt.Ora.Ans (x.Reply Masked.Point.Ans × Calls ρ W)
  | .h x, l => (fun v => (v, (x, mark x v) :: l)) <$> call (R := Dealt.Ora.Ans) (Dealt.Ora.s (T := Sg ρ W) x)
  | x, l => (·, l) <$> Dealt.serves (T := Sg ρ W) i k x
variable (C' : PieceSet (Gs ρ W))
/-- The answers of the game after key generation, with this log. -/
def noted : (x : Dealt.Call (Sg ρ W)) → Dealt.State (Sg ρ W) × Calls ρ W →
    Prog (Dealt.Ora (Sg ρ W)) Dealt.Ora.Ans (x.Reply × Dealt.State (Sg ρ W) × Calls ρ W)
  | .request i l free x, (s, K) => match s.group, s.shares i with
    | some g, some (E, k) => (fun r => ((r.1.1, r.1.2.2),
        { s with links := update s.links (i, l) r.1.2.1, log := r.1.2.2.map (i, ·) ++ s.log }, r.2)) <$>
      (Masked.step g ⟨i, s.ks i, E⟩ (roomOf s g.gid free) x (s.links (i, l))).serve (noting i k) K
    | _, _ => pure ((none, []), s, K)
  | x, (s, K) => (fun r => (r.1, r.2, K)) <$> Dealt.answer C' x s
/-- The game with the log. If bad holds, the event is that the log is not apart. Otherwise it is a win with the log apart. -/
def logged (weak bad : Bool) : Play ρ W :=
  .on Dealt.Ora.law ((fun r => (r.1, r.2, [])) <$> start) (noted C') fun o s => if bad then pure (decide ¬ Calls.Apart s.2) else
    (· && decide (Calls.Apart s.2)) <$> raise ((dealtGame (Sg ρ W) (claim weak) C').last o s.1)

/-- The oracles of the later games: the hash in sessions (s), FIPS 204's hash (f), the digest of commitment number n
(tok), the pad by group, party and digest (pad), and the mask of an honest pair by label (mk). -/
inductive Low (ρ : Row) (W : World ρ.n)
  | s (x : Pt ρ W) | f (y : Bytes) | tok (n : ℕ) | pad (gid : Dig) (i : Fin ρ.n) (d : Dig) | mk (i j : Fin ρ.n) (lab : Dig)
abbrev Low.Ans : Low ρ W → Type | s x => x.Ans | f _ => Out | tok _ => Dig | pad .. => Wraps ρ | mk .. => Vec 7 Fq
/-- The law of Mask on uniform blocks. -/
def maskLaw : PMF (Vec 7 Fq) := (unif (Fin 138 → Block)).map maskOf
/-- The laws of these oracles. Masks are uniform if even holds, and follow maskLaw otherwise. -/
def Low.law (even : Bool) : (z : Low ρ W) → PMF z.Ans
  | s x => x.law | f _ => unif _ | tok _ => unif _ | pad .. => unif _ | mk .. => if even then unif _ else maskLaw
/-- A group identifier and a party. -/
abbrev Stem (ρ : Row) := Dig × Fin ρ.n
/-- A stored commitment: its number n among the Commits, the nonces x, the pad seed sd, the digest cm and the padded cells
sw. -/
structure Tok (ρ : Row) where (n : ℕ) (x : Fin ρ.K → Pair) (sd : Seed) (cm : Dig) (sw : Wraps ρ)
/-- cells holds the answers written over the commitment hash, and log the honest calls with their digests. sent holds, by
session identifier, attempt and party, each response that was sent, with its value before the masks of honest pairs.
opened and signed record the Reveals that answered and the Signs whose openings passed, and no step reads them. -/
structure Kept (ρ : Row) (W : World ρ.n) where
  (cells : Stem ρ × Seed → Option (Dig × Wraps ρ)) (log : List (Low ρ W × Dig))
  (sent : Dig × Fin ρ.K → Fin ρ.n → Option (Vec 7 Fq × Vec 7 Fq)) (opened : List (Fin ρ.n × Tok ρ × Session ρ W))
  (signed : List (Fin ρ.n × Tok ρ × Session ρ W × (Fin ρ.n → Wraps ρ)))
def Kept.empty : Kept ρ W := ⟨fun _ => none, [], fun _ _ => none, [], []⟩
def Kept.note (K : Kept ρ W) (z : Low ρ W) (d : Dig) : Kept ρ W := { K with log := (z, d) :: K.log }
/-- Unequal entries of the log have unequal digests. -/
def Kept.Apart (K : Kept ρ W) : Prop := ∀ a ∈ K.log, ∀ b ∈ K.log, a.2 = b.2 → a.1 = b.1
/-- A written answer exists at this input. -/
def Kept.written (K : Kept ρ W) : Pt ρ W → Bool | .commit gid i sd => (K.cells ((gid, i), sd)).isSome | _ => false
/-- The state of a link, as in the masked signer, with a stored commitment in place of the salt. -/
structure Link (ρ : Row) (W : World ρ.n) where (offer : Option Dig) (other : Option ((Dig × Tok ρ) × Option (Session ρ W)))
/-- How a game answers the two hashes (h, f), makes a commitment (close), completes it at Reveal (shown), and adds the
masks of honest pairs to a response (mask). -/
structure Sim (ρ : Row) (W : World ρ.n) {Q : Type} (R : Q → Type) where
  (h : (x : Pt ρ W) → Kept ρ W → Prog Q R x.Ans) (f : Bytes → Prog Q R Out)
  (close : Mat → Stem ρ → ℕ → Prog Q R (Option (Tok ρ))) (shown : Tok ρ → Prog Q R (Tok ρ))
  (mask : Fin ρ.n → SignerSet (Gs ρ W) → Dig × Fin ρ.K → Dig → Vec 7 Fq → Kept ρ W → Prog Q R (Vec 7 Fq × Kept ρ W))
abbrev KS (ρ : Row) (W : World ρ.n) {Q : Type} (R : Q → Type) := StateT (Kept ρ W) (Prog Q R)
/-- The cells of the images of K nonces. -/
def highs (A : Mat) (x : Fin ρ.K → Pair) : Wraps ρ := fun k => (cellOf (image A (x k))).wrap
/-- The masks that party i shares with the corrupt signers, with their signs. They come from F under the pair keys k. -/
def outer (i : Fin ρ.n) (k : Fin ρ.n → Key) (S : SignerSet (Gs ρ W)) (lab : Dig) : Vec 7 Fq := ∑ j,
  let m := if j ∈ S.1.erase i ∧ j ∈ W.C then maskOf (W.prf.use (k j) (.mask (pairNumber (G := Gs ρ W) i j) lab)) else 0
  if i < j then m else -m
/-- The challenge hashes of the picks, with 64 zero bytes where there is no pick. -/
def cts (p : Fin ρ.K → Option Pick) : Fin ρ.K → Bytes := fun k => (p k).elim (List.replicate 64 0) (·.ctilde)
/-- The number and the challenge input of each attempt with a response, as the log records them. -/
def given (p : Fin ρ.K → Option Pick) (z : Fin ρ.K → Option (Vec 7 Fq)) : List (ℕ × Bytes) :=
  (List.finRange ρ.K).filterMap fun k => (z k).bind fun _ => (p k).map (k, ·.point)
variable (m : Sim ρ W R)
/-- An honest call of the hash in sessions. It is logged unless a written answer exists. -/
def look (x : Pt ρ W) : KS ρ W R x.Ans :=
  fun K => (fun v => (v, if K.written x then K else K.note (.s x) (mark x v))) <$> m.h x K
/-- It runs a program on FIPS 204's hash and logs each call. -/
def onF (p : P α) : KS ρ W R α := fun K => p.serve (fun y K => (fun o => (o, K.note (.f y) (head o))) <$> m.f y) K
def up (p : Prog Q R α) : KS ρ W R α := fun K => (·, K) <$> p
def offer : KS ρ W R Dig := do look m (.handle (← up (sample (unif Seed))))
variable (g : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key)
/-- The masked response to attempt j under the challenge ch, if the accept test passes on the coins u. -/
def share (c : Session ρ W) (a : Tok ρ) (X : Dig) (u : Fin 64 → B 8) (j : Fin ρ.K) (ch : Challenge) : KS ρ W R (Option (Vec 7 Fq)) :=
  let N := shareOf E i c.S
  if accept ρ.Z ρ.L ρ.lnMZ ch N (a.x j) u then do
    let lab ← look m (.mask X j)
    some <$> m.mask i c.S (c.ssid, j) lab (modq (a.x j).1 + scale ch ((ρ.L : Fq)⁻¹ • modq N.1) + outer i k c.S lab)
  else pure none
/-- The steps of the masked signer on stored commitments, where n counts the Commits so far. The salt is not read, and
coins are uniform draws. Reveal writes the digest and the pad as the answer of the commitment hash at the seed that it
shows. -/
def step (room : Room) (n : ℕ) : (x : Req ρ W) → Link ρ W → KS ρ W R (Option x.Rep × Link ρ W × List (Note (Gs ρ W)))
  | .offer, s => if room.offer then do let u ← offer m; pure (some u, { s with offer := u }, [.offer]) else pure (none, s, [])
  | .commit u _, s => if s.offer = some u ∧ room.offer ∧ room.commit then do
      (← up (m.close g.A (g.gid, i) n)).elim (pure (none, { s with offer := none }, [.commit])) fun a => do
        modify (·.note (.tok n) a.cm); let u' ← offer m
        pure (some (a.cm, a.sw, u'), ⟨u', some ((u, a), none)⟩, [.offer, .commit])
    else pure (none, s, [])
  | .reveal u S cms sealed ctx M, s => match s.other with
    | some (a, none) => if a.1 = u ∧ i ∈ S.1 ∧ ctx.length < 256 then
        if cms i = a.2.cm then do
          let mu ← onF m (digest call g.pk (format ctx M)); let ct ← look m (.session g.gid mu S (cms ·) sealed)
          if room.bind ct then do
            let b ← up (m.shown a.2)
            modify fun K => { K with cells := update K.cells ((g.gid, i), b.sd) (some (b.cm, b.sw - highs g.A b.x))
                                     opened := (i, b, ⟨S, mu, ct, cms, sealed⟩) :: K.opened }
            pure (some b.sd, { s with other := some ((u, b), some ⟨S, mu, ct, cms, sealed⟩) }, [.bind S ct (format ctx M)])
          else pure (none, { s with other := none }, [])
        else pure (none, { s with other := none }, [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
  | .sign u sd, s => match s.other with
    | some (a, some c) => if a.1 = u then do
        let o ← each ρ.n fun j => if j ∈ c.S.1 then look m (.commit g.gid j (sd j)) else pure (c.commits j, 0)
        if ∀ j, (o j).1 = c.commits j then do
          modify fun K => { K with signed := (i, a.2, c, fun j => (o j).2) :: K.signed }
          let p ← onF m (Masked.picks g call c (∑ j, (o j).2))
          if ∃ j, (p j).isSome then do
            let X ← look m (.challenges c.ssid (cts p)); let coins ← up (sample (unif (Fin ρ.K → Fin 64 → B 8)))
            let z ← each ρ.K fun j => (p j).elim (pure none) fun x => share m i E k c a.2 X (coins j) j x.c
            pure (some z, { s with other := none }, [.answer c.ssid (given p z)])
          else pure (none, { s with other := none }, [])
        else pure (none, { s with other := none }, [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
/-- The state of the game after key generation, whose links are not read, with links on stored commitments and the kept
values. -/
structure State (ρ : Row) (W : World ρ.n) where
  (base : Dealt.State (Sg ρ W)) (links : Fin ρ.n × ℕ × ℕ → Link ρ W) (kept : Kept ρ W)
/-- The number of Commits in a log, those with a failed nonce among them. -/
def commits (l : List (Fin ρ.n × Note (Gs ρ W))) : ℕ := l.countP (·.2 matches .commit)
/-- The answers of a game with stored commitments. Calls other than hashes and requests are answered as after key
generation. -/
def answer : (x : Dealt.Call (Sg ρ W)) → State ρ W → Prog Q R (x.Reply × State ρ W)
  | .s x, s => (·, s) <$> m.h x s.kept
  | .f y, s => (·, s) <$> m.f y
  | .request i l free x, s => match s.base.group, s.base.shares i with
    | some g, some (E, k) => (fun r => ((r.1.1, r.1.2.2),
        ⟨{ s.base with log := r.1.2.2.map (i, ·) ++ s.base.log }, update s.links (i, l) r.1.2.1, r.2⟩)) <$>
      step m g i E k (roomOf s.base g.gid free) (commits s.base.log) x (s.links (i, l)) s.kept
    | _, _ => pure ((none, []), s)
  | x, s => (fun r => (r.1, { s with base := r.2 })) <$> (Dealt.answer C' x s.base).via fun z => sample z.law
/-- The verdict of the win. If sharp holds, the log must also be apart, with the verdict's own calls. -/
def final (weak sharp : Bool) (o : Dealt.Output) (s : State ρ W) : Prog Q R Bool :=
  if s.base.lost then pure false else s.base.group.elim (pure false) fun g =>
    (fun r => r.1 && (!sharp || decide r.2.Apart)) <$>
      onF m (verdict (Sg ρ W) (claim weak) call g.pk s.base.log o.1 o.2.1 o.2.2.1 o.2.2.2) s.kept
def begin : Prog Q R (Dealt.Input (Gs ρ W) × State ρ W) := (fun r => (r.1, ⟨r.2, fun _ => ⟨none, none⟩, .empty⟩)) <$> start
/-- The game with stored commitments under the simulation m. -/
def stored (even : Bool) (m : Sim ρ W (Low.Ans (ρ := ρ) (W := W))) (weak sharp : Bool) : Play ρ W :=
  .on (Low.law even) begin (answer C' m) (final m weak sharp)
abbrev L (ρ : Row) (W : World ρ.n) := Prog (Low ρ W) Low.Ans
/-- The K nonces of a Commit from uniform strings, or none if a draw fails. -/
def nonces (ρ : Row) : PMF (Option (Fin ρ.K → Pair)) := (unif (Fin ρ.K → Strings)).map fun X =>
  if ∀ k, (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (X k)).isSome then some fun k => (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (X k)).getD 0 else none
/-- It adds the masks that party i shares with honest signers, read from the oracle of masks, with their signs. -/
def inner (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) (_ : Dig × Fin ρ.K) (lab : Dig) (v : Vec 7 Fq) (K : Kept ρ W) :
    L ρ W (Vec 7 Fq × Kept ρ W) := (fun m => (v + ∑ j, if i < j then m j else -m j, K)) <$>
  each ρ.n fun j => if j ∈ S.1.erase i ∧ j ∉ W.C then call (Low.mk (min i j) (max i j) lab) else pure 0
/-- A response is uniform, but for the last honest one of its attempt, which makes the masks of honest pairs cancel. -/
def summed (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) (a : Dig × Fin ρ.K) (_ : Dig) (v : Vec 7 Fq) (K : Kept ρ W) :
    Prog Q R (Vec 7 Fq × Kept ρ W) :=
  (fun z => (z, { K with sent := update K.sent a (update (K.sent a) i (some (z, v))) })) <$>
    if ∀ j ∈ (S.1 \ W.C).erase i, (K.sent a j).isSome then
      pure (v - ∑ j ∈ (S.1 \ W.C).erase i, (K.sent a j).elim 0 fun y => y.1 - y.2)
    else sample (unif _)
/-- A written answer of the commitment hash, or else the oracle's answer. If split holds, the pad is read by group, party
and digest. -/
def reads {Q : Type} {R : Q → Type} (low : (z : Low ρ W) → Prog Q R z.Ans) (split : Bool)
    (cells : Stem ρ × Seed → Option (Dig × Wraps ρ)) : (x : Pt ρ W) → Prog Q R x.Ans
  | .commit gid i sd => (cells ((gid, i), sd)).elim
      (do let v ← low (.s (.commit gid i sd)); if split then (v.1, ·) <$> low (.pad gid i v.1) else pure v) pure
  | x => low (.s x)
/-- Commit draws the nonces and the seed, and calls the commitment hash. -/
def early : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) where
  h x _ := call (Low.s x)
  f y := call (Low.f y)
  close A st n := do (← sample (nonces ρ)).elim (pure none) fun x => do
    let sd ← sample (unif Seed); let v ← call (Low.s (.commit st.1 st.2 sd)); pure (some ⟨n, x, sd, v.1, highs A x + v.2⟩)
  shown := pure
  mask := inner
/-- Commit draws the nonces, the digest and the pad. Reveal draws the seed, and the commitment hash is then written there. -/
def late : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := { early with
  h := fun x K => reads call false K.cells x
  close := fun A _ n => do (← sample (nonces ρ)).elim (pure none) fun x => do
    let v ← sample (unif (Dig × Wraps ρ)); pure (some ⟨n, x, 0, v.1, highs A x + v.2⟩)
  shown := fun a => (fun sd => { a with sd := sd }) <$> sample (unif Seed) }
/-- A Commit that fails with the chance that a nonce fails, and otherwise sends the digest of its number and uniform
padded cells. -/
def blank {Q : Type} {R : Q → Type} (low : (z : Low ρ W) → Prog Q R z.Ans) (n : ℕ) : Prog Q R (Option (Tok ρ)) := do
  (← sample (nonces ρ)).elim (pure none) fun _ => do pure (some ⟨n, 0, 0, ← low (.tok n), ← sample (unif (Wraps ρ))⟩)
/-- Commit is blank. Reveal draws the seed and the nonces, by the sampler's law given that it does not fail. -/
def redrawn (split : Bool) : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := { early with
  h := fun x K => reads call split K.cells x
  close := fun _ _ n => blank call n
  shown := fun a => do
    let sd ← sample (unif Seed); pure { a with sd := sd, x := ← sample (each ρ.K fun _ => sampLaw (32 * ρ.V, 1) (ρ.V, 1)) } }
/-- The same with split pads and with responses by their sum. -/
def flat : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := { redrawn true with mask := summed }

/-- A session as toSums keeps it: its identifier, the pads of the honest signers that bound it, and each response that was
sent, with its masks for corrupt signers. -/
structure Entry (ρ : Row) (W : World ρ.n) where
  (ct : Dig) (pads : Fin ρ.n → Wraps ρ) (sent : Fin ρ.K → Fin ρ.n → Vec 7 Fq × Vec 7 Fq)
/-- The state of toSums. keys holds the pair keys that load named, cells the written answers of the commitment hash, and
entries the sessions in the order of the box. -/
structure Above (ρ : Row) (W : World ρ.n) where
  (rho : Key) (A : Mat) (ks : Fin ρ.n → Key) (img : Option (PieceSet (Gs ρ W) → Vec 8 Fq)) (keys : Fin ρ.n → Option (Fin ρ.n → Key))
  (group : Option (Group (Gs ρ W))) (links : Fin ρ.n × ℕ × ℕ → Link ρ W) (log : List (Fin ρ.n × Note (Gs ρ W)))
  (cells : Stem ρ × Seed → Option (Dig × Wraps ρ)) (entries : List (Entry ρ W))
/-- Programs that call the box of attempts and private oracles. -/
abbrev U (ρ : Row) (W : World ρ.n) := Prog (Sums.Call ρ W ⊕ Low ρ W) (Two Sums.Call.Reply Low.Ans)
def box (x : Sums.Call ρ W) : U ρ W x.Reply := call (Sum.inl x)
def side (z : Low ρ W) : U ρ W z.Ans := call (Sum.inr z)
def fips (y : Bytes) : U ρ W Out := box (.f y)
def toDig (b : Bytes) : Dig := fun i => b.getD i 0
/-- The number of the session with this identifier, or the count of sessions if it is new. -/
def Above.find (s : Above ρ W) (ct : Dig) : ℕ := s.entries.findIdx (·.ct = ct)
/-- One request to party i. Commit is blank. Reveal starts the session in the box at its first bind, takes the pads of
corrupt signers from their listed digests and those of honest signers from the entry, binds in the box and writes its
own pad to fit the cells. Sign tests the openings, computes the picks, and gets the flags from the box. A response is
uniform, unless the box gives the sum, which then fixes it. -/
def request (s : Above ρ W) (room : Room) : (x : Req ρ W) → Link ρ W → U ρ W ((Option x.Rep × Link ρ W × List (Note (Gs ρ W))) × Above ρ W)
  | .offer, l => if room.offer then do
      let u ← side (.s (.handle (← sample (unif Seed)))); pure ((some u, { l with offer := u }, [.offer]), s)
    else pure ((none, l, []), s)
  | .commit u _, l => if l.offer = some u ∧ room.offer ∧ room.commit then do
      (← blank side (commits s.log)).elim (pure ((none, { l with offer := none }, [.commit]), s)) fun a => do
        let u' ← side (.s (.handle (← sample (unif Seed))))
        pure ((some (a.cm, a.sw, u'), ⟨u', some ((u, a), none)⟩, [.offer, .commit]), s)
    else pure ((none, l, []), s)
  | .reveal u S cms sealed ctx M, l => match l.other with
    | some (a, none) => if a.1 = u ∧ i ∈ S.1 ∧ ctx.length < 256 then
        if cms i = a.2.cm then do
          let mu ← digest fips g.pk (format ctx M); let ct ← side (.s (.session g.gid mu S (cms ·) sealed))
          if room.bind ct then do
            let n := s.find ct
            let s ← if n < s.entries.length then pure s else do
              discard (box (.start S (toDig mu))); pure { s with entries := s.entries ++ [⟨ct, 0, 0⟩] }
            let e := s.entries.getD n ⟨ct, 0, 0⟩
            let pad ← each ρ.n fun j => if j ∈ S.1.erase i then
              (if j ∈ W.C then side (.pad g.gid j (cms j)) else pure (e.pads j)) else pure 0
            (← box (.bind n i (sealed - ∑ j, pad j - a.2.sw))).elim (pure ((none, { l with other := none }, []), s)) fun hv => do
              let sd ← sample (unif Seed); let mine := a.2.sw - fun j => (hv j).wrap
              pure ((some sd, { l with other := some ((u, a.2), some ⟨S, mu, ct, cms, sealed⟩) }, [.bind S ct (format ctx M)]),
                { s with cells := update s.cells ((g.gid, i), sd) (some (a.2.cm, mine)),
                         entries := s.entries.set n { e with pads := update e.pads i mine } })
          else pure ((none, { l with other := none }, []), s)
        else pure ((none, { l with other := none }, []), s)
      else pure ((none, l, []), s)
    | _ => pure ((none, l, []), s)
  | .sign u sd, l => match l.other with
    | some (a, some c) => if a.1 = u then do
        let gone := ((none, { l with other := none }, []), s)
        let o ← each ρ.n fun j => if j ∈ c.S.1 then reads side true s.cells (.commit g.gid j (sd j)) else pure (c.commits j, 0)
        if ∀ j, (o j).1 = c.commits j then do
          let p ← Masked.picks g fips c (∑ j, (o j).2)
          if ∃ j, (p j).isSome then do
            let X ← side (.s (.challenges c.ssid (cts p))); let n := s.find c.ssid; let e := s.entries.getD n ⟨c.ssid, 0, 0⟩
            let streams ← each ρ.K fun j => (p j).elim (pure none) fun x => some <$> fips x.ctilde
            (← box (.sign n i streams)).elim (pure gone) fun r => do
              let z ← each ρ.K fun j => if (r j).2.1 then do
                  let out := outer i k c.S (← side (.s (.mask X j)))
                  (fun z => some (z, out)) <$> (r j).2.2.elim (sample (unif _)) fun sum =>
                    pure (sum + out + ∑ h ∈ (c.S.1 \ W.C).erase i, ((e.sent j h).2 - (e.sent j h).1))
                else pure none
              pure ((some fun j => (z j).map (·.1), { l with other := none }, [.answer c.ssid (given p fun j => (z j).map (·.1))]),
                { s with entries := s.entries.set n { e with sent := fun j => update (e.sent j) i ((z j).getD 0) } })
          else pure gone
        else pure gone
      else pure ((none, l, []), s)
    | _ => pure ((none, l, []), s)
/-- How toSums answers a call. Calls of FIPS 204's hash, tries, deal and load go to the box. The layer keeps the hash in
sessions as an oracle of its own. -/
def host : (x : Dealt.Call (Sg ρ W)) → Above ρ W → U ρ W (x.Reply × Above ρ W)
  | .s x, s => (·, s) <$> reads side true s.cells x
  | .f y, s => (·, s) <$> fips y
  | .tries, s => (·, s) <$> box .tries
  | .deal img, s => (fun r => (r, r.elim s fun t => { s with img := some (update img C' t) })) <$> box (.deal img)
  | .load i E k, s => (fun r => (r, if r then { s with keys := update s.keys i (some k) } else s)) <$> box (.load i E)
  | .name gid vs, s => pure ((), match s.img with
    | some img => if s.group = none ∧ ∀ i ∉ W.C, (s.keys i).isSome then { s with group := some ⟨gid, s.rho, s.A, img, vs⟩ } else s
    | none => s)
  | .request i l free x, s => match s.group, s.keys i with
    | some g, some k => let r := room (G := Gs ρ W) (s.log.map (g.gid, ·)) g.gid
      (fun r => ((r.1.1, r.1.2.2), { r.2 with links := update s.links (i, l) r.1.2.1, log := r.1.2.2.map (i, ·) ++ s.log })) <$>
        request g i k s { r with offer := free && r.offer } x (s.links (i, l))
    | _, _ => pure ((none, []), s)
/-- The layer that plays the game after key generation over the box of attempts. It hands in the formatted message and the
first of the two signatures. -/
def toSums : Layer (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output
    (Key × Mat) (Sums.Call.Reply (ρ := ρ) (W := W)) (Bytes × Bytes) where
  σ := Above ρ W
  Z := Low ρ W
  V := Low.Ans
  ν := Low.law true
  first i := (fun ks => ((i.1, i.2, fun j => (W.identity.gen (ks j)).1),
    ⟨i.1, i.2, ks, none, fun _ => none, none, fun _ => ⟨none, none⟩, [], fun _ => none, []⟩)) <$> sample (unif (Fin ρ.n → Key))
  host := host C'
  last o _ := pure (format o.1 o.2.1, o.2.2.1)

/-- A bound on the calls in one step of the signer, and in one step of toSums. -/
def work (ρ : Row) : ℕ := (2 * ρ.n + 24) * (ρ.K + 1)
/-- The count of the games' own calls for N messages, with the first and the last step. -/
def mine (ρ : Row) (N : ℕ) : ℕ := work ρ * (N + 2)
/-- The moment of order a of one mask against the uniform law. -/
def maskMoment (a : ℝ) : ℝ := (moment a maskLaw (unif _) 1).toReal
/-- The count of masks of honest pairs that the step to uniform masks pays for: qC K n. -/
def drawn (ρ : Row) (W : World ρ.n) : ℕ := W.qC * ρ.K * ρ.n
abbrev isOra : Dealt.Call (Sg ρ W) → Bool := Dealt.Call.isOra
/-- The bound on the game after key generation, where y is the chance in the box of attempts: two collision terms, repeats
among the 48-byte values of offers and of pad seeds, the step to uniform masks at the order a, one step to a function
of small range, and one step of hiding for the seeds. -/
def terms (ρ : Row) (W : World ρ.n) (v : Gains) (N : ℕ) (a y : ℝ) : ℝ :=
  let n := mine ρ N; let μ : ℝ := W.qC / 2 ^ 384
  v.collide 1 n (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 385 + W.qC ^ 2 / 2 ^ 385 +
    (√(maskMoment a ^ (drawn ρ W / a) * y ^ (1 - 1 / a) + v.factor 1 n (2 ^ 512) + v.collide 1 n (1 / 2 ^ 512)
      + v.hideE 1 n μ) + v.hideX 1 n μ) ^ 2

/-- A claim on each row, world with fewer than T corrupt parties, set C', win and caller. -/
def Each (P : ∀ (ρ : Row) (W : World ρ.n), PieceSet (Gs ρ W) → Bool → Player ρ W → Prop) : Prop :=
  ∀ (ρ : Row) (W : World ρ.n) C' weak B, 0 < ρ.t → #W.C < ρ.t → P ρ W C' weak B
/-- The same, for a caller with the gains v and at most N messages. -/
def Ruled (P : ∀ (ρ : Row) (W : World ρ.n), PieceSet (Gs ρ W) → Bool → Player ρ W → Gains → ℕ → Prop) : Prop :=
  Each fun ρ W C' weak B => ∀ (v : Gains) N, v.Bounds isOra B → Sends isOra B N → P ρ W C' weak B v N
/-- A win has its log apart, or the log is not apart. -/
def Splits : Prop := Each fun ρ W C' weak B =>
  (dealtGame (Sg ρ W) (claim weak) C').chance B ≤ (logged C' weak false).chance B + (logged C' weak true).chance B
/-- The log is not apart only at a collision of digests or a repeat of the bytes of an offer. -/
def Clashes : Prop := Ruled fun ρ W C' weak B v N =>
  (logged C' weak true).chance B ≤ v.collide 1 (mine ρ N) (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 385
/-- With the log apart, nonces, pad seeds and coins are fresh draws, and masks of honest pairs come from an oracle by
label. -/
def Draws : Prop := Each fun _ _ C' weak B => (logged C' weak false).chance B ≤ (stored C' false early weak false).chance B
/-- A pad seed stays hidden until Reveal, at one step of hiding and the chance that two seeds are equal. -/
def Seals : Prop := Ruled fun ρ W C' weak B v N => let μ : ℝ := W.qC / 2 ^ 384
  ∃ p : ℝ, 0 ≤ p ∧ (stored C' false early weak false).chance B ≤ p + W.qC ^ 2 / 2 ^ 385 ∧
    Near p ((stored C' false late weak false).chance B) (v.hideX 1 (mine ρ N) μ) (v.hideE 1 (mine ρ N) μ)
/-- The nonces are drawn at Reveal, at no cost, since the pad hides their cells until then. -/
def Redraws : Prop := Each fun _ _ C' weak B =>
  (stored C' false late weak false).chance B ≤ (stored C' false (redrawn false) weak false).chance B
/-- The win asks that the log is apart, at one collision term. -/
def Parts : Prop := Ruled fun ρ _ C' weak B v N => (stored C' false (redrawn false) weak false).chance B ≤
  (stored C' false (redrawn false) weak true).chance B + v.collide 1 (mine ρ N) (1 / 2 ^ 512)
/-- The pad of a commitment is read by its digest, at one step to a function of small range. So a corrupt signer's pad is
fixed by the digest that it listed. -/
def Factors : Prop := Ruled fun ρ _ C' weak B v N => (stored C' false (redrawn false) weak true).chance B ≤
  (stored C' false (redrawn true) weak true).chance B + v.factor 1 (mine ρ N) (2 ^ 512)
/-- Masks of honest pairs become uniform, by Rényi divergence at the order a. -/
def Evens : Prop := Each fun ρ W C' weak B => ∀ a : ℝ, 1 < a → (stored C' false (redrawn true) weak true).chance B ≤
  maskMoment a ^ (drawn ρ W / a) * (stored C' true (redrawn true) weak true).chance B ^ (1 - 1 / a)
/-- Responses become uniform but for their sum, at no cost. -/
def Flats : Prop := Each fun _ _ C' weak B =>
  (stored C' true (redrawn true) weak true).chance B ≤ (stored C' true flat weak true).chance B
/-- The last game is at most the box of attempts under toSums. -/
def Boxes : Prop := Each fun ρ W C' weak B =>
  (stored C' true flat weak true).chance B ≤ (triesMasked ρ W C' weak).chance ((toSums C').run B)
/-- The steps together: the chance after key generation is at most terms at the chance in the box of attempts. -/
def Sessions : Prop := Ruled fun ρ W C' weak B v N => ∀ a : ℝ, 1 < a → (dealtGame (Sg ρ W) (claim weak) C').chance B ≤
  terms ρ W v N a ((triesMasked ρ W C' weak).chance ((toSums C').run B))
/-- A step of the signer makes at most work calls. -/
def Works : Prop := ∀ (ρ : Row) (W : World ρ.n) g a room x l, Law.Calls (fun _ => true) ((Sg ρ W).step g a room x l) (work ρ)
/-- How toSums answers a call of a hash, from its written answers. -/
def ans (cells : Stem ρ × Seed → Option (Dig × Wraps ρ)) : (x : Dealt.Call (Sg ρ W)) → U ρ W x.Reply
  | .s x => reads side true cells x | .f y => fips y | .tries => pure none | .deal _ => pure none | .load .. => pure false
  | .name .. => pure () | .request .. => pure (none, [])
/-- toSums passes a call of FIPS 204's hash on as one call, and answers a call of the hash in sessions by at most two
private calls, from at most qC written answers. A step makes at most work calls of oracles and sends at most two
messages to the box. -/
def Shape : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)),
  (toSums C').Reads isOra Sums.Call.isOra (·.cells) ans (max · 2) ∧
  ∃ Inv : Above ρ W → Prop, (∀ s, Inv s → {p | s.cells p ≠ none}.encard ≤ W.qC) ∧
    (toSums C').Steps isOra (Sum.elim Sums.Call.isOra fun _ => true) Inv (work ρ) ∧
    (toSums C').Steps isOra (onBelow Sums.Call.isOra) Inv (work ρ) ∧ (toSums C').Steps isOra (onBelow (!Sums.Call.isOra ·)) Inv 2
end Rime.Mldsa87.MaskedForm.Share
