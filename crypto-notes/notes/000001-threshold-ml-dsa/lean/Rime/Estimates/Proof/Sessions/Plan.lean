import Common.Hops.Statement.Boxes
import Rime.Estimates.Proof.Sums
/-! # Suites 7 and 11: from the sessions of the masked signer to the box of attempts

The games between the game after key generation on residuals and the box of attempts (Proof.Sums), the steps between
them, and the layer toSums. The steps set collisions among the digests of honest calls aside, take the values of F
under honest keys as draws, keep the seed of a commitment hidden until Reveal, and draw the nonces late. They then
read each pad by group, party and digest, make the masks of honest pairs uniform, and make the responses uniform but
for their sum. toSums plays this last game over the box, which holds the hidden piece and the nonces. terms is the
bound that the steps give, as a function of the chance y of a win in the box. -/
open Common Common.Hop Rime.Estimates.Rest.Masked
noncomputable section
namespace Rime.Estimates.Rest.Share
open Classical Finset Function Shared.Games Common
open Rime.Estimates.Rest.Masked (Wraps Req)
variable {ρ : Row} {W : World ρ.n} {Q α : Type} {R : Q → Type}
/-- The setting of a row and a world. -/
abbrev Gs (ρ : Row) (W : World ρ.n) : Setting := Masked.setting ρ W
/-- The masked signer on residuals. -/
abbrev Sg (ρ : Row) (W : World ρ.n) : Signer (Gs ρ W) := Masked.signer ρ W
/-- The inputs of the hash that this signer uses. -/
abbrev Pt := Masked.Point
/-- A program that calls the game after key generation on this signer and hands in a forgery. -/
abbrev Player (ρ : Row) (W : World ρ.n) :=
  Dealt.Input (Gs ρ W) → Prog (Dealt.Call (Sg ρ W)) Dealt.Call.Reply Dealt.Output
abbrev Play (ρ : Row) (W : World ρ.n) := Game (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output
def claim (weak : Bool) : Win := if weak then .weak else .released
def mark : (x : Pt ρ W) → x.Ans → Dig
  | .commit .., v => v.1 | .handle _, v | .token .., v | .nonce .., v | .coin .., v | .mask .., v | .session .., v | .challenges .., v => v
def head (o : Out) : Dig := fun i => o (i.castLE (by decide))
def start : Prog Q R (Dealt.Input (Gs ρ W) × Dealt.State (Sg ρ W)) := do
  let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Fin ρ.n → Key))
  pure ((rho, A, fun i => (W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩)
def roomOf (s : Dealt.State (Sg ρ W)) (gid : Dig) (free : Bool) : Room :=
  let r := room (s.log.map (gid, ·)) gid; { r with offer := free && r.offer }

abbrev Calls (ρ : Row) (W : World ρ.n) := List (Pt ρ W × Dig)
def Calls.Apart (l : Calls ρ W) : Prop :=
  (∀ a ∈ l, ∀ b ∈ l, a.2 = b.2 → a.1 = b.1) ∧ (l.filterMap fun | (.handle r, _) => some r | _ => none).Nodup
def noting (i : Fin ρ.n) (k : Fin ρ.n → Key) : (x : Ask (Gs ρ W) (Pt ρ W)) → Calls ρ W →
    Prog (Dealt.Ora (Sg ρ W)) Dealt.Ora.Ans (x.Reply Masked.Point.Ans × Calls ρ W)
  | .h x, l => (fun v => (v, (x, mark x v) :: l)) <$> call (R := Dealt.Ora.Ans) (Dealt.Ora.s (T := Sg ρ W) x)
  | x, l => (·, l) <$> Dealt.serves (T := Sg ρ W) i k x
variable (C' : PieceSet (Gs ρ W))
def noted : (x : Dealt.Call (Sg ρ W)) → Dealt.State (Sg ρ W) × Calls ρ W →
    Prog (Dealt.Ora (Sg ρ W)) Dealt.Ora.Ans (x.Reply × Dealt.State (Sg ρ W) × Calls ρ W)
  | .request i l free x, (s, K) => match s.group, s.shares i with
    | some g, some (E, k) => (fun r => ((r.1.1, r.1.2.2),
        { s with links := update s.links (i, l) r.1.2.1, log := r.1.2.2.map (i, ·) ++ s.log }, r.2)) <$>
      (Masked.step g ⟨i, s.ks i, E⟩ (roomOf s g.gid free) x (s.links (i, l))).serve (noting i k) K
    | _, _ => pure ((none, []), s, K)
  | x, (s, K) => (fun r => (r.1, r.2, K)) <$> Dealt.answer C' x s
def logged (weak bad : Bool) : Play ρ W :=
  .on Dealt.Ora.law ((fun r => (r.1, r.2, [])) <$> start) (noted C') fun o s => if bad then pure (decide ¬ Calls.Apart s.2) else
    (· && decide (Calls.Apart s.2)) <$> raise ((dealtGame (Sg ρ W) (claim weak) C').last o s.1)

/-- The private oracles of these games: the hash at the signer's inputs, the hash of FIPS 204, the digest of a commitment
by its number, a pad by group, party and digest, and the mask of an honest pair by label. -/
inductive Low (ρ : Row) (W : World ρ.n)
  | s (x : Pt ρ W) | f (y : Bytes) | tok (n : ℕ) | pad (gid : Dig) (i : Fin ρ.n) (d : Dig) | mk (i j : Fin ρ.n) (lab : Dig)
/-- The type of the answer of each private oracle. -/
abbrev Low.Ans : Low ρ W → Type | s x => x.Ans | f _ => Out | tok _ => Dig | pad .. => Wraps ρ | mk .. => Vec 5 Fq
/-- The law of one mask made from uniform blocks. -/
def maskLaw : PMF (Vec 5 Fq) := (unif (Fin 99 → Block)).map maskOf
/-- The law of each answer. A mask is uniform if even holds, and otherwise has maskLaw. -/
def Low.law (even : Bool) : (z : Low ρ W) → PMF z.Ans
  | s x => x.law | f _ => unif _ | tok _ => unif _ | pad .. => unif _ | mk .. => if even then unif _ else maskLaw
/-- A group identifier and a party, the part of the input of a commitment beside its seed. -/
abbrev Stem (ρ : Row) := Dig × Fin ρ.n
/-- A stored commitment: its number among the Commits, its nonces, its seed, its digest and its padded cells. -/
structure Tok (ρ : Row) where (n : ℕ) (x : Fin ρ.K → Pair) (sd : Seed) (cm : Dig) (sw : Wraps ρ)
structure Kept (ρ : Row) (W : World ρ.n) where
  (cells : Stem ρ × Seed → Option (Dig × Wraps ρ)) (log : List (Low ρ W × Dig))
  (sent : Dig × Fin ρ.K → Fin ρ.n → Option (Vec 5 Fq × Vec 5 Fq)) (opened : List (Fin ρ.n × Tok ρ × Session ρ W))
  (signed : List (Fin ρ.n × Tok ρ × Session ρ W × (Fin ρ.n → Wraps ρ)))
def Kept.empty : Kept ρ W := ⟨fun _ => none, [], fun _ _ => none, [], []⟩
def Kept.note (K : Kept ρ W) (z : Low ρ W) (d : Dig) : Kept ρ W := { K with log := (z, d) :: K.log }
def Kept.Apart (K : Kept ρ W) : Prop := ∀ a ∈ K.log, ∀ b ∈ K.log, a.2 = b.2 → a.1 = b.1
def Kept.written (K : Kept ρ W) : Pt ρ W → Bool | .commit gid i sd => (K.cells ((gid, i), sd)).isSome | _ => false
/-- The state of a link: the offered handle, which an Offer or a Commit gives, and a commitment with its handle and, after
Reveal, its session. -/
structure Link (ρ : Row) (W : World ρ.n) where (offer : Option Dig) (other : Option ((Dig × Tok ρ) × Option (Session ρ W)))
structure Sim (ρ : Row) (W : World ρ.n) {Q : Type} (R : Q → Type) where
  (h : (x : Pt ρ W) → Kept ρ W → Prog Q R x.Ans) (f : Bytes → Prog Q R Out)
  (close : Mat → Stem ρ → ℕ → Prog Q R (Option (Tok ρ))) (shown : Tok ρ → Prog Q R (Tok ρ))
  (mask : Fin ρ.n → SignerSet (Gs ρ W) → Dig × Fin ρ.K → Dig → Vec 5 Fq → Kept ρ W → Prog Q R (Vec 5 Fq × Kept ρ W))
abbrev KS (ρ : Row) (W : World ρ.n) {Q : Type} (R : Q → Type) := StateT (Kept ρ W) (Prog Q R)
def highs (A : Mat) (x : Fin ρ.K → Pair) : Wraps ρ := fun k => (encodeHigh (Common.image A (x k))).wrap
/-- The sum of the masks that party i shares with the corrupt members of S under the label, with their signs. -/
def outer (i : Fin ρ.n) (k : Fin ρ.n → Key) (S : SignerSet (Gs ρ W)) (lab : Dig) : Vec 5 Fq := ∑ j,
  let m := if j ∈ S.1.erase i ∧ j ∈ W.C then maskOf (W.prf.use (k j) (.mask (pairNumber (G := Gs ρ W) i j) lab)) else 0
  if i < j then m else -m
/-- The challenge hash of each attempt, or zero bytes of the same length if the attempt has no pick. -/
def cts (p : Fin ρ.K → Option Pick) : Fin ρ.K → Bytes := fun k => (p k).elim (List.replicate 48 0) (·.ctilde)
/-- The attempts that have a response and a pick, each with its challenge input. Sign records this list. -/
def given (p : Fin ρ.K → Option Pick) (z : Fin ρ.K → Option (Vec 5 Fq)) : List (ℕ × Bytes) :=
  (List.finRange ρ.K).filterMap fun k => (z k).bind fun _ => (p k).map (k, ·.point)
variable (m : Sim ρ W R)
def look (x : Pt ρ W) : KS ρ W R x.Ans :=
  fun K => (fun v => (v, if K.written x then K else K.note (.s x) (mark x v))) <$> m.h x K
def onF (p : P α) : KS ρ W R α := fun K => p.serve (fun y K => (fun o => (o, K.note (.f y) (head o))) <$> m.f y) K
def up (p : Prog Q R α) : KS ρ W R α := fun K => (·, K) <$> p
def offer : KS ρ W R Dig := do look m (.handle (← up (sample (unif Seed))))
variable (g : Group (Gs ρ W)) (i : Fin ρ.n) (E : Slot (Gs ρ W) → Pair) (k : Fin ρ.n → Key)
def share (c : Session ρ W) (a : Tok ρ) (X : Dig) (u : Fin 64 → B 8) (j : Fin ρ.K) (ch : Challenge) : KS ρ W R (Option (Vec 5 Fq)) :=
  let N := shareOf E i c.S
  if accept ρ.Z ρ.L ρ.lnMZ ch N (a.x j) u then do
    let lab ← look m (.mask X j)
    some <$> m.mask i c.S (c.ssid, j) lab (modq (a.x j).1 + scale ch ((ρ.L : Fq)⁻¹ • modq N.1) + outer i k c.S lab)
  else pure none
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
structure State (ρ : Row) (W : World ρ.n) where
  (base : Dealt.State (Sg ρ W)) (links : Fin ρ.n × ℕ × ℕ → Link ρ W) (kept : Kept ρ W)
/-- The number of Commits in the log. -/
def commits (l : List (Fin ρ.n × Note (Gs ρ W))) : ℕ := l.countP (·.2 matches .commit)
def answer : (x : Dealt.Call (Sg ρ W)) → State ρ W → Prog Q R (x.Reply × State ρ W)
  | .s x, s => (·, s) <$> m.h x s.kept
  | .f y, s => (·, s) <$> m.f y
  | .request i l free x, s => match s.base.group, s.base.shares i with
    | some g, some (E, k) => (fun r => ((r.1.1, r.1.2.2),
        ⟨{ s.base with log := r.1.2.2.map (i, ·) ++ s.base.log }, update s.links (i, l) r.1.2.1, r.2⟩)) <$>
      step m g i E k (roomOf s.base g.gid free) (commits s.base.log) x (s.links (i, l)) s.kept
    | _, _ => pure ((none, []), s)
  | x, s => (fun r => (r.1, { s with base := r.2 })) <$> (Dealt.answer C' x s.base).via fun z => sample z.law
def final (weak sharp : Bool) (o : Dealt.Output) (s : State ρ W) : Prog Q R Bool :=
  if s.base.lost then pure false else s.base.group.elim (pure false) fun g =>
    (fun r => r.1 && (!sharp || decide r.2.Apart)) <$>
      onF m (verdict (Sg ρ W) (claim weak) call g.pk s.base.log o.1 o.2.1 o.2.2.1 o.2.2.2) s.kept
def begin : Prog Q R (Dealt.Input (Gs ρ W) × State ρ W) := (fun r => (r.1, ⟨r.2, fun _ => ⟨none, none⟩, .empty⟩)) <$> start
def stored (even : Bool) (m : Sim ρ W (Low.Ans (ρ := ρ) (W := W))) (weak sharp : Bool) : Play ρ W :=
  .on (Low.law even) begin (answer C' m) (final m weak sharp)
abbrev L (ρ : Row) (W : World ρ.n) := Prog (Low ρ W) Low.Ans
/-- The K nonces of a Commit on new uniform strings, or none if one draw fails. -/
def nonces (ρ : Row) : PMF (Option (Fin ρ.K → Pair)) := (unif (Fin ρ.K → Strings)).map fun X =>
  if ∀ k, (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (X k)).isSome then some fun k => (gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (X k)).getD 0 else none
def inner (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) (_ : Dig × Fin ρ.K) (lab : Dig) (v : Vec 5 Fq) (K : Kept ρ W) :
    L ρ W (Vec 5 Fq × Kept ρ W) := (fun m => (v + ∑ j, if i < j then m j else -m j, K)) <$>
  each ρ.n fun j => if j ∈ S.1.erase i ∧ j ∉ W.C then call (Low.mk (min i j) (max i j) lab) else pure 0
def summed (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) (a : Dig × Fin ρ.K) (_ : Dig) (v : Vec 5 Fq) (K : Kept ρ W) :
    Prog Q R (Vec 5 Fq × Kept ρ W) :=
  (fun z => (z, { K with sent := update K.sent a (update (K.sent a) i (some (z, v))) })) <$>
    if ∀ j ∈ (S.1 \ W.C).erase i, (K.sent a j).isSome then
      pure (v - ∑ j ∈ (S.1 \ W.C).erase i, (K.sent a j).elim 0 fun y => y.1 - y.2)
    else sample (unif _)
/-- The answer at an input of the hash: the written value if the input of a commitment has one, and otherwise that of the
private oracle. If split holds, the pad is read apart, by group, party and digest. -/
def reads {Q : Type} {R : Q → Type} (low : (z : Low ρ W) → Prog Q R z.Ans) (split : Bool)
    (cells : Stem ρ × Seed → Option (Dig × Wraps ρ)) : (x : Pt ρ W) → Prog Q R x.Ans
  | .commit gid i sd => (cells ((gid, i), sd)).elim
      (do let v ← low (.s (.commit gid i sd)); if split then (v.1, ·) <$> low (.pad gid i v.1) else pure v) pure
  | x => low (.s x)
def early : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) where
  h x _ := call (Low.s x)
  f y := call (Low.f y)
  close A st n := do (← sample (nonces ρ)).elim (pure none) fun x => do
    let sd ← sample (unif Seed); let v ← call (Low.s (.commit st.1 st.2 sd)); pure (some ⟨n, x, sd, v.1, highs A x + v.2⟩)
  shown := pure
  mask := inner
def late : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := { early with
  h := fun x K => reads call false K.cells x
  close := fun A _ n => do (← sample (nonces ρ)).elim (pure none) fun x => do
    let v ← sample (unif (Dig × Wraps ρ)); pure (some ⟨n, x, 0, v.1, highs A x + v.2⟩)
  shown := fun a => (fun sd => { a with sd := sd }) <$> sample (unif Seed) }
/-- A Commit that holds no nonce. It draws K nonces only to see whether a draw fails, and gives none if one does.
Otherwise it reads the digest at its number n and draws uniform padded cells, and its nonces and seed are zero. -/
def blank {Q : Type} {R : Q → Type} (low : (z : Low ρ W) → Prog Q R z.Ans) (n : ℕ) : Prog Q R (Option (Tok ρ)) := do
  (← sample (nonces ρ)).elim (pure none) fun _ => do pure (some ⟨n, 0, 0, ← low (.tok n), ← sample (unif (Wraps ρ))⟩)
def redrawn (split : Bool) : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := { early with
  h := fun x K => reads call split K.cells x
  close := fun _ _ n => blank call n
  shown := fun a => do
    let sd ← sample (unif Seed); pure { a with sd := sd, x := ← sample (each ρ.K fun _ => sampLaw (32 * ρ.V, 1) (ρ.V, 1)) } }
def flat : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := { redrawn true with mask := summed }

/-- A session as the layer keeps it: its identifier, the pads of the honest members that revealed, and each response that
was sent, with the sum of the masks that its sender shares with corrupt members. -/
structure Entry (ρ : Row) (W : World ρ.n) where
  (ct : Dig) (pads : Fin ρ.n → Wraps ρ) (sent : Fin ρ.K → Fin ρ.n → Vec 5 Fq × Vec 5 Fq)
/-- The state of the layer: ρ, A, the seeds of session keys, the images, the pair keys of each loaded party, the group,
the links, the log, the written values of commitments and the sessions. -/
structure Above (ρ : Row) (W : World ρ.n) where
  (rho : Key) (A : Mat) (ks : Fin ρ.n → Key) (img : Option (PieceSet (Gs ρ W) → Vec 6 Fq)) (keys : Fin ρ.n → Option (Fin ρ.n → Key))
  (group : Option (Group (Gs ρ W))) (links : Fin ρ.n × ℕ × ℕ → Link ρ W) (log : List (Fin ρ.n × Note (Gs ρ W)))
  (cells : Stem ρ × Seed → Option (Dig × Wraps ρ)) (entries : List (Entry ρ W))
/-- A program that calls the box of attempts and the private oracles. -/
abbrev U (ρ : Row) (W : World ρ.n) := Prog (Sums.Call ρ W ⊕ Low ρ W) (Two Sums.Call.Reply Low.Ans)
/-- A call of the box of attempts. -/
def box (x : Sums.Call ρ W) : U ρ W x.Reply := call (Sum.inl x)
/-- A call of a private oracle. -/
def side (z : Low ρ W) : U ρ W z.Ans := call (Sum.inr z)
/-- A call of the hash of FIPS 204, which the box answers. -/
def fips (y : Bytes) : U ρ W Out := box (.f y)
/-- The first 64 bytes of a string, with zeros at the end if the string is shorter. -/
def toDig (b : Bytes) : Dig := fun i => b.getD i 0
/-- The place of a session among the entries, or their number if it has none. -/
def Above.find (s : Above ρ W) (ct : Dig) : ℕ := s.entries.findIdx (·.ct = ct)
/-- How the layer answers one request. Commit sends uniform padded cells. Reveal gets the cells of the nonces' images from
the box and writes the pad that fits them at a new seed. Sign gets the flags from the box and sends a response for
each flag that is set. The response is uniform unless the box gives the sum of the attempt. In that case it is the
value that makes the honest responses add up to this sum plus the masks shared with corrupt members. -/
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
/-- How the layer answers each call. It passes f, tries, deal and load to the box, and keeps the pair keys of a load and
the group itself. It answers the hash at the signer's inputs by reads, and a request to a party by the function
request. -/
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
/-- The layer from the game after key generation on residuals to the box of attempts. It draws the seeds of session keys,
plays links, pads and masks itself, and hands in the formatted message and the first signature. -/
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

/-- A bound on the calls that one step of the signer, or of a game in this chain, makes. -/
def work (ρ : Row) : ℕ := (2 * ρ.n + 24) * (ρ.K + 1)
/-- A bound on the calls of the game's own steps for N messages and the verdict. -/
def mine (ρ : Row) (N : ℕ) : ℕ := work ρ * (N + 2)
def maskMoment (a : ℝ) : ℝ := (moment a maskLaw (unif _) 1).toReal
/-- A bound on the number of masks of honest pairs that the game reads: one for each party, in each attempt of each Commit
up to the cap. -/
def drawn (ρ : Row) (W : World ρ.n) : ℕ := W.qC * ρ.K * ρ.n
abbrev isOra : Dealt.Call (Sg ρ W) → Bool := Dealt.Call.isOra
def terms (ρ : Row) (W : World ρ.n) (v : Gains) (N : ℕ) (a y : ℝ) : ℝ :=
  let n := mine ρ N; let μ : ℝ := W.qC / 2 ^ 384
  v.collide 1 n (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 385 + W.qC ^ 2 / 2 ^ 385 +
    (√(maskMoment a ^ (drawn ρ W / a) * y ^ (1 - 1 / a) + v.factor 1 n (2 ^ 512) + v.collide 1 n (1 / 2 ^ 512)
      + v.hideE 1 n μ) + v.hideX 1 n μ) ^ 2

def Each (P : ∀ (ρ : Row) (W : World ρ.n), PieceSet (Gs ρ W) → Bool → Player ρ W → Prop) : Prop :=
  ∀ (ρ : Row) (W : World ρ.n) C' weak B, 0 < ρ.t → #W.C < ρ.t → P ρ W C' weak B
def Ruled (P : ∀ (ρ : Row) (W : World ρ.n), PieceSet (Gs ρ W) → Bool → Player ρ W → Gains → ℕ → Prop) : Prop :=
  Each fun ρ W C' weak B => ∀ (v : Gains) N, v.Bounds isOra B → Sends isOra B N → P ρ W C' weak B v N
def Splits : Prop := Each fun ρ W C' weak B =>
  (dealtGame (Sg ρ W) (claim weak) C').chance B ≤ (logged C' weak false).chance B + (logged C' weak true).chance B
def Clashes : Prop := Ruled fun ρ W C' weak B v N =>
  (logged C' weak true).chance B ≤ v.collide 1 (mine ρ N) (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 385
def Draws : Prop := Each fun _ _ C' weak B => (logged C' weak false).chance B ≤ (stored C' false early weak false).chance B
def Seals : Prop := Ruled fun ρ W C' weak B v N => let μ : ℝ := W.qC / 2 ^ 384
  ∃ p : ℝ, 0 ≤ p ∧ (stored C' false early weak false).chance B ≤ p + W.qC ^ 2 / 2 ^ 385 ∧
    Near p ((stored C' false late weak false).chance B) (v.hideX 1 (mine ρ N) μ) (v.hideE 1 (mine ρ N) μ)
def Redraws : Prop := Each fun _ _ C' weak B =>
  (stored C' false late weak false).chance B ≤ (stored C' false (redrawn false) weak false).chance B
def Parts : Prop := Ruled fun ρ _ C' weak B v N => (stored C' false (redrawn false) weak false).chance B ≤
  (stored C' false (redrawn false) weak true).chance B + v.collide 1 (mine ρ N) (1 / 2 ^ 512)
def Factors : Prop := Ruled fun ρ _ C' weak B v N => (stored C' false (redrawn false) weak true).chance B ≤
  (stored C' false (redrawn true) weak true).chance B + v.factor 1 (mine ρ N) (2 ^ 512)
def Evens : Prop := Each fun ρ W C' weak B => ∀ a : ℝ, 1 < a → (stored C' false (redrawn true) weak true).chance B ≤
  maskMoment a ^ (drawn ρ W / a) * (stored C' true (redrawn true) weak true).chance B ^ (1 - 1 / a)
def Flats : Prop := Each fun _ _ C' weak B =>
  (stored C' true (redrawn true) weak true).chance B ≤ (stored C' true flat weak true).chance B
def Boxes : Prop := Each fun ρ W C' weak B =>
  (stored C' true flat weak true).chance B ≤ (triesMasked ρ W C' weak).chance ((toSums C').run B)
def Sessions : Prop := Ruled fun ρ W C' weak B v N => ∀ a : ℝ, 1 < a → (dealtGame (Sg ρ W) (claim weak) C').chance B ≤
  terms ρ W v N a ((triesMasked ρ W C' weak).chance ((toSums C').run B))
def ans (cells : Stem ρ × Seed → Option (Dig × Wraps ρ)) : (x : Dealt.Call (Sg ρ W)) → U ρ W x.Reply
  | .s x => reads side true cells x | .f y => fips y | .tries => pure none | .deal _ => pure none | .load .. => pure false
  | .name .. => pure () | .request .. => pure (none, [])
def Shape : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)),
  (toSums C').Reads isOra Sums.Call.isOra (·.cells) ans (max · 2) ∧
  ∃ Inv : Above ρ W → Prop, (∀ s, Inv s → {p | s.cells p ≠ none}.encard ≤ W.qC) ∧
    (toSums C').Steps isOra (Sum.elim Sums.Call.isOra fun _ => true) Inv (work ρ) ∧
    (toSums C').Steps isOra (onBelow Sums.Call.isOra) Inv (work ρ) ∧ (toSums C').Steps isOra (onBelow (!Sums.Call.isOra ·)) Inv 2
end Rime.Estimates.Rest.Share
