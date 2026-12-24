import Refine.Serac.Statement.Book
import Refine.Serac.Statement.Terms
/-! # The digest of a view names its message

All pads after the message read the digest d (section 6 of specs/serac.md). A trail lists what d has taken in. Each attempt in
flight has the d and the view of a trail, and d fixes its trail unless the hash collides. OnStreams writes the message of a step once more,
on any family of streams and with no layer key. With Once, each step is sent once. So, if Trails and Once speak of one attempt at each entry (not shown), two messages of a holder share no stream that uses
lists, unless the hash collides. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open serac.party (Party Approval)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Pads deg)
open Refine.Mldsa (read)
open Fips204 (Rq ntt)
open _root_.MoulinCores (Chal)
open Refine.SeedEngine.Batch (listed)
open Refine.Serac.Model (Approves)
open Common (Bytes)

/-- A label with an input. Two different ones collide if the first 64 bytes of the oracle agree on them. -/
abbrev Query := String × Bytes
def Collide (l l' : List Query) : Prop := ∃ x ∈ l, ∃ y ∈ l', x ≠ y ∧ digest x.1 x.2 = digest y.1 y.2

/-- The attempt with the formatted message, then the common part of each reply and the named kit, in their order. -/
inductive Trail | start (a : Ident) (M : Bytes) | reply (t : Trail) (b : Bytes) | kit (t : Trail) (κ : Ident)
namespace Trail
def d : Trail → Bytes
  | start a M => first a.1 a.2 (digest "serac/message" M)
  | reply t b => next t.d b
  | kit t κ => withKit t.d κ
/-- All calls of the oracle that give d. -/
def queries : Trail → List Query
  | start a M => [("serac/view", a.1 ++ le 1 a.2 ++ digest "serac/message" M), ("serac/message", M)]
  | reply t b => ("serac/reply", t.d ++ b) :: t.queries
  | kit t κ => ("serac/kit", t.d ++ κ.1 ++ le 2 κ.2) :: t.queries
def attempt : Trail → Ident | start a _ => a | reply t _ | kit t _ => t.attempt
def message : Trail → Bytes | start _ M => M | reply t _ | kit t _ => t.message
def replies : Trail → ℕ | start .. => 0 | reply t _ => t.replies + 1 | kit t _ => t.replies
def named : Trail → Option Ident | start .. => none | reply t _ => t.named | kit _ κ => some κ
/-- Digests have 64 bytes, and numbers fit their bytes. -/
def Formed : Trail → Prop
  | start a _ => a.1.length = 64 ∧ a.2 < 2 ^ 8
  | reply t _ => t.Formed
  | kit t κ => t.Formed ∧ κ.1.length = 64 ∧ κ.2 < 2 ^ 16
/-- The view after the replies, from the view s at the start. Reply number n is read as the reply to step n. -/
def view (p : Profile) (s : Shown) : Trail → Option Shown
  | start .. => some s
  | reply t b => (t.view p s).bind fun v => (take p v t.replies b).toOption.map (·.1)
  | kit t _ => t.view p s
end Trail

section
variable (sh : key.Share)
/-- The view at the start of an attempt with the signers S and the reply J', on the message of t. -/
def startOf (S : ℕ) (J : List ℕ) (t : Trail) : Shown :=
  opening sh.group.profile S J (Fips204.real.h (bytes sh.group.tr.val ++ t.message) 64)
/-- The flight x of attempt a lies on the trail t. -/
structure On (a : Opened Flying) (x : Flying) (t : Trail) : Prop where
  formed : t.Formed
  d : t.d = x.d
  names : t.attempt = a.key ∧ digest "serac/message" t.message = x.message ∧ t.named = x.kit.map (·.1)
  replies : t.replies = min (stages sh.group.profile + 1) (if x.waits then x.sent else x.sent + 1)
  view : t.view sh.group.profile (startOf sh a.signers (nats a.data.difference.val) t) = some x.view
  kit : ∀ κ ∈ x.kit, κ.2.signers.val = a.signers
/-- Names have 64 bytes, and each flight lies on a trail. -/
def Trailed (m : Memory Flying) : Prop :=
  (∀ x ∈ m.keys ++ m.kits.map (·.1), x.1.length = 64) ∧ ∀ a ∈ m.attempts, ∀ x ∈ a.flight, ∃ t, On sh a x t

/-- The input of a stream of pads with signer l, with a number or without. -/
def numbered (d : Bytes) (l : ℕ) (label : String) (i : ℕ) : Query :=
  (label, bytes sh.group.kid.val ++ d ++ le 1 i ++ (le 1 (min sh.me.val l) ++ le 1 (max sh.me.val l)))
def plain (d : Bytes) (l : ℕ) (label : String) : Query :=
  (label, bytes sh.group.kid.val ++ d ++ (le 1 (min sh.me.val l) ++ le 1 (max sh.me.val l)))
/-- The streams of pads with signer l in step n, on the digest d. A stage names the stage s of its block, and Answer the reply e to Open. -/
def padsUsed (S : ℕ) (d : Bytes) (n s : ℕ) (e : Bytes) (l : ℕ) : List Query :=
  let p := sh.group.profile
  if n = 0 then [numbered sh d l "serac/top" 0]
  else if n ≤ stages p then numbered sh d l "serac/stage" s :: if n < stages p then [] else
    numbered sh d l "serac/mask" 0 :: if p.kind = .First then ((listed S).insert sh.me.val).map (numbered sh d l "serac/tag") else []
  else if p.kind = .Second then [numbered sh d l "serac/release-pad" 0, numbered sh d l "serac/response" 0]
  else if n = stages p + 1 then ["serac/open-p", "serac/open-k"].map (plain sh d l)
  else ["serac/answer-p", "serac/answer-k", "serac/answer-mask"].map (plain sh (second d e) l)
/-- The input of the tag of signer a toward signer b in step n. -/
def tagInput (d : Bytes) (n a b : ℕ) : Query := ("serac/seal-tag", bytes sh.group.kid.val ++ d ++ le 1 n ++ le 1 a ++ le 1 b)
/-- All streams with signer l that step n reads: those of both tags under a seal, and those of pads. -/
def uses (S : ℕ) (d : Bytes) (n s : ℕ) (e : Bytes) (l : ℕ) : List Query :=
  (if SealsAt sh.group.profile n then [tagInput sh d n l sh.me.val, tagInput sh d n sh.me.val l] else []) ++ padsUsed sh S d n s e l
/-- Step n comes after n replies, and Answer after those of Open. -/
def Sending (t : Trail) (n : ℕ) : Prop := t.Formed ∧ n ≤ lastStep sh.group.profile ∧ t.replies = min (stages sh.group.profile + 1) n
end

/-- A stream for each signer and input, and the streams under layer keys. -/
abbrev Streams := ℕ → Query → Tape
def streams (layer : List Bytes) : Streams := fun l u => prf layer[l]! u.1 u.2

namespace OnStreams
variable (sh : key.Share) (τ : Streams) (hand : Bytes → Lot → Option Both) (S : ℕ) (d : Bytes)
/-- The other signers and the signs of their pads. -/
abbrev pairs : Pads := padsOf sh [] S []
def top (a : attempts.Attempt) : Bytes :=
  let p := sh.group.profile
  let pad (l b : ℕ) : ℕ := if (own sh S)[b]!.2.2.testBit l then number (read (τ l (numbered sh d l "serac/top" 0))
    ((((own sh S).take b).filter (·.2.2.testBit l)).map (topBytes p)).sum (topBytes p (own sh S)[b]!)) else 0
  (own sh S).zipIdx.flatMap fun x => le (topBytes p x.1)
    ((pairs sh S).others.foldl (fun n l => n ^^^ pad l x.2) (topBits sh a x.1) % 2 ^ (4 * stages p * x.1.2.1))
def stage (s : ℕ) (rest : List Fq) : Option Bytes :=
  let pad (l : ℕ) (x : Part × List Fq) : Draws (List Fq) :=
    if x.1.2.2.testBit l then padQ (τ l (numbered sh d l "serac/stage" s)) ((pairs sh S).sign l) x.2 else pure x.2
  ((pairs sh S).others.foldlM (fun v l => (((own sh S).zip v).mapM (pad l)).run' 0)
    ((own sh S).map fun x => ((rest.drop x.1).take x.2.1).map (weight pointQ 0 x.2.2 sh.me.val * ·))).map (qBytes ·.flatten)
def mask (point : Fp) : Option Bytes :=
  ((pairs sh S).others.foldlM (fun x l => (belowWide (τ l (numbered sh d l "serac/mask" 0)) 0).map fun π => x + (pairs sh S).sign l * (π.1 : Fp))
    (point * weight pointP 0 S sh.me.val)).map fun x => pBytes [x]
def tag (c : Rq) (a : attempts.Attempt) (v : ℕ) : Option (F × K) :=
  let ζ := a.zeta.val[(listed S).idxOf v]!
  (pairs sh S).others.foldlM (fun x l => let t := τ l (numbered sh d l "serac/tag" v)
      (do let π ← nextF t; let π' ← nextK t; pure (x.1 + (pairs sh S).sign l * π, x.2 + π') : Draws _).run' 0)
    ((elF ζ.1 + dot (elsF ((sh.sigmas.val.drop (256 * v)).take 256)) ((ntt c).toList.map inF)) * inF (weight pointQ 0 S sh.me.val),
      elK ζ.2 * weight (pointE (deg sh.group.profile.cores)) 0 S sh.me.val)
def tags (c : Rq) (a : attempts.Attempt) : Option (Bytes × F × K) := do
  let sent ← (pairs sh S).others.mapM (tag sh τ S d c a)
  let mine ← tag sh τ S d c a sh.me.val
  pure (sent.flatMap fun x => fBytes x.1 ++ kBytes x.2, mine.1 + elF a.shown.1, mine.2 + elK a.shown.2)
def release (s : Shown) (a : attempts.Attempt) (rest : List Fq) (point : Fp) (κ : items.Kit) (σ : Secrets) : Option Bytes := do
  let p := sh.group.profile
  let j := sh.me.val
  let P := pairs sh S
  let L := atSlot sh S
  let (top, low) ← weighed sh d s a rest
  let terms : List Four := (List.range (f p + 1)).map fun i =>
    (∑ b ∈ Finset.range (slots p), σ.top b i * (top[b]! * L b) + (σ.keys i).1 * L 0,
      ((σ.blinds i).1 * low + (σ.keys i).2.1) * inF (weight pointQ 0 S j),
      ((σ.blinds i).2.1 * inSix (point - s.d) + (σ.keys i).2.2.1) * inSix (weight pointP 0 S j),
      (σ.blinds i).2.2 * (failing (deg p.cores) κ s.d * L κ.slot.val) + (σ.keys i).2.2.2 * L 0)
  let x ← P.others.foldlM (fun x l => (x.mapM (padFour (τ l (numbered sh d l "serac/release-pad" 0)) (P.sign l))).run' 0) terms
  let z ← P.others.foldlM (fun z l => (padQ (τ l (numbered sh d l "serac/response" 0)) (P.sign l) z).run' 0) (response sh S s.c a)
  let last := x.flatMap fun y => kBytes y.2.2.2
  let keys := three (front σ.own)
  let (last, z) ← if j ∈ keepers sh S then (underWrap d j keys last, ·) <$> underLock d j (keys ++ kBytes σ.own.2.2.2) 1 z
    else pure (last, z)
  pure (x.flatMap (fun y => three (front y)) ++ last ++ qBytes z)
def among (overP overK : String) (x : Both) : Option Both :=
  (pairs sh S).others.foldlM (fun x l => x.shift (τ l (plain sh d l overP)) (τ l (plain sh d l overK)) ((pairs sh S).sign l)) x
def opens (κ : items.Kit) (kit nonce : Ident) (c : Chal) (D : ℕ) (β : Twin) (u : List Fp) : Option Bytes := do
  let p := sh.group.profile
  let (L, L', a) := (weights sh (everyone p), weights sh S, twin κ.screens)
  let Δ := statistic p.scale.val c u (resPs sh.gamma.val) + resP κ.mask - D
  let held := weigh p.scale.val c D (← hand kit.1 .pool) (← hand kit.1 (.kit kit.2)) (← hand kit.1 (.nonce nonce.1 nonce.2))
  Both.write <$> among sh τ S d "serac/open-p" "serac/open-k"
    ⟨[β.1 * inSix (Δ * L.1) - a.1 * inSix L'.1 - held.1], [β.2 * failing (deg p.cores) κ D * L.2 + a.2 * L'.2 + held.2]⟩
def answer (κ : items.Kit) (kit : Ident) (reply : Bytes) (e : Both) (z : List Fq) : Option Bytes := do
  let j := sh.me.val
  let d' := second d reply
  let (L, L', a) := (weights sh (everyone sh.group.profile), weights sh S, twin κ.screens)
  let ξ : Twin := (← (nextSix (keyTapes sh d').1).run' 0, kOf (read (keyTapes sh d').2 0 32))
  let factor : Twin := (e.p[0]! * inSix L'.1 + a.1 * inSix L.1, e.k[0]! * L'.2 + a.2 * L.2)
  let held ← hand kit.1 (.kit kit.2)
  let toward := (listed S).mapIdx fun i l =>
    twin κ.factors.val[i]! * factor - (held.p[1 + i]!, held.k[63 + i]!) + if l = j then ξ else 0
  let x ← among sh τ S d' "serac/answer-p" "serac/answer-k" ⟨toward.map (·.1), toward.map (·.2)⟩
  let y ← (pairs sh S).others.foldlM (fun y l => (padQ (τ l (plain sh d' l "serac/answer-mask")) ((pairs sh S).sign l) y).run' 0)
    (.zipWith (· + ·) (← lockOf d' j ξ) z)
  pure (sixesBytes x.p ++ wrapped d' j ξ.1 (x.k.flatMap kBytes) ++ qBytes y)
def «seal» (n : ℕ) (b : Bytes) : Bytes :=
  let (j, tag) := (sh.me.val, fun l a c => read (τ l (tagInput sh d n a c)) 0 32)
  if SealsAt sh.group.profile n then
    covered S d n j ((pairs sh S).others.flatMap fun l => tag l l j) b ++ (pairs sh S).others.flatMap fun l => tag l j l
  else b
/-- The message of step x.sent of attempt a in the flight x, from the item y that the step spends and the pools of m. hand gives the sums
of hand pads. -/
def step (secrets : ℕ → Bytes → ℕ → Secrets) (m : Memory Flying) (a : Opened Flying) (x : Flying) (y : Option pool.Item) : Option Bytes :=
  let (p, S, d) := (sh.group.profile, a.signers, x.d)
  if x.sent = 0 then some («seal» sh τ S d 0 (top sh τ S d a.data))
  else if x.sent ≤ stages p then match y with
    | some (.Block y) => do
      let sums ← stage sh τ S d y.stage.val (restOf sh x.view.c y)
      let masked ← if x.sent = stages p then mask sh τ S d x.point else pure []
      let tagged ← if x.sent = stages p ∧ p.kind = .First then tags sh τ S d x.view.c a.data else pure ([], x.own)
      pure («seal» sh τ S d x.sent (sums ++ masked) ++ tagged.1)
    | _ => none
  else x.kit.bind fun κ =>
    if p.kind = .Second then release sh τ S d x.view a.data x.rest x.point κ.2 (secrets S d κ.2.slot.val)
    else if x.sent = stages p + 1 then match y with
      | some (.Nonce y _) => ((m.pool κ.1.1).bind (m.pools[·]?)).bind fun β =>
        opens sh τ hand S d κ.2 κ.1 a.names[0]! (chal x.view.c) x.view.d (twin β.2.2) (resPs y.u.val)
      | _ => none
    else (Both.parse (1, 1) x.opened).bind fun e => answer sh τ hand S d κ.2 κ.1 x.opened e (response sh S x.view.c a.data)
end OnStreams
/-- The stage of a block. -/
def stageOf : Option pool.Item → ℕ | some (.Block y) => y.stage.val | _ => 0

/-- **d fixes its trail.** -/
def Fixed : Prop := ∀ t t' : Trail, t.Formed → t'.Formed → t.d = t'.d → t = t' ∨ Collide t.queries t'.queries

/-- **A trail, the signers and J' fix the attempt and the view in the model's label,** and the view holds w₁ as Model.Joined asks. -/
def Labelled : Prop := ∀ π (η : Model.Naming π) sh a a' x x' t, On sh a x t →
  Approves sh t.message x.message x.view.mu ∧ (0 < t.replies → x.view.w1 = (afterTop sh.group.profile x.view x.view.top).w1) ∧
  (On sh a' x' t → a.signers = a'.signers → a.data.difference = a'.data.difference →
    a.key = a'.key ∧ Model.view η sh t.message x = Model.view η sh t.message x')

/-- **All steps keep flights on trails,** under approvals of some message M. SpentOnce shows that other calls start no flight. An entry that
sends step n sends the message of OnStreams under the layer keys, in a flight x on a trail that goes on from the trail of an attempt in memory. The proof takes the attempt that the entry names and the item that
the step spends, but the clause names neither, so no claim joins them to those of Once. -/
def Trails : Prop := ∀ (P : Party) A secrets M, Approves P.share M (bytes A.message.val) (bytes A.mu.val) →
  (∀ m m' : Memory Flying, Trailed P.share m → (∀ x ∈ m'.keys ++ m'.kits.map (·.1), x.1.length = 64) →
    (∀ a ∈ m'.attempts, a ∈ m.attempts ∨ a.flight = none) → Trailed P.share m') ∧
  (∀ b x σ, Trailed P.share (memory flying P.pool) → Signing.signs P A secrets b = some (x, σ) → Trailed P.share σ.mem) ∧
  ∀ σ b r σ', Trailed P.share σ.mem → Signing.entry P A secrets σ b = some (r, σ') → Trailed P.share σ'.mem ∧
    ∀ len more, r = .ok (len, more) → more ≠ [] → (∀ a ∈ σ.mem.attempts, ∀ x ∈ a.flight, x.sent < lastStep P.share.group.profile) →
      (∀ a ∈ σ.mem.attempts, ∀ h ∈ σ.mem.items, a.names[0]? = some h.id → partOf h.item = 0) →
      ∃ a ∈ σ.mem.attempts, ∃ t x y, let n := a.flight.elim 0 (·.sent + 1)
        Sending P.share t n ∧ On P.share a x t ∧ x.sent = n ∧ (a.flight = none → t = .start a.key M) ∧
        (∀ x₀ ∈ a.flight, (∃ t₀, On P.share a x₀ t₀ ∧ (t = t₀ ∨ ∃ κ, t = .kit t₀ κ)) ∧ let x₁ := { x₀ with sent := n, waits := true }
          x = x₁ ∨ ∃ i σ₁, Signing.takeKit P σ i a x₁ (b.drop 10) = .ok (x, σ₁)) ∧
        (∀ z ∈ y, z ∈ σ.mem.items.map (·.item)) ∧ OnStreams.step P.share (streams (Signing.layer P))
          (hands P.share (Signing.layer P) a.signers) secrets σ.mem a x y = some more

/-- **A step reads the streams that uses lists, and no other,** in each family of streams. -/
def Reads : Prop := ∀ sh (τ τ' : Streams) hand secrets m (a : Opened Flying) (x : Flying) y,
  (∀ l ∈ (OnStreams.pairs sh a.signers).others, ∀ u ∈ uses sh a.signers x.d x.sent (stageOf y) x.opened l, τ l u = τ' l u) →
  OnStreams.step sh τ hand secrets m a x y = OnStreams.step sh τ' hand secrets m a x y

/-- **Streams are apart.** The list uses names no stream twice for one message (that no pad serves twice within a message is read off OnStreams). Two messages
that read one stream go on one trail, in one step and toward
one signer, and two answers follow one reply. -/
def Unshared : Prop := ∀ (sh : key.Share) S S' t t' n n' s s' e e' l l', let j := sh.me.val
  j < 32 → l < 32 → l' < 32 → l ≠ j → l' ≠ j → Sending sh t n → Sending sh t' n' → (uses sh S t.d n s e l).Nodup ∧
  ∀ u ∈ uses sh S t.d n s e l, u ∈ uses sh S' t'.d n' s' e' l' →
    l = l' ∧ (t = t' ∧ n = n' ∧ (stages sh.group.profile + 1 < n → e = e') ∨
      Collide (("serac/opened", t.d ++ e) :: t.queries) (("serac/opened", t'.d ++ e') :: t'.queries))

open _root_.MoulinCores Terms in
/-- **Pads with corrupt parties are a shift.** The model leaves out the pads with an end in the set C, and Terms takes C empty. The two
messages of a signer differ by these pads, which C holds: those of the step with signers in C and, in the first kind, the hand pads of helpers in C. No clause covers deposits. -/
def Shifted : Prop := ∀ π (R : Wire.Rings π) C C' j,
  (∀ T σ x y l m, Returns T (Run.ownSend (R := R) C C' σ x y j l) m → Returns T (Run.ownSend ∅ C' σ x y j l)
    (m + l.gather σ.crew j fun O => ∑ i ∈ (O ∩ C).erase j, SeedEngine.signed j i (T (.pads l) s(j, i)))) ∧
  ∀ panel T c named s₂ x ζ y ν l m, Returns T (Run.First.ownSend (R := R) panel C C' c named s₂ x ζ y ν j l) m →
    let from' (z : Wire.First.Lot) : z.Msg R := ∑ i ∈ (panel c \ π.signers c) ∩ C, T (.hands z) i j
    let hand := Wire.First.joined (from' (.pool l.kit.1)) (from' (.kit l.kit)) (from' (.nonce ν))
    let held : (l : Wire.First.Label R) → l.Msg
      | .open _ v => hand.weigh v
      | .answer .. => (fun i => (hand.screened i).1, fun i => (hand.screened i).2, 0)
      | .top .. | .stage .. => 0
    Returns T (Run.First.ownSend panel ∅ C' c named s₂ x ζ y ν j l)
      (m + l.gather c j fun O => ∑ i ∈ (O ∩ C).erase j, SeedEngine.signed j i (T (.pads l) s(j, i)) - held l)

def Labels : Prop := Fixed ∧ Labelled ∧ Trails ∧ Reads ∧ Unshared ∧ Shifted

end Refine.Serac
