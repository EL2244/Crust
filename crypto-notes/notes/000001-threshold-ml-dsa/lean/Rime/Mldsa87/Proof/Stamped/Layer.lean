import Rime.Mldsa87.Proof.BoxCall
import Rime.Mldsa87.Proof.Gains
/-! # The stamped form: the sessions over the box

The layer toBox plays the game after key generation over the box. It holds the digests cm, the pads, the stamps, a
private table for μ, and the masks shared with corrupt parties. It holds no mask of an honest pair: it draws a
response uniformly, or takes it from the sum that the box gives. A commitment is eligible if its party is the honest
party with the least number in its signer set. At the Bind of an eligible commitment the layer makes a plan, which
fixes the digest dg that a Sign must find. The hash of the batch is programmed to give dg once each honest commitment
in it has shown its pad. An answer of FIPS 204's hash on an input with the key's tr and a plan's dg carries the number
of the plan's commitment, hidden by the table of names. -/
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q α : Type} {R : Q → Type}
abbrev Gs (ρ : Row) (W : World ρ.n) : Setting := setting ρ W
abbrev Sg (ρ : Row) (W : World ρ.n) : Signer (Gs ρ W) := signer ρ W
abbrev Pt := Stamped.Point
/-- A caller of the game after key generation. -/
abbrev Player (ρ : Row) (W : World ρ.n) :=
  Dealt.Input (Gs ρ W) → Prog (Dealt.Call (Sg ρ W)) Dealt.Call.Reply Dealt.Output

/-- The tables: the hash of sessions, FIPS 204's hash, the digest cm of each commitment, pads by party and digest, masks
of honest pairs (which the games of the proof read, and toBox does not), the digest of each plan, the tables of a plan
for μ and for entries, and the table of names. -/
inductive Low (ρ : Row) (W : World ρ.n)
  | s (x : Pt ρ W) | f (y : Bytes) | tok (n : Fin W.qC) | pad (gid : Dig) (i : Fin ρ.n) (d : Dig)
  | mk (i j : Fin ρ.n) (lab : Dig) | dig (n : Fin W.qC) | mu (n : Fin W.qC) (y : Bytes) | ct (n : Fin W.qC) (mu : Dig)
  | digits (n : Fin W.qC) (mu : Dig) (k : Fin ρ.K) | offset (n : Fin W.qC) (mu : Dig) (k : Fin ρ.K) | gm (h : B 55)
abbrev Low.Ans : Low ρ W → Type
  | s x => x.Ans | f _ | mu .. => Out | tok _ | pad .. | dig _ | ct .. => Dig | mk .. => Vec 7 Fq
  | digits .. => Digits ρ | offset .. => Offsets | gm _ => B 9
/-- The law of a mask on uniform bytes. -/
def maskLaw : PMF (Vec 7 Fq) := (unif (Fin 138 → Block)).map maskOf
/-- The laws of the tables. Masks are uniform if even holds. -/
def Low.law (even : Bool) : (z : Low ρ W) → PMF z.Ans
  | s x => x.law | mk .. => if even then unif _ else maskLaw
  | f _ | mu .. | tok _ | pad .. | dig _ | ct .. | digits .. | offset .. | gm _ => unif _
abbrev Stem (ρ : Row) := Dig × Fin ρ.n
/-- A commitment with its number. -/
structure Tok (ρ : Row) (W : World ρ.n) where
  (n : Fin W.qC) (u : Dig) (S : SignerSet (Gs ρ W)) (body : Body ρ) (sd : Seed) (cm pad : Dig)
structure Link (ρ : Row) (W : World ρ.n) where (offer : Option Dig) (other : Option (Tok ρ W × Option (Batch ρ)))
/-- What the Bind of the eligible commitment n fixes: the signer set, the batch, tr and dg (D). The slot of a party holds
the commitment whose digest the batch lists there, or else the pad of the listed digest. -/
structure Plan (ρ : Row) (W : World ρ.n) where
  (n : Fin W.qC) (S : SignerSet (Gs ρ W)) (batch : Batch ρ) (slot : Fin ρ.n → Fin W.qC ⊕ Dig) (tr D : Dig)
/-- The programmed points of the commitment hash and of the batch hash, the commitments made, the pads shown and the
plans. -/
structure Book (ρ : Row) (W : World ρ.n) where
  (cells : Stem ρ × Seed → Option (Dig × Dig)) (stamps : Pt ρ W → Option Dig) (made : List (Fin W.qC × Fin ρ.n × Dig))
  (pads : Fin W.qC → Option Dig) (plans : List (Plan ρ W))
def Book.empty : Book ρ W := ⟨fun _ => none, fun _ => none, [], fun _ => none, []⟩
/-- The input of the batch hash that the plan stands for, once each pad in it is known. -/
def Plan.point (P : Plan ρ W) (gid : Dig) (pads : Fin W.qC → Option Dig) : Option (Pt ρ W) :=
  let v (j : Fin ρ.n) : Option Dig := (P.slot j).elim pads some
  if ∀ j ∈ P.S.1, (v j).isSome then some (.stamp gid P.S (P.batch.cms ·) P.batch.total fun j => (v j).getD 0) else none
/-- The points of the batch hash that the pad of commitment n completes. -/
def Book.due (b : Book ρ W) (gid : Dig) (i : Fin ρ.n) (n : Fin W.qC) : List (Pt ρ W × Dig) := b.plans.filterMap fun P =>
  if i ∈ P.S.1 ∧ P.slot i = .inl n then (P.point gid b.pads).map (·, P.D) else none
/-- The book after a commitment shows its opening and its pad. -/
def Book.bound (b : Book ρ W) (gid : Dig) (i : Fin ρ.n) (a : Tok ρ W) : Book ρ W :=
  let b := { b with cells := update b.cells ((gid, i), a.sd) (some (a.cm, a.pad)), pads := update b.pads a.n (some a.pad) }
  { b with stamps := (b.due gid i a.n).foldl (fun t p => update t p.1 (some p.2)) b.stamps }
/-- The commitment that party j made with the digest d. -/
def Book.find (b : Book ρ W) (j : Fin ρ.n) (d : Dig) : Option (Fin W.qC) := (b.made.find? (·.2 = (j, d))).map (·.1)
/-- The plan with the digest D. -/
def Book.under (b : Book ρ W) (D : Dig) : Option (Plan ρ W) := b.plans.find? (·.D = D)
/-- The length of the longest input from which a signer reads μ. -/
def longest (ρ : Row) : ℕ := 321 + ρ.most
/-- The plan whose tr and dg stand in the input y where an input of μ holds them. Longer inputs than a signer hashes go to
the base table. -/
def Book.over (b : Book ρ W) (y : Bytes) : Option (Plan ρ W) :=
  b.plans.find? fun P => y.take 64 = P.tr.bytes ∧ (y.drop 66).take 64 = P.D.bytes ∧ y.length ≤ longest ρ
/-- The input without the 64 bytes of dg. -/
def blanked (y : Bytes) : Bytes := y.take 66 ++ y.drop 130
/-- The answer with t in the place of bytes 55 to 63. -/
def renamed (o : Out) (t : B 9) : Out := fun i => if h : 55 ≤ i.val ∧ i.val < 64 then t ⟨i - 55, by omega⟩ else o i
section
variable (low : (z : Low ρ W) → Prog Q R z.Ans)
/-- The hash of sessions: a programmed point, or else a table. If split holds, a pad is read by party and digest. If
active holds, a session identifier, digits or an offset under the digest of a plan comes from that plan's tables. -/
def reads (split active : Bool) (b : Book ρ W) : (x : Pt ρ W) → Prog Q R x.Ans
  | .commit gid i sd => (b.cells ((gid, i), sd)).elim
      (do let v ← low (.s (.commit gid i sd)); if split then (v.1, ·) <$> low (.pad gid i v.1) else pure v) pure
  | .stamp gid S cms total pads => (b.stamps (.stamp gid S cms total pads)).elim (low (.s (.stamp gid S cms total pads))) pure
  | .session D mu => (if active then b.under D else none).elim (low (.s (.session D mu))) fun P => low (.ct P.n mu)
  | .digits D mu k => (if active then b.under D else none).elim (low (.s (.digits D mu k))) fun P => low (.digits P.n mu k)
  | .offset D mu k => (if active then b.under D else none).elim (low (.s (.offset D mu k))) fun P => low (.offset P.n mu k)
  | x => low (.s x)
/-- FIPS 204's hash. If active holds, an input under a plan is read from that plan's table, and if named holds too, its
answer names the plan. -/
def hashes (active named : Bool) (b : Book ρ W) (y : Bytes) : Prog Q R Out :=
  (if active then b.over y else none).elim (low (.f y)) fun P => do
    let o ← low (.mu P.n (blanked y))
    if named then (fun g => renamed o (Box.tag P.n + g)) <$> low (.gm (B.take 55 o)) else pure o
/-- The field slot of the plan that a commitment makes for a list of digests. -/
def slots (b : Book ρ W) (gid : Dig) (i : Fin ρ.n) (a : Tok ρ W) (cms : Fin ρ.n → Dig) : Prog Q R (Fin ρ.n → Fin W.qC ⊕ Dig) :=
  each ρ.n fun j => if j = i then pure (.inl a.n) else if j ∈ a.S.1 then
    (b.find j (cms j)).elim (.inr <$> low (.pad gid j (cms j))) (pure ∘ .inl) else pure (.inr 0)
end
/-- The Bind of this commitment makes a plan. -/
def Book.Opens (b : Book ρ W) (i : Fin ρ.n) (a : Tok ρ W) : Prop := Box.Leads i a.S ∧ a.n ∉ b.plans.map (·.n)
/-- The picks of all attempts. -/
def picks (hash : Bytes → Prog Q R Out) (A : Mat) (total : Wh ρ) (mu : Dig) (d : Fin ρ.K → Digits ρ) (y : Fin ρ.K → Offsets) :
    Prog Q R (Fin ρ.K → Option Pick) :=
  each ρ.K fun k => pick hash ρ.filt (pointAt A ρ.hidden mu (aim A (partsOf total) k (y k) (d k)))
/-- The masks that party i shares with corrupt signers, with their signs. -/
def outer (i : Fin ρ.n) (k : Fin ρ.n → Key) (S : SignerSet (Gs ρ W)) (lab : Dig) : Vec 7 Fq := ∑ j,
  let m := if j ∈ S.1.erase i ∧ j ∈ W.C then maskOf (W.prf.use (k j) (.mask (pairNumber (G := Gs ρ W) i j) lab)) else 0
  if i < j then m else -m
def cts (p : Fin ρ.K → Option Pick) : Fin ρ.K → Bytes := fun k => (p k).elim (List.replicate 64 0) (·.ctilde)
def given (p : Fin ρ.K → Option Pick) (z : Fin ρ.K → Option (Vec 7 Fq)) : List (ℕ × Bytes) :=
  (List.finRange ρ.K).filterMap fun k => (z k).bind fun _ => (p k).map (k, ·.point)
def commits (l : List (Fin ρ.n × Note (Gs ρ W))) : ℕ := l.countP (·.2 matches .commit)

/-- The state of the layer. sent holds, by session and attempt, each response that left, with its outer masks. -/
structure Above (ρ : Row) (W : World ρ.n) where
  (rho : Key) (A : Mat) (ks : Fin ρ.n → Key) (img : Option (PieceSet (Gs ρ W) → Vec 8 Fq)) (keys : Fin ρ.n → Option (Fin ρ.n → Key))
  (group : Option (Group (Gs ρ W))) (links : Fin ρ.n × ℕ × ℕ → Link ρ W) (log : List (Fin ρ.n × Note (Gs ρ W)))
  (book : Book ρ W) (sent : Dig × Fin ρ.K → Fin ρ.n → Vec 7 Fq × Vec 7 Fq)
abbrev U (ρ : Row) (W : World ρ.n) := Prog (Box.Call ρ W ⊕ Low ρ W) (Two Box.Call.Reply Low.Ans)
def box (x : Box.Call ρ W) : U ρ W x.Reply := call (Sum.inl x)
/-- The box holds FIPS 204's hash, the entries and the table of names. All other tables are the layer's own. -/
def below : (z : Low ρ W) → U ρ W z.Ans
  | .f y => box (.f y) | .ct n mu => box (.ct n mu) | .digits n mu k => box (.digits n mu k)
  | .offset n mu k => box (.offset n mu k) | .gm h => box (.gm h) | z => call (Sum.inr z)
variable (g : Group (Gs ρ W)) (i : Fin ρ.n) (k : Fin ρ.n → Key) (C' : PieceSet (Gs ρ W))
/-- The responses for the flags and sums that the box gave. A response is uniform, but for one that comes with a sum. -/
def shares (s : Above ρ W) (S : SignerSet (Gs ρ W)) (ct X : Dig) (r : Fin ρ.K → Bool × Option (Vec 7 Fq)) :
    U ρ W (Fin ρ.K → Option (Vec 7 Fq × Vec 7 Fq)) := each ρ.K fun j => if (r j).1 then do
    let out := outer i k S (← below (.s (.mask X j)))
    (fun z => some (z, out)) <$> (r j).2.elim (sample (unif _)) fun sum =>
      pure (sum + out + ∑ h ∈ (S.1 \ W.C).erase i, ((s.sent (ct, j) h).2 - (s.sent (ct, j) h).1))
  else pure none
/-- One session request, as the layer answers it. -/
def request (s : Above ρ W) (room : Room) :
    (x : Req ρ W) → Link ρ W → U ρ W ((Option x.Rep × Link ρ W × List (Note (Gs ρ W))) × Above ρ W)
  | .offer, l => if room.offer then do
      let u ← below (.s (.handle (← sample (unif Seed)))); pure ((some u, { l with offer := u }, [.offer]), s)
    else pure ((none, l, []), s)
  | .commit u _ S, l => if h : commits s.log < W.qC ∧ l.offer = some u ∧ i ∈ S.1 ∧ room.offer ∧ room.commit then do
      (← box (.commit i S)).elim (pure ((none, { l with offer := none }, [.commit]), s)) fun wh => do
        let n : Fin W.qC := ⟨_, h.1⟩
        let cm ← below (.tok n); let u' ← below (.s (.handle (← sample (unif Seed))))
        pure ((some (cm, wh, u'), ⟨u', some (⟨n, u, S, ⟨0, 0, 0⟩, 0, cm, 0⟩, none)⟩, [.offer, .commit]),
          { s with book := { s.book with made := (n, i, cm) :: s.book.made } })
    else pure ((none, l, []), s)
  | .bind u cms total, l => match l.other with
    | some (a, none) => if a.u = u then
        if cms i = a.cm then do
          let b ← if s.book.Opens i a then do
              let tr ← hashes below true true s.book g.pk.encode; let sl ← slots below s.book g.gid i a cms
              let D ← below (.dig a.n); discard (box (.activate a.n (partsOf total) fun j => (sl j).getLeft?))
              pure { s.book with plans := ⟨a.n, a.S, ⟨cms, total⟩, sl, B.take 64 tr, D⟩ :: s.book.plans }
            else pure s.book
          let sd ← sample (unif Seed); let a := { a with sd := sd, pad := ← sample (unif Dig) }
          pure ((some sd, { l with other := some (a, some ⟨cms, total⟩) }, []), { s with book := b.bound g.gid i a })
        else pure ((none, { l with other := none }, []), s)
      else pure ((none, l, []), s)
    | _ => pure ((none, l, []), s)
  | .sign u sd ctr ctx M, l => match l.other with
    | some (a, some c) => if a.u = u ∧ ctx.length ≤ 189 ∧ M.length ≤ ρ.most then do
        let l' := { l with other := none }; let h := reads below true true s.book; let f := hashes below true true s.book
        let o ← each ρ.n fun j => if j ∈ a.S.1 then h (.commit g.gid j (sd j)) else pure (c.cms j, 0)
        if ∀ j, (o j).1 = c.cms j then do
          let D ← h (.stamp g.gid a.S (c.cms ·) c.total fun j => (o j).2)
          let msg := format (D.bytes ++ ctr.bytes ++ ctx) M
          let mu ← muOf f g.pk msg; let ct ← h (.session D mu)
          if low ρ.wb ct then do
            let d ← each ρ.K fun j => h (.digits D mu j)
            if narrow d ∧ room.bind ct then do
              let p ← picks f g.A c.total mu d (← each ρ.K fun j => h (.offset D mu j))
              let r ← (s.book.under D).elim
                ((·.map (·.map fun f j => (f j, none))) <$> box (.askOff a.n ct fun j => (p j).map (·.c)))
                fun P => box (.ask a.n P.n mu)
              r.elim (pure ((none, l', []), s)) fun r => r.elim (pure ((some fun _ => none, l', []), s)) fun r => do
                let z ← shares i k s a.S ct (← below (.s (.challenges ct (cts p)))) r
                pure ((some fun j => (z j).map (·.1), l', [.bind a.S ct msg, .answer ct (given p fun j => (z j).map (·.1))]),
                  { s with sent := fun y => if y.1 = ct then update (s.sent y) i ((z y.2).getD 0) else s.sent y })
            else pure ((none, l', []), s)
          else pure ((none, l', []), s)
        else pure ((none, l', []), s)
      else pure ((none, l, []), s)
    | _ => pure ((none, l, []), s)
/-- How the layer answers each call. -/
def host : (x : Dealt.Call (Sg ρ W)) → Above ρ W → U ρ W (x.Reply × Above ρ W)
  | .s x, s => (·, s) <$> reads below true true s.book x
  | .f y, s => (·, s) <$> hashes below true true s.book y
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
/-- The layer. It hands μ of the forgery and its first string to the box. -/
def toBox : Layer (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output
    (Key × Mat) (Box.Call.Reply (ρ := ρ) (W := W)) (Dig × Bytes) where
  σ := Above ρ W
  Z := Low ρ W
  V := Low.Ans
  ν := Low.law true
  first i := (fun ks => ((i.1, i.2, fun j => (W.identity.gen (ks j)).1),
    ⟨i.1, i.2, ks, none, fun _ => none, none, fun _ => ⟨none, none⟩, [], .empty, 0⟩)) <$> sample (unif (Fin ρ.n → Key))
  host := host C'
  last o s := (·, o.2.2.1) <$> s.group.elim (pure 0) fun g => muOf (hashes below true true s.book) g.pk (format o.1 o.2.1)

/-- A bound on the calls of one step. -/
def work (ρ : Row) : ℕ := (2 * ρ.n + 28) * (ρ.K + ρ.m + 1)
/-- A bound on the layer's own calls for N messages, with those of the first and last steps. -/
def mine (ρ : Row) (N : ℕ) : ℕ := work ρ * (N + 2)
/-- The calls for one oracle call, where a call of the box counts as k: one call of the box and one of a table, or two of
tables. -/
def profile (k : ℕ) : ℕ := max (k + 1) 2
/-- The moment of order a of one mask against the uniform law. -/
def maskMoment (a : ℝ) : ℝ := (Hop.moment a maskLaw (unif _) 1).toReal
/-- A bound on the number of masks of honest pairs that a run reads. -/
def drawn (ρ : Row) (W : World ρ.n) : ℕ := W.qC * ρ.K * ρ.n
abbrev isOra : Dealt.Call (Sg ρ W) → Bool := Dealt.Call.isOra
/-- What a step with the pair of gains (x, e) makes of the bound y on the next game. -/
def past (x e y : ℝ) : ℝ := (√(y + e) + x) ^ 2
/-- A bound on the chance of equal digests, of an answer of FIPS 204's hash that begins as its input does, or of a new
commitment digest that an earlier Bind listed. -/
def stops (ρ : Row) (W : World ρ.n) (v : Gains) (n : ℕ) : ℝ :=
  v.collide 2 n (1 / 2 ^ 512) + max 0 (v.search 2 n (1 / 2 ^ 512)) + ((ρ.t + 1) * W.qC) ^ 2 / 2 ^ 513
/-- The bound, where y is the chance in the box. From the outside in, the steps rule out collisions of digests and of
fresh bytes, hide the openings, split off the pads, program the batch hash, stop at rare events, make masks uniform at
the order a, open the plans' tables and name μ. -/
def terms (ρ : Row) (W : World ρ.n) (v : Gains) (w : More) (N : ℕ) (a y : ℝ) : ℝ :=
  let n := mine ρ N; let μ : ℝ := W.qC / 2 ^ 384
  let fresh := past (v.freshX 2 n W.qC (1 / 2 ^ 512)) (v.freshE 2 n W.qC (1 / 2 ^ 512))
  v.collide 1 n (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 385 + W.qC ^ 2 / 2 ^ 385 +
    past (v.hideX 1 n μ) (v.hideE 1 n μ) (v.factor 1 n (2 ^ 512) + fresh (stops ρ W v n +
      maskMoment a ^ (drawn ρ W / a) * fresh (past (w.partX 2 n (2 ^ 440)) (w.partE 2 n (2 ^ 440)) y) ^ (1 - 1 / a)))

/-- The released win in the game after key generation is at most terms at the chance in the box. -/
def Sessions : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)) (B : Player ρ W), #W.C < ρ.t →
  ∀ (v : Gains) (w : More) N, v.Bounds isOra B → w.Bounds isOra B → Sends isOra B N → ∀ a : ℝ, 1 < a →
  (dealtGame (Sg ρ W) .released C').chance B ≤ terms ρ W v w N a ((Mldsa87.box ρ W C').chance ((toBox C').run B))
/-- How the layer answers an oracle call, from its book. -/
def ans (b : Book ρ W) : (x : Dealt.Call (Sg ρ W)) → U ρ W x.Reply
  | .s x => reads below true true b x | .f y => hashes below true true b y | .tries => pure none | .deal _ => pure none
  | .load .. => pure false | .name .. => pure () | .request .. => pure (none, [])
/-- The parts of a book that these answers read have at most qC entries each. -/
def Book.Small (b : Book ρ W) : Prop :=
  {p | b.cells p ≠ none}.encard ≤ W.qC ∧ {x | b.stamps x ≠ none}.encard ≤ W.qC ∧ b.plans.length ≤ W.qC
/-- The layer answers an oracle call by at most one call of the box, and a step makes at most work oracle calls and one
message below. -/
def Shape : Prop := (∃ k, profile k < 2 * k) ∧ ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Gs ρ W)),
  (toBox C').Reads isOra Box.Call.isOra (·.book) ans profile ∧
  ∃ Inv : Above ρ W → Prop, (∀ s, Inv s → s.book.Small) ∧
    (toBox C').Steps isOra (Sum.elim Box.Call.isOra fun _ => true) Inv (work ρ) ∧
    (toBox C').Steps isOra (onBelow Box.Call.isOra) Inv (work ρ) ∧ (toBox C').Steps isOra (onBelow (!Box.Call.isOra ·)) Inv 1
end Rime.Mldsa87.Share
