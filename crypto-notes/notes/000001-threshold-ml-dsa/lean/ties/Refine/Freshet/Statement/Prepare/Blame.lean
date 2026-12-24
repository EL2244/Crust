import Refine.Freshet.Statement.Prepare.Played
import Refine.Freshet.Statement.Prepare.Bridge
/-!
# The preparation with cheaters: who is named, and who is left out

The coordinator is honest, one party y follows the protocol, and all other parties send any bytes. Each definition below says what one
call gives, first in the specification and then on the crate. Premises on hashes and on ML-KEM speak of the bytes at hand, and no claim
bounds the chance that they fail. A corrupt coordinator can name anyone, and no claim makes a name convince another party. No bound on
forgeries reads these claims.

The premises rest on duties of the host and of the links. The host shows y only the fronts that the coordinator holds, reads a reply only in the session and round of its request, gives settle each showing with the list that it asked for, and gives expose the parts for the dealer at hand. Three more follow, and later rounds rest on a fourth.
* Replies of rounds 4 and 6 and showings bear no signature, so the link from y to the coordinator must be authentic. Other bytes in the
  name of y can name y.
* The coordinator keeps the dealing of y with the seal that y made. This needs that link, or strong unforgeability of ML-DSA-87.
* The coordinator's seeds of rounds 6 and 8 are fresh and hidden from the senders, and its salt is drawn after the dealings. Else false
  rows and sums can be chosen to pass, and a false row can frame an honest dealer.
* The host fetches each parcel that a party lacks, and leaves out a dealer that does not supply it. Judge does not act on a verdict of
  missing, and a party echoes no count that lists a dealer whose points it lacks.

Limits. The claims go call by call. Prepare.Unnamed joins them, and covers the names that come from the decoding of replies in rounds 6
and 8 and from false lists of openings. Prepare.Caught says what the tests show of a false dealer. An honest dealer is cleared only if its
values are decoded and 2f senders give true sums: with N = 3f + 1 and f liars, all honest parties but one must reply in round 6. For a
dealer that fewer than 2f senders fit and that is not caught, the host must ask all senders (short), and Prepare.Caught says what expose
gives. No claim here says which dealers are short. A liar that shows nothing stays unnamed, and short lists nobody if more than f dealers are short. The ML-KEM key of a party that complains is its own choice, while the failure rate of FIPS 203 is for drawn keys.
-/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical Honest
open Refine.RangeKeys (A64 Wide sentTo)
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys.Spec (Vals cut seedBytes)
open Refine.Nilas (byteList)
open freshet.prepare
variable (O : Oracles) (g : Group)

/-! ## An honest party beside the coordinator -/

abbrev me (y : Drawn) : ℕ := y.joined.session.me
/-- The coordinator c and the state x of a party that drew y and sent out. The join at the party's place is its own, among any joins. The
coordinator is offered no other dealing in the party's name, and any dealings of others at any time. The party takes any parcels under
the fronts that c holds. -/
inductive Facing (y : Drawn) (out : Deal) : Checking → Dealt → Prop
  | starts {z : Greeted} {sh lives joins s₂ s₃ lasting keys body σ c asks x} : z.me ∈ g.s.parties →
      z.join O g sh lives s₂ lasting = .ok (y.joined, keys, body) → joins[z.me - 1]! = keys ++ σ →
      Checking.new O g sh lives joins = .ok (c, asks) → y.joined.draw O g asks[z.me - 1]! s₃ lasting = .ok y →
      y.«seal» O g = .ok (x, out) → Facing y out c x
  | keeps {c x} i front back : Facing y out c x → (i = me y → front = out.front ∧ back = out.back) →
      Facing y out (c.take O g i front back).2 x
  | takes {c x v x'} i pc : Facing y out c x → x.take O g i c.fronts[i - 1]! pc = .ok (v, x') → Facing y out c x'
  | hears {c x} l v : Facing y out c x → Facing y out (c.judge O g l v) x
  | drops {c x} i : Facing y out c x → Facing y out (c.leaveOut i) x
/-- The coordinator counts on c and reads any replies of round 6. It may have named more parties since. -/
def Opens (c : Checking) (req : Bytes) (replies : List Bytes) (j : Judging) : Prop := ∃ salt k seed j₀ more, salt.length = 32 ∧
  c.count O g salt = .ok (k, req) ∧ k.spares O g replies seed = .ok j₀ ∧ j = { j₀ with counted := j₀.counted.noted more }
/-- The party echoes this request and passes the test of echoes, and its reply is among the replies. -/
def Sends (x : Dealt) (req : Bytes) (replies : List Bytes) (s : Spared) : Prop := ∃ e a tags reply columns,
  x.check.1.echo O g req = .ok (e, a) ∧ e.spares O g tags = .ok (s, reply, columns) ∧ replies[x.session.me - 1]! = reply

/-! ## Complaints -/

/-- The 26 scores of the points v under the weights of a header. -/
def scores (sh : Shape) (sid : Bytes) (i : ℕ) (header : Bytes) (v : Vals) : Vals := let w := testWeights O g sh sid i (header.take g.scoresAt)
  maskedScores (v.take (sh.low g)) 128 16 w.1 ++ maskedScores (v.drop (sh.low g)) g.s.width 10 w.2
/-- **When a parcel fails.** Under a header that ends in the scores of rows d, points pass only with the scores of the points of d. The
parcel of an honest dealer fails if Decaps gives another secret whose stream has other scores. -/
def Fails : Prop :=
  (∀ sh sid i l (d : Dealing) top pc seed r, d.Ok g sh → top.length = g.scoresAt → let header := d.close O g sh sid i top
    receive O g sh sid i l header pc seed = .ok r →
      scores O g sh sid i header (r.low ++ r.high) = scores O g sh sid i header (d.lowAt g i l ++ d.highAt g i l)) ∧
  ∀ y x out l seed, Drew O g y → y.«seal» O g = .ok (x, out) → l ∈ y.present →
    let s := y.joined.session; let header := out.front.take g.headerLen
    let z k := scores O g s.shape s.sid s.me header (stream O s.sid s.me l k (s.shape.low g + s.shape.high g))
    z (O.decaps seed y.keys.ciphertexts[l - 1]!) ≠ z y.keys.secrets[l - 1]! →
      ¬ (receive O g s.shape s.sid s.me l header out.parcels[l - 1]! seed).toBool
/-- **Take.** On a front that the coordinator holds and the parcel that it names, the first verdict of an honest party is 2 if the tests
fail, and else 0. -/
def Took (x : Dealt) (i : ℕ) (front pc : Bytes) (r : Except Spec.Abort (ℕ × Dealt)) : Prop := ∀ y out c, Facing O g y out c x →
  front = c.fronts[i - 1]! → c.Fits O g i (me y) pc → x.verdicts[i - 1]! = 1 → ∃ v x', r = .ok (v, x') ∧ x'.verdicts[i - 1]!.val = v ∧
    v = if (receive O g c.shape c.sid i (me y) (front.take g.headerLen) pc x.seeds[i - 1]!).toBool then 0 else 2
/-- A reply of round 4 with the verdicts v, and a seed and a parcel for each complaint. -/
def reply (v : Bytes) (seed pc : ℕ → Bytes) : Bytes :=
  v ++ (g.s.parties.filter (v[· - 1]! = (2 : Fin 256))).flatMap fun i => seed i ++ pc i
/-- A later call in round 4: a dealing of i is offered, a reply of i is heard, or i is left out. -/
def later (c : Checking) : ℕ × Option (Bytes × Option Bytes) → Checking
  | (i, some (front, some back)) => (c.take O g i front back).2
  | (i, some (reply, none)) => c.judge O g i reply
  | (i, none) => c.leaveOut i
/-- Dealer i is out of the count, also after more dealings are offered, more replies are heard and more dealers are left out. -/
def Barred (z : Checking) (i : ℕ) : Prop :=
  ∀ (L : List (ℕ × Option (Bytes × Option Bytes))) salt k, (L.foldl (later O g) z).count O g salt = .ok k → i ∉ k.1.dealers
/-- **Judge**, from c to z on the bytes b of party l. -/
structure Judged (c : Checking) (l : ℕ) (b : Bytes) (z : Checking) : Prop where
  /-- The reply of an honest party names and drops the dealers that it complains of and whose dealings are still held, and nobody else. It finds its own dealing good. -/
  convicts : ∀ y out x, Facing O g y out c x → l = me y → b = x.check.2 → x.verdicts[l - 1]! = 0 ∧
    (∀ i ∈ g.s.parties, z.fronts[i - 1]! = if x.verdicts[i - 1]! = (2 : Fin 256) then [] else c.fronts[i - 1]!) ∧
    ∀ p, p ∈ z.named ↔ p ∈ c.named ∨ p ∈ g.s.parties ∧ x.verdicts[p - 1]! = (2 : Fin 256) ∧ c.fronts[p - 1]! ≠ []
  /-- In a well-formed reply of a party that joined, a complaint on a dealing that is still held names this party and keeps the dealer if it does not convict, as on a dealing that passes. -/
  lies : ∀ v seed pc, b = reply g v seed pc → l ∈ g.s.parties → c.Joined l → v.length = g.s.n →
    (∀ i, (seed i).length = 64 ∧ (pc i).length = c.shape.parcelLen g i l) → ∀ i ∈ g.s.parties, v[i - 1]! = (2 : Fin 256) →
    c.fronts[i - 1]! ≠ [] → ¬ c.Convicts O g i l (seed i) (pc i) →
      l ∈ z.named ∧ z.fronts[i - 1]! = c.fronts[i - 1]! ∧ (i ∈ z.named → i ∈ c.named ∨ i = l)
  /-- An honest dealer stays on any bytes of another party. Where they show a seed of the listed key and a parcel with the named digest,
  the parcel must be the true one, and Decaps must give the dealer's secret. -/
  stays : ∀ y out x, Facing O g y out c x → l ≠ me y → (∀ seed pc, seed ++ pc <:+: b → let key := keyDig O (O.kemKey seed)
      key = y.keys.digests[l - 1]! → Named O out.front l key pc →
        pc = out.parcels[l - 1]! ∧ O.decaps seed y.keys.ciphertexts[l - 1]! = y.keys.secrets[l - 1]!) →
    z.fronts[me y - 1]! = c.fronts[me y - 1]! ∧ (me y ∈ z.named → me y ∈ c.named)
  /-- On any bytes, it marks as left out exactly the dealers whose dealing it drops, and these stay out of the count. -/
  bars : c.Ok g → ∀ i ∈ g.s.parties, let Drops := c.fronts[i - 1]! ≠ [] ∧ z.fronts[i - 1]! = []
    (z.out[i - 1]! = true ↔ c.out[i - 1]! = true ∨ Drops) ∧ (Drops → Barred O g z i)
/-- **Leave out.** The invariant holds, nobody is named, this dealer alone is marked, and it stays out of the count. -/
def Dropped (c : Checking) (i : ℕ) (z : Checking) : Prop := z.Ok g ∧ z.named = c.named ∧ z.out = c.out.set (i - 1) true ∧
  (∀ salt k, z.count O g salt = .ok k → k.1.dealers = g.s.parties.filter fun p => p ≠ i ∧ c.fronts[p - 1]! ≠ []) ∧ Barred O g z i

/-! ## Spares -/

/-- Sender l gave for the dealer at place k the sums over the spares among these points. -/
def Gave (j : Judging) (k l : ℕ) (high : Vals) : Prop := let c := j.counted; let i := c.dealers[k]!
  cut j.sums[j.senders.idxOf l]! (2 * k) 2 = spotSums O g c.dealt.shape c.deal i (gather g high c.sorted[i - 1]!.spare)
/-- The string w is the part for dealer i of the showing that the state s gives on a request for counted dealers. -/
def Part (j : Judging) (s : Spared) (i : ℕ) (w : Bytes) : Prop := let n := j.counted.dealt.shape.showingLen g
  ∃ D all m, D.Sublist j.counted.dealers ∧ s.show O g (byteList D) = .ok all ∧ m < D.length ∧ D[m]! = i ∧ w = cut all (n * m) n
/-- The decoded values for the dealer at place k are those that y dealt. RangeKeys.Bridge.Decodes gives conditions for this. -/
def Decoded (j : Judging) (k : ℕ) (y : Drawn) : Prop :=
  let sh := j.counted.dealt.shape; let low := y.dealing.low[0]!; let spare := j.counted.sorted[me y - 1]!.spare
  cut j.seeds (sh.opened * k) sh.opened = seedsOf low spare ++ seedsOf (low.drop (sh.openingsAt g)) (spare.take (sh.keys * sh.spareKeys))
/-- **Examine**, with the result e for the dealer at place k. -/
structure Checked (j : Judging) (k : ℕ) (e : Examined) : Prop where
  /-- A dealer is caught, fails and is named if the decoded seed of a spare does not give its body or its digest. -/
  catches : let c := j.counted; let sh := c.dealt.shape; let i := c.dealers[k]!; let spare := c.sorted[i - 1]!.spare
    ∀ m < spare.length, let a := spare[m]!; let lot := form O g sh c.dealt.sid i a (seedBytes (cut j.seeds (sh.opened * k + 17 * m) 17))
      lot.body ≠ c.body g i a ∨ a < sh.keyLots ∧ cut (c.digests g i) (64 * a) 64 ≠ lot.digest →
        e.caught = true ∧ e.passes = false ∧ ∀ es, e ∈ es → i ∈ j.named es
  /-- An honest dealer whose values are decoded is not caught. Let at most f senders, the liars, give other sums than those of its points. It
  passes if 2f senders give these sums, and if it passes the misfits are the liars. An honest sender that holds its points, as Passes
  gives, is no liar. The showing of a liar does not stand, unless it opens the root to other points. -/
  clears : ∀ y out c x req replies, Facing O g y out c x → Opens O g c req replies j → j.counted.dealers[k]! = me y → Decoded g j k y →
    let high := y.dealing.highAt g (me y); let liars := j.senders.filter fun l => ¬ Gave O g j k l (high l)
    e.caught = false ∧ (liars.length ≤ g.s.f → (liars.length + 2 * g.s.f ≤ j.senders.length → e.passes = true) ∧
      (e.passes = true → e.misfits = liars)) ∧
    (∀ y' out' x' s, Facing O g y' out' c x' → Sends O g x' req replies s → s.earlier.held.high[me y - 1]! = high (me y') → me y' ∉ liars) ∧
    ∀ l ∈ liars, ∀ w, let spare := j.counted.sorted[me y - 1]!.spare
      (∀ v ∈ shown O g c.shape (pair c.sid (me y) l) (cut out.front (g.rootsAt + 48 * (l - 1)) 48) spare w, v = gather g (high l) spare) →
        ¬ j.Stands O g k l w
/-- **Settle**, on the results es and the bytes w that l shows for the dealers D, with the state and the results r after it. -/
structure Settled (j : Judging) (es : List Examined) (l : ℕ) (D : List ℕ) (w : Bytes) (r : Judging × List Examined) : Prop where
  /-- The showing of an honest sender stands for all counted dealers, whatever they dealt. It fails those of D for which the sender is
  a misfit, names those among them on whose sums 2f senders fit, and names nobody else. -/
  stands : ∀ y out c x req replies s, Facing O g y out c x → Opens O g c req replies j → Sends O g x req replies s → l = me y →
    D.Sublist j.counted.dealers → let n := c.shape.showingLen g; let Hit (e : Examined) := e.dealer ∈ D ∧ l ∈ e.misfits
    ∃ w', s.show O g (byteList D) = .ok w' ∧ (∀ m < D.length, j.Stands O g (j.counted.dealers.idxOf D[m]!) l (cut w' (n * m) n)) ∧
      (w = w' → r.2 = es.map (fun e => if Hit e then { e with passes := false } else e) ∧
        ∀ p, p ∈ r.1.counted.dealt.named ↔ p ∈ j.counted.dealt.named ∨ ∃ e ∈ es, (Hit e ∧ j.Fixed g e) ∧ e.dealer = p)
  /-- A misfit that is asked for no dealer twice and whose showing has the length asked for and does not stand is named, and the dealer keeps its result. -/
  falls : let n := j.counted.dealt.shape.showingLen g
    l ∈ g.s.parties → D.Nodup → w.length = n * D.length → ∀ k < es.length, ∀ m < D.length, es[k]!.dealer = D[m]! → l ∈ es[k]!.misfits →
      ¬ j.Stands O g k l (cut w (n * m) n) → l ∈ r.1.counted.dealt.named ∧ r.2[k]! = es[k]! ∧
        (D[m]! ∈ r.1.counted.dealt.named → D[m]! ∈ j.counted.dealt.named ∨ D[m]! = l)
  /-- On any bytes, a dealer keeps its result and, if it is not l itself, is not named, unless l is its misfit and a part of w stands. -/
  keeps : ∀ k < es.length, (l ∈ es[k]!.misfits → ∀ part, part <:+: w → ¬ j.Stands O g k l part) → r.2[k]! = es[k]! ∧
    (es[k]!.dealer ∈ r.1.counted.dealt.named → es[k]!.dealer ∈ j.counted.dealt.named ∨ es[k]!.dealer = l)
  /-- On any bytes, a dealer other than l is not named if fewer than 2f senders fit its sums. -/
  spares : ∀ k < es.length, ¬ j.Fixed g es[k]! →
    es[k]!.dealer ∈ r.1.counted.dealt.named → es[k]!.dealer ∈ j.counted.dealt.named ∨ es[k]!.dealer = l
/-- **Plan.** The dealers that serve are those whose results pass, and all names are kept. -/
def Planned (j : Judging) (es : List Examined) (p : Prepare.Planned) : Prop :=
  p.plan.passing.Perm ((es.filter (·.passes)).map (·.dealer)) ∧ p.counted.dealt.named = j.named es

/-! ## The claims -/

/-- **Complaints, in the specification.** -/
def Complaints : Prop := ∀ O g, g.s.Ok → Lengths O.toRange → Fails O g ∧ (∀ x i front pc, Took O g x i front pc (x.take O g i front pc)) ∧
  ∀ c, c.Ok g → (∀ l b, Judged O g c l b (c.judge O g l b)) ∧ ∀ i ∈ g.s.parties, Dropped O g c i (c.leaveOut i)
/-- **Spares, in the specification.** The results es are one for each counted dealer, in order. -/
def Spares : Prop := ∀ O g, g.s.Ok → Lengths O.toRange → ∀ j : Judging, j.Ok g →
  (∀ k < j.counted.dealers.length, Checked O g j k (j.examine O g k)) ∧ ∀ es, es.map (·.dealer) = j.counted.dealers →
    (∀ l D w, Settled O g j es l D w (j.settle O g es l D w)) ∧ ∀ seed p, j.plan O g es seed = .ok p → Planned j es p.1
/-- **The same on the crate's calls**, from states that keep their invariants, on the group of their session. That results come from examine on
the same state, as the last settle left them, is the host's duty. The crate's named gives the names on a list that matches. Prepares ties check, show and the other calls. -/
def OnCode : Prop := ∀ [X : Ext] O grp g, On X O grp g → Lengths O.toRange →
  (∀ x (i : Usize) (front pc : Slice U8), DealtGood g x → x.take grp i front pc ⦃ r x' => Took O g (dealtOf x) i.val (bytes front.val)
    (bytes pc.val) (match r with | .Ok v => .ok (v.val, dealtOf x') | .Err e => .error e) ⦄) ∧
  (∀ c (l : Usize), (checkingOf c).Ok g →
    (∀ b : Slice U8, (checkingOf c).Began g O → c.judge grp l b ⦃ z => Judged O g (checkingOf c) l.val (bytes b.val) (checkingOf z) ⦄) ∧
    (l.val ∈ g.s.parties → c.leave_out l ⦃ z => Dropped O g (checkingOf c) l.val (checkingOf z) ⦄)) ∧
  ∀ j, JudgingGood g j → (checkingOf j.counted.dealt).Began g O →
    (∀ k : Usize, k.val < j.counted.dealers.val.length → j.examine grp k ⦃ e => Checked O g (judgingOf j) k.val (examinedOf e) ⦄) ∧
    (∀ (es : Slice coordinator.Examined) (l : Usize) (D w : Slice U8), Matches j es.val → D.val.length < 2 ^ 32 →
      j.settle grp es l D w ⦃ j' fs => Settled O g (judgingOf j) (es.val.map examinedOf) l.val (nats D.val) (bytes w.val)
        (judgingOf j', fs.val.map examinedOf) ⦄) ∧
    ∀ (es : alloc.vec.Vec coordinator.Examined) (seed : A64), Matches j es.val → j.plan grp es seed ⦃ r =>
      ∀ p, r = .Ok p → Planned (judgingOf j) (es.val.map examinedOf) (coPlannedOf p.1) ⦄

/-- The calls of a run of seven parties. Dealer 7 sends the dealing forged, with a parcel for party 1 alone. Party 6 supplies no parcels, and
sends the reply sums in round 6 and the bytes showing when it is asked. The parties 1 to 5 are honest. -/
def Blamed [Ext] (grp : shape.Group) (u : Inputs) (forged : Deal) (sums showing : Bytes) : Prop :=
  let b (x : alloc.vec.Vec U8) := bytes x.val; let t (x : Bytes) := (vector (unbytes x)).deref; let H := { u with S := [1, 2, 3, 4, 5] }
  let Names (N : List ℕ) (c : coordinator.Checking) := ∀ p ∈ g.s.parties, p ∈ nats c.named.val ↔ p ∈ N
  Each u (fun l => value (party.hello grp (word l) (u.seed l 1) (u.lasting l))) (fun _ => any) fun x₁ =>
  Val (coordinator.lives grp (texts g u fun l => b (x₁ l).2)) any fun ls =>
  Each u (fun l => value ((x₁ l).1.join grp u.sh ls.deref (u.seed l 2) (u.lasting l))) (fun _ => any) fun x₂ =>
  Val (value (coordinator.Checking.new grp u.sh ls.deref (texts g u fun l => b (x₂ l).2.1 ++ u.sign l (b (x₂ l).2.2)))) any fun c₂ =>
  Each u (fun l => value ((x₂ l).1.deal grp (sentTo c₂.2 l) (u.seed l 3) (u.lasting l))) (fun _ => any) fun x₃ =>
  let d i := if i = 7 then forged else dealOf (x₃ i).2
  Val (u.S.foldlM (fun c i => Prod.snd <$> c.take grp (word i) (t (d i).front) (t (d i).back)) c₂.1) any fun c₃ =>
  Each H (fun l => (H.S ++ if l = 1 then [7] else []).foldlM (fun (x : party.Dealt) i => c₃.front (word i) >>= fun a =>
      Prod.snd <$> Run.step (x.take grp (word i) a (t (d i).parcels[l - 1]!))) (x₃ l).1)
    (fun l x => ∃ y out, me y = l ∧ Facing O g y out (checkingOf c₃) (dealtOf x)) fun x => Each H (fun l => (x l).check)
    (fun l y => (b y.2).take 7 = [0, 0, 0, 0, 0, 1, if l = 1 then 2 else 1]) fun x₄ =>
  Val (H.S.foldlM (fun c l => c.judge grp (word l) (x₄ l).2.deref) c₃) (Names [7]) fun c₄ =>
  Val (c₄.leave_out (word 6) >>= fun c => value (c.count grp u.salt)) (fun y => nats y.1.dealers.val = H.S) fun c₅ =>
  Each H (fun l => value ((x₄ l).1.echo grp c₅.2.deref)) (fun _ => any) fun x₅ =>
  Val (coordinator.relay grp (texts g H fun l => b (x₅ l).2)) any fun tags =>
  Each H (fun l => value ((x₅ l).1.spares grp (sentTo tags l))) (fun _ => any) fun x₆ =>
  Val (value (c₅.1.spares grp (texts g { u with S := H.S ++ [6] } fun l => if l = 6 then sums else b (x₆ l).2.1) (u.seed 0 6))) any fun j =>
  Val ((List.range 5).mapM fun k => j.examine grp (word k)) any fun es =>
  Val (j.disputes (vector es).deref (word 6)) (nats ·.val = [1]) fun D =>
  Val (j.settle grp (vector es).deref (word 6) D.deref (t showing)) (fun r => Names [6, 7] r.1.counted.dealt) fun r =>
  Val (value (r.1.plan grp (vector r.2.val) (u.seed 0 7)))
    (fun p => (nats p.1.plan.passing.val).Perm H.S ∧ Names [6, 7] p.1.counted.dealt) any
/-- **A run with two cheaters reaches a plan**, on the standards' hashes and the stand-ins of HonestLive. Party 1 complains of dealer 7 and
judge names it. Party 6 is left out as a dealer and is asked to show for dealer 1, and it is named after settle (the claim does not read the names between judge
and settle). The five honest dealers serve, and
no honest party is named. Once the honest parties have taken the dealings, their states meet Facing. -/
def BlameLive : Prop := Wide → ∃ X O grp g u, Hashed [] O ∧ Made X O 7#usize grp g ∧ Fair g u ∧ u.S = g.s.parties ∧
  shapeOf u.sh = ⟨[1], 0, 1, 1, 48, 15, 0⟩ ∧ ∃ forged sums showing, @Blamed O g X grp u forged sums showing

end Refine.Freshet.Prepare.Blame
