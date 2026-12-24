import LargeFew.Statement.Wire.Game
import LargeFew.Statement.Claims

/-! # Frazil for large groups with few signers, on messages: the translator and the claims

The translator turns an adversary on messages into an adversary on the ideal steps. It passes each
call on, reads the book that the game shows, and makes up the messages. Rows, commitments and responses are uniform values of its own. A padded value, or a term
d_a, is uniform unless it is the last one under its label. Then it completes the sum: to Ω, to a uniform element with the number D, to a uniform value, to cut terms
that sum to 2^63 ξ_l + ∑ β_l ω under a fresh λ and fresh factors, or to the keys for the true verdict. It draws keys and MACs itself, notes the calls on
commitments, and sets Hash when a seed leaves or a position passes. It reads no secret and makes no search, if a function with point updates is read as a table. It
hands the named shares of makers on, and neither tests nor evaluates them. Running time is not counted, so the claims have content only for rings, rules and caps that
are cheap. A table with many entries, such as the rows of a name, is read entry by entry, and a last message draws some N'² elements for the N' signers of the
profile, which no premise bounds.

The claims bound one event, forgery, over ideal batches and for one key with exact noise. Setting Hash after the fact is a classical step. OneUse and Approved are
claims on the ideal steps, with no form on messages. No claim here says that honest parties sign.

**Limits.** The error is
layer, whose last term is the bound of RarelyGuessed. Collisions of digests and roots and repeated salts are not priced, since these are
ideal. Each honest pair has one common key, so a pair that reads two runs is left out. An early call of H₊ is paid on the ideal steps. The translator asks for a verdict as soon as all honest signers have answered on one view, and not at the first
call that opens a body. -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (bits smoothFactor)
open MoulinTables (Name)
open LargeTables (Long loss)
variable {p : Profile} (R : Rings p)

variable (p) in
/-- What the translator keeps on coins: the values that it has set on commitments, and for a signer, a salt, a coin and a value the first seed that gave this value in a
call. -/
structure Coins where
  (set : p.Signer × ℕ × ℕ × Word → Option Digest := fun _ => none) (log : p.Signer × ℕ × ℕ × Digest → Option Word := fun _ => none)
/-- What it keeps on sums: the terms d_a and the padded values that were sent, before the streams of bodies, the true values of W, and of e and e', by list and
position, and the values that it has set on locks. -/
structure Sums where
  (terms : p.Req → Name → p.Helper → Vec 6 Fq := 0) (sent : View p → p.Signer → Msg R := 0)
  (masked : Listing p → Fin 16 → R.P := 0) (opened : Listing p → Fin 16 → R.P × R.K := 0)
  set : View p × ℕ × p.Signer × R.K → Option (Vec 5 Fq) := fun _ => none
/-- What Mask and Release have shown at the last message on a view: D, and the verdict with Z, by position. -/
abbrev Shown := (Fin 16 → Option Long) × (Fin 16 → Option (Option (Vec 5 Fq)))

variable {R} (C : Finset p.Helper) (Cs : Finset p.Signer) {X : Type} {Y : X → Type}
namespace Coins
variable (M : Coins p)
/-- A call on a commitment, with the values that were set. -/
def read (j : p.Signer) (n i : ℕ) (e : Word) : With R X Y Digest := (M.set (j, n, i, e)).elim (look (.hash (.commit j n i e))) pure
/-- Notes a call with its answer. -/
def hear (j : p.Signer) (n i : ℕ) (e : Word) (c : Digest) : Coins p := { M with log := update M.log (j, n, i, c) ((M.log (j, n, i, c)).or (some e)) }
/-- The seeds that the calls so far give for the root. -/
def found (l : Listing p) (i : p.Signer) : Option Word := M.log (i, l.coin.1.salt i, l.coin.2, l.root i)
/-- The signer that does not go on, if ⊥ must be named before the last call by j: one whose entry is not the true one, or j if a preimage is missing. -/
def barred (l : Listing p) (j : p.Signer) : With R X Y (Option p.Signer) := do
  let c ← each p.N' fun i => if i ∈ l.signers \ Cs then look (.seal i (l.coin.1.salt i) l.coin.2) else pure 0
  pure ({i ∈ l.signers \ Cs | c i ≠ l.root i}.min.or (if ∃ i ∈ l.signers ∩ Cs, M.found l i = none then some j else none))
/-- The seed e has left, and its commitment is tied to it. -/
def tie (j : p.Signer) (n i : ℕ) (e : Word) : With R X Y (Coins p) := (fun c => { M with set := update M.set (j, n, i, e) (some c) }) <$> look (.seal j n i)
/-- The test of told seeds. Its calls are noted. -/
def test (j : p.Signer) (l : Listing p) (own : Word) (e : Seeds p) : With R X Y (Prop × Coins p) :=
  (fun c => (Gives j l own e c, l.signers.toList.foldl (fun M i => M.hear i (l.coin.1.salt i) l.coin.2 (e i) (c i)) M)) <$> opening M.read l e
end Coins
namespace Sums
variable (M : Sums R)
/-- A call on a lock, with the values that were set. -/
def read (v : View p) (i : ℕ) (j : p.Signer) (k : R.K) : With R X Y (Vec 5 Fq) := (M.set (v, i, j, k)).elim (look (.hash (.lock v i j k))) pure
/-- The rows and terms of a hand-off, where done holds the makers that have handed on x. -/
def handing (done : Set p.Helper) (Ω : Name → Vec 6 Fq) (a : p.Helper) (x : p.Req) : With R X Y ((Rows R × (Fin p.most → Slot R → Vec 6 Fq)) × Sums R) := do
  let r ← look (.rows x)
  let d ← eachAttempt x fun n => let O := (makers C x n).erase a
    if a ∉ makers C x n then pure 0 else if ∀ l ∈ O, l ∈ done then pure (Ω n - ∑ l ∈ O, M.terms x n l) else sample (unif (Vec 6 Fq))
  let kept (n : Name) : Vec 6 Fq := ∑ g, ∑ s with n = nameOf x.attempts g.val s.val, d g s
  pure ((sentBy x a (r a), d), { M with terms := update M.terms x fun n => update (M.terms x n) a (kept n) })
/-- What the values hold beside the shares of the honest signers: the weighed rows of honest senders, and the points y of corrupt ones. -/
def rest (y : p.Helper → Wires R) (x : p.Req) : With R X Y (Slot R → Rows R) :=
  (fun r => weigh x ∅ fun a => if a ∈ C then (y a).rows 0 else r a) <$> look (.rows x)
/-- Terms of the members of H that are uniform given their sum, from uniform values t. The member j takes what the others leave. -/
def split {A : Type} [AddCommGroup A] (H : Finset p.Signer) (j : p.Signer) (total : A) (t : p.Signer → A) (l : p.Signer) : A :=
  if l = j then total - ∑ i ∈ H.erase j, t i else t l
/-- Position i has passed, and the honest responses sum to Z. The streams of all honest locks are set. -/
def unlock (j : p.Signer) (v : View p) (i : ℕ) (Z : Vec 5 Fq) : With R X Y (Sums R) := do
  let H := v.list.signers \ Cs; let z := split H j Z (← sample (unif (p.Signer → Vec 5 Fq)))
  H.toList.foldlM (fun (M : Sums R) l => do
    pure { M with set := update M.set (v, i, l, ← look (.sigma v i l true)) (some ((← look (.ahead v i l)) - z l)) }) M
/-- The sum of all honest padded values on the view v, at the last message, which j sends. -/
def closing (y : p.Helper → Wires R) (j : p.Signer) (v : View p) (d : Shown) : With R X Y (Msg R × Sums R) := do
  let l := v.list; let H := l.signers \ Cs; let σ ← rest C y l.coin.1; let r := Wire.terms σ v; let e := said R v
  -- Mask and Open.
  let W ← sample (unif (Fin 16 → R.P)); let E ← sample (unif (Fin 16 → R.P × R.K))
  let M := { M with
    masked := update M.masked l fun i => if Masks v i then withNumber (W i) ((d.1 i).getD 0) else M.masked l i
    opened := update M.opened l fun i => if Opens v i then E i else M.opened l i }
  -- Answer. The wire ω is e* + a.
  let ξ : p.Signer → Xi R.w R.s ← each p.N' fun o => if o ∈ H ∧ ∃ i, Answers v i then look (.xi v o) else pure 0
  let key ← sample (unif (Fin 16 → R.P)); let β ← sample (unif (Fin 16 → p.Signer → R.P)); let t₀ ← sample (unif (p.Signer → p.Signer → R.P))
  let ω (i : Fin 16) := (e.2 i).1 - (M.opened l i).1 + key i * (M.masked l i - (said R (before v)).1 i)
  let t := split H j (fun o => R.wide.top (ξ o) + (∑ i : Fin 16, if Answers v i then β i o * ω i else 0) - r.2.2.1 o) t₀
  -- Bodies. The keys for the true verdict show on a true e'*, and all other sums are uniform.
  let u₀ ← sample (unif (Fin 16 → p.Signer → Bool → R.K))
  let u : Fin 16 → p.Signer → Bool → R.K ← each 16 fun i => ((d.2 i).filter fun _ => decide ((e.2 i).2 = (M.opened l i).2)).elim (pure (u₀ i)) fun z =>
    each p.N' fun o => update (u₀ i o) z.isSome <$> if o ∈ H then look (.sigma v i o z.isSome) else pure 0
  let M ← (List.finRange 16).foldlM (fun (M : Sums R) (i : Fin 16) => (d.2 i).join.elim (pure M) fun Z => M.unlock Cs j v i (Z - response σ v i)) M
  pure ((M.masked l - r.1, M.opened l - r.2.1, fun o => ∑ i ∈ H, cut (t i o), u - r.2.2.2), M)
/-- The message of j on the view v. The values d are given if it is the last one. -/
def fake (y : p.Helper → Wires R) (j : p.Signer) (v : View p) (d : Option Shown) : With R X Y (Message R × Sums R) := do
  let (m, M) ← d.elim ((·, M) <$> sample (unif (Msg R))) fun d =>
    (fun r => (r.1 - ∑ l ∈ (v.list.signers \ Cs).erase j, M.sent v l, r.2)) <$> M.closing C Cs y j v d
  pure ((only v m, 0) + (← bodies v j), { M with sent := update M.sent v (update (M.sent v) j m) })
end Sums

variable (R) in
/-- The book that the game has shown last, what the adversary has named, the values Ω, and the notes on coins and sums. -/
structure Notes where
  (book : Book p := {}) (named : p.Req → Option (Named R) := fun _ => none) (image : p.Req → Name → Vec 6 Fq := 0) (coins : Coins p := {}) (sums : Sums R := {})
variable (R) in
/-- Code that calls H, the game on ideal steps and oracles of its own. -/
abbrev Relay := With R (Bytes ⊕ Call p) (Two (fun _ => Out) fun x => x.Reply × Book p)
namespace Notes
variable (M : Notes R)
/-- Forwards a call to the game on ideal steps, and keeps the book. -/
def pass (x : Call p) : Relay R (x.Reply × Notes R) := (fun r : x.Reply × Book p => (r.1, { M with book := r.2 })) <$>
  call (R := Two (Two (fun _ => Out) fun x : Call p => x.Reply × Book p) Table.Val) (.inl (.inr x))
/-- A step with a test: the call x if the test holds, and else the call no, which has the effect of a failed test. -/
def tested (ok : Prop) (x no : Call p) (g : x.Reply → Prop) : Relay R (Prop × Notes R) :=
  if ok then Prod.map g id <$> M.pass x else (fun r => (False, r.2)) <$> M.pass no
/-- Mask on the positions that the view masks, and Release on those that it answers. -/
def asking (v : View p) : Relay R (Shown × Notes R) := do
  let s ← (List.finRange 16).foldlM (fun (s : Shown × Notes R) (i : Fin 16) => (v.picks[i.val]?.filter fun _ => decide (Masks v i)).elim (pure s) fun π =>
    (fun r => ((update s.1.1 i r.1, s.1.2), r.2)) <$> s.2.pass (.number v.list.coin i π)) ((fun _ => none, fun _ => none), M)
  (List.finRange 16).foldlM (fun (s : Shown × Notes R) (i : Fin 16) =>
    if Answers v i then (fun r => ((s.1.1, update s.1.2 i r.1), r.2)) <$> s.2.pass (.ask v) else pure s) s

/-- One move of the adversary on messages. -/
def move : (x : Move R) → Relay R (x.Reply × Notes R)
  | .hash (.commit j n i e) => (fun c => (c, { M with coins := M.coins.hear j n i e c })) <$> M.coins.read j n i e
  | .hash (.lock v i j k) => (·, M) <$> M.sums.read v i j k
  | .hash z => (·, M) <$> look (.hash z)
  | .hand a x ν => do
    let (r, M) ← M.pass (.hand a x)
    if r then do
      let ν := (M.named x).getD ν
      let M ← (univ : Finset (Fin p.most × Slot R)).toList.foldlM (fun (M : Notes R) z => let n := nameOf x.attempts z.1 z.2
        (fun e : Option (Vec 6 Fq) × Notes R => { e.2 with image := update M.image x (update (M.image x) n (e.1.getD (M.image x n))) }) <$>
          M.pass (.commit x n (ν.split n))) { M with named := update M.named x (some ν) }
      let (u, S) ← M.sums.handing C {l | (l, x) ∈ M.book.handed} (M.image x) a x
      (fun c => (some ⟨u.1, u.2, c⟩, { M with sums := S })) <$> macs Cs x a
    else pure (none, M)
  | .draw j coins => do
    let (r, M) ← M.pass (.draw j coins)
    r.elim (pure (none, M)) fun n => (fun c => (some (n, c), M)) <$> each p.most fun i => if i.val < coins then look (.seal j n i) else pure 0
  | .take j x w mac => if M.book.Takes j x then do M.tested (← macsHold C j x mac) (.take j x w) (.forget j) id else pure (False, M)
  | .list j n msg root pairs => let l := M.book.listing j n msg root pairs
    if M.book.Lists j l then do
      let b ← if ∀ i ∈ (l.signers \ Cs).erase j, { list := l } ∈ M.book.called i then M.coins.barred Cs l j else pure none
      let M ← b.elim (pure M) fun b => (·.2) <$> M.pass (.void l b)
      let (e, M) ← M.pass (.list j n msg root pairs fun i => (M.coins.found l i).getD 0)
      e.elim (pure (none, M)) fun e => (fun S => (some e, { M with coins := S })) <$> M.coins.tie j (n.1.salt j) n.2 e
    else pure (none, M)
  -- Seeds that pass before the last call make the translator name ⊥, with an honest member that has not called.
  | .seeds j n e => (M.book.lists j n).elim (pure (False, M)) fun v => do
    let (ok, S) ← if v.seeds = none then M.coins.test j v.list (M.book.shown v.list j) e else pure (False, M.coins)
    let b := {i ∈ v.list.signers \ Cs | { list := v.list } ∉ M.book.called i}.min
    let M ← if ok then b.elim (pure M) fun b => (·.2) <$> M.pass (.void v.list b) else pure M
    { M with coins := S }.tested ok (.seeds j n e) (.close j n) id
  | .step j n y count => (M.book.lists j n).elim (pure (none, M)) fun v => do
    let (r, M) ← M.tested (Formed R v y) (.step j n (numbers R v y) count y) (.close j n) id
    ((M.book.lists j n).filter fun _ => decide r).elim (pure (none, M)) fun v => do
      let (d, M) ← if M.book.Agreed Cs v then Prod.map some id <$> M.asking v else pure (none, M)
      (fun u => (some u.1, { M with sums := u.2 })) <$> M.sums.fake C Cs (((M.named n.1).map (·.points)).getD fun _ => {}) j v d
  | .respond j n i => do
    let (r, M) ← M.pass (.respond j n i)
    ((M.book.lists j n).filter fun _ => decide r).elim (pure (none, M)) fun v => (fun u => (some u, M)) <$> look (.ahead (home v i) i j)
  | .show j n i k => (M.book.lists j n).elim (pure (False, M)) fun v => do
    M.tested (← if p.chain ∧ i < v.answered then (k = ·) <$> look (.sigma (home v i) i j true) else pure False) (.show j n i) (.close j n) id
  | .call x => if Plain x then M.pass x else pure (x.refuse, M)
end Notes
/-- The adversary on the ideal steps. It runs the adversary on messages once. -/
def translate {α : Type} (A : Player R α) : Adversary p α := Prod.fst <$> aside Table.law (A.serve (σ := Notes R) (fun
  | .inl z, M => (·, M) <$> call (R := Two (Two (fun _ => Out) fun x : Call p => x.Reply × Book p) Table.Val) (.inl (.inl z))
  | .inr x, M => M.move C Cs x) {})

/-! ## The claims -/
/-- The adversary makes at most h calls of H, g calls of Hash and m other moves, among them the calls of H₊. At most u of these are hand-offs, requests for salts, Takes,
Lists, replies to List, requests for steps 2 to 4 or showings, and at most k make a kit. -/
def Player.Calls {α : Type} (A : Player R α) (h g m u k : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧
  Law.Calls (fun | .inr (.hash _) => true | _ => false) A g ∧ Law.Calls (fun | .inl _ | .inr (.hash _) => false | _ => true) A m ∧
  Law.Calls (fun | .inr (.hand ..) | .inr (.draw ..) | .inr (.take ..) | .inr (.list ..) | .inr (.seeds ..) | .inr (.step ..) | .inr (.show ..) => true | _ => false) A u ∧
  Law.Calls (fun | .inr (.call (.kit _)) => true | _ => false) A k
variable (R) in
/-- ε_layer = Q_m 2^-256 + 4 Q_h² 2^-512 + Q_h 2^-253 + Pr[B'], with the bound of RarelyGuessed. Here u bounds Q_m, k stands for Q_k, and n stands for Q_h: the calls of Hash by the
adversary, with the commitments, fields of roots and calls in tests that each of the u moves can bring. -/
def layer (g u k : ℕ) : ℝ := let n : ℝ := g + (p.most + p.T + 1) * u
  u * bits 256 + 4 * n ^ 2 * bits 512 + n * bits 253 + ((R.s + 2) * k * n / 2 ^ (R.w * (R.s + 1)) + 3 * k / Fintype.card R.K)
variable (R) in
/-- The calls of the translator beside those of H, for batches of at most b groups and κ slots: m + (b κ + 32) u. -/
def passes (m u : ℕ) : ℕ := m + (p.most * R.κ + 32) * u
variable (C' : Finset p.Helper)
variable (R) in
/-- The premises: a profile and rings in bounds, a set C⁺ ⊇ C of f holders, and fewer than T corrupt signers. -/
structure Fine : Prop where (ok : p.Ok) (rings : R.Ok) (sub : C ⊆ C') (card : #C' = p.f) (few : #Cs < p.T)
/-- **A forger on messages gives a forger on the ideal steps.** At most Q lists are complete, so at most 16 Q kits count. -/
def Translates : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Player R (Bytes × Sig)) (h g m u k : ℕ),
  Fine R C Cs C' → A.Calls h g m u k → Pr (game C C' Cs Q A) ≤ Pr (LargeFew.game C Cs Q (translate C Cs A)) + layer R g u (min k (16 * Q))
/-- The counts of the translator. -/
def TranslatorCalls : Prop := ∀ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Signer) (α : Type) (A : Player R α) (h g m u k : ℕ),
  A.Calls h g m u k → (translate C Cs A).Calls h (passes R m u)
/-- **The bound on messages,** for one key, over ideal key generation and batches, and in numbers. -/
def UnforgeableOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Player R (Bytes × Sig))
  (h g m u k : ℕ) (a : ℝ), Fine R C Cs C' → Q ≤ 2 ^ 65 → A.Calls h g m u k →
  let m' := passes R m u; let y := endTerm C Cs Q (translate C Cs A) h m'
  Pr (game C C' Cs Q A) ≤ layer R g u (min k (16 * Q)) + floor Q h m' + smoothFactor ^ ((p.N + 2) * Q) * Real.exp (Q * loss) * y ^ (1 - 1 / 256 : ℝ) ∧
  Pr (game C C' Cs Q A) ≤ layer R g u (min k (16 * Q)) + floor Q h m' + 2 ^ (0.19 + a / 256) * max y (bits a)
/-- The key-only forger around the translator calls the hash at most h + 544 m' times, and the bound in numbers ends in the lattice problems. This count is 2^137.1 at 2^128
moves, and Fine/Statement has a count by signing moves. -/
def LatticesOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Player R (Bytes × Sig))
  (h g m u k : ℕ) (a : ℝ), Fine R C Cs C' → Q ≤ 2 ^ 65 → A.Calls h g m u k →
  let m' := passes R m u; let F := forger C Cs Q (translate C Cs A)
  (∀ pk, Law.Calls (fun _ => true) (F pk) (h + 544 * m')) ∧
  Pr (game C C' Cs Q A) ≤ layer R g u (min k (16 * Q)) + floor Q h m' + 2 ^ (0.19 + a / 256) * max (MoulinTables.latticeTerm F h m') (bits a)
/-- **The added terms in numbers.** Take w = 8 and s = 40, at most 256 signers in a set, 128 slots and 2^10 groups or wires in a batch, 2^128 calls of H, of Hash and other moves,
and 2^100 hand-offs, steps and tests. Then the layer adds under 2^-124.6 at 2^67 kits and under 2^-124.2 at 2^69, which is 16 for each of 2^65 attempts. The floor is
under 2^-126.9 beside 2^-165 for each attempt. -/
def LayerNumbers : Prop := ∀ (p : Profile) (R : Rings p) (Q h g m u k : ℕ), R.w = 8 → R.s = 40 → 2 ^ 256 ≤ Fintype.card R.K → p.T ≤ 256 → R.κ ≤ 128 →
  p.most ≤ 2 ^ 10 → h ≤ 2 ^ 128 → g ≤ 2 ^ 128 → m ≤ 2 ^ 128 → u ≤ 2 ^ 100 →
  (k ≤ 2 ^ 67 → layer R g u k ≤ bits 124.6) ∧ (k ≤ 2 ^ 69 → layer R g u k ≤ bits 124.2) ∧ floor Q h (passes R m u) ≤ bits 126.9 + Q * bits 165

end LargeFew.Wire
