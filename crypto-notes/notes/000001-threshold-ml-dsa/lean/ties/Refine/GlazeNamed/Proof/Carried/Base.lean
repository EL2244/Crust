import Refine.GlazeNamed.Statement.Carried
import Common.Tools.Prog
/-! # The relation between the game on the text and the game on streams behind the front -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Named (Sn Shelf rowOf)
variable {Y : Setup} {α β : Type}

/-! ## Laws on a table -/
/-- The state below the shelf, and what the draws keep. -/
abbrev Setup.Inner (Y : Setup) := (Streams.scheme (Γ := Y.G) Y.N).State
abbrev Setup.Store (Y : Setup) := Draws.Store (Γ := Y.G) (routine Y.Δ Y.shape).draws
abbrev Setup.Input (Y : Setup) := In₂ Y.G × (Party Y.ρ → Option Opening)
/-- The law of a program of the front under the game's host, on the tables g. -/
def below (g : Y.Tables) (p : Below Y α) (c : Config Y.S) : PMF (α × Config Y.S) := fixed g (p.serve Y.model.answer c)
/-- A call from below the shelf. Coins are taken under the order without its file. -/
def bared : (y : (((Bytes ⊕ (Ora Y.G ⊕ Ora₂ Y.G) ⊕ Ora₃ Y.G) ⊕ Streams.Ora₅ Y.G) ⊕ Ask₃ Y.G)) →
    Prog (Y.Point ⊕ Ask₃ Y.G) (Two (Streams.Hashes₈ Y.N) fun x => x.1.Ans) (Two (Streams.Hashes₅ Y.N) (fun x : Ask₃ Y.G => x.1.Ans) y)
  | .inl z => call (R := Two (Streams.Hashes₈ Y.N) fun x : Ask₃ Y.G => x.1.Ans) (.inl (.inl z))
  | .inr ⟨.take id S B, _⟩ => call (R := Two (Streams.Hashes₈ Y.N) fun x : Ask₃ Y.G => x.1.Ans) (.inr ⟨.take id S (Named.bare B), rfl⟩)
  | .inr x => call (R := Two (Streams.Hashes₈ Y.N) fun x : Ask₃ Y.G => x.1.Ans) (.inr x)
/-- The law of a program of party i below the shelf, with the ideal coins in the state z. -/
def ev (g : Y.Tables) (i : Party Y.ρ) (p : Streams.Calls₅ (Γ := Y.G) Y.N α) (z : Ideal Y.G) : PMF (α × Ideal Y.G) :=
  fixed g ((p.via bared).serve (Y.S.link (· ∈ Y.C) i) z)
def joinsOf (w : Log Y.S) : List (B32 × ℕ × Option ℕ × Option Sn) :=
  w.events.filterMap fun | .step _ _ (.inr (.request id S b sn)) _ _ => some (id, b, rowOf (Γ := Y.G) S sn, sn) | _ => none
def answersOf (w : Log Y.S) : List (B32 × ℕ) :=
  w.events.filterMap fun | .step _ _ (.inr (.other (.answer id b _, _))) (.inner (.inner (.response _), _)) _ => some (id, b) | _ => none
/-- The configuration after a step of party i. -/
def stepped (c : Config Y.S) (i : Party Y.ρ) (run : ℕ) (x : Command (types Y.G) ⊕ Y.S.In) (y : Y.S.Out) (s : Y.S.State)
    (z : Ideal Y.G) : Config Y.S := ⟨c.log.add (.step i run x y []), @update _ _ (fun _ _ => propDecidable _) c.state i s, z⟩
theorem stepped_self (c : Config Y.S) (i run x y s z) : (stepped c i run x y s z).state i = s := by simp [stepped]
theorem stepped_other (c : Config Y.S) {i j} (h : j ≠ i) (run x y s z) : (stepped c i run x y s z).state j = c.state j := by
  simp [stepped, h]

/-! ## The relation -/
section
variable (p : Pool) (r : Round Y.G)
def Tossed (t : Toss) : Prop := str r.seed = t.seed ∧ four r.lam = t.lambda
def Opened (t : Toss) : Prop := Tossed r t ∧ t.links = (List.range r.size).map fun n => four (r.links n)
/-- The step of the round in the game, for the link of the pool in the text. -/
def Linked : Link → Prop
  | .started => r.step = 1
  | .echoed => r.step = 2
  | .tossed t => r.step = 3 ∧ Tossed r t
  | .opened t => r.step = 4 ∧ Opened r t
  | .committed t share salt commit => r.step = 5 ∧ Opened r t ∧ ext r.share = share ∧ str r.salt = salt ∧ str r.commit = commit
  | .settling t commits => r.step = 6 ∧ Opened r t ∧ commits = across r.set fun j => str (r.commits j)
  | .ready => r.step = 7 ∧ ∀ t ∈ p.toss, Opened r t
end
section
variable (g : Y.Tables) (H : Hash) (i : Party Y.ρ) (B : Order Y.G) (κ : Fin 128 → ℤ) (p : Pool) (id : B32) (r : Round Y.G) (v : Vault Y.G)
  (u : Y.Store) (m : Glaze.Game.Made) (sh : Shelf)
/-- The digest of a content and this pick is the game's view at its challenge. -/
def Viewed (x : Pick) : Prop := ∀ ct c, x.c = chal c → digest H "glaze/pick-view" [str ct, x.ct.take 48] = str (g (.inr (.view ct c)))
def Picked (bd : Bound) (picks : ℕ → Option Chal) (o : ℕ → Score) : Prop :=
  bd.picks.map (·.map (·.c)) = List.ofFn (fun k : Fin B.K => (picks k).map chal) ∧ bd.scores = List.ofFn (fun k : Fin B.K => field (o k)) ∧
  (∀ k, B.K ≤ k → picks k = none) ∧ ∀ x, some x ∈ bd.picks → Viewed g H x
/-- What was fixed for block b, while the block is not wiped. -/
def Stored (b : ℕ) : Prop :=
  (∃ seed f, p.seeds[b]! = str seed ∧ m.block b = some (sealedAt g (id, i, b) seed κ, f) ∧
    fixed (argued g) ((sealedAt g (id, i, b) seed κ).commit (Γ := Y.G) (id, i, b)) = .pure f ∧ p.digests[b]! = str (widen f.digest) ∧
    ∀ k < B.K, let n := b * B.K + k
      (m.leaf n).1 = fun c => (m.values n).entries c - held (sealedAt g (id, i, b) seed κ).col c.1) ∧
  ∀ k < B.K, let n := b * B.K + k
    coin (r.coins n) = p.coins[n]! ∧ p.salts[n]! = str (m.leaf n).2 ∧ ∃ e d, u.listed (id, n) = some (e, d) ∧ e.κ = κ ∧ e.Fits ∧
      m.values n = (e, (r.coins n).1, (r.coins n).2.1) ∧ p.fixed[n]! = ⟨.ofFn d, .ofFn e.a, e.j.val, e.j'.val⟩ ∧
      ∃ f a j, Sample.fix f a = some (p.fixed[n]!, j)
/-- The radius, the latent and the nonce of each attempt of block b. -/
def Sampled (b : ℕ) (drawn : List (Latent × Nonce)) : Prop := ∀ k < B.K, let x := drawn[k]!
  u.drawn (id, b * B.K + k) = some (((x.1.rho + 2 ^ 53) / 2 ^ 54, x.1.rho, fn x.1.g), pairOf x.2.y) ∧
  x.1.g.length = 257 ∧ 0 ≤ x.1.rho ∧ x.1.rho < 2 ^ 69
/-- The stage of block b in the game, for its state in the text. -/
def AtStage (k : Public) (retired : Prop) (b : ℕ) : Block → Stage Y.G → Prop
  | .fresh, .fresh => Stored g i B κ p id r u m b
  | .committed drawn seed cm, .committed cm' => Stored g i B κ p id r u m b ∧ Sampled B id u b drawn ∧ str cm' = cm ∧ str (v.seed (id, b)) = seed
  | .bound drawn bd, .bound w ct => Stored g i B κ p id r u m b ∧ Sampled B id u b drawn ∧ bd.picks = [] ∧ str ct = bd.content ∧
      bd.mu = Common.take 64 (hashed g (Common.take 64 (hashed g k.pk.encode) ++ w.msg)) ∧
      bd.cms = across r.set (fun j => str (w.cms j)) ∧ bd.sums = padded B w.sums ∧ w.sums = B.read w.sums
  | .bound drawn bd, .scored ct picks o => Stored g i B κ p id r u m b ∧ Sampled B id u b drawn ∧ bd.picks ≠ [] ∧ str ct = bd.content ∧
      Picked g H B bd picks o
  | .proved y links bd k sent, .proved ct k' c os => k = k' ∧ k < B.K ∧ str ct = bd.content ∧ (∃ x ∈ bd.picks[k]!, x.c = chal c ∧ Viewed g H x) ∧
      sent = across r.set (fun j => field (os j)) ∧ links = four ((r.coins (b * B.K + k)).link r.lam) ∧
      (∃ d ∈ u.drawn (id, b * B.K + k), Flat y d.2) ∧ (B.name.isSome → sh.views (id, b) = some (g (.inr (.view ct c)), ct))
  | .used, x => retired ∨ x = .used
  | _, _ => False
end
/-- The pool p of the text is the pool id of the game's party i, with the order B. -/
structure Live (g : Y.Tables) (H : Hash) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (B : Order Y.G) (t : Notes Y) (s : Y.S.State) (id : B32) (h : Held Y.G)
    (r : Round Y.G) (m : Glaze.Game.Made) (p : Pool) : Prop where
  named : p.id = str id ∧ p.set = across (G := Y.G) S (·.val) ∧ p.place = p.set.idxOf i.val ∧ p.blocks = B.blocks
  lengths : p.coins.length = B.size ∧ p.fixed.length = B.size ∧ p.salts.length = B.size ∧ p.seeds.length = p.blocks ∧
    p.state.length = p.blocks
  own : str r.own.1 = root p.tree ∧ str r.own.2.1 = p.tossCommit ∧ str r.own.2.2 = p.checkCommit ∧
    str r.secret = p.tossSecret ∧ str r.checkSecret = p.checkSecret
  paths : ∀ n < B.blocks + B.size, path p.tree n = (m.tree.path (Glaze.Game.depth B.shape) n).reverse.map str ∧
    (m.tree.path (Glaze.Game.depth B.shape) n).length = Glaze.Game.depth B.shape
  lines : p.link ≠ .started → p.roots = across S (fun j => str (r.lines j).1) ∧
    p.tossCommits = across S (fun j => str (r.lines j).2.1) ∧ p.checkCommits = across S fun j => str (r.lines j).2.2
  link : Linked p r p.link
  sent : ∀ x, p.link = .tossed x → x.links.length = B.size
  tag : h.tag.map str = p.toss.map (·.seed) ∧ (p.toss.isSome ↔ p.link = .ready) ∧ (p.toss.isSome ↔ (i, id) ∈ t.ready)
  early : p.toss = none → ∀ b < p.blocks, p.state[b]! = .fresh
  retired : ∀ b, (id, i, b) ∈ t.retired → p.state[b]! = .used
  stages : ∀ b < p.blocks, AtStage g H i B (Y.Δ.shape B.row (Y.Δ.rest s.1.1.1.1.2.2.key S i)) p id r s.1.1.1.1.2.2 s.1.2 m s.2 s.1.1.1.1.1
    ((id, i, b) ∈ t.retired) b p.state[b]! (h.stage b)
/-- The signer's pool is the one that the front noted, under the file that the host keeps, or it ended at a failed check. -/
def Pooled (K : Funs Y) (g : Y.Tables) (i : Party Y.ρ) (a : Seat Y) (file : Bytes) (t : Notes Y) (s : Y.S.State) (σ : Signer) : Prop :=
  match t.pool i a with
  | none => σ.pool = none
  | some (id, B) => ∃ h r m, s.1.1.1.1.2.1.pools id = some h ∧ s.1.1.1.2 id = some r ∧ s.1.1.2.1 id = B.shape ∧ s.1.1.2.2 id = some m ∧
      h.set = a.1 ∧ r.set = a.1 ∧ h.order = B ∧ m.B = B.shape ∧ r.order = B ∧ 0 < B.blocks ∧ B.size < 2 ^ 16 ∧
      B = a.order B.blocks file ∧ (id ∈ s.2.centred ↔ a.2.isSome) ∧ (a.2 = none → ∀ b, s.2.views (id, b) = none) ∧
      match σ.pool with
      | none => r.step = 8 ∧ h.tag = none ∧ (∀ b < B.blocks, h.stage b = .fresh) ∧ (i, id) ∉ t.ready
      | some p => Live g (K.X g (a.order 0 file)).H i a.1 B t s id h r m p
/-- Party i took the coins of the pool id. -/
def Took (z : Ideal Y.G) (i : Party Y.ρ) (id : B32) : Prop := ∃ p ∈ z.coins id, i ∈ p.taken
structure Sim (K : Funs Y) (g : Y.Tables) (pub : Public × Pair) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) (s : Hosted Y) (t : Notes Y)
    (c : Config Y.S) : Prop where
  sound : s.broke = false
  «public» : c.log.pub = pub
  corrupt : ∀ i, c.log.Corrupt i ↔ i ∈ Y.C
  ideal : c.shared = s.ideal
  asked : joinsOf c.log = s.asked
  answered : (answersOf c.log).map (fun x => (str x.1, x.2)) = s.answered
  started : ∀ i run x, c.log.Started i run x → run < t.run ∧ ∃ S M, M ∈ s.approved ∧ x = .sign ⟨holding pub.1, S, [0, 0] ++ M, ()⟩
  keys : ∀ i, (dealt i).1 = pub.1 ∧ (c.state i).1.1.1.1.1 = pub.1 ∧ (c.state i).1.1.1.1.2.2.key = (dealt i).2.2.key ∧
    (c.state i).1.1.1.1.2.2.pair = (dealt i).2.2.pair
  files : ∀ i ∉ Y.C, t.files i = s.files i ∧ (c.state i).2.files = s.files i
  sizes : ∀ id, ∀ p ∈ s.ideal.coins id, p.order.size < 2 ^ 16
  took : ∀ i ∉ Y.C, ∀ id, ((c.state i).1.1.1.1.2.1.pools id ≠ none ∨ (i, id) ∈ t.ready ∨ (∃ b, (id, i, b) ∈ t.retired) ∨
    (∃ a, (s.signers i a).last = some (str id)) ∨ id ∈ (c.state i).2.centred ∨ ∃ b, (c.state i).2.views (id, b) ≠ none) → Took s.ideal i id
  last : ∀ i a, ∀ x ∈ (s.signers i a).last, x.length = 32
  signers : ∀ i a, HasSigner i a → (s.signers i a).coins = none ∧ Pooled K g i a (s.file i a) t (c.state i) (s.signers i a)

/-- The row of a seat. -/
abbrev Seat.row (a : Seat Y) : ℕ := (rowOf (Γ := Y.G) a.1 a.2).getD 0
/-- What the deal gives each signer. -/
structure Keys (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) : Prop where
  row : Y.ρ ∈ rows
  rows : Y.Δ.OnRows
  passes : ∀ i a, HasSigner i a → let x := Y.Δ.rest (dealt i).2.2.key a.1 i
    Short (Y.Δ.shape a.row x) ∧ ((Y.Δ.row a.row).checked x (Y.Δ.shape a.row x)).Passes 49 44.76 0.0159925
/-- On the move y the host and the game behind the front have one law of replies, and stay related. -/
def Coupled (K : Calls Y) (g : Y.Tables) (pub : Public × Pair) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G)
    (y : Y.Point ⊕ Move Y) : Prop := ∀ s t c, Sim K g pub dealt s t c →
  ∃ p : PMF (Replies Y y × Hosted Y × Notes Y × Config Y.S), host K g dealt y s = p.map (fun a => (a.1, a.2.1)) ∧
    below g (front K.φ pub.1 y t) c = p.map (fun a => ((a.1, a.2.2.1), a.2.2.2)) ∧ ∀ a ∈ p.support, Sim K g pub dealt a.2.1 a.2.2.1 a.2.2.2
/-- The claim for one kind of request. -/
def Handles (P : Request → Prop) : Prop := ∀ (Y : Setup) (K : Calls Y) g pub dealt, Y.Drawn g → Keys dealt →
  ∀ i a x, P x → HasSigner i a → Coupled K g pub dealt (.inr (.send i a x))

end Refine.Glaze.Play
