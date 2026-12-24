import Refine.Glaze.Statement.Carried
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {α β : Type}

/-! ## Laws on a table -/
/-- The law of a program of the front under the game's host, on the tables g. -/
def below (g : Y.Tables) (p : Below Y α) (c : Config Y.S) : PMF (α × Config Y.S) := fixed g (p.serve Y.model.answer c)
/-- The law of a program of party i, with the ideal coins in the state z. -/
def ev (g : Y.Tables) (i : Party Y.ρ) (p : Streams.Calls₅ (Γ := Y.G) Y.N α) (z : Ideal Y.G) : PMF (α × Ideal Y.G) :=
  fixed g (p.serve (Y.S.link (· ∈ Y.C) i) z)
def joinsOf (w : Log Y.S) : List (B32 × ℕ) :=
  w.events.filterMap fun | .step _ _ (.inr (.pool1 id _ B, _)) _ _ => some (id, B) | _ => none
def answersOf (w : Log Y.S) : List (B32 × ℕ) :=
  w.events.filterMap fun | .step _ _ (.inr (.answer id b _, _)) (.inner (.response _), _) _ => some (id, b) | _ => none
/-- The configuration after a step of party i. -/
def stepped (c : Config Y.S) (i : Party Y.ρ) (run : ℕ) (x : Command (types Y.G) ⊕ Y.S.In) (y : Y.S.Out) (s : Y.S.State)
    (z : Ideal Y.G) : Config Y.S := ⟨c.log.add (.step i run x y []), @update _ _ (fun _ _ => propDecidable _) c.state i s, z⟩
theorem stepped_self (c : Config Y.S) (i run x y s z) : (stepped c i run x y s z).state i = s := by simp [stepped]
theorem stepped_other (c : Config Y.S) {i j} (h : j ≠ i) (run x y s z) : (stepped c i run x y s z).state j = c.state j := by
  simp [stepped, h]

/-! ## The relation -/
section
variable (g : Y.Tables) (i : Party Y.ρ) (κ : Fin 128 → ℤ) (p : Pool) (id : B32) (r : Round Y.G) (v : Vault Y.G)
  (u : Draws.Store (Γ := Y.G) (routine Y.ρ Y.shape).draws) (m : Glaze.Game.Made)
/-- What was fixed for block b, while the block is not wiped. -/
def Stored (b : ℕ) : Prop :=
  (∃ seed f, p.seeds[b]! = str seed ∧ m.block b = some (sealedAt g (id, i, b) seed κ, f) ∧
    fixed (argued g) ((sealedAt g (id, i, b) seed κ).commit (Γ := Y.G) (id, i, b)) = .pure f ∧ p.digests[b]! = str (widen f.digest) ∧
    ∀ k < Y.ρ.K, let n := b * Y.ρ.K + k
      (m.leaf n).1 = fun c => (m.values n).entries c - held (sealedAt g (id, i, b) seed κ).col c.1) ∧
  ∀ k < Y.ρ.K, let n := b * Y.ρ.K + k
    coin (r.coins n) = p.coins[n]! ∧ p.salts[n]! = str (m.leaf n).2 ∧ ∃ e d, u.listed (id, n) = some (e, d) ∧ e.κ = κ ∧ e.Fits ∧
      m.values n = (e, (r.coins n).1, (r.coins n).2.1) ∧ p.fixed[n]! = ⟨.ofFn d, .ofFn e.a, e.j.val, e.j'.val⟩ ∧
      ∃ f a j, Sample.fix f a = some (p.fixed[n]!, j)
/-- The radius, the latent and the nonce of each attempt of block b. -/
def Sampled (b : ℕ) (drawn : List (Latent × Nonce)) : Prop := ∀ k < Y.ρ.K, let x := drawn[k]!
  u.drawn (id, b * Y.ρ.K + k) = some (((x.1.rho + 2 ^ 53) / 2 ^ 54, x.1.rho, fn x.1.g), pairOf x.2.y) ∧
  x.1.g.length = 257 ∧ 0 ≤ x.1.rho ∧ x.1.rho < 2 ^ 69
/-- The stage of block b in the game, for its state in the text. -/
def AtStage (k : Public) (retired : Prop) (b : ℕ) : Block → Stage Y.G → Prop
  | .fresh, .fresh => Stored g i κ p id r u m b
  | .committed drawn seed cm, .committed cm' => Stored g i κ p id r u m b ∧ Sampled id u b drawn ∧ str cm' = cm ∧ str (v.seed (id, b)) = seed
  | .bound drawn bd, .bound w ct => Stored g i κ p id r u m b ∧ Sampled id u b drawn ∧ bd.picks = [] ∧ str ct = bd.content ∧
      bd.mu = Common.take 64 (g (.inl (.inl (Common.take 64 (g (.inl (.inl k.pk.encode))) ++ w.msg)))) ∧
      bd.cms = across r.set (fun j => str (w.cms j)) ∧ bd.sums = padded w.sums
  | .bound drawn bd, .scored ct picks o => Stored g i κ p id r u m b ∧ Sampled id u b drawn ∧ bd.picks ≠ [] ∧ str ct = bd.content ∧
      Picked bd picks o
  | .proved y links bd k sent, .proved ct k' c os => k = k' ∧ str ct = bd.content ∧ (∃ x ∈ bd.picks[k]!, x.c = chal c) ∧
      sent = across r.set (fun j => field (os j)) ∧ links = four ((r.coins (b * Y.ρ.K + k)).link r.lam) ∧
      ∃ d ∈ u.drawn (id, b * Y.ρ.K + k), Flat y d.2
  | .used, x => retired ∨ x = .used
  | _, _ => False
end
/-- The pool p of the text is the pool id of the game's party i. -/
structure Live (g : Y.Tables) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (t : Notes Y) (s : Y.S.State) (id : B32) (h : Held Y.G)
    (r : Round Y.G) (m : Glaze.Game.Made) (p : Pool) : Prop where
  named : p.id = str id ∧ p.set = across (G := Y.G) S (·.val) ∧ p.place = p.set.idxOf i.val ∧ p.blocks = h.blocks
  lengths : p.coins.length = r.size ∧ p.fixed.length = r.size ∧ p.salts.length = r.size ∧ p.seeds.length = p.blocks ∧
    p.state.length = p.blocks
  own : str r.own.1 = root p.tree ∧ str r.own.2.1 = p.tossCommit ∧ str r.own.2.2 = p.checkCommit ∧
    str r.secret = p.tossSecret ∧ str r.checkSecret = p.checkSecret
  paths : ∀ n < h.blocks + r.size, path p.tree n = (m.tree.path (Glaze.Game.depth Y.G h.blocks) n).reverse.map str ∧
    (m.tree.path (Glaze.Game.depth Y.G h.blocks) n).length = Glaze.Game.depth Y.G h.blocks
  lines : p.link ≠ .started → p.roots = across S (fun j => str (r.lines j).1) ∧
    p.tossCommits = across S (fun j => str (r.lines j).2.1) ∧ p.checkCommits = across S fun j => str (r.lines j).2.2
  link : Linked p r p.link
  sent : ∀ x, p.link = .tossed x → x.links.length = r.size
  tag : h.tag.map str = p.toss.map (·.seed) ∧ (p.toss.isSome ↔ p.link = .ready) ∧ (p.toss.isSome ↔ (i, id) ∈ t.ready)
  early : p.toss = none → ∀ b < p.blocks, p.state[b]! = .fresh
  retired : ∀ b, (id, i, b) ∈ t.retired → p.state[b]! = .used
  stages : ∀ b < p.blocks, AtStage g i (Y.Δ.shape (Y.Δ.rest s.1.1.1.2.2.key S i)) p id r s.1.1.1.2.2 s.2 m s.1.1.1.1
    ((id, i, b) ∈ t.retired) b p.state[b]! (h.stage b)
/-- The signer's pool is the one that the front noted, or it ended at a failed check. -/
def Pooled (g : Y.Tables) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (t : Notes Y) (s : Y.S.State) (σ : Signer) : Prop :=
  match t.pool i S with
  | none => σ.pool = none
  | some (id, B) => ∃ h r m, s.1.1.1.2.1.pools id = some h ∧ s.1.1.2 id = some r ∧ s.1.2.1 id = B ∧ s.1.2.2 id = some m ∧
      h.set = S ∧ r.set = S ∧ h.blocks = B ∧ m.B = B ∧ r.size = B * Y.ρ.K ∧ 0 < B ∧ B * Y.ρ.K < 2 ^ 16 ∧
      match σ.pool with
      | none => r.step = 8 ∧ h.tag = none ∧ (∀ b < B, h.stage b = .fresh) ∧ (i, id) ∉ t.ready
      | some p => Live g i S t s id h r m p
/-- Party i took the coins of the pool id. -/
def Took (z : Ideal Y.G) (i : Party Y.ρ) (id : B32) : Prop := ∃ p ∈ z.coins id, i ∈ p.taken
structure Sim (g : Y.Tables) (pub : Public × Pair) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) (s : Hosted Y) (t : Notes Y)
    (c : Config Y.S) : Prop where
  sound : s.broke = false
  «public» : c.log.pub = pub
  corrupt : ∀ i, c.log.Corrupt i ↔ i ∈ Y.C
  ideal : c.shared = s.ideal
  asked : joinsOf c.log = s.asked
  answered : (answersOf c.log).map (fun x => (str x.1, x.2)) = s.answered
  started : ∀ i run x, c.log.Started i run x → run < t.run ∧ ∃ S M, M ∈ s.approved ∧ x = .sign ⟨holding pub.1, S, [0, 0] ++ M, ()⟩
  keys : ∀ i, (dealt i).1 = pub.1 ∧ (c.state i).1.1.1.1 = pub.1 ∧ (c.state i).1.1.1.2.2.key = (dealt i).2.2.key ∧
    (c.state i).1.1.1.2.2.pair = (dealt i).2.2.pair
  sizes : ∀ id, ∀ p ∈ s.ideal.coins id, p.blocks * Y.ρ.K < 2 ^ 16
  took : ∀ i ∉ Y.C, ∀ id, ((c.state i).1.1.1.2.1.pools id ≠ none ∨ (i, id) ∈ t.ready ∨ (∃ b, (id, i, b) ∈ t.retired) ∨
    ∃ S, (s.signers i S).last = some (str id)) → Took s.ideal i id
  last : ∀ i S, ∀ x ∈ (s.signers i S).last, x.length = 32
  signers : ∀ i S, HasSigner i S → (s.signers i S).coins = none ∧ Pooled g i S t (c.state i) (s.signers i S)

/-- What the deal gives each signer. -/
structure Keys (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) : Prop where
  row : Y.ρ ∈ rows
  passes : ∀ i S, HasSigner i S → let x := Y.Δ.rest (dealt i).2.2.key S i
    Short (Y.Δ.shape x) ∧ (Y.ρ.checked x (Y.Δ.shape x)).Passes 49 44.76 0.0159925
/-- On the move y the host and the game behind the front have one law of replies, and stay related. -/
def Coupled (K : Calls Y) (g : Y.Tables) (pub : Public × Pair) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G)
    (y : Y.Point ⊕ Move Y) : Prop := ∀ s t c, Sim g pub dealt s t c →
  ∃ p : PMF (Replies Y y × Hosted Y × Notes Y × Config Y.S), host K g dealt y s = p.map (fun a => (a.1, a.2.1)) ∧
    below g (front K.φ pub.1 y t) c = p.map (fun a => ((a.1, a.2.2.1), a.2.2.2)) ∧ ∀ a ∈ p.support, Sim g pub dealt a.2.1 a.2.2.1 a.2.2.2
/-- The claim for one kind of request. -/
def Handles (P : Request → Prop) : Prop := ∀ (Y : Setup) (K : Calls Y) g pub dealt, Y.Drawn g → Keys dealt →
  ∀ i S x, P x → HasSigner i S → Coupled K g pub dealt (.inr (.send i S x))

end Refine.Glaze.Play
