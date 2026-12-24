import Refine.Glaze.Statement.Model
/-! # What lies behind a ready pool and behind a response

Both claims read the history of a signer: the requests that it took and the replies that it gave. -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes Fq q)
open Mldsa (read intProduct)

variable (O : Outside) (Γ : Setting) (κ : Key)

/-- The bytes m are the n strings x of w bytes each. -/
def Lists (w n : ℕ) (x : List Bytes) (m : Bytes) : Prop := x.length = n ∧ (∀ b ∈ x, b.length = w) ∧ m = x.flatten

/-- How a pool began: the coins, the request and the seed of Pool1, the pool that Pool1 made, and the events since. -/
structure Origin where
  coins : Coins
  (msg seed : Bytes)
  made : Pool
  later : List Event
/-- The pool p began so in the history h. Pool1 made it on the coins delivered last, and replied with its root and two
commitments. No pool has started since, and p has kept its tree. Request and coins name the pool and its set, and the pool
is seated. -/
def Origin.Of (o : Origin) (h : List Event) (p : Pool) : Prop :=
  (∃ h₀ r h₁, (∀ e ∈ h₁, ¬ Coined e) ∧ h = h₀ ++ (.takeCoins o.coins, r) :: h₁ ++
    (.start o.msg o.seed, .ok (root o.made.tree ++ o.made.tossCommit ++ o.made.checkCommit)) :: o.later) ∧
  (∀ e ∈ o.later, ¬ Started e) ∧
  (Pool.make O Γ κ p.id p.set p.place p.blocks o.coins.shares o.seed).run = some (.ok o.made) ∧ p.tree = o.made.tree ∧
  o.msg = p.id ++ two p.set.length ++ (p.set.map two).flatten ++ two p.blocks ∧
  (o.coins.pool = p.id ∧ o.coins.set = p.set ∧ o.coins.party = κ.id) ∧ p.Seated Γ κ

/-! ## The pool -/
section
variable (p : Pool) (t : Toss)
/-- Roots and commitments are those of the request m of Pool2, and the own place holds those that Pool1 made. -/
def Echoed (made : Pool) (m : Bytes) : Prop := ∃ all, Lists 64 (3 * p.set.length) all m ∧
  let part (j : ℕ) := (List.range p.set.length).map fun i => all[3 * i + j]!
  p.roots = part 0 ∧ p.tossCommits = part 1 ∧ p.checkCommits = part 2 ∧ p.roots[p.place]! = root made.tree ∧
  p.tossCommits[p.place]! = made.tossCommit ∧ p.checkCommits[p.place]! = made.checkCommit
/-- The request m lists secrets x that open the commitments under the label l. -/
def Unveiled (l : String) (commits x : List Bytes) (m : Bytes) : Prop := Lists 32 p.set.length x m ∧
  ∀ i < p.set.length, digest O.H l [p.id, two p.set[i]!, x[i]!] = commits[i]!
/-- The toss seed hashes tr, the pool, and each member's root, commitment and secret. lambda' is drawn from it. -/
def Seeded (x : List Bytes) : Prop := linkChallenge O.H t.seed = some t.lambda ∧ t.seed = digest O.H "glaze/toss"
  (Γ.tr :: Γ.tag.toList ++ [p.id] ++ (List.range p.set.length).flatMap fun i => [two p.set[i]!, p.roots[i]!, p.tossCommits[i]!, x[i]!])
/-- rho is drawn from the seed of the check on the secrets y, and the pad is keyed on toss seed, check seed and links. -/
def Weighed (y : List Bytes) (rho : List F3) (pad : F3) : Prop :=
  let seed := digest O.H "glaze/check" ([p.id, t.seed] ++ (List.range p.set.length).flatMap fun i =>
    [two p.set[i]!, p.checkCommits[i]!, y[i]!])
  coefficients O.H seed t.links.length = some rho ∧
  checkPad O.H κ.pairs κ.id p.set p.id (digest O.H "glaze/check-view" [t.seed, seed, putFours t.links]) = some pad
/-- The message m lists shares and salts that open the commitments, and the shares sum to zero. -/
def SumToZero (commits : List Bytes) (m : Bytes) : Prop := ∃ x : List (F3 × Bytes), x.length = p.set.length ∧
  (∀ v ∈ x, v.2.length = 32) ∧ m = x.flatMap (fun v => putF3 v.1 ++ v.2) ∧
  (∀ i < p.set.length, checkCommit O.H p.id p.set[i]! x[i]!.1 x[i]!.2 = commits[i]!) ∧ (x.map (·.1)).sum = 0
end

/-- **A ready pool passed its MAC check on values fixed in turn.** Let a signer hold a pool whose toss is set. Since Pool1 it
gave these six replies in this order: the toss secret once it had all roots and commitments, its shares of the links on the
toss of opened secrets, the check secret once it had the opened links, a commitment to its padded check share, that share
once it had all commitments with its own in place, and the last pass on opened shares that sum to zero. -/
def Tossed : Prop := ∀ [Ext] g K O ρ, Premises g K O ρ → ∀ h s, After g K h s →
  let Γ := setting g; let κ := keyOf K
  ∀ p ∈ (signerOf s).pool, ∀ t ∈ p.toss, ∃ o : Origin, o.Of O Γ κ h p ∧ t.links.length = o.coins.shares.length ∧
    ∃ m₂ m₃ m₅ seed m₆ m₇ x y rho pad commits,
      let share := checkShare o.coins.shares t.lambda t.links rho + pad
      let salt := read (stream O.H "glaze/check-salt" [seed, p.id, two κ.id]) 0 32
      let own := checkCommit O.H p.id κ.id share salt
      [(.echo m₂, .ok o.made.tossSecret), (.toss m₃, .ok (putFours (o.coins.shares.map (·.link t.lambda)))),
        (.link (putFours t.links), .ok o.made.checkSecret), (.check m₅ seed, .ok own), (.settle m₆, .ok (putF3 share ++ salt)),
        (.ready m₇, .ok [])].Sublist o.later ∧
      Echoed p o.made m₂ ∧ Unveiled O p "glaze/toss-commit" p.tossCommits x m₃ ∧ Seeded O Γ p t x ∧
      Unveiled O p "glaze/check-toss-commit" p.checkCommits y m₅ ∧ Weighed O κ p t y rho pad ∧
      Lists 64 p.set.length commits m₆ ∧ commits[p.place]! = own ∧ SumToZero O p commits m₇

/-! ## A block -/
section
variable (p : Pool) (t : Toss) (b k : ℕ) (bd : Bound)
/-- Commit with this seed read the pad seed from the first 32 bytes of its stream, and then drew the attempts in turn, each
from the place where the last one ended, on the values that Pool1 fixed. Its reply holds the commitment to the pad seed, and
the cells of the nonce under their pad at place k. -/
def Drew (made : Pool) (seed out padSeed : Bytes) (lat : Latent) (nonce : Nonce) : Prop :=
  let f := stream O.H "glaze/commit" [seed, p.id, two κ.id, two b]
  let w := Γ.cells * Γ.bits / 8
  padSeed = read f 0 32 ∧ out.take 64 = padCommit O.H p.id κ.id b padSeed ∧
  (∃ (place : ℕ → ℕ) (x : ℕ → Latent × Nonce), place 0 = 32 ∧ x k = (lat, nonce) ∧
    ∀ n ≤ k, made.attempt O κ t.seed f (b * Γ.perBlock + n) (place n) = some (x n, place (n + 1))) ∧
  (out.drop (64 + k * w)).take w = pack Γ.bits
    (List.zipWith (fun c r => (c + r) % 2 ^ Γ.bits) nonce.cells (cellPad O.H p.id κ.id b padSeed k Γ.cells Γ.bits))
/-- The request m of Reveal holds the message M, the commitments to the pads with the own one cm in place, and the padded
sums. mu is that of M, and the content hashes pool, toss seed, block, set, mu, commitments and sums. -/
def Binds (m M cm : Bytes) : Prop :=
  m = p.id ++ two b ++ le 4 M.length ++ M ++ bd.cms.flatten ++ bd.sums ∧ bd.cms[p.place]! = cm ∧
  bd.mu = read (O.shake (Γ.tr ++ [0, 0] ++ M)) 0 64 ∧
  bd.content = digest O.H "glaze/content" ([p.id, t.seed, two b] ++ p.set.map two ++ [bd.mu] ++ bd.cms ++ [bd.sums])
/-- The request m of Score lists pad seeds that open the commitments, and the picks are steering's on mu and the sums that
these seeds open. -/
def Steered (m : Bytes) : Prop := ∃ seeds cells, m = p.id ++ two b ++ seeds.flatten ∧
  (∀ l < p.set.length, padCommit O.H p.id p.set[l]! b seeds[l]! = bd.cms[l]!) ∧
  openSums O.H Γ p.id p.set b bd.sums seeds = some cells ∧ bd.picks = cells.map fun x => O.steer bd.mu x p.set.length
/-- The attempts with a pick drew their dithers in turn from place 0 of the stream, each from the place where the last one
ended. If attempt k has a pick, its score is the share e plus the dithered score of the latent on kappa c. -/
def Scores (seed : Bytes) (lat : Latent) (e : F) : Prop :=
  let f := stream O.H "glaze/score" [seed, p.id, two κ.id, two b]
  ∃ place : ℕ → ℕ, place 0 = 0 ∧
    (∀ n < k, if bd.picks[n]! = none then place (n + 1) = place n else ∃ θ u, O.dithered θ f (place n) = some (u, place (n + 1))) ∧
    ∀ pick ∈ bd.picks[k]!, ∃ units : ℤ, O.dithered (O.padded (intProduct κ.kappa pick.c) lat) f (place k) =
      some (units, place (k + 1)) ∧ bd.scores[k]! = e + units
end

/-- **What stands behind a response.** Let a signer reply to Answer after the history h. Since Pool1 it replied to Commit,
Reveal, Score and Prove on this block. The nonce y was drawn on the values that Pool1 fixed for this attempt, and Commit sent
its cells. The caller passed M to Reveal, which fixed the content in the step that gave the pad seed. The challenge is
steering's pick. Score sent the scores, and Prove named the attempt and listed the own score. The own pair is true: score and
share of the link come from the coin that was delivered for this attempt. -/
def Behind : Prop := ∀ [Ext] g K O ρ, Premises g K O ρ → ∀ h s, After g K h s → ∀ (msg : Slice U8) out s',
  msg.length < 2 ^ 32 → Ask.run s (.answer msg) = .ok (.ok out, s') →
  let Γ := setting g; let κ := keyOf K
  ∃ A : Asked, A.At (signerOf s) (bytes msg.val) ∧ A.Seated Γ κ (bytes msg.val) ∧ ∃ o : Origin, o.Of O Γ κ h A.p ∧
    ∃ seed₁ out₁ m₂ M padSeed m₃ seed₃ seed₄ out₄ lat nonce,
      let coin := o.coins.shares[A.attempt Γ]!
      [(.commit (A.p.id ++ two A.b) seed₁, .ok out₁), (.reveal m₂ M, .ok padSeed), (.score m₃ seed₃, .ok (putF A.bd.scores)),
        (.prove (A.p.id ++ two A.b ++ two A.k ++ putF A.sent) seed₄, .ok out₄)].Sublist o.later ∧
      nonce.y = A.y ∧ Drew O Γ κ A.p A.t A.b A.k o.made seed₁ out₁ padSeed lat nonce ∧
      Binds O Γ A.p A.t A.b A.bd m₂ M (out₁.take 64) ∧ Steered O Γ A.p A.b A.bd m₃ ∧
      Scores O κ A.p A.b A.k A.bd seed₃ lat coin.e ∧ A.sent[A.p.place]! = A.bd.scores[A.k]! ∧ A.links = coin.link A.t.lambda

/-- The strings that the content of A hashes. -/
def Asked.hashed (A : Asked) : List Bytes := [A.p.id, A.t.seed, two A.b] ++ A.p.set.map two ++ [A.bd.mu] ++ A.bd.cms ++ [A.bd.sums]
/-- **A label of masks serves once.** The masks of a response are keyed on the content and the attempt. Let a signer reply to
Answer twice, with no pool of the first id started in between. Then the two contents are digests of two different lists, so
equal contents are a collision on these lists. -/
def Labels : Prop := ∀ [Ext] g K O ρ, Premises g K O ρ → ∀ s m₁ out₁ h s₁ (m₂ : Slice U8) out₂ s₂ (A₁ A₂ : Asked), Reached g K s →
  Goes s ((.answer m₁, .ok out₁) :: h) s₁ → m₂.length < 2 ^ 32 → Ask.run s₁ (.answer m₂) = .ok (.ok out₂, s₂) →
  A₁.At (signerOf s) m₁ → A₂.At (signerOf s₁) (bytes m₂.val) → (∀ x ∈ h, poolIn x ≠ some A₁.p.id) →
  A₁.hashed ≠ A₂.hashed ∧ A₁.bd.content = digest O.H "glaze/content" A₁.hashed ∧
    A₂.bd.content = digest O.H "glaze/content" A₂.hashed

end Refine.Glaze
