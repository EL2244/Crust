import Ml87.Glaze.Common.Tools.Coupled
import Ml87.Glaze.Joined.Proof.Session.Sane
-- A copy of `Glaze.Joined.Proof.Session.Tie` at the constants of ML-DSA-87.
/-! # Sessions: how the real state is tied to the simulator's state and its cells -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

/-- The real keys: `K'` for two hidden parties, and the simulator's `K` for all other pairs. -/
def mixed (i l : Party Γ.ρ) : B32 := if i ∉ U.1 ∧ l ∉ U.1 then K' i l else K i l
/-- The draws of the hidden party `i` for attempt `n` of block `b`. -/
def DrawTie (L : Real Γ) (s : Sim Γ) (c : Core U Z) (t : Track Γ) (st : Stock Γ) (id : Sid) (p q : Pool Γ) (i : Party Γ.ρ) (b : ℕ)
    (n : ℕ) : Prop :=
  ∃ e ∈ (L.vault i).listed (id, p.order.number b n), e.1.κ = Γ.Δ.shape p.order.row (Γ.Δ.rest d p.set i) ∧ (p.entries i).bind (· (p.order.number b n)) = some ⟨e.1, 0, 0⟩ ∧
    (s.made (id, b, i) = none → st (.draw id (p.order.number b n) i) = some (.listed e) ∧
      t.law (.draw id (p.order.number b n) i) = some (listLaw d p.set p.order i)) ∧
    (s.made (id, b, i) ≠ none → ∃ ω ∈ q.spins b, ∃ r ∈ (L.vault i).drawn (id, p.order.number b n),
      (s.view (id, b, i) = none → st (.draw id (p.order.number b n) i) = some (.drawn ((e.1, (ω i).at n, r.1), r.2)) ∧
        t.law (.draw id (p.order.number b n) i) = some (drawLaw d a p.set p.order i ((ω i).at n))) ∧
      (s.view (id, b, i) ≠ none → ∃ z ∈ slotAt c id p.order (p.order.number b n), z.drawn i = some ((ω i).at n, (e.1, (ω i).at n, r.1), r.2)))
/-- The shares of the coin of attempt `n`. -/
def ShareTie (s : Sim Γ) (c : Core U Z) (t : Track Γ) (st : Stock Γ) (id : Sid) (p q : Pool Γ) (n : ℕ) : Prop :=
  (p.shares n = none ↔ q.shares n = none) ∧ ∀ u ∈ p.shares n, ∀ u' ∈ q.shares n, ∀ τ ∈ p.tossed, (∀ l ∈ p.joined ∩ U.1, u' l = u l) ∧
    (∀ l x, s.sent (id, n) l = some x → ∃ z ∈ slotAt c id p.order n, ∃ y ∈ z.scores l, x = u l + (y.1 : ℤ)) ∧
    ((∃ l ∈ p.set \ U.1, s.sent (id, n) l = none) → ∃ E, st (.coin id n) = some (.coin E u) ∧ ∑ l ∈ p.joined, u l = E.1 - τ.due n ∧
      t.dealt (id, n) = (p.joined, τ.due n) ∧ t.law (.coin id n) = some (shareLaw (p.joined, τ.due n) p.order (t.read (id, n))) ∧
      ∀ l, t.read (id, n) l = if l ∈ p.joined ∩ U.1 ∨ s.sent (id, n) l ≠ none then some (u l) else none)
/-- The real pool `p` and the simulator's pool `q`. -/
structure PoolTie (L : Real Γ) (s : Sim Γ) (c : Core U Z) (t : Track Γ) (st : Stock Γ) (id : Sid) (p q : Pool Γ) : Prop where
  same : p.set = q.set ∧ p.order = q.order ∧ p.joined = q.joined ∧ p.tossed = q.tossed ∧ p.spins = q.spins ∧ p.links = q.links
  entries : ∀ l, (l ∈ U.1 → p.entries l = q.entries l) ∧ (p.entries l = none ↔ q.entries l = none)
  proved : ∀ x : Claimed Γ, (x.who ∈ U.1 → p.proved x = q.proved x) ∧ (p.proved x = none ↔ q.proved x = none)
  shares : ∀ n, ShareTie U Z s c t st id p q n
  draws : ∀ i ∈ p.joined, i ∉ U.1 → ∀ b < p.order.blocks, ∀ n < p.order.K, DrawTie U Z d a L s c t st id p q i b n
/-- The pads of a block of a hidden party under the seed `sd`, and no point beyond its attempts. -/
def Padded (V : Vault Γ) (T : Table Γ) (id : Sid) (i : Party Γ.ρ) (b : ℕ) (sd : B32) (B : Order Γ) (x : Block Γ (Pad 11)) : Prop :=
  (∀ n < B.K, ∃ r ∈ V.drawn (id, B.number b n), T (.cellPad id i b sd n) = some (x n - cells (image a.2 r.2))) ∧
    (∀ n, B.K ≤ n → T (.cellPad id i b sd n) = none) ∧ i ∉ U.1
structure Tie (L : LeftSt Γ) (R : NowSt U Z) : Prop where
  stop : L.1.1.2.stop = none ∧ ¬ R.1.2.Set
  lone : Lone U (mixed U K K')
  ghosts : L.1.2 = R.1.1.closed ∧ L.1.1.2.view = R.1.1.view ∧ L.1.1.2.cm = commits R.1.1
  table : ∀ z, R.1.1.table z = if Secret U L.1.1.1 L.1.1.2.cm L.1.1.2.view z then none else L.2 z
  seen : (∀ z, Digest z → L.1.1.2.seen z = R.1.1.table z) ∧ ∀ id i b sd, Touched L.1.1.2.seen id i b sd ↔ Touched R.1.1.table id i b sd
  keys : ∀ i, (L.1.1.1.vault i).key = d.heldBy i ∧ (L.1.1.1.vault i).pair = fun l => mixed U K K' (min i l) (max i l)
  pools : ∀ id, (L.1.1.1.pools id = none ↔ R.1.1.pools id = none) ∧ ∀ p ∈ L.1.1.1.pools id, ∀ q ∈ R.1.1.pools id,
    PoolTie U Z d a L.1.1.1 R.1.1 R.2.1.1 R.2.1.2 R.2.2 id p q
  pending : ∀ id b i, ∀ x ∈ R.1.1.made (id, b, i), R.1.1.view (id, b, i) = none → let sd := (L.1.1.1.vault i).seed (id, b)
    L.2 (.padCommit id i b sd) = some x.1 ∧ R.2.2 (.seed (id, b, i)) = some (.seed sd) ∧
    R.2.1.2.law (.seed (id, b, i)) = some ((Common.unif B32).map .seed) ∧
    ∃ q ∈ R.1.1.pools id, Padded U a (L.1.1.1.vault i) L.2 id i b sd q.order x.2
  masks : ∀ i l lab, i < l → i ∉ U.1 → l ∉ U.1 → L.2 (.mask (K' i l) lab) ≠ none → R.1.1.bare lab i ≠ none ∨ R.1.1.bare lab l ≠ none
  bare : ∀ lab l z, R.1.1.bare lab l = some z → ∃ id n ct x o ℓ os ls, ∃ q ∈ R.1.1.pools id, R.1.1.table (.label ct (n % q.order.K) os ls) = some lab ∧
    q.proved ⟨n, l, ct, x, o, ℓ⟩ ≠ none ∧ ∃ r ∈ (L.1.1.1.vault l).drawn (id, n), ∃ m : Party Γ.ρ → Response,
      (∀ l' ∈ (q.set \ U.1).erase l, L.2 (.mask (K' (min l l') (max l l')) lab) = some (m l')) ∧
      z = modp r.2.1 + timesShare (Γ := Γ) x.2 (d.share q.set l) + signed (q.set \ U.1) l m

/-- A hidden seed or key lies in the simulator's table. -/
def Hit (R : NowSt U Z) : Prop := R.1.2.late ∨
  (∃ id b i sd, R.1.1.made (id, b, i) ≠ none ∧ R.2.2 (.seed (id, b, i)) = some (.seed sd) ∧
    R.2.1.2.law (.seed (id, b, i)) = some ((Common.unif B32).map .seed) ∧ Touched R.1.1.table id i b sd) ∨
  ∃ i l lab, i < l ∧ i ∉ U.1 ∧ l ∉ U.1 ∧ R.1.1.table (.mask (K' i l) lab) ≠ none
variable {U Z} in
def Failed (c : Core U Z) : Prop := ∃ b p z n, c.1.blocks b = some (p, z) ∧ (Γ.test U Z).FailedAtPick p n (z n)
variable {U Z} in
/-- The same, with the image of the watched signer, in which form no call undoes it. -/
def FailedOpen (c : Core U Z) : Prop := ∃ b p z n, c.1.blocks b = some (p, z) ∧ (Γ.test U Z).FailedAtPick p n (z n) ∧ (z n).images ((Γ.test U Z).watched p.team) ≠ none
/-- What the simulator's state shows of the cause that stopped the real run. -/
def Carried (R : NowSt U Z) : Cause Γ → Prop
  | .hit => Hit U Z K' R
  | .fail l => l = j → FailedOpen R.2.1.1
  | _ => True
/-- The hosts of whole moves. -/
def leftMove := under (leftHost U g d a j) (ruling U N.a N.s (keyOf d a).pub)
def nowMove := under (nowHost U Z g N d a j K) (ruling U N.a N.s (keyOf d a).pub)
/-- After a move the real run has stopped, or both sides gave one reply and are tied. -/
def Outcome (x : Move (scheme Γ)) (r : x.Reply × Top Γ × LeftSt Γ) (r' : x.Reply × Top Γ × NowSt U Z) : Prop :=
  (∃ c, r.2.2.1.1.2.stop = some c ∧ Carried U Z j K' r'.2.2 c) ∨ r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Tie U Z d a K K' r.2.2 r'.2.2
/-- The move keeps the simulator's state sane, unless a mark is set. -/
def KeepsSane (x : Move (scheme Γ)) : Prop := ∀ t (R : NowSt U Z), Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1 →
  ∀ r ∈ (nowMove U Z j g N d a K x (t, R)).support,
    r.2.2.1.2.Set ∨ Sane U Z j g N (keyOf d a).pub r.2.1 r.2.2.1.1 r.2.2.2.1.1
/-- The move keeps the two sides tied, unless the real run stops. -/
def KeepsTie (x : Move (scheme Γ)) : Prop := ∀ t L (R : NowSt U Z), Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1 →
  Tie U Z d a K K' L R → Coupled (Outcome U Z j d a K K' x) 1 0 (leftMove U j g N d a x (t, L)) (nowMove U Z j g N d a K x (t, R))

end Glaze.Game.Joined.Sess
