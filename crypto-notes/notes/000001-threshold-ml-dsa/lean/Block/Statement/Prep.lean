import MoulinUnaided.Statement.Online
import MoulinTracked.Signer.Statement.Box
import Common.Threshold
/-! # Ideal preprocessing, with one block in a session

An MPC engine runs the preprocessing. Here it is ideal, up to the final check. A batch is one *block*: its attempts share one draw of the kit's nonce, which has a public part, the
*coin*, and a secret part. On lines in 18 directions a block has 238 attempts, the coin is the public signs and the secret part
is the secret signs. The row of the rejection test, the noise `E`, the lifts and the dithers are the kit's.

For each session the adversary names the shares of all parties of the computing set `S` and of the coordinator, but for one
party `i₀`, the first honest party of `S`. For a block it has seen the coin by then. The true values are then drawn from their
distribution, given the coin, and `i₀` gets each true value less all named shares.

* *Dealing.* A receiver of key generation or resharing gets a named point, which holds the other dealers' part and any
  error, plus the point of a fresh sharing of the true value that is 0 at the corrupt receivers.
* *Zero-shares* that enter a party's nonce or its share of `s₁` are uniform at the honest parties, and sum over `S` to a
  named value. No claim derives them from pairwise keys.
* A party's dithers are drawn here with its block, and each party draws the whole dither. The wide masks of `i₀` are exact
  discrete Gaussians, and no claim here pays for the parties' sampler of them.

The definitions are those of `MoulinUnaided.Statement.Prep`, but for the block and its coin. `Block/Engine` has the engine's
theorem at the length and constants of a block, and `Block/Joined` leads from it to this resource, with the program on lines
and its layout, for one key at one parameter set and ideal tosses. It proves that the secret part is uniform given the coin and all
that the session has shown. That a pass of the final check leaves all honest parties with one coin is built into the engine's model,
and is covered by sections 4 and 6 of `proofs/block-sessions.md` alone. The engine gives no trusted coin.
The parties toss it, and `Statement/Tossed` states the step from that toss to a fresh uniform value. -/
noncomputable section
namespace Block
open Common Common.Threshold Moulin MoulinUnaided Finset Classical
open MoulinTracked.Signer (Kit Slot row noise)
instance : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
variable [kit : Kit]

/-! ## Names -/
/-- What a verifier trusts: `ρ` and `t₁`. -/
abbrev Key := Rho × Vec 6 (Fin 1024)
/-- The rest of a command. A stored share is named by the session `old` that wrote it, and `new` marks the run of a new party.
`coin` joins a session that will toss a coin, and `batch` names that coin `k`. A `Slot` is one of the attempts of a block. -/
inductive Aux | keygen (sid : ℕ) | reshare (sid old : ℕ) (S : Finset ℕ) (new : Bool) | coin (sid old : ℕ)
  | batch (sid old : ℕ) (S : Finset ℕ) (k : kit.Pub) | attempt (sid : ℕ) (a : Slot)
abbrev τ : Types := { Id := ℕ, Card := ℕ, Pub := Unit, Key := Key, Msg := Bytes, Sig := Sig, Aux := Aux, Mark := Bytes }
/-- The task of a batch holds the coin `k` of its block, so that all honest parties of a session read one coin. -/
inductive Task
  | keygen (c : Committee τ) | reshare (old : ℕ) (h : Holding τ) (S : Finset ℕ) (c : Committee τ)
  | batch (old : ℕ) (h : Holding τ) (S : Finset ℕ) (k : kit.Pub)
/-- The computing set. -/
def Task.S : Task → Finset ℕ | keygen c => c.parties | reshare _ _ S _ | batch _ _ S _ => S
/-- The committee that receives shares. -/
def Task.receivers : Task → Option (Committee τ) | keygen c | reshare _ _ _ c => some c | batch .. => none
/-- `i₀`, the first honest party of the computing set. -/
def Task.lead (t : Task) (bad : ℕ → Prop) : ℕ := sInf {j | j ∈ t.S ∧ ¬ bad j}

/-! ## Sharings -/
/-- A party's point: its rank in the committee, from 1. -/
def rank (ps : Finset ℕ) (j : ℕ) : ℕ := #{i ∈ ps | i ≤ j}
variable (K : Type) [Field K]
/-- The Lagrange weight at 0 of party `j` in the set `S`. -/
def lagrange (ps S : Finset ℕ) (j : ℕ) : K := ∏ i ∈ S.erase j, (rank ps i : K) / ((rank ps i : K) - rank ps j)
/-- The polynomial that is 1 at 0 and 0 at the corrupt parties of the committee, at party `j`. -/
def vanish (c : Committee τ) (bad : ℕ → Prop) (j : ℕ) : K :=
  ∏ i ∈ c.parties.filter bad, (1 - (rank c.parties j : K) / rank c.parties i)
/-- Point `j` of a polynomial of degree below `T` that is `k` at 0 and 0 at the corrupt parties. Uniform `ψ` make it uniform. -/
def sharing {V : Type} [AddCommGroup V] [Module K V] (c : Committee τ) (bad : ℕ → Prop) (k : V) (ψ : Fin 127 → V) (j : ℕ) : V :=
  vanish K c bad j • (k + ∑ e : Fin 127 with e.val + 1 + #(c.parties.filter bad) < c.T, (rank c.parties j : K) ^ (e.val + 1) • ψ e)

/-! ## The true values -/
/-- Wide masks `(wm, wb)`. -/
abbrev Wide (R : Type) := Vec 5 R × (Fin 21 → R)
/-- The one-time keys of the key rows, the conversion rows, the rows of the late seed, the row of the test bits and the
rows for `t~`. -/
abbrev KeyingKeys := (Fin 982 → F) × (Fin 7 → F) × (Fin 4 → F) × F × (Fin 256 × Fin 2 → F)
/-- Key generation or resharing: the dealt vector `M`, the masks `mb`, the late seed, the quotient mask, the keys of the rows
and the wide masks of `i₀`. -/
structure Keying where (M : Auth) (mb : Fin 21 → Fp) (sd : LateSeed) (κ : QuotientMask) (Δ : KeyingKeys) (wide : Wide ℤ)
/-- `M` is `K` under a uniform `χ` in key generation, and a uniform mask in a resharing. -/
def Keying.law (M : PMF Auth) : PMF Keying := do
  let (mb, sd, κ, Δ) ← unif (_ × _ × _ × KeyingKeys)
  pure ⟨← M, mb, sd, κ, Δ, ← IdealSigner.wide _, ← IdealSigner.wide _⟩
/-- An attempt: the nonce, the noise, the mask `r`, the dither of `i₀`, the masks `mw` and the keys of its rows with `φ`. -/
structure Try where (x : Pair) (E : ℕ) (r : Fp) (e : Pair) (mw : Fin 768 → Fp) (Δ : Keys AttemptRow)
/-- A batch: the masks `M` of the key, the keys of the key rows and the attempts. -/
structure Batch where (M : Auth) (Δ : Fin 982 → F) (tries : Slot → Try)
/-- The block on the coin `k`: one secret part `β` for all nonces, and for each attempt the noise, the mask and the dither. The type
`Coin` holds the random bits of the noise. No attempt is void. -/
def Batch.law (k : kit.Pub) : PMF Batch := do
  let (β, u) ← unif (kit.Sec × (Slot → Coin × Fp)); let d ← each kit.m fun _ => dither kit.d₁ kit.d₂
  let (M, Δ, n) ← unif (Auth × (Fin 982 → F) × (Slot → (Fin 768 → Fp) × Keys AttemptRow))
  pure ⟨M, Δ, fun a => ⟨kit.source.nonce k β a, noise (u a).1, (u a).2, d a, (n a).1, (n a).2⟩⟩

/-! ## Shares -/
/-- Shares of `M`, of the key rows, the conversion rows, the rows of the seed, the row of the bits and the rows for `t~`. -/
abbrev KeyingShare := Auth × (Fin 982 → Held (Fin 3)) × (Fin 7 → Held (Fin (5 * 256) ⊕ Fin 3)) ×
  (Fin 4 → Held (Fin 3)) × Held (Fin 2) × (Fin 256 × Fin 2 → Held TildeMask)
/-- Shares of `M`, of the key rows and, for each attempt, of its MACs, of the values of the test row and of `mw`. -/
abbrev BatchShare := Auth × (Fin 982 → Held (Fin 3)) × (Slot → Shares AttemptRow.Mask × (TestMask → Fp) × (Fin 768 → Fp))
/-- The sum of all shares, for the key `s`. Key generation uses no key row, and a resharing neither the bits nor `t~`. -/
def Keying.total (x : Keying) (s : Pair) : KeyingShare :=
  (x.M, fun j => .whole (x.Δ.1 j) (keyRowValues x.M j),
    fun ι => .whole (x.Δ.2.1 ι) (Sum.elim (el ∘ x.M.1.s1) fun a => el (x.mb ⟨3 * ι.val + a.val, by omega⟩)),
    fun ι => .whole (x.Δ.2.2.1 ι) fun a => el (x.sd ⟨3 * ι.val + a.val, by omega⟩),
    .whole x.Δ.2.2.2.1 ![el (testBits s).1.toNat, el (testBits s).2.toNat],
    fun g => .whole (x.Δ.2.2.2.2 g) (el ∘ Sum.elim (slotOf (modP s).1 · g.1) fun a =>
      slotOf (n := 6) (fun k => (modP s).2 k + q * (x.κ k).val) (finProdFinEquiv (g.2, a)) g.1))
/-- The values of the test row: `x`, `u_m = ∑ g x s(m)*`, `Γ'(m)` and `E + r`. -/
def Try.test (y : Try) (ρ : Moulin.Row) (m : KeyVec) : TestMask → Fp :=
  Sum.elim (Sum.elim (modP y.x).1 (modP y.x).2) (Sum.elim (fun k => (cross ρ y.x m.pair k : ℤ)) (Sum.elim m.gamma fun _ => y.E + y.r))
/-- The values of all rows of an attempt: `mw`, the test values and the one-hot bits of the cell of `r`. -/
def Try.carried (y : Try) (ρ : Moulin.Row) (m : KeyVec) : (a : AttemptRow) → a.Mask → Fp
  | .digit g => fun (b : Fin 3) => y.mw ⟨3 * g.val + b.val, by omega⟩
  | .test => y.test ρ m
  | .cell => fun (j : Fin 120) => if y.r.val / 2 ^ 37 = j.val then 1 else 0
def Batch.total (x : Batch) (ρ : Moulin.Row) : BatchShare :=
  (x.M, fun j => .whole (x.Δ j) (keyRowValues x.M j),
    fun a => let y := x.tries a; (Moulin.total (y.carried ρ x.M.1) y.Δ, y.test ρ x.M.1, y.mw))

/-! ## What the parties get -/
/-- A receiver's points of `M` modulo `P` and of the wide masks modulo `q`. -/
abbrev Dealt := Auth × Wide Fq
/-- The zero-shares for each nonce and for the share of `s₁`. -/
abbrev Pads := (Slot → Vec 5 Fp × Vec 6 Fp) × Vec 5 Fq
instance : Fintype Auth := inferInstance
instance : Fintype (Wide Fq) := inferInstance
instance : Fintype Pads := inferInstance
/-- What the adversary names: shares (`none` is the coordinator), wide masks, the pads of corrupt parties with the sum of all
pads, the receivers' named points and the public part of each nonce. -/
structure Named where
  (keying : Option ℕ → KeyingShare) (batch : Option ℕ → BatchShare) (wide : ℕ → Wide ℤ) (pads : ℕ → Pads) (padSum : Pads)
  (dealt : ℕ → Dealt) (pub : Slot → Vec 5 Fp × Vec 6 Fp)
/-- What an honest party gets. -/
structure Fetched where
  (keying : KeyingShare) (batch : BatchShare) (wide : Wide ℤ) (pads : Pads) (dithers : Slot → Pair) (dealt : Dealt)
  (pub : Slot → Vec 5 Fp × Vec 6 Fp)
/-- The sums of all shares, with the wide masks and dithers of `i₀`. -/
structure Totals where (keying : KeyingShare) (batch : BatchShare) (wide : Wide ℤ) (dithers : Slot → Pair)
/-- Their distribution for the key `s`. -/
def totals (s : Pair) : Task → PMF Totals
  | .keygen _ => (fun x => ⟨x.total s, 0, x.wide, 0⟩) <$> Keying.law (authOf s <$> unif F)
  | .reshare .. => (fun x => ⟨x.total s, 0, x.wide, 0⟩) <$> Keying.law (unif Auth)
  | .batch _ _ _ k => (fun x => ⟨0, x.total row, 0, fun a => (x.tries a).e⟩) <$> Batch.law k
/-- The other draws of a session: the higher coefficients of the sharings, and pads and dithers by rank in `S`. -/
abbrev Extra := ((Fin 127 → Auth) × (Fin 127 → Wide Fq) × (Fin 129 → Pads)) × (Fin 129 → Slot → Pair)
def Extra.law : PMF Extra := do
  pure (← unif _, ← each 129 fun _ => each kit.m fun _ => dither kit.d₁ kit.d₂)
/-- What each honest party gets. -/
def deliver (bad : ℕ → Prop) (t : Task) (N : Named) (x : Totals) (u : Extra) (j : ℕ) : Fetched :=
  let i₀ := t.lead bad; let at' (i : ℕ) : Fin 129 := .ofNat _ (rank t.S i)
  let dealt : Dealt := t.receivers.elim 0 fun c => N.dealt j + (sharing Fp c bad x.keying.1 u.1.1 j,
    sharing Fq c bad (modq x.wide.1, fun l => (x.wide.2 l : Fq)) u.1.2.1 j)
  if j = i₀ then
    ⟨x.keying - ∑ i ∈ t.S.erase i₀, N.keying i - N.keying none, x.batch - ∑ i ∈ t.S.erase i₀, N.batch i - N.batch none, x.wide,
      N.padSum - ∑ i ∈ t.S.erase i₀, if bad i then N.pads i else u.1.2.2 (at' i), x.dithers, dealt, N.pub⟩
  else ⟨N.keying j, N.batch j, N.wide j, u.1.2.2 (at' j), u.2 (at' j), dealt, N.pub⟩
end Block
