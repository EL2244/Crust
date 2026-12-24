import MoulinUnaided.Statement.Online
import Moulin.IdealSigner.Statement.Box
import Common.Threshold
/-! # Ideal preprocessing

An MPC engine runs the preprocessing, and its own theorem covers it up to the final check. Here it is ideal, in the form
that the engine gives. For each session the adversary names the shares of all parties of the computing set `S` and of the
coordinator, but for one party `i₀`, the first honest party of `S`. The true values are then drawn from their distribution,
and `i₀` gets each true value less all named shares.

* *Dealing.* A receiver of key generation or resharing gets a named point, which holds the other dealers' part and any
  error, plus the point of a fresh sharing of the true value that is 0 at the corrupt receivers.
* *Zero-shares* that enter a party's nonce or its share of `s₁` are uniform at the honest parties, and sum over `S` to a
  named value.
* A party's dithers are drawn here with its batch. The wide masks of `i₀` are exact discrete Gaussians. The engine's theorem in
  Lean draws them so and pays for the parties' sampler in its factor, while proofs/moulin-unaided.md (section 6) keeps the chain of 13 weights.

Three steps lead from the engine to this resource. The engine's theorem is in `Statement/Engine`, and the laws of the programs'
outputs are in `Statement/ProgramsGive` and `Statement/OnEngine`, and `Statement/Joined` joins the two halves. The zero-shares
of this resource stay ideal, and no claim derives them from pairwise keys. -/
noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Moulin Finset Classical
instance : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

/-! ## Names -/
/-- What a verifier trusts: `ρ` and `t₁`. -/
abbrev Key := Rho × Vec 6 (Fin 1024)
/-- The 32 attempts of a batch, in eight blocks of four. -/
abbrev Slot := Fin 8 × Fin 4
/-- The rest of a command. A stored share is named by the session `old` that wrote it, and `new` marks the run of a new party. -/
inductive Aux | keygen (sid : ℕ) | reshare (sid old : ℕ) (S : Finset ℕ) (new : Bool) | batch (sid old : ℕ) (S : Finset ℕ) (k : Size)
  | attempt (sid : ℕ) (a : Slot)
abbrev τ : Types := { Id := ℕ, Card := ℕ, Pub := Unit, Key := Key, Msg := Bytes, Sig := Sig, Aux := Aux, Mark := Bytes }
inductive Task
  | keygen (c : Committee τ) | reshare (old : ℕ) (h : Holding τ) (S : Finset ℕ) (c : Committee τ)
  | batch (old : ℕ) (h : Holding τ) (S : Finset ℕ) (k : Size)
/-- The computing set. -/
def Task.S : Task → Finset ℕ | keygen c => c.parties | reshare _ _ S _ | batch _ _ S _ => S
/-- The committee that receives shares. -/
def Task.receivers : Task → Option (Committee τ) | keygen c | reshare _ _ _ c => some c | batch .. => none
/-- The parameter set. The protocol takes it from the size of `S`, and the claims hold for either set. -/
def Task.size : Task → Size | batch _ _ _ k => k | _ => .small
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
def Batch.law (k : Size) : PMF Batch := do
  let β ← each 8 fun _ => do pure (← unif (Block × (Fin 4 → Coin × Fp)), ← each 4 fun _ => k.dither)
  let (M, Δ, n) ← unif (Auth × (Fin 982 → F) × (Slot → (Fin 768 → Fp) × Keys AttemptRow))
  pure ⟨M, Δ, fun a => let b := β a.1; ⟨b.1.1.nonce a.2, (b.1.2 a.2).1.E, (b.1.2 a.2).2, b.2 a.2, (n a).1, (n a).2⟩⟩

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
  | .batch _ _ _ k => (fun x => ⟨0, x.total k.row, 0, fun a => (x.tries a).e⟩) <$> Batch.law k
/-- The other draws of a session: the higher coefficients of the sharings, and pads and dithers by rank in `S`. -/
abbrev Extra := ((Fin 127 → Auth) × (Fin 127 → Wide Fq) × (Fin 129 → Pads)) × (Fin 129 → Fin 8 → Fin 4 → Pair)
def Extra.law (k : Size) : PMF Extra := do
  pure (← unif _, ← each 129 fun _ => each 8 fun _ => each 4 fun _ => k.dither)
/-- What each honest party gets. -/
def deliver (bad : ℕ → Prop) (t : Task) (N : Named) (x : Totals) (u : Extra) (j : ℕ) : Fetched :=
  let i₀ := t.lead bad; let at' (i : ℕ) : Fin 129 := .ofNat _ (rank t.S i)
  let dealt : Dealt := t.receivers.elim 0 fun c => N.dealt j + (sharing Fp c bad x.keying.1 u.1.1 j,
    sharing Fq c bad (modq x.wide.1, fun l => (x.wide.2 l : Fq)) u.1.2.1 j)
  if j = i₀ then
    ⟨x.keying - ∑ i ∈ t.S.erase i₀, N.keying i - N.keying none, x.batch - ∑ i ∈ t.S.erase i₀, N.batch i - N.batch none, x.wide,
      N.padSum - ∑ i ∈ t.S.erase i₀, if bad i then N.pads i else u.1.2.2 (at' i), x.dithers, dealt, N.pub⟩
  else ⟨N.keying j, N.batch j, N.wide j, u.1.2.2 (at' j), fun a => u.2 (at' j) a.1 a.2, dealt, N.pub⟩
end MoulinUnaided
