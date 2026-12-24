import MoulinMajority.Sealed.Identify.Signs
/-! # Identification under the sealed layer: the values of a batch have the form that its program gives

A batch deals random values and runs a program on them, and one batched check tests all openings before the commit point. `Identify/Ends` says that a phase with no
finding opens the values at 0 through the points of honest signers. This file fixes the form of these values and their product with the key mask. `BatchTrue` holds for any adversary of the layer, beside at
most f cheaters in each committee, who may deal, round and sign. If live processes of all honest signers stand on one hash after the commit point, then within the budget
each attempt that is not void has a nonce modulo P that is a slice of a block, the true product with the key mask, and noise and cell bits of one mask. If the rounding
parties of the batch are honest, the nonce modulo q with the public part is also an integer vector that lies at the nonce modulo P divided by 2 g plus the summed dithers over P, within a half for each rounding.
`LogSeated` says that the batch of each phase in the coordinator's log stands in this way, and `EndsFollow` joins the two. `LogPooled` ties the pool of each such phase to the key, the matrix, the masked key and the public parts,
and the pool of each load to the attempts that are not void.

Limits. `Shaped` fixes the form of the values for some signs and masks, which it does not read from the dealt values: `Identify/Checked` ties them to the checked relations. So it pins the product with the key mask and the one-hot form of the cell bits, and it
does not exclude false noise, cell bits or nonces of the right form. `Identify/Refusals` bounds refusals, and not long responses. It says nothing on their distribution or secrecy, on void attempts, on the key or on values modulo q. The value at 0 is
the one through the f + 1 least honest signers, and it is not said here that all honest points fit one polynomial. One session outside the budget, which the cheaters can cause, voids the event.
The size of the summed dithers is not bounded here. The clause on rounding asks that all 2 f + 1 rounding parties are honest.
These are the 2 f + 1 least parties of the batch, who also deal in a plain batch. At an odd threshold they are all its signers outside the wide mode, and at an even one all but one, so
the clause is void for each batch with a cheater among them, and one quiet cheater among the least members can void it for the whole life. At 17 of 25 no cheater signs in such a batch
outside the wide mode, and at 86 of 128 at most one. False rounding messages that the audit misses are outside. The public
part is the one that the steps give on what the rounding parties hold and, in a packed batch, on the shares that the honest signers got in round 6. A load with no phase is not covered, since a signer need not have got
its last reply. In the claims on the log the collision on 48 bytes leads, with the figures of `Identify/Signs` and `Identify/Forms`. `BatchFigures` of `Identify/BatchForms` has the classical
figures: 2^-193 for any adversary and 2^-129 for the log. `LogPooled` leaves the pool of a phase free outside its request, and has no witness and no form for cheaters alone. The other limits are those of `Identify/Statement` and `Identify/Ends`. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold Shared.Games Moulin Moulin.Proof
open MoulinMajority.Sessions (Room)
open Moulin.Engine (nth)
variable {G : Setup} {V : Type} {D : Form G V}

/-- The values x have the form of outputs of the program of a batch, for some signs and masks. For each attempt that is not void, the nonce modulo P is a slice of a
block, the product is that of the nonce and the key mask, and the noise is E + r, followed by the cell bits of r. -/
def Shaped (r : Row) (x : OutputShares) (told : ℕ → Option (ℕ → Fp)) : Prop := ∃ z : Fin 8 → Block × (Fin 4 → Coin × Fp), ∀ τ, told τ ≠ none →
  let b := z (.ofNat 8 (τ / 4)); let u := b.2 (.ofNat 4 τ)
  τ < 32 ∧ (∀ k < 2816, (x (.nonce τ) k).1 = flat (modP (Proof.slice b.1.nonce (.ofNat 4 τ))) k) ∧
  (∀ k < 256, (x (.cross τ) k).1 = ∑ p ∈ range 11, scaleOf r p * slot (fun g => (x (.nonce τ) g).1) p k * slot (fun g => (x .keyMask g).1) p (255 - k)) ∧
  (x (.noise τ) 0).1 = u.1.gn + u.2 ∧ ∀ j < 120, (x (.noise τ) (1 + j)).1 = hotOf u.2 j
variable (pub : List KeyInfo) (q : Party G → Desk G V) (t : Task G) (c : Party G → ℕ)
/-- The processes c of the honest signers of the batch t under a kept key are live, and stand on one hash after the commit point. -/
def Stands : Prop := (∃ S key K, t = .batch S key K ∧ key ∈ pub) ∧ t.Ok ∧ ∃ rid th, ∀ j ∈ t.signers \ G.corrupt,
  ∃ a ∈ (q j).procs (c j), a.live ∧ a.t = t ∧ a.rid = rid ∧ a.th = th ∧ (a.memory.phases 0).isSome
/-- The run of party j up to the commit point. -/
def early' (j : Party G) : Option (Sessions.Batch G) := ((q j).procs (c j)).bind (·.memory.batch)
/-- The public outputs that the steps of the least honest signer give on its replies. -/
def toldAt : ℕ → Option (ℕ → Fp) := (((honest t.signers).head?.bind fun j => (early' q c j).bind fun b =>
  match (t.plan.party t j).after b.transcript.gots with | .done κ => some κ.revealed | _ => none).getD fun _ => none)
/-- The sum over the rounding parties of f on what each holds and the rounding pair of attempt τ. -/
def overRounders {β : Type} [AddCommMonoid β] (τ : ℕ) (f : Party G → PartyState G → ℕ → β) : β :=
  ∑ i ∈ t.rounders, (early' q c i).elim 0 fun b => f i b.own (Correct.roundingPair b.transcript τ)
/-- The nonce modulo P less its mask: the value that a plain batch opened or, in a packed batch, the value at 0 of the shares x that the coordinator handed out in round 6. -/
def shownBy (told : ℕ → Option (ℕ → Fp)) (x : Party G → Vals) (τ k : ℕ) : Fp := let n := Packed.polysPerUnit t
  if t.slots = 0 then (told τ).getD 0 k else
    (secretOf t.signers t.f (fun j _ => x j) .keyMask (Packed.place t true 6 + (t.slots * (n * (11 * τ + k / 256) + k % 256 % n) + k % 256 / n))).1
/-- The public part of the nonce, from this value and the messages that the steps of the rounding parties give in round 3. -/
def truePart (τ : ℕ) : Both Fq := let r := rounded t (shownBy t (toldAt q t c) (fun j => (early' q c j).elim 0 (·.own.received true j)) τ) 0
  both (fun k => overRounders q t c τ fun i o p => (t.plan.roundingMessage t i o (2816 * p + k)).2) + (modq r.1, modq r.2)
/-- The rounding parties of the batch are honest. -/
def Rounds : Prop := Disjoint t.rounders G.corrupt
/-- The vector y lies at x / (2 g) plus the dithers e over P, within a half for each of n roundings and a rest. -/
def Close {m : ℕ} (g n : ℕ) (x e y : Fin m → ℤ) : Prop := ∀ k, |(y k : ℝ) - x k / (2 * g) - e k / Moulin.P| ≤ n / 2 + |(x k : ℝ)| / (2 * g * Moulin.P)
/-- For each attempt that is not void, the nonce modulo q is an integer vector close to x / (2 g) plus the summed dithers over P, where x is the nonce modulo P. -/
def Lifted : Prop := ∀ τ, toldAt q t c τ ≠ none → let x := whole q t c; let d := overRounders q t c τ fun _ o p => o.dither p
  ∃ u y : Pair, both (fun k => (x (.nonce τ) k).1) = modP u ∧ (∃ (β : Block) (i : Fin 4), u = Proof.slice β.nonce i) ∧
    both (fun k => (x (.nonce τ) k).2) + truePart q t c τ = (modq y.1, modq y.2) ∧
    Close t.row.sc1 (#t.rounders + 1) u.1 d.1 y.1 ∧ Close t.row.sc2 (#t.rounders + 1) u.2 d.2 y.2
/-- The values at 0 have this form, and the rounded nonce is close if the rounding parties are honest. -/
def Follows : Prop := Shaped t.row (whole q t c) (toldAt q t c) ∧ (Rounds t → Lifted q t c)

/-- For any adversary, within the budget, the values at 0 of each batch that stands have this form. -/
def BatchTrue : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (A : Threshold.Adversary (layered D) α) n₀ M₀ S₀ M (v : Gains), G.Ok →
  Room D.driver n₀ M₀ S₀ M → Grows v → v.Bounds Threshold.Move.isOracle A → Common.Sends Threshold.Move.isOracle A M → let e := n₀ + own G M
  Near ((model D).adv (.random (Oracle.law G)) G.corrupt (fun _ g => let q (i : Party G) := (g.state i).2
    pure ((∃ t c, Stands g.log.pub.1 q t c ∧ ¬ Follows q t c) ∧ Budget g.log)) A) (checkError G) (rootTerm v G e M) (addedTerm v G e M)
/-- The batch of a phase stands, the attempts in its pool are not void, and with honest rounding parties the coordinator holds the true public parts of the attempts that are not void. -/
def Outcome.Seated : Outcome G → Prop
  | .load .. => True
  | .phase t c p part ts .. => Stands pub q t c ∧ (∀ τ ∈ ts, toldAt q t c τ ≠ none) ∧ (∀ τ, p.image τ ≠ none → toldAt q t c τ ≠ none) ∧
      (Rounds t → ∀ τ, toldAt q t c τ ≠ none → part τ = truePart q t c τ)
/-- So it is for each phase in the log, up to the two terms for collisions, with no budget. -/
def LogSeated : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n M (v : Gains), G.Ok → Reads D dec → Grows v →
  v.Bounds Threshold.Move.isOracle (B.kept dec n) → Common.Sends Threshold.Move.isOracle (B.kept dec n) M →
  (model D).adv (.random (Oracle.law G)) G.corrupt (fun y g => pure (∃ e ∈ y.1.2, ¬ e.Seated g.log.pub.1 fun i => (g.state i).2)) (B.kept dec n) ≤
    v.collide 1 (own G M) (1 / 2 ^ 384) + v.collide 1 (own G M) (1 / 2 ^ 512)
/-- The pool of a load holds exactly the attempts that are not void. The pool of a phase has the key of its batch, the matrix of ExpandA and the true masked key, and the parties hash the image of the public part that the log holds. -/
def Outcome.pooled : Outcome G → Box.X Prop
  | .load t c _ got => pure (∀ p ∈ got, ∀ τ, p.image τ ≠ none ↔ toldAt q t c τ ≠ none)
  | .phase t c p part ts .. => (fun A => (∃ S K, t = .batch S p.key K) ∧ p.A = A ∧ p.maskedKey = masked (whole q t c) ∧
      ∀ τ ∈ ts, p.image τ = some (A.app (part τ).1 + (part τ).2)) <$> call (Box.Ora.a p.key.rho)
/-- So it is for each entry of the log, up to the same two terms. -/
def LogPooled : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n M (v : Gains), G.Ok → Reads D dec → Grows v →
  v.Bounds Threshold.Move.isOracle (B.kept dec n) → Common.Sends Threshold.Move.isOracle (B.kept dec n) M →
  (model D).adv (.random (Oracle.law G)) G.corrupt (faulty fun g => Outcome.pooled fun i => (g.state i).2) (B.kept dec n) ≤
    v.collide 1 (own G M) (1 / 2 ^ 384) + v.collide 1 (own G M) (1 / 2 ^ 512)
/-- The entry is seated, and the values of its batch have this form. -/
def Outcome.Formed (e : Outcome G) : Prop := e.Seated pub q ∧ match e with | .load .. => True | .phase t c .. => Follows q t c
/-- Joined: within the budget, each phase with no finding runs on values of this form. -/
def EndsFollow : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (B : Cheaters D) n n₀ M₀ S₀ M (v : Gains), G.Ok →
  Room D.driver n₀ M₀ S₀ M → Reads D dec → Grows v → v.Bounds Threshold.Move.isOracle (B.kept dec n) →
  Common.Sends Threshold.Move.isOracle (B.kept dec n) M → let e := n₀ + own G M
  Near ((model D).adv (.random (Oracle.law G)) G.corrupt (fun y g =>
    pure ((∃ x ∈ y.1.2, ¬ x.Formed g.log.pub.1 fun i => (g.state i).2) ∧ Budget g.log)) (B.kept dec n))
    (checkError G + v.collide 1 e (1 / 2 ^ 384) + v.collide 1 e (1 / 2 ^ 512)) (rootTerm v G e M) (addedTerm v G e M)
end MoulinMajority.Sealed.Identify
