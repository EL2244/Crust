import MoulinTables.Statement.Sampled

/-! # Robust Frazil: the profile, the further oracles, and the values that parties send

Robust Frazil (proofs/frazil-robust.md) lets an honest coordinator sign on beside `f` cheaters among `3f + 1` holders, on timely links, and name a holder whose lie shows. This file adds
to the profile and the rings of Frazil on messages (`MoulinTables/Statement/Wire`), lists the oracles of Table 1 of proofs/frazil-robust.md, and defines all
new messages as functions of points.

A value is given by itself and by the points of the `f` holders `C⁺`, as there. Digests of views are ideal, so a label holds the view itself, and the
digest `dl` of a dispute is the list of open elements itself. Leaves, roots and tags are values of random oracles. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits)

/-- What the profile adds: the rings, the field `𝔽` over the residues modulo `q`, the batch of each item, the items and the preparers of each batch, and the
number of top digits in a term of Commit for `w`. Batches are named by numbers, like items. A name fixes its batch, preparers and panels. A profile that gives each set
of preparers and each size endless names lets the adversary choose them. -/
structure Firm (p : Profile) where
  R : Rings p
  (F : Type) [fieldF : Field F] [finF : Fintype F] (emb : Fq →+* F)
  (batch : Item → Name) (items : Name → List Item) (crew : Name → Finset p.Party)
  digits : ℕ
attribute [instance] Firm.fieldF Firm.finF

/-- 32 bytes: a salt of a leaf, or the bytes of a request. -/
abbrev Salt := Fin 32 → Fin 256
/-- 16 bytes. -/
abbrev Tag := Fin 16 → Fin 256
/-- A Commit as it is sent: a residue for each place of `y`, and the top digits for each place of `w`. -/
abbrev Sent := Vec 5 Fq × Vec 6 ℕ
/-- The shares `a_j` of a member. -/
abbrev Centres := Vec 5 Short × Vec 6 Narrow
/-- The owner of a noise key, or the two owners of a term key. -/
abbrev Owner (p : Profile) := p.Party ⊕ Sym2 p.Party
variable {p : Profile}
/-- A pair has an end in `C`. -/
def Meets (C : Finset p.Party) (e : Sym2 p.Party) : Prop := ∃ j ∈ e, j ∈ C
def Owner.Known (C : Finset p.Party) : Owner p → Prop | .inl j => j ∈ C | .inr e => Meets C e

namespace Firm
variable (X : Firm p)
/-- The members of an attempt: the parties of its larger panel. -/
def members (a : Name) : Finset p.Party := p.wide a 0 ∪ p.narrow a 0
/-- The preparers of an item. -/
def makers (y : Item) : Finset p.Party := X.crew (X.batch y)
/-- The attempts of a batch, in order. -/
def attempts (b : Name) : List Name := (X.items b).filterMap fun | .attempt a => some a | _ => none
/-- The attempts of a batch for which `j` has a leaf. -/
def leaves (b : Name) (j : p.Party) : List Name := (X.attempts b).filter fun a => decide (j ∈ members a)
/-- The premises. One pair of panel sizes, one pair of widths and one number of digits serve all numbers of preparers. -/
structure Ok (ε : ℝ) : Prop where
  profile : p.Ok
  holders : p.N = 3 * p.f + 1 ∧ p.T = 2 * p.f + 1 ∧ p.preparers = univ
  rings : X.R.Ok ε
  salts : bits 256 ≤ ε
  items : ∀ b, (X.items b).Nodup ∧ ∀ y, y ∈ X.items b ↔ X.batch y = b
  crews : ∀ b, p.T ≤ #(X.crew b)
  /-- Panels do not read the place, and lie among the preparers. -/
  panels : ∀ a, (∀ i, p.wide a i = p.wide a 0) ∧ (∀ i, p.narrow a i = p.narrow a 0) ∧ members a ⊆ X.makers (.attempt a)
  nested : ∀ a, p.wide a 0 ⊆ p.narrow a 0 ∨ p.narrow a 0 ⊆ p.wide a 0

/-! ## Ahead of the message -/
/-- The noise keys and term keys of an attempt, or one point of each. -/
abbrev Keys := Owner p → X.R.K
/-- What a member shows in (A1), beside its salt: its noise key, its term keys by the other end, its shares and its points of `μ` at 0. -/
structure Claimed where (η : X.R.K) (keys : p.Party → X.R.K) (shares : Centres) (μ : Vec 5 Fq)
/-- The weights of (A2). -/
abbrev Blend := (Fin 64 → Vec 5 Short) × (Fin 64 → Vec 6 Narrow) × Vec 5 X.F × X.Keys
/-- An answer in (A2): points of 64 sums on each part of the nonce, of one sum on `μ` and of one sum on all keys. -/
abbrev Sums := (Fin 64 → X.R.R₁) × (Fin 64 → X.R.R₂) × X.F × X.R.K
/-- The public oracles ahead of the message. `noise` stands for the private seed and the sampler together, and `pad` for `F` under a term key. -/
inductive Early
  | noise (a : Name) (j : p.Party) (η : X.R.K) (c : Centres) | pad (a : Name) (e : Sym2 p.Party) (k : X.R.K)
  | leaf (a : Name) (j : p.Party) (s : Salt) (m : Sent) | root (b : Name) (j : p.Party) (l : List Dig)
  | blend (a : Name) (K : Finset Name) (s : Salt)
variable {X} in
abbrev Early.Val : X.Early → Type
  | noise .. => Pair | pad .. => Vec 5 Fq × Vec 6 Fq | leaf .. | root .. => Dig | blend .. => X.Blend
/-- These oracles, and the keys of each attempt, which honest code alone reads. -/
abbrev Ahead := X.Early ⊕ Name
variable {X} in
abbrev Ahead.Val : X.Ahead → Type := Two Early.Val fun _ => X.Keys
variable {X} in
/-- The noise has the law `ν` of the sampler at the shares, and all else is uniform. -/
def Ahead.law (ν : Shares → PMF Pair) : (z : X.Ahead) → PMF z.Val
  | .inl (.noise _ _ _ c) => ν (fun i => some (c.1 i).val, fun i => some (c.2 i).val)
  | .inl (.pad ..) | .inl (.leaf ..) | .inl (.root ..) | .inl (.blend ..) | .inr _ => unif _

variable {X} (C' : Finset p.Party)
/-- The top digits of the terms for `w`. -/
def cut (X : Firm p) (u : Vec 5 Fq × Vec 6 Fq) : Sent := (u.1, fun i => 2 ^ X.digits * (u.2 i).val / q)
/-- The whole terms of Commit of `j`, from its points `μ`, its noise `y` and its pads `π` toward each party. -/
def commitTerms (X : Firm p) (A : Mat) (a : Name) (j : p.Party) (μ : Vec 5 Fq) (y : Pair) (π : p.Party → Vec 5 Fq × Vec 6 Fq) : Vec 5 Fq × Vec 6 Fq :=
  (Label.commit a).gather (R := X.R) j fun O => let w := X.R.ptsQ.weight 0 O j
    (modq y.1 - fun i => w * μ i, modq y.2 + fun i => w * A.app μ i) + ∑ l ∈ O.erase j, signed j l (π l)
/-- The Commit that these keys, shares and points give, for code `ask` that calls the oracles. Honest members form it so, and the coordinator forms it again. -/
def remake {Q : Type} {Y : Q → Type} (ask : (z : X.Early) → Prog Q Y z.Val) (A : Mat) (a : Name) (j : p.Party) (c : X.Claimed) : Prog Q Y Sent := do
  let y : Pair ← ask (.noise a j c.η c.shares)
  let π : p.Party → Vec 5 Fq × Vec 6 Fq ← each p.N fun l => if l ∈ (members a).erase j then ask (.pad a s(j, l) (c.keys l)) else pure 0
  pure (X.cut (X.commitTerms A a j c.μ y π))
/-- The true values of (A1), from the named points `m`, the nonce `x`, the mask `μ` and the keys `k`. -/
def claimed (m : Named X.R) (a : Name) (x : Pair) (μ : Vec 5 Fq) (k : X.Keys) (j : p.Party) : X.Claimed :=
  ⟨k (.inl j), fun l => if l ∈ (members a).erase j then k (.inr s(j, l)) else 0, (m.share₁ C' a x.1 j, m.share₂ C' a x.2 j), m.atZero C' μ j⟩
/-- The keys that an attempt uses: one for each member and one for each pair of members. -/
def owners (a : Name) : Finset (Owner p) := {o | match o with | .inl j => j ∈ members a | .inr e => ¬ e.IsDiag ∧ ∀ j ∈ e, j ∈ members a}
/-- The points of `j` of these keys, in their forms at 0, from the named points `n`. -/
def keyPoints (n : p.Party → X.Keys) (a : Name) (k : X.Keys) (j : p.Party) : X.Keys :=
  fun o => if o ∈ owners a then X.R.ptsK.fill 0 C' (k o) (n · o) j else 0
/-- The points of `j` of the sums of (A2). -/
def sums (m : Named X.R) (n : p.Party → X.Keys) (a : Name) (x : Pair) (μ : Vec 5 Fq) (k : X.Keys) (w : X.Blend) (j : p.Party) : X.Sums :=
  (fun t => ∑ i, X.R.up₁ (w.1 t i) * X.R.pts₁.fill (X.R.slot₁ m.slot) C' (x.1 i) (m.x₁ i) j,
    fun t => ∑ i, X.R.up₂ (w.2.1 t i) * X.R.pts₂.fill (X.R.slot₂ m.slot) C' (x.2 i) (m.x₂ i) j,
    ∑ i, w.2.2.1 i * X.emb (m.atZero C' μ j i), ∑ o, w.2.2.2 o * keyPoints C' n a k j o)

/-! ## After the message -/
variable (X)
/-- A key under a tag: a chain, or the reject seed (`false`) or accept seed of a position. -/
inductive Keyed | chain (k : Chain X.R) | seed (b : Bool) (k : X.R.K)
/-- The tags of a Release: one on the chain, and two for each position. -/
abbrev Tags := Tag × (Fin 16 → Bool → Tag)
/-- One element for each place of a list: List, the terms toward the keys `ξ`, the Masks, the terms toward the keys `ξ'` (under the first position of their
Release), and the terms in bodies. -/
abbrev Opens := (X.R.K × X.R.K) × (p.Party → X.R.K) × (Fin 16 → Fp) × (Fin 16 → p.Party → X.R.L) × (Fin 16 → p.Party → X.R.K)
/-- One weight for each place. -/
abbrev Weights := (X.R.K × X.R.K) × (p.Party → X.R.K) × (Fin 16 → X.R.L) × (Fin 16 → p.Party → X.R.L) × (Fin 16 → p.Party → X.R.K)
/-- An element of each of the two rings of a dispute. -/
abbrev Both := X.R.K × X.R.L
/-- The label of a dispute: the last view with its challenges (the digest `d`), the height and `dl`. -/
structure Dispute where (view : View p) (chals : List Chal) (height : ℕ) (dl : p.Party → X.Opens)
/-- The public oracles after the message. `known` gives the pads of pairs with a corrupt end, and its values for honest pairs serve nothing. -/
inductive Late
  | tag (v : View p) (i : Fin 16) (j : p.Party) (k : X.Keyed) | lanes (v : View p) (i : Fin 16) (s : Salt) | weights (d : X.Dispute)
  | known (l : Label p)
variable {X} in
abbrev Late.Val : X.Late → Type
  | tag .. => Tag | lanes .. => Vec 5 X.F | weights _ => X.Weights | known l => Sym2 p.Party → l.Msg X.R
/-- These oracles, and the masks `r` of the sketches of each dispute, which honest code alone reads. -/
abbrev After := X.Late ⊕ X.Dispute
variable {X} in
abbrev After.Val : X.After → Type := Two Late.Val fun _ => Sym2 p.Party → X.Both
variable {X} in
def After.law : (z : X.After) → PMF z.Val
  | .inl (.tag ..) | .inl (.lanes ..) | .inl (.weights _) | .inl (.known (.commit _)) | .inl (.known (.list _)) | .inl (.known (.step _))
  | .inr _ => unif _

variable {X}
/-- The view after the first `n` later requests. -/
def upTo (v : View p) (n : ℕ) : View p := { v with steps := v.steps.take n }
/-- The labels of all messages of a list up to the view `v`. -/
def trail (v : View p) : List (Label p) := .list v.list :: (List.range' 1 v.steps.length).map fun n => .step (upTo v n)
/-- The view in which the body of position `i` was sent. -/
def bodyView (v : View p) (i : ℕ) : View p := (((List.range' 1 v.steps.length).map (upTo v)).find? fun u => decide (Released u i)).getD v
/-- The entries of one message at their places. -/
def spread : (l : Label p) → l.Msg X.R → X.Opens
  | .commit _, _ => 0
  | .list _, m => (m, 0)
  | .step v, m => (0, m.1, m.2.1, fun i => if i.val = sent v then m.2.2.1 else 0, m.2.2.2)
/-- The entries that `j` sends up to the view `v`, where `g l O` gives those under the label `l` among the senders `O`. -/
def gathered (j : p.Party) (v : View p) (g : (l : Label p) → Finset p.Party → l.Msg X.R) : X.Opens :=
  ((trail v).map fun l => spread l (l.gather j (g l))).sum
/-- The open elements: the terms in bodies count below the height alone. -/
def below (h : ℕ) (x : X.Opens) : X.Opens := (x.1, x.2.1, x.2.2.1, x.2.2.2.1, fun i => if i.val < h then x.2.2.2.2 i else 0)
/-- The sums under the weights, in both rings. -/
def dot (ω : X.Weights) (x : X.Opens) : X.Both :=
  (ω.1.1 * x.1.1 + ω.1.2 * x.1.2 + ∑ l, ω.2.1 l * x.2.1 l + ∑ i, ∑ l, ω.2.2.2.2 i l * x.2.2.2.2 i l,
    ∑ i, ω.2.2.1 i * X.R.up (x.2.2.1 i) + ∑ i, ∑ l, ω.2.2.2.1 i l * x.2.2.2.1 i l)
/-- The sketch of a pair, from its pads `π` at all places and its mask `r`. -/
def sketch (d : X.Dispute) (ω : X.Weights) (π : X.Opens) (r : X.Both) : X.Both := dot ω (below d.height π) - r
/-- The row of (D2), from the terms `t` of `j`, its open elements, its sketches `ψ` and the masks `r`. -/
def rowSum (d : X.Dispute) (ω : X.Weights) (j : p.Party) (t mine : X.Opens) (ψ : p.Party → X.Both) (r : Sym2 p.Party → X.Both) : X.Both :=
  dot ω (below d.height (t - mine)) + ∑ l ∈ d.view.list.signers.erase j, signed j l (ψ l + r s(j, l))
/-- The key is the one that `j` holds for position `i` of the view. -/
def Keyed.Right (σ : Setting X.R) (s : Secrets X.R) (v : View p) (i : Fin 16) (j : p.Party) : X.Keyed → Prop
  | .chain k => k = σ.chain C' v s i j
  | .seed b k => k = if b then (σ.kit v i).accept C' (s.2 i) j else ((σ.kit v i).seeds C' (s.2 i) j).1
/-- The points of `j` of `μ + c s₁`, each place in its lane, from the points `k` of the key and `m` of the attempt. -/
def places (k m : Named X.R) (s₁ μ : Vec 5 Fq) (c : Chal) (j : p.Party) : Vec 5 Fq := fun i => ∑ s with s.val = i.val % (p.T - p.f),
  (X.R.ptsQ.fill (X.R.lanes.x s) C' (μ i) (m.μ · i) j + scale c (fun l => X.R.ptsQ.fill (X.R.lanes.x s) C' (s₁ l) (k.s₁ s · l) j) i)
/-- The sums `W_s` of (Z1) on the points `z`, with one weight for each bundle. -/
def laneSums (χ : Vec 5 X.F) (z : Vec 5 Fq) : Fin (p.T - p.f) → X.F := fun s =>
  ∑ i with i.val % (p.T - p.f) = s.val, χ ⟨i.val / (p.T - p.f), (Nat.div_le_self _ _).trans_lt i.2⟩ * X.emb (z i)
end Firm

end RobustTables
