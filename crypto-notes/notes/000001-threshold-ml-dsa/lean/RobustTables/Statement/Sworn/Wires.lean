import RobustTables.Statement.Parties
import RobustTools.Statement.Accounts
import Adaptive.Records.Statement.Signing

/-! # Robust Frazil with accounts, signatures and pair keys: wires and statements

An account (section 2 of proofs/exact-robust.md) runs in four check rings: the field of keys, the field over the residues modulo `P`, the field `𝔽` and a local ring over
the values modulo `2^17`. This file lists the wires that stand once items are made, gives the points of a holder on them, and writes the four statements of
proofs/frazil-robust.md as rows on these wires.

That file holds the second part of a nonce modulo `2^17` and doubles the rows on its sums. The model keeps its points modulo `2^16`, as `Parties` does, and reads them
times 2 alone. This gives the same rows, and the test on powers of two is built into this wire. That each point which step 4 admits lies on a polynomial of degree `f` in
the ring of its row is built into the wires too. The ring forms of `s₁` and `s₂`, the mask `r`, wires modulo `2^22`, words, blinds of the run, and pieces in other slots or
at other offsets have no wire of their own. A free wire (`Game`) reaches those of their values in the four rings that the key and the secrets of the items fix. Words and
blinds of the run are out of its reach. `Scaled` and `DescribedWires` of `RobustTools/Statement/Keys` give their degree, and are not joined to this game. Honest provers give
accounts on these four statements alone. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly Common.Negacyclic SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal)
open RobustTools (Quad Claim Checks Accounting holding)
open Adaptive.Records (Scheme)
namespace Firm
variable {p : Profile} (X : Firm p)

/-- The check rings. -/
inductive Ring | key | wide | lane | word
instance : Fintype Ring := ⟨{.key, .wide, .lane, .word}, by intro c; cases c <;> simp⟩
/-- The ring over the values modulo `2^17`, with the way in for both parts of a nonce. `in₂` stands for twice a point. -/
structure Words where
  (Λ : Type) [ring : CommRing Λ] [isLocal : IsLocalRing Λ] [fin : Fintype Λ]
  (pts : Points p.Party Λ) (slot : Λ) (in₁ : X.R.R₁ →+* Λ) (in₂ : X.R.R₂ →+ Λ)
attribute [instance] Words.ring Words.isLocal Words.fin
variable {X} in
@[reducible] def Words.carrier (w : X.Words) : Ring → Type | .key => X.R.K | .wide => X.R.L | .lane => X.F | .word => w.Λ
instance (w : X.Words) (c : Ring) : CommRing (w.carrier c) := match c with | .key | .wide | .lane | .word => inferInstance
instance (w : X.Words) (c : Ring) : IsLocalRing (w.carrier c) := match c with | .key | .wide | .lane | .word => inferInstance
instance (w : X.Words) (c : Ring) : Fintype (w.carrier c) := match c with | .key | .wide | .lane | .word => inferInstance

/-! ## Wires -/
/-- Wires over the field of keys: the coin `κ` (`toss`), the keys `ξ` (`gate`) with their blinds `λ`, the seeds `σ` and `δ` (`true`), verdict bits, noise keys and term keys
(`owner`), pair keys, and the masks of sketches, at 0 or read at an end of the pair. -/
inductive KeyWire
  | toss (n : Name) (b : Bool) | gate (n : Name) (g : p.Party) | blind (n : Name) (g : p.Party) (b : Bool) | seed (κ : Name) (g : p.Party) (b : Bool)
  | bit (κ : Name) (c : Fin 128) | owner (a : Name) (o : Owner p) | pair (e : Sym2 p.Party) | mask (d : X.Dispute) (e : Sym2 p.Party) (j : Option p.Party)
/-- Wires over the residues modulo `P`: `û` (`second`), `g₀ Γ` (`gram`), `r̂` (`sum`), the keys `ξ'` (`guard`) with their blinds `λ'` (`shade`), and the masks of
sketches. -/
inductive WideWire
  | second (a : Name) (i : Fin 256) | gram (i : Fin 256) | sum (κ : Name) | guard (κ : Name) (g : p.Party) | shade (κ : Name) (g : p.Party)
  | mask (d : X.Dispute) (e : Sym2 p.Party) (j : Option p.Party)
/-- Wires over the residues modulo `q`: `μ` at 0 and in its lane, and `s₁` in each lane. -/
inductive LaneWire (p : Profile) | zero (a : Name) (i : Fin (5 * 256)) | lane (a : Name) (i : Fin (5 * 256)) | key (s : Fin (p.T - p.f)) (i : Fin (5 * 256))
/-- The two parts of a nonce. -/
inductive WordWire | first (a : Name) (i : Fin (5 * 256)) | second (a : Name) (i : Fin (6 * 256))
@[reducible] def WireOf : Ring → Type | .key => X.KeyWire | .wide => X.WideWire | .lane => LaneWire p | .word => WordWire
/-- What the adversary names beside the points of items: points of pair keys and of the masks of sketches. -/
structure Side where
  (pair : Sym2 p.Party → p.Party → X.R.K := 0) (mask : X.Dispute → Sym2 p.Party → Option p.Party → p.Party → X.Both := 0)
/-- All that the points of wires read. Free wires also read the key and the secrets of the items, and nothing beyond this record. -/
structure World where
  (named : Option Item → Named X.R) (points : Name → p.Party → X.Keys) (side : X.Side) (values : Values X.R := {}) (nonce : Name → Pair := 0)
  (coin : Name → CoinKeys X.R := 0) (kit : Name → KitKeys X.R := 0) (keys : Name → X.Keys := 0) (pair : Sym2 p.Party → X.R.K := 0)
  masks : X.Dispute → Sym2 p.Party → X.Both := 0
  (key : Option Key := none) (vault : Vault p := {})
variable {X} (C' : Finset p.Party) (away : p.Party → Finset p.Party)
/-- The point of `l` of a mask with the value `r`. At 0 the points of `C⁺` are named. Read at an end `j`, the points of `f` holders without `j` are named. -/
def maskPoint {R : Type} [CommRing R] (π : Points p.Party R) (e : Sym2 p.Party) (r : R) (y : p.Party → R) (l : p.Party) : Option p.Party → R
  | none => π.fill 0 C' r y l
  | some j => if j ∈ e then π.fill (π.x j) (away j) r y l else 0
/-- The points of holder `l`. -/
def World.hand (w : X.Words) (W : X.World) (l : p.Party) : (c : Ring) → X.WireOf c → w.carrier c :=
  let att (a : Name) := W.named (some (.attempt a)); let kit (κ : Name) := W.named (some (.kit κ)); let coin (n : Name) := W.named (some (.coin n))
  let pick {β : Type} (b : Bool) (y : β × β) : β := if b then y.2 else y.1
  fun
  | .key, .toss n b => X.R.ptsK.fill 0 C' (pick b (W.values.toss n)) (fun i => pick b ((coin n).toss i)) l
  | .key, .gate n g => X.R.ptsK.fill 0 C' ((coin n).gateKey C' (W.coin n) g) (((coin n).gate g).2 · |>.1) l
  | .key, .blind n g b => X.R.ptsK.fill 0 C' (pick b (W.coin n g).2) (fun i => pick b (((coin n).gate g).2 i).2) l
  | .key, .seed κ g b => X.R.ptsK.fill (X.R.slotK (kit κ).slot) C' (pick b ((kit κ).seeds C' (W.kit κ) g)) (fun i => pick b (((kit κ).seed g).2 i)) l
  | .key, .bit κ c => X.R.ptsK.fill (X.R.slotK (kit κ).slot) C' (W.values.bit κ c) ((kit κ).bit c) l
  | .key, .owner a o => keyPoints C' (W.points a) a (W.keys a) l o
  | .key, .pair e => X.R.ptsK.fill 0 C' (W.pair e) (W.side.pair e) l
  | .key, .mask d e j => maskPoint C' away X.R.ptsK e (W.masks d e).1 (fun i => (W.side.mask d e j i).1) l j
  | .wide, .second a i => X.R.ptsL.fill 0 C' (X.R.up (W.values.second a i)) ((att a).second i) l
  | .wide, .gram i => X.R.ptsL.fill 0 C' (X.R.up (W.values.gram i)) ((W.named none).gram i) l
  | .wide, .sum κ => X.R.ptsL.fill 0 C' (X.R.up (W.values.mask κ)) (kit κ).mask l
  | .wide, .guard κ g => X.R.ptsL.fill 0 C' ((kit κ).guardKey C' (W.kit κ) g) (((kit κ).guard g).2 · |>.1) l
  | .wide, .shade κ g => X.R.ptsL.fill 0 C' (W.kit κ g).2.2 (((kit κ).guard g).2 · |>.2) l
  | .wide, .mask d e j => maskPoint C' away X.R.ptsL e (W.masks d e).2 (fun i => (W.side.mask d e j i).2) l j
  | .lane, .zero a i => X.emb ((att a).atZero C' (W.values.μ a) l i)
  | .lane, .lane a i => X.emb (∑ s with s.val = i.val % (p.T - p.f), X.R.ptsQ.fill (X.R.lanes.x s) C' (W.values.μ a i) ((att a).μ · i) l)
  | .lane, .key s i => X.emb (X.R.ptsQ.fill (X.R.lanes.x s) C' (W.values.s₁ i) ((W.named none).s₁ s · i) l)
  | .word, .first a i => w.in₁ (X.R.pts₁.fill (X.R.slot₁ (att a).slot) C' ((W.nonce a).1 i) ((att a).x₁ i) l)
  | .word, .second a i => w.in₂ (X.R.pts₂.fill (X.R.slot₂ (att a).slot) C' ((W.nonce a).2 i) ((att a).x₂ i) l)

/-! ## The data of accounts -/
variable (X) in
/-- What is signed under a key for claims: the digest of a summary, or the digest of a pair and a dispute with a sketch. -/
inductive Text (Dg Sm : Type) | summary (j : p.Party) (sm : Sm) | sketch (j : p.Party) (D : Dg) (ψ : X.Both)
variable (X) in
/-- Nodes, pairs of weights, caps on rows, inputs (`wide`), levels (`deep`) and disputes in a summary (`most`), block counts for each number of products, digests, and the
scheme for claims with its code for texts. The scheme is any scheme on fixed functions. `away j` is a device of the proof like `C⁺`: the `f` holders whose points are named
when a mask is read at `j`. The claims have content where `node`, `pair`, `blocks`, `code` and the test of the scheme are cheap. -/
structure Ledger extends X.Words where
  (A B : Ring → Type) [left : ∀ c, Fintype (A c)] [right : ∀ c, Fintype (B c)]
  (node : ∀ c, ℕ → toWords.carrier c) (pair : ∀ c, ℕ → A c × B c) (cap wide deep most : ℕ) (blocks : ℕ → List ℕ)
  (Dg Sm : Type) [dg : Fintype Dg] [dg' : Nonempty Dg] [sm : Fintype Sm] [sm' : Nonempty Sm]
  (Γ : Scheme) (code : X.Text Dg Sm → Bytes)
  away : p.Party → Finset p.Party
attribute [instance] Ledger.left Ledger.right Ledger.dg Ledger.dg' Ledger.sm Ledger.sm'
namespace Ledger
variable (Y : X.Ledger)
/-- The points of the holders in each ring, and a slot. -/
def points : (c : Ring) → Points p.Party (Y.carrier c)
  | .key => X.R.ptsK | .wide => X.R.ptsL | .word => Y.pts
  | .lane => ⟨fun j => X.emb (X.R.ptsQ.x j), fun j l h => by simpa using (X.R.ptsQ.apart j l h).map X.emb⟩
def base : (c : Ring) → Y.carrier c | .word => Y.slot | .key | .wide | .lane => 0
/-- The setting of `RobustTools.Accounts`. A hand gives a point for each wire, and forms are constants and sums of wires. All inputs are whole elements of the ring. -/
@[reducible] def accountingOn (C : Finset p.Party) (hid : Finset (Sets p.Party p.f)) : Accounting p.Party p.f :=
  { Rg := Ring, K := Y.carrier, η c := X.WireOf c → Y.carrier c, A := Y.A, B := Y.B
    forms _ := Submodule.span _ (insert 1 (Set.range fun y u => u y))
    node := Y.node, pair := Y.pair, cap := Y.cap, Dg := Y.Dg, Sm := Y.Sm, P := Y.carrier, emb _ := RingHom.id _
    ptsP := Y.points, pts := Y.points, slot := Y.base, wide := Y.wide, deep := Y.deep, corrupt := C, hidden := hid }
/-- The streams of the sets that hold `C` are hidden. -/
abbrev accounting (C : Finset p.Party) := Y.accountingOn C (holding p.f C)
/-- The premises. Points of the holders modulo `P` are residues, and both ways into the ring of words keep points. (A2) has 128 rows on words, single keys have a row for each
owner, and (D2) reads one dispute and has at most 18 products. -/
structure Ok (C : Finset p.Party) : Prop where
  fine : (Y.accounting C).Fine
  words : (∀ j, Y.in₁ (X.R.pts₁.x j) = Y.pts.x j) ∧ (∀ j y, Y.in₂ (X.R.pts₂.x j * y) = Y.pts.x j * Y.in₂ y) ∧ Injective Y.in₁ ∧ Injective Y.in₂
  residues : ∀ j, X.R.ptsL.x j ∈ X.R.up.range
  room : 128 ≤ Y.cap ∧ Fintype.card (Owner p) ≤ Y.cap ∧ 1 ≤ Y.most ∧
    ∀ n ≤ 18, 0 < n → (∀ b ∈ Y.blocks n, 1 ≤ b ∧ b ≤ 8) ∧ n < (Y.blocks n).prod ∧ (Y.blocks n).length ≤ Y.deep
  code : Injective Y.code
  away : ∀ j, #(Y.away j) = p.f ∧ j ∉ Y.away j ∧ (j ∉ C → C ⊆ Y.away j)

/-! ## The four statements -/
variable {Y}
/-- A statement in all rings. -/
abbrev Statement (Y : X.Ledger) := (c : Ring) → Claim (X.WireOf c → Y.carrier c) (Y.carrier c)
/-- A form on the hand. -/
abbrev Form (Y : X.Ledger) (c : Ring) := (X.WireOf c → Y.carrier c) → Y.carrier c
/-- A statement with no input, from its rows. -/
def rows (c : Ring) (l : List (List (Y.Form c × Y.Form c) × Y.Form c)) : Claim (X.WireOf c → Y.carrier c) (Y.carrier c) :=
  let n := (l.map (·.1.length)).sum
  ⟨[], 0, l.map fun r => ⟨r.1.map fun y => (fun v => y.1 v.1, fun v => y.2 v.1), fun v => r.2 v.1⟩, if n = 0 then [] else Y.blocks n⟩
/-- Rows with no product. -/
def plain (c : Ring) (l : List (Y.Form c)) : Claim (X.WireOf c → Y.carrier c) (Y.carrier c) := rows c (l.map ([], ·))
/-- The points of the sums of (A2). -/
def onSums (a : Name) (w : X.Blend) (y : X.Sums) : Y.Statement
  | .word => plain .word ((List.ofFn (α := Y.Form .word) fun t u => ∑ i, ((w.1 t i).val : Y.Λ) * u (.first a i) - Y.in₁ (y.1 t)) ++
      List.ofFn (α := Y.Form .word) fun t u => ∑ i, ((w.2.1 t i).val : Y.Λ) * u (.second a i) - Y.in₂ (y.2.1 t))
  | .lane => plain .lane [fun u => ∑ i, w.2.2.1 i * u (.zero a i) - y.2.2.1]
  | .key => plain .key [fun u => ∑ o, w.2.2.2 o * u (.owner a o) - y.2.2.2]
  | .wide => plain .wide []
/-- The points of single keys. -/
def onKeys (a : Name) (y : X.Keys) : Y.Statement
  | .key => plain .key (univ.toList.map fun o u => u (.owner a o) - y o)
  | c => plain c []
/-- The sums of (Z1). -/
def onLanes (a : Name) (c : Chal) (χ : Vec 5 X.F) (y : Fin (p.T - p.f) → X.F) : Y.Statement
  | .lane => plain .lane (List.ofFn fun s u => ∑ i : Fin (5 * 256) with i.val % (p.T - p.f) = s.val,
      χ ⟨i.val / (p.T - p.f), (Nat.div_le_self _ _).trans_lt i.2⟩ * (u (.lane a i) + scale c (fun l => u (.key s l)) i) - y s)
  | c => plain c []
/-- The two rows of (D2), where `slot` gives the slot of a kit. -/
def onRow (slot : Name → X.R.Slot) (j : p.Party) (d : X.Dispute) (ω : X.Weights) (mine : X.Opens) (ψ : p.Party → X.Both) : Y.Statement :=
  let v := d.view; let S := v.list.signers; let n := v.list.coin; let κ (i : Fin 16) := (position v i).kit
  let told := dot ω (below d.height mine)
  let sent' := (List.finRange 16).filter fun i => decide (i.val < done v)
  fun
  | .key => let L := X.R.ptsK.weight 0 S j; let L' (i : Fin 16) := X.R.ptsK.weight (X.R.slotK (slot (κ i))) S j
    let opened := sent'.filter fun i => decide (i.val < d.height)
    let gates : List (Y.Form .key × Y.Form .key) := [(fun u => L * ∑ g ∈ S, ω.2.1 g * u (.blind n g false), fun u => u (.toss n false) - (X.R.enc v.toss).1),
      (fun u => L * ∑ g ∈ S, ω.2.1 g * u (.blind n g true), fun u => u (.toss n true) - (X.R.enc v.toss).2)]
    let bodies : List (Y.Form .key × Y.Form .key) :=
      opened.map fun i => (fun u => L' i * ∑ g ∈ S, ω.2.2.2.2 i g * u (.seed (κ i) g true), fun u => u (.bit (κ i) (cellOf p (reported v i))))
    rows .key [((if 0 < done v then gates else []) ++ bodies,
      fun u => L * (ω.1.1 * u (.toss n false) + ω.1.2 * u (.toss n true)) + (if 0 < done v then L * ∑ g ∈ S, ω.2.1 g * u (.gate n g) else 0) +
        (opened.map fun i => L' i * ∑ g ∈ S, ω.2.2.2.2 i g * u (.seed (κ i) g false)).sum - told.1 +
        ∑ l ∈ S.erase j, signed j l ((ψ l).1 + u (.mask d s(j, l) (some j))))]
  | .wide => let L := X.R.ptsL.weight 0 S j
    let masked (i : Fin 16) : Y.Form .wide := fun u => let c := d.chals.getD i 0
      ∑ l, c l * u (.second (position v i).attempt l) + ∑ l, (mul c (conj c) l : ℤ) * u (.gram l) + u (.sum (κ i))
    let first (i : Fin 16) : Fin 16 := .ofNat 16 (sent (bodyView v i))
    rows .wide [(sent'.map fun i => (fun u => L * ∑ g ∈ keepers S, ω.2.2.2.1 (first i) g * u (.shade (κ i) g), fun u => masked i u - X.R.up (reported v i)),
      fun u => L * ∑ i : Fin 16 with i.val < (v.steps.map (·.2)).sum, ω.2.2.1 i * masked i u +
        L * ∑ i : Fin 16 with i.val < done v ∧ first i = i, ∑ g ∈ keepers S, ω.2.2.2.1 i g * u (.guard (κ i) g) - told.2 +
        ∑ l ∈ S.erase j, signed j l ((ψ l).2 + u (.mask d s(j, l) (some j))))]
  | c => plain c []
end Ledger
end Firm

end RobustTables
