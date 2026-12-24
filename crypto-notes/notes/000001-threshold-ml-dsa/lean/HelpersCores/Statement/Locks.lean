import StagedHelpers.Statement.Values
/-! # Outside helpers on cores: the two locks of an honest signer

This is step 3 of the proof in proofs/stored-value-cores.md, section 5, for covers and from the sums on: that rows and single messages hide the keys is granted. An honest signer has lasting keys `K` and `K'`. In step 4 of an attempt it draws a
fresh pair `(g, g')`, and its parts of the last seeds leave under the cover `G(d₃, j, g, g')`. A *cell* is the memory of one such pair. Once all honest signers have
answered, the pads cancel or they do not. On one `d₃` the sums of the locks show `(g, g')` plus the tag of the true values less the tag of the told ones. On different
digests nothing shows. The cover is *bare* if a call of `G` names the pair.

A call names a cell and a pair. It counts for each digest and may come at any time, also before the pair is drawn. Known errors, from false rows and false
shares, are left out, since the caller can add them. `F(s_j; d₃)` is a uniform draw, and calls are classical. -/
noncomputable section
namespace HelpersCores
open Classical Finset Function Common
open Nunatak.Protocol (ModPair)
open StagedHelpers (High)

/-- The field and the packing of the first lock are those on three helpers. The second lock has a field `E`, and `top` places the bits of `W` in `n` elements. -/
structure Locks extends StagedHelpers.Lock where
  (E : Type) [field' : Field E] [fin' : Fintype E] (n : ℕ)
  top : High → Fin n → E
attribute [instance] Locks.field' Locks.fin'
/-- The design of proofs/stored-value-cores.md takes fields of `q^11` and `2^260` elements and `n = 24`, which meet this at `ε = q^-11` (`Witness.design_ok`). -/
structure Locks.Ok (L : Locks) (ε : ℝ) : Prop where
  first : L.toLock.Ok ε
  covers : Injective L.top
  large : 1 / (Fintype.card L.E : ℝ) ≤ ε

variable (L : Locks)
/-- `(K, K')`. -/
abbrev Locks.Key := (Fin 256 → L.F) × (Fin L.n → L.E)
/-- `(g, g')`, or the two sums. -/
abbrev Locks.Tag := L.F × L.E
/-- What the locks read: `(ψ, ψ' + 16 c t)` and `W`. -/
abbrev Value := ModPair × High
def Locks.tag (K : L.Key) (x : Value) : L.Tag := (∑ i, K.1 i * L.pack x.1 i, ∑ i, K.2 i * L.top x.2 i)

/-- The calls on a cell. -/
inductive Op
  /-- All honest signers have answered: on one digest, with the true and the told values, or on different digests (`none`). -/
  | sums (o : Option (Value × Value))
  /-- A call of `G` at the cover. Its answer is a fresh string and is left out. -/
  | cover (γ : L.Tag)
  | bare
variable {L}
abbrev Op.Reply : Op L → Type | sums _ => Option L.Tag | cover _ => Unit | bare => Prop
def Op.isCover : Op L → Bool | cover _ => true | _ => false
variable (L) in
/-- The values of the first call of `sums` with the pair that it drew, and the calls at the cover. -/
structure Cell where (shut : Option (Option (Value × Value) × L.Tag) := none) (calls : List L.Tag := [])
/-- The locks under the keys `K`. The sums show once. -/
def Cell.real (K : L.Key) : (x : Op L) → Cell L → PMF (x.Reply × Cell L)
  | .sums o, c => if c.shut = none then
      (fun g => (o.map fun x => g + L.tag K x.1 - L.tag K x.2, { c with shut := some (o, g) })) <$> unif L.Tag else pure (none, c)
  | .cover γ, c => pure ((), { c with calls := γ :: c.calls })
  | .bare, c => pure (∃ y ∈ c.shut, y.2 ∈ c.calls, c)
/-- The same with no key. The sums are uniform, and a cover is bare only if the told values are true and a call names the sums. -/
def Cell.ideal : (x : Op L) → Cell L → PMF (x.Reply × Cell L)
  | .sums o, c => if c.shut = none then (fun g => (o.map fun _ => g, { c with shut := some (o, g) })) <$> unif L.Tag else pure (none, c)
  | .cover γ, c => pure ((), { c with calls := γ :: c.calls })
  | .bare, c => pure (∃ x g, c.shut = some (some (x, x), g) ∧ g ∈ c.calls, c)

variable {ι O : Type}
/-- A call names its cell. -/
abbrev Named (y : ι × Op L) : Type := y.2.Reply
def onCells (h : ι → (x : Op L) → Cell L → PMF (x.Reply × Cell L)) (y : ι × Op L) (c : ι → Cell L) : PMF (Named y × (ι → Cell L)) :=
  (fun r => (r.1, update c y.1 r.2)) <$> h y.1 y.2 (c y.1)
variable (L) in
/-- Each owner has one uniform pair of keys for all its cells. -/
def realLocks [Fintype O] (owner : ι → O) : Env (ι × Op L) Named where
  σ := (O → L.Key) × (ι → Cell L)
  start := (·, fun _ => {}) <$> unif (O → L.Key)
  answer y s := (fun r => (r.1, s.1, r.2)) <$> onCells (fun i => Cell.real (s.1 (owner i))) y s.2
variable (L ι) in
def idealLocks : Env (ι × Op L) Named := ⟨ι → Cell L, pure fun _ => {}, onCells fun _ => Cell.ideal⟩

/-- **The locks hold.** Each caller with at most `Q_g` calls at covers gains at most `Q_g ε` from the keyed locks, over all cells and owners. -/
def LocksHold : Prop := ∀ (L : Locks) (ε : ℝ) (ι O : Type) [Fintype O] (owner : ι → O) (P : Prog (ι × Op L) Named Prop) (Qg : ℕ),
  L.Ok ε → P.Calls (·.2.isCover) Qg → (realLocks L owner).Pr P ≤ (idealLocks L ι).Pr P + Qg * ε
end HelpersCores
