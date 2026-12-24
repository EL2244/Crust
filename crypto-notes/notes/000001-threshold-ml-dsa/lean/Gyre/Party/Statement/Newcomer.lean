import Gyre.Party.Statement.Member
/-! # Gyre's party on bytes: decoding, a newcomer in a resharing, and the rule for erasing an old share -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset
variable (O : Oracles)

/-- The vectors of length `n` at the listed points lie on polynomials of degree `f`. -/
def OnCurves (f n : ℕ) (l : List (ℕ × List Fq)) : Prop :=
  ∃ P : ℕ → Polynomial Fq, ∀ c < n, (P c).natDegree ≤ f ∧ ∀ a ∈ l, a.2.getD c 0 = (P c).eval (a.1 : Fq)
/-- What the decoder gives on a list `l` with distinct points. A result is a sublist of `2f + 1` or more vectors on polynomials of degree `f`. If such a
sublist leaves out at most `f` vectors and holds all that fit it, then it is the result. -/
def Decodes (f n : ℕ) (l : List (ℕ × List Fq)) (r : Option (List (ℕ × List Fq))) : Prop :=
  (∀ g ∈ r, g.Sublist l ∧ 2 * f + 1 ≤ g.length ∧ OnCurves f n g) ∧
  ∀ g : List (ℕ × List Fq), g.Sublist l → 2 * f + 1 ≤ g.length → l.length ≤ g.length + f → OnCurves f n g →
    (∀ a ∈ l, OnCurves f n (a :: g) → a ∈ g) → r = some g

def giveText (x : Task) (b : Bytes) (digests : Bytes) : Bytes := O.digest 22 (x.name O ++ b.take 128 ++ digests)
/-- The giver signed the `n` digests at place `i`, for the task and for the batch and view that start the bytes. -/
def Gave (x : Task) (giver : ℕ) (b : Bytes) (i n : ℕ) : Prop :=
  x.who.signed O giver "gyre/given" (giveText O x b (cut b i (64 * n))) (cut b (i + 64 * n) sigBytes)
/-- The share for newcomer `j` in the gift at place `i`. -/
def unwrap (x : Task) (n j : ℕ) (link : Bytes) (giver : ℕ) (b : Bytes) (i : ℕ) : Option (List Fq) := do
  let parcel := cut b (i + 64 * n + sigBytes) (kemBytes + packedLen 1280)
  if ¬ (O.digest 23 parcel = cut b (i + 64 * (j - 1)) 64 ∧ Gave O x giver b i n) then none
  let v ← unpack parcel kemBytes 1280
  let secret ← O.decapsulate (O.linkKemSeed link) (parcel.take kemBytes)
  some (v.mapIdx fun c a => a - O.givePad secret (b.take 64) giver j (cut b 64 64) (parcel.take kemBytes) c)
/-- The gifts that open, or why the message is refused. -/
def gifts (me : Identity) (x : Task) (j : ℕ) (link : Bytes) (held : Option Share) (b : Bytes) :
    Except Abort (List (ℕ × List Fq)) := do
  let some next := x.target | throw .outOfTurn
  let some _ := x.sharing | throw .outOfTurn
  if ¬ (x.Valid O ∧ j ∈ next.all ∧ next.keys.getD (j - 1) [] = me.vk ∧ held = none ∧
    O.kemKey (O.linkKemSeed link) = next.linkKey j) then throw .notApproved
  let some givers := parties b 128 x.who.all | throw .malformed
  let size := 64 * next.keys.length + sigBytes + kemBytes + packedLen 1280
  if b.length ≠ 129 + givers.length * (1 + size) then throw .malformed
  pure ((givers.mapIdx fun k i => (unwrap O x next.keys.length j link i b (129 + givers.length + k * size)).map (i, ·)).filterMap id)
/-- A newcomer decodes the gifts, takes the values at 0 as its share, and signs the name of the new sharing with that of its record. -/
def Receives (me : Identity) (x : Task) (j : ℕ) (link : Bytes) (held : Option Share) (b : Bytes)
    (r : Except Abort (Share × Bytes)) : Prop :=
  match gifts O me x j link held b, x.sharing, x.target with
  | .error e, _, _ => r = .error e
  | .ok l, some old, some next => ∃ d, Decodes x.who.f 1280 l d ∧ r = d.elim (.error .tooFew) fun g =>
      let s := made O (b.take 64) (cut b 64 64) old.rho old.t
      let v := through ((g.take (x.who.f + 1)).map (·.1)) (g.map (·.2)) 0 1280
      .ok (⟨s, next.name O, j, x.wide, (v.getD · 0), link⟩, me.sign O "gyre/stored" (O.digest 25 (s.name ++ next.name O)))
  | _, _, _ => False
/-- `f + 1` givers have signed their digests, and all newcomers have signed for the new sharing. -/
def Moved (x : Task) (b : Bytes) : Prop := ∃ next ∈ x.target, ∃ old ∈ x.sharing, ∃ givers ∈ parties b 128 x.who.all,
  let n := next.keys.length; let size := 64 * n + sigBytes; let receipts := 129 + givers.length * (1 + size)
  x.Valid O ∧ givers.length = x.who.f + 1 ∧ b.length = receipts + n * sigBytes ∧
  next.allSigned O next.all "gyre/stored" (O.digest 25 ((made O (b.take 64) (cut b 64 64) old.rho old.t).name ++ next.name O)) b receipts ∧
  ∀ k < givers.length, Gave O x (givers.getD k 0) b (129 + givers.length + k * size) n
/-- The old share may go then. -/
def MayErase (s : Share) (x : Task) (b : Bytes) : Prop :=
  Moved O x b ∧ s.committee = x.who.name O ∧ ∀ old ∈ x.sharing, s.sharing.name = old.name
/-- So may a share in a record `c` that took its key from the same sharing and record, under an earlier label. -/
def MayEraseAbandoned (s : Share) (c : Committee) (x : Task) (b : Bytes) : Prop :=
  Moved O x b ∧ c.Valid O ∧ s.committee = c.name O ∧ (∀ old ∈ x.sharing, c.origin = old.name) ∧
    ∀ next ∈ x.target, c.parent = next.parent ∧ c.label < next.label
end Gyre.Party
