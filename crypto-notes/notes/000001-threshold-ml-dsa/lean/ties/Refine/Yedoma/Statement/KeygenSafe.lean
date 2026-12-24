import Refine.Yedoma.Statement.Keygen
import Fips204.Statement.Model
/-! # Key generation returns on all bytes

The layout against the net of its plan, what a holder has noted after each round, and the values on true replies. -/
noncomputable section
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Rust yedoma Classical Deal
open _root_.seed_engine (keys.Keys keys.Origin name.Salt)
open _root_.seed_engine.program (Wire Public Ring)
open Refine.SeedEngine (Either)
open Refine.SeedEngine.Seal (delta)
open _root_.ExactSeeds.Lines (bit num fold foldQ)
open Common (q Fq)

/-- w has this ring, these lanes, this round, this kind and this rule. -/
def IsNode (n : Net) (w : Wire) (ring : Ring) (c r : ℕ) (made : Made) (rule : Rule) : Prop :=
  c < lanes ∧ ∃ y ∈ n.node w, y.ring = ring ∧ y.count = c ∧ y.ready = r ∧ y.made = made ∧ y.rule = rule
/-- u is a reply of c bits that stands by round r. -/
def IsReply (n : Net) (c r : ℕ) (u : Public) : Prop := c < lanes ∧ ∃ y ∈ n.shown u, y.ring = .Bit ∧ y.count = c ∧ y.ready ≤ r ∧ y.reply
/-- Step 1 of a slot in the net. The word that absorbs lists late entries with residues, each whole, and no entry under the lines modulo p
is late. -/
structure First.Laid (x : First) (D : Dealing) (n : Net) : Prop where
  lines : Covers D x.long ∧ Covers D x.short ∧ x.long.long ∧ ¬ x.short.long ∧ x.short.count = 5 * x.long.count
  late : ∀ y ∈ x.long.words[D.code.leadersOf]!, D.entries[y.1]!.late ∧ y.2.2 = D.entries[y.1]!.count ∧ D.entries[y.1]!.source ≠ none
  trits : let c := 2 * x.short.count + 8
    IsNode n x.a .Residue c 0 .drawn .free ∧ IsNode n x.squares .Residue c 1 .kept (.form [(x.a, x.a)] none) ∧
      n.shown x.cubes = some ⟨.Residue, c, 2, true, .form [(x.a, x.squares)] none⟩
  opened : Pieces.Cover n x.long.count 2 x.opened
  early : ∀ w ∈ x.short.words, ∀ y ∈ w, D.entries[y.1]!.late = false
/-- Step 4 of a slot in the net. -/
structure Slot.Laid (x : Slot) (slots tops : ℕ) (n : Net) : Prop where
  picks : x.count < lanes ∧ n.shown x.picks = some ⟨.Residue, x.count, tops, false, .free⟩
  digits : x.digits.length = 10 ∧ (∀ u ∈ x.digits.take 6, IsReply n x.count (tops + 1) u) ∧ ∀ u ∈ x.digits.drop 6, IsReply n x.short.count tops u
  again : if 1 < slots then ∃ a ∈ x.inLong, ∃ b ∈ x.inShort,
      IsNode n a.1 .Residue x.count tops .given .free ∧ IsNode n a.2 .Residue x.count (tops + 1) .kept (.form [] (some a.1)) ∧
      IsNode n b.1 .Short x.count (tops + 1) .given .free ∧ b.2.length = slots ∧
        ∀ w ∈ b.2, IsNode n w .Short x.count (tops + 2) .kept (.form [] (some b.1))
    else x.inLong = none ∧ x.inShort = none
/-- The layout of the profile p in the net n. -/
structure Layout.Laid (L : Layout) (p : Profile) (n : Net) : Prop where
  profile : p.Valid ∧ p.Fits n.terms ∧ n.parties.outsiders = 0#u32
  dealing : L.dealing.code = L.code ∧ Dealt L.dealing n ∧ Opened L.dealing n false 1 ∧ Opened L.dealing n true 4
  late : ∀ i < L.dealing.entries.length, L.dealing.entries[i]!.late → ∃ x ∈ L.slots, i ∈ x.long.words[L.code.leadersOf]!.map (·.1)
  slots : L.slots.map (·.count) = (List.range p.slots).map (Pieces.size 2816 p.slots) ∧
    ∀ x ∈ L.slots, x.toFirst.Laid L.dealing n ∧ x.Laid p.slots L.tops n
  last : 3 < L.tops ∧ L.tops + 3 ≤ n.last ∧ IsReply n 256 (L.tops + 2) L.rho ∧ Pieces.Cover n 1536 (L.tops + 2) L.t
  bound : Bound L.dealing n false ∧ Bound L.dealing n true

/-- The line in lane l, from the bits that were entered. -/
def line (D : Dealing) (L : Lines) (V : Values) (l : ℕ) : ℕ :=
  (D.code.row L.count (fun w i => (num (width L.long) fun d => joined V.bit (L.words[w]!.filterMap (D.part d)) i : ℤ)) l +
    D.code.offset (width L.long)).toNat
/-- On true replies, candidate i of line g has the bits 4i to 4i + 3 of the fold modulo q, and the digits that open are those of the fold
modulo p of its own line plus these bits: the top four in its lane, and the low six in the lane that picks it. These are the forms of
KeyDigits. -/
def Layout.Valued (L : Layout) (n : Net) (V : Values) : Prop := V.Agree n → ∀ x ∈ L.slots, ∀ l < x.short.count,
  let T := line L.dealing x.long V (l % x.long.count)
  let t := line L.dealing x.short V l + num 4 fun j => foldQ (bit T) (4 * (l / x.long.count) + j)
  T / 2 ^ 23 ≤ 126 ∧ t / 2 ^ 10 ≤ 19 ∧ (∀ j < 4, V.shownBit x.digits[6 + j]! l = bit (fold 10 3 t) (6 + j)) ∧
    ∀ c < x.count, V.list x.picks c = l → ∀ j < 6, V.shownBit x.digits[j]! c = bit (fold 10 3 t) j

open _root_.ExactSeeds (Fp) in
open _root_.ExactSeeds.Lines (coefficient keptList keyOf) in
/-- **The forms of a holder give the key of KeyDigits**, if they are read on values in place of points. On the true squares and cubes of
the sources each candidate is a coefficient. Let line l modulo q absorb the value of spread for five such candidates, and let the line
modulo p of number i have the residue b. Then the four bits are the coefficient plus 4, and at a kept line shortPoint is the coefficient
modulo p. The kept lanes are the first ones whose top is not zero, t is A s₁ + s₂ for the key that the kept coefficients fill, and ρ
holds the 256 opened bits. The model's KeyBatch pairs trits and numbers candidates in another order. -/
def KeyForms : Prop :=
  (∀ (a b o : List ℕ) n y, 2 * n ≤ o.length → (∀ j < o.length, (b[j]! : Fq) = (a[j]! : Fq) ^ 2 ∧ (o[j]! : Fq) = (a[j]! : Fq) ^ 3) →
    SeedEngine.trits a b o (2 * n) = .ok y → ∀ i < n, ∃ τ, ((paired y n)[i]! : Fq) = coefficient τ) ∧
  (∀ (k : Code) (sums all : List ℕ) l (τ : Fin 5 → Fin 3 × Fin 3) (i : Fin 5) (T T₀ b : ℕ), l < sums.length → T / 2 ^ 23 ≤ 126 →
    (∀ e : Fin 5, (all[e * sums.length + l]! : Fq) = coefficient (τ e)) →
    (T : Fq) = sums[l]! + (spread k sums all)[l]! + k.offset 23 → (T₀ : Fp) = b + k.offset 10 →
    let four := num 4 fun j => foldQ (bit T) (4 * i + j)
    let top := num 4 fun j => bit (fold 10 3 (T₀ + four)) (6 + j)
    four = coefficient (τ i) + 4 ∧ ((T₀ + four) / 2 ^ 10 ≤ 19 → top ≠ 0 →
      (shortPoint k (num 6 (bit (fold 10 3 (T₀ + four))) + 64 * top) b : Fp) = coefficient (τ i))) ∧
  (∀ [Engine] (x : Slot) r l r' (top : ℕ → ℕ), Holder.keptLanes x r = some (l, r') →
    (∀ i < x.short.count, Pieces.number (replies r) (x.digits.drop 6) i = some (top i)) →
    l = (keptList (fun i : Fin x.short.count => top i ≠ 0) (·.val) id).take x.count) ∧
  (∀ rho (s : List ℕ) (l : List ℤ), ∀ K ∈ keyOf l, (∀ i < 2816, ((s[i]! : ℕ) : Fq) = l.getD i 0) → ∀ i : Fin (6 * 256),
    (((image rho s)[i.val]! : ℕ) : Fq) = Common.image (Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used rho)) K i) ∧
  ∀ words : List U64, 4 ≤ words.length → (seed words).length = 32 ∧ number (seed words) = SeedEngine.wide (words.take 4)

variable [X : Engine] (E : Sight)
/-- What a holder has noted once it has worked on k replies. -/
structure Holder.Noted (h : Holder) (k : ℕ) : Prop where
  drawn : if 2 < k ∧ k ≤ h.layout.tops then List.Forall₂ (fun l x => Residues q x.short.count l) h.drawn h.layout.slots else h.drawn = []
  kept : if h.layout.tops < k then List.Forall₂ (fun l x => l.length = x.count ∧ ∀ a ∈ l, a < x.short.count) h.kept h.layout.slots
    else h.kept = []
  long : Residues q (if h.layout.tops + (if 1 < h.profile.slots then 1 else 0) < k then 2816 else 0) h.long
  short : Residues 1021 (if h.profile.slots = 1 ∧ h.layout.tops + 1 < k then 2816 else 0) h.short
/-- The invariant of a holder that started on the keys k. -/
def Holder.Sound (h : Holder) (k : keys.Keys) : Prop := (Either k ∧ h.profile.Kind k) ∧ h.setup = delta k ∧ h.me = k.me.val ∧ h.terms = k.terms ∧
  ∃ n, (n.terms = k.terms ∧ n.guards = h.profile.guarding (word32 (2 ^ h.profile.n - 1))) ∧ h.layout.Laid h.profile n ∧ (∀ w ∈ h.waiting, h.run = none ∧ h.Noted 0 ∧ n.run = false ∧ ∃ R, E.Plans w.2 n R) ∧
    ∀ r ∈ h.run, ∃ x, E.Runs r x ∧ x.net = n ∧ x.me = h.me ∧ x.stage ≠ .ready ∧ x.stage ≠ .passed ∧
      (x.stage = .joined → x.done = 0) ∧ h.Noted (if x.stage = .joined then 0 else x.done + 1)
def Host.Sound (h : Host) : Prop := ∃ n R, n.guards = h.profile.guarding (word32 (2 ^ h.profile.n - 1)) ∧
  (∀ P ∈ h.plan, E.Plans P n R) ∧ ∀ c ∈ h.relay, ∃ k, E.Relays c n R k

/-- **Under the laws, the program returns** on all profiles and terms, its vectors hold the model's forms on true replies, and under a
sealed profile all holders are its guards. -/
def ProgramReturns : Prop := ∀ [Engine] (E : Sight) V, Laws E → ∀ p t, ∃ o ∈ program p t, ∀ a ∈ o.toOption,
  ∃ n R, E.Plans a.1 n R ∧ n.terms = t ∧ a.2.Laid p n ∧ a.2.Valued n V ∧ n.parties.preparers = word32 (2 ^ p.n - 1) ∧ n.run = false ∧
    n.guards = p.guarding (word32 (2 ^ p.n - 1))

/-- **Under the laws, each call returns on all bytes** and keeps the invariant, on keys with the number of those of the first call or with another
digest. A pass gives a formed share of a run that has admitted these keys. The keys that sealed gives back keep their form and digest. -/
def KeygenReturns : Prop := ∀ [Engine] (E : Sight), Laws E →
  (∀ p k dealer kems fresh, Either k → (∃ o ∈ Holder.new p k dealer kems fresh, ∀ a ∈ o.toOption, a.1.Sound E k) ∧
    ∃ o ∈ Holder.sealed p k dealer kems fresh, Either o.2 ∧ delta o.2 = delta k ∧ o.2.me = k.me ∧ ∀ a ∈ o.1.toOption, a.1.Sound E k) ∧
  (∀ (h : Holder) k, h.Sound E k → h.waits ≠ none ∧ ∀ b,
    (∀ k', Either k' → k'.me = k.me ∨ delta k' ≠ delta k → ∃ a ∈ h.step k' b, a.2.Sound E k) ∧
    ∃ o ∈ h.finish b, ∀ s ∈ o.toOption, s.Formed ∧ s.Fits k ∧ s.origin = .Run) ∧
  (∀ p t setup, ∃ o ∈ Host.new p t setup, ∀ h ∈ o.toOption, h.Sound E) ∧
  ∀ (h : Host) m, h.Sound E → ∃ a ∈ h.round m, a.2.Sound E

/-- new or sealed has given the holder h and the message m, with the salt s. -/
def Began (p : Profile) (k : keys.Keys) (dealer : Option Common.Bytes) (kems : List Common.Bytes) (fresh : Common.Bytes) (h : Holder) (m : Common.Bytes) (s : name.Salt) : Prop :=
  Holder.new p k dealer kems fresh = some (.ok (h, m)) ∧ s = salt k (standIn p k.terms) fresh ∨
  ∃ k', Holder.sealed p k dealer kems fresh = some (.ok (h, m), k') ∧ sealedSalt k (standIn p k.terms) (standIn p k.terms) fresh = .ok (s, k')
/-- **A holder joins on its own request only.** Its keys have the dealer and the holders that the caller names, and are sealed just if the profile is. The
first message that it accepts after new or sealed is a request with no body, for all holders and no outsider, under the digest of profile
and terms, with the own salt at the own place, and it comes with keys that have the digest of those of the first call and are sealed if the profile is. -/
def JoinsOwn : Prop := ∀ [Engine] (E : Sight), Laws E → ∀ p k dealer kems fresh h m,
  ((∃ k', Holder.sealed p k dealer kems fresh = some (.ok (h, m), k')) → ∃ s, Began p k dealer kems fresh h m s) ∧ ∀ s, Began p k dealer kems fresh h m s →
  Recorded k dealer kems ∧ p.Kind k ∧ m = bytes s.bytes.val ∧ ∀ k' b out h', Either k' → h.step k' b = some (.ok out, h') → delta k' = delta k ∧ (p.Sealed → k'.«seal».isSome) ∧
    ∃ r, request (bytes b.val) = .ok r ∧ r.body.val = [] ∧
      SeedEngine.Admits r k' s ∧ r.kid = standIn p k.terms ∧ r.preparers = word32 (2 ^ p.n - 1) ∧ r.outsiders = 0#u32

end Refine.Yedoma.Keygen
