import SeedEngine.Specified.Witness.SizeSeeds
import SeedEngine.Specified.Proof.ClockTools
import GyreHelped.Links.Statement.Kem

/-! # The engine as specified at its sizes: streams under keys

A MAC is 32 bytes. Pads are read in turn, with BelowQ and BelowP for residues. The streams of seeds are long, in the form with Keccak or in
the form with AES. Other steps have a short label and a long one. Time shows the refused strings of seeds, pads and pads of Verdict. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common Setting SeedEngine.Witness
open SeedEngine.Witness.Short (pair)
open List (finRange)

variable (Z : SeedEngine.Witness.Sizes)

/-- The entries at a place. -/
@[reducible] def spotCode : (x : (G Z).Spot) → Turned (Spot.V (G Z) x)
  | .prog p => resCode p
  | .nbit .. | .kbit .. => .one .bit (.refl _)
  | .coin _ => ringCode Z .two
  | .note _ t => resCode t.1
  | .part .. => (ringCode Z .two).prod (ringCode Z .two)
  | .level c .. | .opened c _ => ringCode Z c
  | .bundle b => b.elim

/-- The entries of the pads of a round, and of Verdict. -/
@[reducible] def msgCode : Turned (G Z).Msg := .pi (spotCode Z)
@[reducible, inherit_doc msgCode] def verCode : Turned (G Z).Ver := .pi (ringCode Z)

/-- The places with pads in the order of their calls: the two sums, the two coins, the levels and Open. -/
def padded : List (msgCode Z).ι :=
  [⟨.prog true, ()⟩, ⟨.prog false, ()⟩, ⟨.coin false, ()⟩, ⟨.coin true, ()⟩] ++
    ((finRange 6).flatMap fun i => (finRange 14).map fun m => ⟨.level .two i m, ()⟩) ++ [⟨.opened .two 0, ()⟩]
/-- Those of round `r` whose senders hold both ends of the pair. -/
def padOrder (P : (G Z).Program) (r : ZMod (2 ^ 16)) (a : Sym2 (G Z).H) : List (msgCode Z).ι :=
  (padded Z).filter fun x => (P.when x.1 : ZMod (2 ^ 16)) = r ∧ ∀ j ∈ a, j ∈ P.senders x.1
/-- The rings that Verdict tests, in order. -/
def verOrder (P : (G Z).Program) : List (verCode Z).ι := ⟨.two, ()⟩ :: [true, false].flatMap fun m =>
  if (P.dealing m).Nonempty then (finRange (pair.degree m)).map fun x => ⟨.odd m, x⟩ else []

/-- A label with no key of pages. -/
abbrev idle : Reach (hashing Z).No := ⟨0, finZeroElim, finZeroElim⟩

/-- Bytes with room for twice the entries of a value and 64 more strings. -/
abbrev Roomy {V : Type} (C : Turned V) := Fin (32 * (2 * Fintype.card C.ι + 64)) → Fin 256

section Turn
variable {V : Type} (C : Turned V) (u : List C.ι)

/-- The course over such bytes, with the entries `u` first. -/
abbrev turn : Course ((idle Z).Pages Page × Roomy C) :=
  course rule C (n := 1) 0 u ((Equiv.uniqueProd _ _).trans (Equiv.funUnique _ _).symm)

/-- Reads a value, or takes zero. -/
def inTurn [Zero V] (t : (idle Z).Pages Page × Roomy C) : V := (turn Z C u).read (decode rule C (n := 1) 0 u) (0, t)

/-- With an entry modulo `q` the refused strings differ between streams. -/
theorem turn_varies {i : C.ι} (h : C.kind i = .big) : ∃ t t', (turn Z C u).refused t ≠ (turn Z C u).refused t' := by
  have one (x : Fin 256) : (turn Z C u).refused (default, fun _ => x) (0 : Fin 1) =
      refusals _ ((turn Z C u).rules (0 : Fin 1)) (.replicate (32 * (2 * Fintype.card C.ι + 64)) x) :=
    congrArg (refusals _ _) (List.ofFn_const ..)
  have l : ((turn Z C u).rules (0 : Fin 1)).length ≤ Fintype.card C.ι := (List.length_map _).trans_le (length_entries ..)
  have ok (d) (hd : d ∈ (turn Z C u).rules (0 : Fin 1)) : d.Ok ∧ d.bytes ≤ 32 := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
    exact ⟨(rule_ok _).1, (rule_ok _).2.1⟩
  refine ⟨(default, fun _ => 0), (default, fun _ => 255), fun e => none_refused _ _ _ (fun d hd => (ok d hd).1.2.2.1)
    ((one 0).symm.trans ((congrFun e _).trans (one 255)) ▸ some_refused _ _ _ (l.trans ?_) (by omega) (fun d hd => (ok d hd).2)
      (List.mem_map.2 ⟨i, (mem_entries ..).2 rfl, by rw [h]⟩))⟩
  show _ ≤ 32 * _
  omega

set_option exponentiation.threshold 500 in
theorem turn_short : (#{t | (turn Z C u).Short t} : ℝ) / Fintype.card ((idle Z).Pages Page × Roomy C) ≤ 1 / 2 ^ 263 := by
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  refine (seldom rule C _ u _ rule_ok _ le_rfl fun _ => le_rfl).trans ?_
  gcongr
  norm_num

variable [Zero V] [Fintype V]

theorem inTurn_near : statDist ((unif _).map (inTurn Z C u)) (unif V) ≤ 1 / 2 ^ 263 :=
  (Proof.nearly _ V _ _ 0 (fits rule C _ u _ fun a => (rule_ok a).1)).trans (turn_short Z C u)

theorem inTurn_timed : leak (inTurn Z C u) (turn Z C u).refused ≤ 1 / 2 ^ 263 :=
  (Proof.nearlyTimed _ V _ _ 0 (fits rule C _ u _ fun a => (rule_ok a).1)).trans (turn_short Z C u)
end Turn

/-- A MAC from 32 bytes. -/
def macEq : (idle Z).Pages Page × (Fin 32 → Fin 256) ≃ (G Z).Mac := (Equiv.uniqueProd _ _).trans ((cells 8).trans flat)

/-- What time shows: the refused strings of each entry of a seed, the marks of a course, or nothing. -/
abbrev Seen := (seedCode Z).Marks ⊕ (Fin 1 → List Bool) ⊕ Unit

/-- A form of long streams: keys of pages and a plain part for `n` streams, and the values and refused strings that three streams give. -/
structure Long where
  reach : ℕ → Reach (hashing Z).No
  Plain : ℕ → Type
  [plain : ∀ n, Fintype (Plain n)] [plain' : ∀ n, Nonempty (Plain n)]
  read : (reach 3).Pages Page × Plain 3 → Seeded Z
  refused : (reach 3).Pages Page × Plain 3 → (seedCode Z).Marks

attribute [instance] Long.plain Long.plain'

variable {Z} (L : Long Z)

/-- A seed has three long streams under a name. The label `true` of another step has one, and the label `false` gives 32 bytes. -/
@[reducible] def Long.reachAt : (G Z).Use ⊕ Bool → Reach (hashing Z).No
  | .inl (.seed ..) => L.reach 3
  | .inr true => L.reach 1
  | _ => idle Z
@[reducible, inherit_doc Long.reachAt] def Long.PlainAt : (G Z).Use ⊕ Bool → Type
  | .inl (.seed ..) => L.Plain 3
  | .inr true => L.Plain 1
  | .inl (.join ..) | .inr false => Fin 32 → Fin 256
  | .inl (.pad ..) => Roomy (msgCode Z)
  | .inl (.verdict ..) => Roomy (verCode Z)
  | .inl (.cover ..) => Unit

/-- The streams under keys of 32 bytes. -/
@[reducible] def Long.streaming : Streaming (hashing Z) where
  Key := GyreHelped.Links.Key
  Other := Bool
  reach := L.reachAt
  Plain := L.PlainAt
  plain
    | .inl (.seed ..) | .inr true | .inl (.join ..) | .inr false | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) => inferInstance
  plain'
    | .inl (.seed ..) | .inr true | .inl (.join ..) | .inr false | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) => inferInstance
  read P
    | .seed .. => L.read
    | .join .. => macEq Z
    | .pad r _ a => inTurn Z (msgCode Z) (padOrder Z P r a)
    | .verdict .. => inTurn Z (verCode Z) (verOrder Z P)
    | .cover .. => fun _ b => b.elim
  seeds
    | .seed n U, _ => ⟨n, U, rfl⟩
    | .join .., h | .pad .., h | .verdict .., h | .cover .., h => absurd rfl h
  Shown := Seen Z
  shown P
    | .seed .. => fun t => .inl (L.refused t)
    | .pad r _ a => fun t => .inr (.inl ((turn Z (msgCode Z) (padOrder Z P r a)).refused t))
    | .verdict .. => fun t => .inr (.inl ((turn Z (verCode Z) (verOrder Z P)).refused t))
    | .join .. | .cover .. => fun _ => .inr (.inr ())

theorem near_any {A V : Type} {a a' : Fintype A} {b b' : Nonempty A} {c c' : Fintype V} {d d' : Nonempty V} {f : A → V} {δ : ℝ}
    (h : statDist ((@unif A a b).map f) (@unif V c d) ≤ δ) : statDist ((@unif A a' b').map f) (@unif V c' d') ≤ δ := by
  cases Subsingleton.elim a a'
  cases Subsingleton.elim c c'
  exact h

theorem Long.reads (h : statDist ((unif _).map L.read) (unif (Seeded Z)) ≤ 1 / 2 ^ 263) (X : (G Z).Profile) :
    L.streaming.long.Reads X (1 / 2 ^ 263) 1 := by
  refine ⟨by positivity, fun x y _ u => ?_, .inl rfl⟩
  cases u with
  | seed n U => exact near_any h
  | join n j v => exact near_any ((statDist_eq_zero.2 (unif_map_equiv (macEq Z))).trans_le (by positivity))
  | pad r g a => exact near_any (inTurn_near Z (msgCode Z) _)
  | verdict g v a => exact near_any (inTurn_near Z (verCode Z) _)
  | cover r g B =>
    refine (statDist_eq_zero.2 ?_).trans_le (by positivity)
    have : Unique (Use.Ans (G Z) (.cover r g B)) := Pi.uniqueOfIsEmpty _
    have k (p : PMF (Use.Ans (G Z) (.cover r g B))) : p = .pure default := by
      rw [← p.bind_pure, show (PMF.pure : _ → PMF _) = fun _ => PMF.pure default from funext fun a => congrArg _ (Subsingleton.elim ..),
        PMF.bind_const]
    exact (k _).trans (k _).symm

theorem leak_any {A V W : Type} {a a' : Fintype A} {b b' : Nonempty A} {c c' : Fintype V} {d d' : Nonempty V} {f : A → V} {g : A → W} {δ : ℝ}
    (h : @leak A V W a b c d f g ≤ δ) : @leak A V W a' b' c' d' f g ≤ δ := by
  cases Subsingleton.elim a a'
  cases Subsingleton.elim c c'
  exact h

theorem Long.timed {X : (G Z).Profile} (r : L.streaming.long.Reads X (1 / 2 ^ 263) 1) (h : leak L.read L.refused ≤ 1 / 2 ^ 263) :
    L.streaming.Timed X (1 / 2 ^ 263) 1 := by
  refine ⟨fun x y hx u => ?_, .inl rfl⟩
  cases u with
  | seed n U => exact leak_any ((Proof.coded _ _ _ (Seen Z) _ _ .inl).trans h)
  | join n j v => exact (Proof.leak_const _ _).trans (r.near x y hx _)
  | pad k g a => exact leak_any ((Proof.coded _ _ _ (Seen Z) _ _ fun w => .inr (.inl w)).trans (inTurn_timed Z (msgCode Z) _))
  | verdict g v a => exact leak_any ((Proof.coded _ _ _ (Seen Z) _ _ fun w => .inr (.inl w)).trans (inTurn_timed Z (verCode Z) _))
  | cover k g B => exact (Proof.leak_const _ _).trans (r.near x y hx _)

/-- Time shows the refused strings. The stream of a seed is cut into strings and a rest. Each value is the first of its strings that fits, and all its
strings that do not fit show. Pads and pads of
Verdict are read by a course, whose marks show. Under each of these labels two streams show unlike. -/
def Long.Shows : Prop :=
  (∃ (Rest : Type) (x : (L.reach 3).Pages Page × L.Plain 3 ≃ (seedCode Z).Strings × Rest), ∀ P n U t,
    L.streaming.read P (.seed n U) t = (seedCode Z).e (fun i => spared 1 _ ((x t).1 i)) ∧
    L.streaming.shown P (.seed n U) t = .inl fun i => refusedAt ((seedCode Z).kind i).m ((x t).1 i)) ∧
  (∀ P r g a, ∃ u, ∀ t, L.streaming.read P (.pad r g a) t = (turn Z (msgCode Z) u).read (decode rule (msgCode Z) (n := 1) 0 u) (0, t) ∧
    L.streaming.shown P (.pad r g a) t = .inr (.inl ((turn Z (msgCode Z) u).refused t))) ∧
  (∀ P g v a, ∃ u, ∀ t, L.streaming.read P (.verdict g v a) t = (turn Z (verCode Z) u).read (decode rule (verCode Z) (n := 1) 0 u) (0, t) ∧
    L.streaming.shown P (.verdict g v a) t = .inr (.inl ((turn Z (verCode Z) u).refused t))) ∧
  ∀ P u, (∀ n j v, u ≠ .join n j v) → (∀ r g B, u ≠ .cover r g B) → ∃ t t', L.streaming.shown P u t ≠ L.streaming.shown P u t'

theorem Long.shows (h : (∃ (Rest : Type) (x : (L.reach 3).Pages Page × L.Plain 3 ≃ (seedCode Z).Strings × Rest), ∀ t,
      L.read t = (seedCode Z).e (fun i => spared 1 _ ((x t).1 i)) ∧
      L.refused t = fun i => refusedAt ((seedCode Z).kind i).m ((x t).1 i)) ∧
    ∃ t t', L.refused t ≠ L.refused t') : L.Shows := by
  obtain ⟨⟨_, x, h⟩, t, t', ne⟩ := h
  refine ⟨⟨_, x, fun _ _ _ t => ⟨(h t).1, congrArg Sum.inl (h t).2⟩⟩, fun _ _ _ _ => ⟨_, fun _ => ⟨rfl, rfl⟩⟩,
    fun _ _ _ _ => ⟨_, fun _ => ⟨rfl, rfl⟩⟩, fun P u a b => ?_⟩
  cases u with
  | seed n U => exact ⟨t, t', fun e => ne (Sum.inl.inj e)⟩
  | join n j v => exact absurd rfl (a n j v)
  | pad r g c =>
    obtain ⟨s, s', k⟩ := turn_varies Z (msgCode Z) (padOrder Z P r c) (i := ⟨.prog true, ()⟩) rfl
    exact ⟨s, s', fun e => k (Sum.inl.inj (Sum.inr.inj e))⟩
  | verdict g v c =>
    obtain ⟨s, s', k⟩ := turn_varies Z (verCode Z) (verOrder Z P) (i := ⟨.odd true, (0 : Fin 11)⟩) rfl
    exact ⟨s, s', fun e => k (Sum.inl.inj (Sum.inr.inj e))⟩
  | cover r g B => exact absurd rfl (b r g B)

theorem Long.most (h : ∀ n, (L.reach n).keys ≤ n) (l) : (L.streaming.reach l).keys ≤ 3 := by
  rcases l with (_ | _ | _ | _ | _) | (_ | _)
  exacts [h 3, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, (h 1).trans (by decide)]

/-! ## The two forms -/

/-- Two lists as one. -/
def twice (n : ℕ) : Bool × Fin n ≃ Fin (2 * n) := (finTwoEquiv.symm.prodCongr (.refl _)).trans finProdFinEquiv

/-- The pages under a key: `2⁹` from the start, and one for the spare strings of each string, by modulus. -/
abbrev PageIx := Fin (2 ^ 9) ⊕ Bool × Fin (3 * (2 ^ 9 * 272))
/-- Their count. -/
def pageCount : ℕ := 2 ^ 9 + 2 * (3 * (2 ^ 9 * 272))
/-- A list of them. -/
def pageList : PageIx ≃ Fin pageCount := ((Equiv.refl _).sumCongr (twice _)).trans finSumFinEquiv
/-- Their numbers: `p`, and `2⁶⁴ + s` or `2⁶⁵ + s`. -/
def pageNo : PageIx ↪ Fin (2 ^ 128) :=
  ⟨fun | .inl p => ⟨p, by omega⟩ | .inr (b, s) => ⟨2 ^ 64 * (1 + b.toNat) + s, by cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩, by
    rintro (p | ⟨_ | _, s⟩) (p' | ⟨_ | _, s'⟩) h <;> simp only [Fin.mk.injEq, Bool.toNat_false, Bool.toNat_true] at h <;>
      first | omega | (congr; omega)⟩
/-- A page holds 272 cells, and spare strings fill the first 128 bytes of their page. -/
def pagePlace : Where (2 ^ 9 * 272) ↪ Fin pageCount × Fin 272 :=
  (finProdFinEquiv.symm.toEmbedding.sumMap ((Embedding.refl _).prodMap (Fin.castLEEmb (by decide)))).trans
    ((Equiv.sumProdDistrib ..).symm.trans (pageList.prodCongr (.refl _))).toEmbedding

/-- A block of 16 bytes. -/
abbrev Block := Fin 16 → Fin 256
/-- The blocks under a key: `2¹⁵` from the start, and eight for the spare strings of each string, by modulus. -/
abbrev BlockIx := Fin (2 ^ 15) ⊕ (Bool × Fin (3 * (2 ^ 15 * 4))) × Fin 8
/-- Their count. -/
def blockCount : ℕ := 2 ^ 15 + 2 * (3 * (2 ^ 15 * 4)) * 8
/-- A list of them. -/
def blockList : BlockIx ≃ Fin blockCount :=
  ((Equiv.refl _).sumCongr (((twice _).prodCongr (.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv
/-- Their numbers: `i`, and `2⁶⁴ a + s` for `a` from 1 to 8, or from 9 to 16. -/
def blockNo : BlockIx ↪ Fin (2 ^ 128) :=
  ⟨fun | .inl i => ⟨i, by omega⟩ | .inr ((b, s), a) => ⟨2 ^ 64 * (1 + 8 * b.toNat + a) + s, by
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩, by
    rintro (p | ⟨⟨_ | _, s⟩, a⟩) (p' | ⟨⟨_ | _, s'⟩, a'⟩) h <;> simp only [Fin.mk.injEq, Bool.toNat_false, Bool.toNat_true] at h <;>
      first | omega | (congr <;> omega)⟩
/-- A block holds four cells. -/
def blockPlace : Where (2 ^ 15 * 4) ↪ Fin blockCount × Fin 4 :=
  ((finProdFinEquiv.symm.sumCongr (((Equiv.refl _).prodCongr (finProdFinEquiv (m := 8) (n := 4)).symm).trans (Equiv.prodAssoc ..).symm)).trans
    ((Equiv.sumProdDistrib ..).symm.trans (blockList.prodCongr (.refl _)))).toEmbedding
/-- The counters: the numbers in 16 bytes, low end first. -/
def counters : Fin blockCount ↪ Block :=
  blockList.symm.toEmbedding.trans (blockNo.trans
    ((finCongr (by norm_num)).trans (finFunctionFinEquiv (m := 256) (n := 16)).symm).toEmbedding)

variable (Z) (pick : Fin Z.N → Bool) [Fact (Z.N ≤ 31)]

/-- With Keccak each long stream has a key, and it is the pages under this key. -/
@[reducible] def paged : Long Z where
  reach n := ⟨n, fun _ => pageCount, fun _ => pageList.symm.toEmbedding.trans pageNo⟩
  Plain _ := Unit
  read := seedRead Z pick (by norm_num) pagePlace (Equiv.prodUnique _ _)
  refused := seedRefused Z pick (by norm_num) pagePlace (Equiv.prodUnique _ _)
/-- With AES each long stream is a list of blocks. -/
@[reducible] def blocked : Long Z where
  reach _ := idle Z
  Plain n := Fin n → Fin blockCount → Block
  read := seedRead Z pick (by norm_num) blockPlace (Equiv.uniqueProd _ _)
  refused := seedRefused Z pick (by norm_num) blockPlace (Equiv.uniqueProd _ _)

/-- The streams in the form with Keccak. -/
abbrev keccak : Streaming (hashing Z) := (paged Z pick).streaming
/-- The streams in the form with AES. -/
abbrev aes : Streaming (hashing Z) := (blocked Z pick).streaming

theorem paged_near : statDist ((unif _).map (paged Z pick).read) (unif (Seeded Z)) ≤ 1 / 2 ^ 263 :=
  seedRead_near Z pick (M := 2 ^ 9 * 272) (n := pageCount) (w := 272) (by norm_num) pagePlace
    (Raw := ((paged Z pick).reach 3).Pages Page × (paged Z pick).Plain 3) (Equiv.prodUnique _ _)
theorem blocked_near : statDist ((unif _).map (blocked Z pick).read) (unif (Seeded Z)) ≤ 1 / 2 ^ 263 :=
  seedRead_near Z pick (M := 2 ^ 15 * 4) (n := blockCount) (w := 4) (by norm_num) blockPlace
    (Raw := ((blocked Z pick).reach 3).Pages Page × (blocked Z pick).Plain 3) (Equiv.uniqueProd _ _)

/-- **With Keccak each label gives values within `2⁻²⁶³` of uniform.** -/
theorem keccak_reads (X) : (keccak Z pick).long.Reads X (1 / 2 ^ 263) 1 := (paged Z pick).reads (near_any (paged_near Z pick)) X
/-- **So with AES.** -/
theorem aes_reads (X) : (aes Z pick).long.Reads X (1 / 2 ^ 263) 1 := (blocked Z pick).reads (near_any (blocked_near Z pick)) X

/-- **With Keccak the refused strings tell at most `2⁻²⁶³` of the values under a label.** -/
theorem keccak_timed (X) : (keccak Z pick).Timed X (1 / 2 ^ 263) 1 := (paged Z pick).timed (keccak_reads Z pick X) (leak_any
  (seedRead_timed Z pick (M := 2 ^ 9 * 272) (n := pageCount) (w := 272) (by norm_num) pagePlace
    (Raw := ((paged Z pick).reach 3).Pages Page × (paged Z pick).Plain 3) (Equiv.prodUnique _ _)))
/-- **So with AES.** -/
theorem aes_timed (X) : (aes Z pick).Timed X (1 / 2 ^ 263) 1 := (blocked Z pick).timed (aes_reads Z pick X) (leak_any
  (seedRead_timed Z pick (M := 2 ^ 15 * 4) (n := blockCount) (w := 4) (by norm_num) blockPlace
    (Raw := ((blocked Z pick).reach 3).Pages Page × (blocked Z pick).Plain 3) (Equiv.uniqueProd _ _)))

theorem paged_shows : (paged Z pick).Shows := (paged Z pick).shows
  (seedRefused_shows Z pick (M := 2 ^ 9 * 272) (n := pageCount) (w := 272) (by norm_num) pagePlace (Equiv.prodUnique _ _))
theorem blocked_shows : (blocked Z pick).Shows := (blocked Z pick).shows
  (seedRefused_shows Z pick (M := 2 ^ 15 * 4) (n := blockCount) (w := 4) (by norm_num) blockPlace (Equiv.uniqueProd _ _))

end SeedEngine.Specified.Witness.Size
