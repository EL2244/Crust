import SeedEngine.Specified.Witness.RichSeeds
import SeedEngine.Specified.Witness.SizeStreams

/-! # The second instance: streams under keys

A MAC is 32 bytes. Pads, pads of Verdict and covers are read in turn, with BelowQ and BelowP for residues, in a fixed order that is not that of the
specification. The streams of seeds are long, in the form with Keccak or in the form with AES. Other steps have a short label and a long one. Time
shows the refused strings of seeds, pads, pads of Verdict and covers. -/
noncomputable section
namespace SeedEngine.Specified.Witness.Rich
open Finset Function Classical Common Setting SeedEngine.Witness
open SeedEngine.Witness.Short (pair)
open Size (Page Coded Turned rule rule_ok resCode course decode fits seldom flat cells Roomy none_refused some_refused length_entries mem_entries
  near_any leak_any pageCount pageList pageNo pagePlace Block blockCount blockPlace)

variable (Z : Terms)

/-- A whole value. -/
@[reducible] def overCode (m : Bool) : Turned (Over m) := ringCode Z (.odd m)
/-- The entries of a value. -/
@[reducible] def rowCode : (k : Row) → Turned (kind Z k).V
  | .bit => .one .bit (.refl _)
  | .res => resCode true
  | .whole => overCode Z true

/-- The entries at a place. -/
@[reducible] def spotCode : (x : (G Z).Spot) → Turned (Spot.V (G Z) x)
  | .prog p => rowCode Z p.sort
  | .nbit .. | .kbit .. => .one .bit (.refl _)
  | .coin _ => ringCode Z .two
  | .note _ t => resCode t.1
  | .part .. => (ringCode Z .two).prod (ringCode Z .two)
  | .level c .. | .opened c _ => ringCode Z c
  | .bundle _ => resCode true

/-- The entries of the pads of a round, of the pads of Verdict, and of the covers of a round. -/
@[reducible] def msgCode : Turned (G Z).Msg := .pi (spotCode Z)
@[reducible, inherit_doc msgCode] def verCode : Turned (G Z).Ver := .pi (ringCode Z)
@[reducible, inherit_doc msgCode] def coverCode : Turned ((b : (G Z).Bundle) → ((G Z).carrier b).T) := .pi fun _ => resCode true

/-- A label with no key of pages. -/
abbrev idle : Reach (Fin (2 ^ 128)) := ⟨0, finZeroElim, finZeroElim⟩

section Turn
variable {V : Type} (C : Turned V)

/-- The course over bytes with room for twice the entries and 64 more strings. -/
abbrev turn : Course (idle.Pages Page × Roomy C) :=
  course rule C (n := 1) 0 [] ((Equiv.uniqueProd _ _).trans (Equiv.funUnique _ _).symm)

/-- Reads a value, or takes zero. -/
def inTurn [Zero V] (t : idle.Pages Page × Roomy C) : V := (turn C).read (decode rule C (n := 1) 0 []) (0, t)

/-- With an entry modulo `q` the refused strings differ between streams. -/
theorem turn_varies {i : C.ι} (h : C.kind i = .big) : ∃ t t', (turn C).refused t ≠ (turn C).refused t' := by
  have one (x : Fin 256) : (turn C).refused (default, fun _ => x) (0 : Fin 1) =
      refusals _ ((turn C).rules (0 : Fin 1)) (.replicate (32 * (2 * Fintype.card C.ι + 64)) x) :=
    congrArg (refusals _ _) (List.ofFn_const ..)
  have l : ((turn C).rules (0 : Fin 1)).length ≤ Fintype.card C.ι := (List.length_map _).trans_le (length_entries ..)
  have ok (d) (hd : d ∈ (turn C).rules (0 : Fin 1)) : d.Ok ∧ d.bytes ≤ 32 := by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
    exact ⟨(rule_ok _).1, (rule_ok _).2.1⟩
  refine ⟨(default, fun _ => 0), (default, fun _ => 255), fun e => none_refused _ _ _ (fun d hd => (ok d hd).1.2.2.1)
    ((one 0).symm.trans ((congrFun e _).trans (one 255)) ▸ some_refused _ _ _ (l.trans ?_) (by omega) (fun d hd => (ok d hd).2)
      (List.mem_map.2 ⟨i, (mem_entries ..).2 rfl, by rw [h]⟩))⟩
  show _ ≤ 32 * _
  omega

set_option exponentiation.threshold 500 in
theorem turn_short : (#{t | (turn C).Short t} : ℝ) / Fintype.card (idle.Pages Page × Roomy C) ≤ 1 / 2 ^ 262 := by
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  refine (seldom rule C _ [] _ rule_ok _ le_rfl fun _ => le_rfl).trans ?_
  gcongr
  norm_num

variable [Zero V] [Fintype V]

theorem inTurn_near : statDist ((unif _).map (inTurn C)) (unif V) ≤ 1 / 2 ^ 262 :=
  (Proof.nearly _ V _ _ 0 (fits rule C _ [] _ fun a => (rule_ok a).1)).trans (turn_short C)

theorem inTurn_timed : leak (inTurn C) (turn C).refused ≤ 1 / 2 ^ 262 :=
  (Proof.nearlyTimed _ V _ _ 0 (fits rule C _ [] _ fun a => (rule_ok a).1)).trans (turn_short C)
end Turn

/-- A MAC from 32 bytes. -/
def macEq : idle.Pages Page × (Fin 32 → Fin 256) ≃ (G Z).Mac := (Equiv.uniqueProd _ _).trans ((cells 8).trans flat)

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
  | _ => idle
@[reducible, inherit_doc Long.reachAt] def Long.PlainAt : (G Z).Use ⊕ Bool → Type
  | .inl (.seed ..) => L.Plain 3
  | .inr true => L.Plain 1
  | .inl (.join ..) | .inr false => Fin 32 → Fin 256
  | .inl (.pad ..) => Roomy (msgCode Z)
  | .inl (.verdict ..) => Roomy (verCode Z)
  | .inl (.cover ..) => Roomy (coverCode Z)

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
  read _
    | .seed .. => L.read
    | .join .. => macEq Z
    | .pad .. => inTurn (msgCode Z)
    | .verdict .. => inTurn (verCode Z)
    | .cover .. => inTurn (coverCode Z)
  seeds
    | .seed n U, _ => ⟨n, U, rfl⟩
    | .join .., h | .pad .., h | .verdict .., h | .cover .., h => absurd rfl h
  Shown := Seen Z
  shown _
    | .seed .. => fun t => .inl (L.refused t)
    | .pad .. => fun t => .inr (.inl ((turn (msgCode Z)).refused t))
    | .verdict .. => fun t => .inr (.inl ((turn (verCode Z)).refused t))
    | .cover .. => fun t => .inr (.inl ((turn (coverCode Z)).refused t))
    | .join .. => fun _ => .inr (.inr ())

theorem Long.reads (h : statDist ((unif _).map L.read) (unif (Seeded Z)) ≤ 1 / 2 ^ 262) (X : (G Z).Profile) :
    L.streaming.long.Reads X (1 / 2 ^ 262) 1 := by
  refine ⟨by positivity, fun x y _ u => ?_, .inl rfl⟩
  cases u with
  | seed n U => exact near_any h
  | join n j v => exact near_any ((statDist_eq_zero.2 (unif_map_equiv (macEq Z))).trans_le (by positivity))
  | pad r g a => exact near_any (inTurn_near (msgCode Z))
  | verdict g v a => exact near_any (inTurn_near (verCode Z))
  | cover r g B => exact near_any (inTurn_near (coverCode Z))

theorem Long.timed {X : (G Z).Profile} (r : L.streaming.long.Reads X (1 / 2 ^ 262) 1) (h : leak L.read L.refused ≤ 1 / 2 ^ 262) :
    L.streaming.Timed X (1 / 2 ^ 262) 1 := by
  refine ⟨fun x y hx u => ?_, .inl rfl⟩
  cases u with
  | seed n U => exact leak_any ((Proof.coded _ _ _ (Seen Z) _ _ .inl).trans h)
  | join n j v => exact (Proof.leak_const _ _).trans (r.near x y hx _)
  | pad k g a => exact leak_any ((Proof.coded _ _ _ (Seen Z) _ _ fun w => .inr (.inl w)).trans (inTurn_timed (msgCode Z)))
  | verdict g v a => exact leak_any ((Proof.coded _ _ _ (Seen Z) _ _ fun w => .inr (.inl w)).trans (inTurn_timed (verCode Z)))
  | cover k g B => exact leak_any ((Proof.coded _ _ _ (Seen Z) _ _ fun w => .inr (.inl w)).trans (inTurn_timed (coverCode Z)))

/-- Time shows the refused strings. The stream of a seed is cut into strings and a rest. Each value is the first of its strings that fits, and all its
strings that do not fit show. Pads, pads of Verdict and covers are read by a course, whose marks show. Under each of these labels two streams
show unlike. -/
def Long.Shows : Prop :=
  (∃ (Rest : Type) (x : (L.reach 3).Pages Page × L.Plain 3 ≃ (seedCode Z).Strings × Rest), ∀ P n U t,
    L.streaming.read P (.seed n U) t = (seedCode Z).e (fun i => spared 1 _ ((x t).1 i)) ∧
    L.streaming.shown P (.seed n U) t = .inl fun i => refusedAt ((seedCode Z).kind i).m ((x t).1 i)) ∧
  (∀ P r g a t, L.streaming.read P (.pad r g a) t = inTurn (msgCode Z) t ∧
    L.streaming.shown P (.pad r g a) t = .inr (.inl ((turn (msgCode Z)).refused t))) ∧
  (∀ P g v a t, L.streaming.read P (.verdict g v a) t = inTurn (verCode Z) t ∧
    L.streaming.shown P (.verdict g v a) t = .inr (.inl ((turn (verCode Z)).refused t))) ∧
  (∀ P r g B t, L.streaming.read P (.cover r g B) t = inTurn (coverCode Z) t ∧
    L.streaming.shown P (.cover r g B) t = .inr (.inl ((turn (coverCode Z)).refused t))) ∧
  ∀ P u, (∀ n j v, u ≠ .join n j v) → ∃ t t', L.streaming.shown P u t ≠ L.streaming.shown P u t'

theorem Long.shows (h : (∃ (Rest : Type) (x : (L.reach 3).Pages Page × L.Plain 3 ≃ (seedCode Z).Strings × Rest), ∀ t,
      L.read t = (seedCode Z).e (fun i => spared 1 _ ((x t).1 i)) ∧
      L.refused t = fun i => refusedAt ((seedCode Z).kind i).m ((x t).1 i)) ∧
    ∃ t t', L.refused t ≠ L.refused t') : L.Shows := by
  obtain ⟨⟨_, x, h⟩, t, t', ne⟩ := h
  refine ⟨⟨_, x, fun _ _ _ t => ⟨(h t).1, congrArg Sum.inl (h t).2⟩⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩,
    fun _ _ _ _ _ => ⟨rfl, rfl⟩, fun P u a => ?_⟩
  cases u with
  | seed n U => exact ⟨t, t', fun e => ne (Sum.inl.inj e)⟩
  | join n j v => exact absurd rfl (a n j v)
  | pad r g c =>
    obtain ⟨s, s', k⟩ := turn_varies (msgCode Z) (i := ⟨.prog .sum, ()⟩) rfl
    exact ⟨s, s', fun e => k (Sum.inl.inj (Sum.inr.inj e))⟩
  | verdict g v c =>
    obtain ⟨s, s', k⟩ := turn_varies (verCode Z) (i := ⟨.odd true, (0 : Fin 11)⟩) rfl
    exact ⟨s, s', fun e => k (Sum.inl.inj (Sum.inr.inj e))⟩
  | cover r g B =>
    obtain ⟨s, s', k⟩ := turn_varies (coverCode Z) (i := ⟨true, ()⟩) rfl
    exact ⟨s, s', fun e => k (Sum.inl.inj (Sum.inr.inj e))⟩

theorem Long.most (h : ∀ n, (L.reach n).keys ≤ n) (l) : (L.streaming.reach l).keys ≤ 3 := by
  rcases l with (_ | _ | _ | _ | _) | (_ | _)
  exacts [h 3, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, (h 1).trans (by decide)]

/-! ## The two forms -/
variable (Z)

/-- With Keccak each long stream has a key, and it is the pages under this key. -/
@[reducible] def paged : Long Z where
  reach n := ⟨n, fun _ => pageCount, fun _ => pageList.symm.toEmbedding.trans pageNo⟩
  Plain _ := Unit
  read := seedRead Z (by norm_num) pagePlace (Equiv.prodUnique _ _)
  refused := seedRefused Z (by norm_num) pagePlace (Equiv.prodUnique _ _)
/-- With AES each long stream is a list of blocks. -/
@[reducible] def blocked : Long Z where
  reach _ := idle
  Plain n := Fin n → Fin blockCount → Block
  read := seedRead Z (by norm_num) blockPlace (Equiv.uniqueProd _ _)
  refused := seedRefused Z (by norm_num) blockPlace (Equiv.uniqueProd _ _)

/-- The streams in the form with Keccak. -/
abbrev keccak : Streaming (hashing Z) := (paged Z).streaming
/-- The streams in the form with AES. -/
abbrev aes : Streaming (hashing Z) := (blocked Z).streaming

theorem paged_near : statDist ((unif _).map (paged Z).read) (unif (Seeded Z)) ≤ 1 / 2 ^ 262 :=
  seedRead_near Z (M := 2 ^ 9 * 272) (n := pageCount) (w := 272) (by norm_num) pagePlace
    (Raw := ((paged Z).reach 3).Pages Page × (paged Z).Plain 3) (Equiv.prodUnique _ _)
theorem blocked_near : statDist ((unif _).map (blocked Z).read) (unif (Seeded Z)) ≤ 1 / 2 ^ 262 :=
  seedRead_near Z (M := 2 ^ 15 * 4) (n := blockCount) (w := 4) (by norm_num) blockPlace
    (Raw := ((blocked Z).reach 3).Pages Page × (blocked Z).Plain 3) (Equiv.uniqueProd _ _)

/-- **With Keccak each label gives values within `2⁻²⁶²` of uniform.** -/
theorem keccak_reads (X) : (keccak Z).long.Reads X (1 / 2 ^ 262) 1 := (paged Z).reads (near_any (paged_near Z)) X
/-- **So with AES.** -/
theorem aes_reads (X) : (aes Z).long.Reads X (1 / 2 ^ 262) 1 := (blocked Z).reads (near_any (blocked_near Z)) X

/-- **With Keccak the refused strings tell at most `2⁻²⁶²` of the values under a label.** -/
theorem keccak_timed (X) : (keccak Z).Timed X (1 / 2 ^ 262) 1 := (paged Z).timed (keccak_reads Z X) (leak_any
  (seedRead_timed Z (M := 2 ^ 9 * 272) (n := pageCount) (w := 272) (by norm_num) pagePlace
    (Raw := ((paged Z).reach 3).Pages Page × (paged Z).Plain 3) (Equiv.prodUnique _ _)))
/-- **So with AES.** -/
theorem aes_timed (X) : (aes Z).Timed X (1 / 2 ^ 262) 1 := (blocked Z).timed (aes_reads Z X) (leak_any
  (seedRead_timed Z (M := 2 ^ 15 * 4) (n := blockCount) (w := 4) (by norm_num) blockPlace
    (Raw := ((blocked Z).reach 3).Pages Page × (blocked Z).Plain 3) (Equiv.uniqueProd _ _)))

theorem paged_shows : (paged Z).Shows := (paged Z).shows
  (seedRefused_shows Z (M := 2 ^ 9 * 272) (n := pageCount) (w := 272) (by norm_num) pagePlace (Equiv.prodUnique _ _))
theorem blocked_shows : (blocked Z).Shows := (blocked Z).shows
  (seedRefused_shows Z (M := 2 ^ 15 * 4) (n := blockCount) (w := 4) (by norm_num) blockPlace (Equiv.uniqueProd _ _))

end SeedEngine.Specified.Witness.Rich
