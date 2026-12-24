import Refine.MoulinMajorityFull.Proof.Quorum
import Rust.MoulinMajorityFull.Types.Wire
/-! # A field of the code's messages as a field of the game

A message of one round is a row of fields. A field of wire.rs has a route, which its kind numbers from 0 to 10, the
forms of its entries, its senders and its receivers. FieldIs says that such a field is the game's field f of the task
t in round n, counted from 0. The number n fixes the lengths of the bytes for the coordinator alone and the round of a
packed field, and kept marks a round in which the coordinator keeps only the sum of the values that it alone gets.
Outside a resharing no field names the new parties. Shaped compares vectors with the game's forms by the bytes that
they take and admit. -/
open Common MoulinMajority MoulinMajority.Packed
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_majority_full
variable {G : Setup}

/-- The vector v has the form x: it holds x.2 values, mod q in 23 bits if x.1 is set, and else mod P in 44 bits. -/
def VecIs (v : wire.Vector) (x : Bool × ℕ) : Prop := v.count.val = x.2 ∧ v.bits.val = MoulinMajority.width x.1 ∧ v.modulus.val = modulus x.1
/-- The vector v holds n bytes: values of 8 bits with no modulus. -/
def OctetsIs (v : wire.Vector) (n : ℕ) : Prop := v.count.val = n ∧ v.bits.val = 8 ∧ v.modulus.val = 0
/-- The vectors l have the forms that f lists, one for one. -/
def VecsAre (l : alloc.vec.Vec wire.Vector) (f : Form) : Prop := List.Forall₂ VecIs l.val f
/-- The list l is a single vector of n bytes. -/
def OneOctets (l : alloc.vec.Vec wire.Vector) (n : ℕ) : Prop := ∃ v, l.val = [v] ∧ OctetsIs v n
/-- The label that the tags of an echo or of a batched opening read, as the game spells it. -/
def nameOf : wire.Name → String
  | .Dealt => "dealt" | .Gate => "gate" | .Committed => "locked" | .Omega => "omega" | .Tz => "Tz" | .T => "T" | .Stored => "stored"
  | .Load => "load" | .Loaded => "loaded" | .Coin => "coin" | .Rows => "rows" | .Signing => "sign" | .W => "w" | .WListed => "w listed"
  | .Gv => "gv" | .Acc => "acc" | .Held => "held"
/-- The length of what a party sends the coordinator alone as bytes in round n of a batch, from 0: a hash of 192 bytes for
each candidate's seed, then one for each run key, and later the audited seeds of 64 bytes. A dealer, and each party of
a packed batch, has a run key with each other party, and any other party has one with each dealer. -/
def octetsAt (t : MoulinMajority.Task G) (n : ℕ) (dealer : Bool) : ℕ :=
  if n = 0 then 192 * t.candidates else if n = 1 then 192 * (if dealer ∨ t.slots ≠ 0 then #t.parties - 1 else t.dealers.length) else 64 * t.audits
/-- The game's form of a vector: bytes alone if it has no modulus, and else values mod q or, at any other modulus, mod P. -/
def formOf (v : wire.Vector) : Form × ℕ := if v.modulus.val = 0 then ([], v.count.val) else ([(v.modulus.val = q, v.count.val)], 0)
/-- The vector holds values of one of the two fields, or bytes. -/
def Plain (v : wire.Vector) : Prop := (∃ x, VecIs v x) ∨ ∃ n, OctetsIs v n
/-- The number of bytes that a list of forms takes, each with the bytes after it. -/
def sizeOf' (l : List (Form × ℕ)) : ℕ := (l.map fun x => x.1.size + x.2).sum
/-- The vectors vs are plain, take as many bytes as the forms l, and admit the same byte strings. -/
def Shaped (vs : List wire.Vector) (l : List (Form × ℕ)) : Prop := (∀ v ∈ vs, Plain v) ∧ sizeOf' (vs.map formOf) = sizeOf' l ∧
  ∀ d, (cutBy (vs.map formOf) d).isSome = (cutBy l d).isSome

/-- The code's forms for the packed field of round m, from 1, are the game's: for each party of S its entry and its
private part of the reply, which has at most three vectors, and the values in clear. Only round 11 has values in
clear, k for each opening. -/
def PackingIs (t : MoulinMajority.Task G) (m : ℕ) (p : packed.routes.Packing) : Prop :=
  List.Forall₂ (fun v j => VecsAre v ((packing t j m {}).map (·.1))) p.sent.val t.partyList ∧
  List.Forall₂ (fun v j => Shaped v.val [Field.pieceAt t j (.packed m)] ∧ v.val.length ≤ 3) p.private.val t.partyList ∧
  VecsAre p.common (if m = 2 then [] else [(false, if m = 11 then t.slots * openedIn t 11 else 0)])
/-- The game's fields less the values in clear, for which the code has no field of its own. -/
def codeFields (fs : List (MoulinMajority.Field G)) : List (MoulinMajority.Field G) := fs.filter fun f => !(f matches .clear _)
def commonAt (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) : List (Form × ℕ) :=
  if f = .packed 11 then (Field.clear (t.slots * openedIn t 11) : MoulinMajority.Field G).common t else f.common t
theorem commonAt_eq {t : MoulinMajority.Task G} {f : MoulinMajority.Field G} (h : f ≠ .packed 11) : commonAt t f = f.common t := if_neg h
theorem flatMap_commonAt {t : MoulinMajority.Task G} {fs : List (MoulinMajority.Field G)} (h : Field.packed 11 ∉ fs) : fs.flatMap (commonAt t) = fs.flatMap (·.common t) :=
  List.flatMap_congr fun _ m => commonAt_eq fun e => h (e ▸ m)
/-- The code's field c is the game's field f: the same senders, the route of f, the same forms and, where pieces go to
parties, the same receivers. The values in clear match no field, since the packed field of round 11 carries their
form, and only the echo that opens v may add bytes to the label in its tags. In a packed batch tags go to signers
alone, and ciphertexts and batched openings do not occur. -/
def FieldIs (t : MoulinMajority.Task G) (n : ℕ) (kept : Bool) (c : wire.Field) (f : MoulinMajority.Field G) : Prop :=
  sideParties t c.from = f.senders t ∧ (t.receivers = ∅ → c.from ≠ .New ∧ c.to ≠ .New) ∧ match f with
  | .nonces => c.kind.val = 0 ∧ OneOctets c.entry 64 ∧ c.other_entry = c.entry
  | .list x => c.kind.val = 0 ∧ VecsAre c.entry x ∧ c.other_entry = c.entry
  | .sum _ x => c.kind.val = 1 ∧ VecsAre c.entry x ∧ c.other_entry = c.entry
  | .echo w _ to' x more => c.kind.val = 2 ∧ nameOf c.name = w ∧ VecsAre c.entry (x ++ more) ∧ VecsAre c.other_entry x ∧ targetParties t c.to = to' ∧
      (w ≠ "gv" → c.named.val = [])
  | .ciphertexts _ to' => c.kind.val = 3 ∧ OneOctets c.entry 1568 ∧ c.other_entry = c.entry ∧ sideParties t c.to = to' ∧ t.slots = 0
  | .deal b => c.kind.val = 4 ∧ VecsAre c.entry (dealForm t b) ∧ c.other_entry = c.entry ∧
      c.to = if b then (if t.receivers = ∅ then .Old else .New) else .Dealers
  | .toCoordinator _ x => c.kind.val = (if kept then 6 else 5) ∧ VecsAre c.entry x ∧ c.other_entry = c.entry
  | .octets _ => c.kind.val = 5 ∧ OneOctets c.entry (octetsAt t n true) ∧ OneOctets c.other_entry (octetsAt t n false)
  | .word k => c.kind.val = 7 ∧ OneOctets c.entry k ∧ c.from = .Coordinator
  | .image k => c.kind.val = 7 ∧ VecsAre c.entry [(true, k)] ∧ c.from = .Coordinator
  | .batched w x => c.kind.val = 8 ∧ nameOf c.name = w ∧ VecsAre c.entry [x] ∧ c.other_entry = c.entry ∧ sideParties t c.to = t.partyList ∧
      c.named.val = [] ∧ t.slots = 0
  | .packed m => c.kind.val = (if m = 2 then 9 else 10) ∧ m = n + 1 ∧ c.to = .Old ∧ PackingIs t m c.packing.val ∧ t.slots ≠ 0
  | .clear _ => False
theorem FieldIs.packed_k {t : MoulinMajority.Task G} {n kept c m} (h : FieldIs t n kept c (.packed m)) : t.slots ≠ 0 ∧ m = n + 1 := ⟨h.2.2.2.2.2.2, h.2.2.2.1⟩
theorem codeFields_eq {t : MoulinMajority.Task G} {n kept cs} {fs : List (MoulinMajority.Field G)} (h : List.Forall₂ (FieldIs t n kept) cs fs) : codeFields fs = fs := by
  refine List.filter_eq_self.2 fun f m => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  have := h.get (h.length_eq ▸ hi) hi
  simp only [List.get_eq_getElem] at this
  generalize fs[i] = f at this
  cases f <;> first | rfl | exact this.2.2.elim
theorem no_eleven {t : MoulinMajority.Task G} {n kept cs} {fs : List (MoulinMajority.Field G)} (h : List.Forall₂ (FieldIs t n kept) cs fs) (z : t.slots = 0 ∨ n ≠ 10) :
    Field.packed 11 ∉ fs := fun m => by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem m
  have := h.get (h.length_eq ▸ hi) hi
  simp only [List.get_eq_getElem, e] at this
  have := this.packed_k
  omega
theorem VecIs.unique {v x y} (h : VecIs v x) (h' : VecIs v y) : x = y := by
  obtain ⟨a, n⟩ := x; obtain ⟨b, m⟩ := y
  have := h.2.1.symm.trans h'.2.1
  cases a <;> cases b <;> simp_all [VecIs, MoulinMajority.width]
theorem VecsAre.unique {l x y} (h : VecsAre l x) (h' : VecsAre l y) : x = y := by
  unfold VecsAre at h h'
  generalize l.val = u at h h'
  induction h generalizing y with
  | nil => cases h'; rfl
  | cons a _ ih => cases h' with | cons b h' => rw [a.unique b, ih h']
theorem OneOctets.not_vecs {l n x} (h : OneOctets l n) (h' : VecsAre l x) : False := by
  obtain ⟨v, e, _, b, _⟩ := h
  rw [VecsAre, e] at h'
  cases h' with | @cons _ y _ _ a _ => have := a.2.1; rw [b] at this; unfold MoulinMajority.width at this; split at this <;> omega
theorem OneOctets.unique {l n m} (h : OneOctets l n) (h' : OneOctets l m) : n = m := by
  obtain ⟨v, e, a, _⟩ := h; obtain ⟨v', e', a', _⟩ := h'
  rw [e] at e'; cases e'; exact a.symm.trans a'
theorem FieldIs.unique {t : MoulinMajority.Task G} {n kept c f f'} (h : FieldIs t n kept c f) (h' : FieldIs t n kept c f') : f = f' := by
  obtain ⟨s, -, h⟩ := h; obtain ⟨s', -, h'⟩ := h'
  replace s := s.symm.trans s'
  cases f <;> cases f' <;> dsimp only [Field.senders] at h h' s <;>
    first
    | rfl
    | exact h.elim
    | exact h'.elim
    | (exfalso; have := h.1.symm.trans h'.1; (repeat' split at this) <;> omega)
    | exact (h.2.1.not_vecs h'.2.1).elim
    | exact (h'.2.1.not_vecs h.2.1).elim
    | skip
  case ciphertexts.ciphertexts => rw [s, ← h.2.2.2.1, ← h'.2.2.2.1]
  case deal.deal a b => have := h.2.2.2.symm.trans h'.2.2.2; cases a <;> cases b <;> first | rfl | (exfalso; revert this; by_cases e : t.receivers = ∅ <;> simp only [e, if_true, if_false, Bool.false_eq_true, reduceCtorEq, not_false_eq_true, imp_false])
  case sum.sum => rw [s, h.2.1.unique h'.2.1]
  case list.list => rw [h.2.1.unique h'.2.1]
  case echo.echo =>
    obtain rfl := h.2.2.2.1.unique h'.2.2.2.1
    rw [s, ← h.2.1, ← h'.2.1, ← h.2.2.2.2.1, ← h'.2.2.2.2.1, List.append_cancel_left (h.2.2.1.unique h'.2.2.1)]
  case batched.batched => rw [← h.2.1, ← h'.2.1, (List.cons.inj (h.2.2.1.unique h'.2.2.1)).1]
  case toCoordinator.toCoordinator => rw [s, h.2.1.unique h'.2.1]
  case octets.octets => rw [s]
  case packed.packed => rw [h.2.1, h'.2.1]
  case word.word => rw [h.2.1.unique h'.2.1]
  case image.image => rw [(Prod.mk.inj (List.cons.inj (h.2.1.unique h'.2.1)).1).2]

def routeKind : wire.Route → ℕ
  | .Listed => 0 | .Summed => 1 | .Echo _ => 2 | .Direct => 3 | .Dealt => 4 | .Told => 5 | .Kept => 6 | .Added => 7
  | .Spread _ => 8 | .Pack => 9 | .Give => 10
def routeName : wire.Route → wire.Name | .Echo w | .Spread w => w | _ => .Dealt
def routeFrom : wire.Route → quorum.Side | .Added => .Coordinator | _ => .Old
def routeTo : wire.Route → quorum.Side | .Told | .Kept => .Coordinator | _ => .Old
def routeOf (c : wire.Field) : wire.Route :=
  match c.kind with
  | 0#uscalar => .Listed | 1#uscalar => .Summed | 2#uscalar => .Echo c.name | 3#uscalar => .Direct | 4#uscalar => .Dealt
  | 5#uscalar => .Told | 6#uscalar => .Kept | 7#uscalar => .Added | 8#uscalar => .Spread c.name
  | 9#uscalar => .Pack | _ => .Give
def routeOfNat (w : wire.Name) : ℕ → wire.Route
  | 0 => .Listed | 1 => .Summed | 2 => .Echo w | 3 => .Direct | 4 => .Dealt | 5 => .Told | 6 => .Kept | 7 => .Added
  | 8 => .Spread w | 9 => .Pack | _ => .Give
theorem routeOf_kind {c : wire.Field} {k : ℕ} (h : c.kind.val = k) (hk : k < 8) : routeOf c = routeOfNat c.name k := by
  interval_cases k
  · have e : c.kind = 0#u32 := by scalar_tac
    rw [routeOf, e]; rfl
  · have e : c.kind = 1#u32 := by scalar_tac
    rw [routeOf, e]; rfl
  · have e : c.kind = 2#u32 := by scalar_tac
    rw [routeOf, e]; rfl
  · have e : c.kind = 3#u32 := by scalar_tac
    rw [routeOf, e]; rfl
  · have e : c.kind = 4#u32 := by scalar_tac
    rw [routeOf, e]; rfl
  · have e : c.kind = 5#u32 := by scalar_tac
    rw [routeOf, e]; rfl
  · have e : c.kind = 6#u32 := by scalar_tac
    rw [routeOf, e]; rfl
  · have e : c.kind = 7#u32 := by scalar_tac
    rw [routeOf, e]; rfl
theorem routeOf_eight {c : wire.Field} (h : c.kind.val = 8) : routeOf c = .Spread c.name := by
  have e : c.kind = 8#u32 := by scalar_tac
  rw [routeOf, e]; rfl
theorem routeOf_nine {c : wire.Field} (h : c.kind.val = 9) : routeOf c = .Pack := by
  have e : c.kind = 9#u32 := by scalar_tac
  rw [routeOf, e]; rfl
theorem routeOf_ten {c : wire.Field} (h : c.kind.val = 10) : routeOf c = .Give := by
  have e : c.kind = 10#u32 := by scalar_tac
  rw [routeOf, e]; rfl

def widerOf : quorum.Side → quorum.Side → quorum.Side
  | .New, .New => .New | .New, _ | _, .New => .All | .All, _ | _, .All => .All | .Old, _ | _, .Old => .Old
  | .Signers, _ | _, .Signers => .Signers
  | .Dealers, _ | _, .Dealers => .Dealers | .Rounders, _ | _, .Rounders => .Rounders | .Coordinator, .Coordinator => .Coordinator
def sendersOf (cs : List wire.Field) : quorum.Side :=
  ((cs.filter (·.from ≠ .Coordinator)).map (·.from)).foldl widerOf (((cs.filter (·.from ≠ .Coordinator)).map (·.from)).headD .Old)

def PieceIs (vs : List wire.Vector) (x : Form × ℕ) : Prop :=
  ∃ a b, vs = a ++ b ∧ List.Forall₂ VecIs a x.1 ∧ (b = [] ∧ x.2 = 0 ∨ ∃ v, b = [v] ∧ OctetsIs v x.2)
def FormsAre (vs : List wire.Vector) (l : List (Form × ℕ)) : Prop :=
  ∃ parts : List (List wire.Vector), vs = parts.flatten ∧ List.Forall₂ PieceIs parts l
end Refine.MoulinMajorityFull
