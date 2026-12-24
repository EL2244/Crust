import ExactSeeds.SlotBatch.Witness.Passes
import RobustTools.Witness.BatchMet
/-! # Orders and a profile for robust batches among 25 holders on nine slots

The design, its circuits and its two requests are those of `SlotBatch/Witness`. A first request makes 36 kept parts, 36 fresh parts and 36 gates,
and runs 36 attempts. A second request carries the 36 kept parts of another batch. A run reads all residues modulo `q` of an attempt in one slot.
So attempt `a` has its parts in slot `a % 9`, and gate `g` goes out whole in slot `g % 9`. A string is a number with two parts, one for the reply
to a round and one for the notes. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Nine
open Classical Finset Function SlotBatch SlotBatch.Batch SlotBatch.Prep SlotBatch.Prep.Design SlotBatch.Witness
open Common (Mat q)
open SeedEngine (Setting)
open SeedEngine.Witness (Digest)
open ExactSeeds.Witness (layouts)
open Full (circuit pattern ruled request holder origin)
open RobustTools (Extra)
open scoped BigOperators

variable (κ : Eight) (A : Mat)
/-- Each output goes out in one slot, but for the bits of `w₁`, which go out spread too. -/
def slots (r : BatchReq 25) : (Full.design κ A).Slots where
  place
    | .enter x => slot x.1.2.1
    | .node x => (circuit κ A).node x
    | .opens x => (pattern κ A).opening r x
    | .diff l | .sum l => slot (l / 1536)
    | .power (P, _) l _ => slot (l / (layouts P).slots + l % (layouts P).slots)
  carried a := slot a
  number := Sum.elim (fun c => slot c.2.1) fun x => slot (x.1 / 1536)
  tie := Sum.elim (fun c => slot c.2.1) fun l => slot (l / 1536)
  holds
    | .part _ i _, s => s = slot i
    | .gate l, s => s = slot (l / 1536)
    | .scaled _, _ => False
    | .w1 l e, s => s = slot (l / 1536) ∨ s = slot (4 * (l % 1536) + e)
    | .vector (P, _) l _, s | .zeta P l, s => s = slot (l / (layouts P).slots + l % (layouts P).slots)
    | .table P l .., s | .lam P l, s => s = slot (l / (layouts P).slots)
/-- The dealers, leaders and senders of the earlier orders, in these slots. -/
def plain (second : Bool) (rid : Digest) : (Full.design κ A).Order := { Full.plain κ A false second rid 0 with slots := slots κ A (request second) }
def order (second : Bool) (rid : Digest) : (Full.design κ A).Order := (Full.room κ A).framed (plain κ A second rid)
/-- Each name gives a request. -/
def profile : (Full.design κ A).setting.Profile where
  parse x := let y := order κ A x.2.isSome ((x.2.map Prod.fst).getD 0)
    some ⟨program y, x.1, fun _ c => ((x.2.map Prod.snd).getD 0, origin κ A y c)⟩
  read _ _ (i : ℕ) := SeedEngine.Witness.Wide.decode _ i.unpair.1
  used := univ
  rowed := univ
  width := 26

variable (b : Bool) (rid : Digest)
theorem order_ok : (order κ A b rid).Ok := by
  have h := Full.order_ok κ A false b rid 0
  rw [Full.order, Room.framed] at h
  rw [order, Room.framed, plain]
  exact ⟨h.hides, h.fits, h.once⟩
theorem apart (l d) : (plain κ A b rid).leader l d ≠ (plain κ A b rid).further l := Full.apart κ A false b rid 0 l d
/-- The orders keep to Table 1. -/
theorem table : (order κ A b rid).Table (ruled κ A false) (circuit κ A).node where
  entered _ := ⟨rfl, rfl⟩
  bits := ⟨fun _ => rfl, fun _ => rfl⟩
  residues a p hp := by
    obtain ⟨-, rfl⟩ := Full.attempt b hp
    refine ⟨fun l e => congrArg slot e, fun fresh i t e => congrArg slot ?_⟩
    cases fresh <;> exact (Prod.mk.inj e).2
  ahead _ _ := ⟨_, fun _ => rfl⟩
  digits _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  masks _ _ := ⟨⟨_, rfl⟩, rfl, fun _ _ => rfl⟩
  tops _ _ := ⟨.inl rfl, fun _ h => Option.some.inj h ▸ .inr rfl⟩
  gates _ := ⟨rfl, rfl⟩
  spread _ h := nomatch h
  packed := (Full.room κ A).framed_packed _ (apart κ A b rid)
theorem shape : (program (order κ A b rid)).Shape (profile κ A) := by
  refine (Full.room κ A).framed_shape Prep.Proof.inSlots (table κ A b rid) (fun p hp => ?_) (apart κ A b rid) rfl rfl
    (fun j => (numbers_le (plain κ A b rid) (order_ok κ A b rid).fits.1 (c := 2)
      (by convert Full.columns j using 2; congr)).trans (show 11 * ((55575 / 25 + 1) * 2) + 55575 * 8 ≤ 2 ^ 20 by decide))
    ((if_pos rfl).mpr (by decide : 3 * 8 + 1 ≤ Fintype.card (Fin 25)))
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  have := List.mem_range.1 hi
  exact ⟨show i < 55575 by omega, show i < 55575 by omega⟩
theorem separates : (program (order κ A b rid)).Separates := Room.framed_separates _ _
theorem linked : (program (order κ A b rid)).Linked :=
  ⟨holder 0, mem_filter.2 ⟨mem_univ _, .inr (⟨0, Nat.succ_pos _⟩, (0 : Fin 8)), by
    rw [owner, if_pos (show 0 < 1536 * (order κ A b rid).r.gates from (by decide : 0 < 1536 * 36))]
    rfl⟩⟩
theorem last_eq : (program (order κ A b rid)).last = 142 := by
  have : (program (order κ A b rid)).height = 0 := sup_const (univ_nonempty_iff.2 ⟨.two⟩) 0
  rw [Setting.Program.last_eq_closing rfl, Setting.Program.closing, this]
  rfl
/-- The first difference opens bare, all preparers are targets, and no place is loose. -/
theorem robust : Extra.Robust (program (order κ A b rid)) := by
  refine ⟨fun h => ?_, rfl, fun p ⟨S, φ, w, e⟩ => ?_, fun _ l => l.elim⟩
  · have := h (.diff ⟨0, Nat.succ_pos _⟩)
    rw [role_eq, role, if_pos (show 0 < (Full.design κ A).count (order κ A b rid).r .round from (by decide : 0 < 1536 * 36))] at this
    exact this
  · have := ((Full.room κ A).framed_rounds _ (apart κ A b rid) p).2
    rw [show (program ((Full.room κ A).framed (plain κ A b rid))).role p = _ from e] at this
    exact this

/-! ## The picker -/

/-- The order that a program names. It is the second one if the program carries its first coefficient, with the name in the address of
this coefficient. -/
def read (P : (Full.design κ A).setting.Program) : (Full.design κ A).Order :=
  let a := P.reads .large (⟨0, Nat.succ_pos _⟩, 0)
  order κ A a.isSome ((a.map (·.rid)).getD 0)
def picker : (Full.design κ A).Picker where
  get P := if program (read κ A P) = P then some (read κ A P) else none
  ok P y e := by
    split_ifs at e with h
    cases e
    exact ⟨order_ok .., h⟩
theorem no_reads (s c) : (program (order κ A false rid)).reads s c = none := by
  refine congrArg (Option.map _) (if_neg fun ⟨_, lt, ne⟩ => ne ?_)
  change (if _ then ((request false).attempts.getD c.1 default).1.1 else ((request false).attempts.getD c.1 default).2.1) = 0
  rw [List.getD_eq_getElem _ _ (show c.1.val < (request false).attempts.length from lt)]
  simp [request]
/-- What the second request carries: the kept part with the number of the attempt, from the slot of the attempt. -/
theorem reads_iff {s c a} : (program (order κ A true rid)).reads s c = some a ↔ s = .large ∧ c.1.val < 36 ∧
    ∃ h : c.2.val < 768, a = ⟨rid, .part false c.1 ⟨c.2, h⟩, slot c.1, ∅⟩ := by
  obtain ⟨i, t⟩ := c
  have p (hi : i.val < 36) : (order κ A true rid).r.attempts.getD i default = ((1, i.val), (0, i.val)) := by
    rw [List.getD_eq_getElem _ _ (show i.val < (order κ A true rid).r.attempts.length from hi)]
    exact List.getElem_map _ |>.trans (by simp)
  have c : Carries (order κ A true rid) (i, t) ↔ i.val < 36 ∧ t.val < 768 := and_congr_right fun hi => by
    simp only [p hi]
    split_ifs with h <;> simp [h]
  have e (hi : i.val < 36) (ht : t.val < 768) : address (order κ A true rid) (i, t) = some ⟨rid, .part false i ⟨t, ht⟩, (0 : Fin 9), ∅⟩ := by
    simp only [address, p hi, ht, if_true, decide_eq_false ht.not_ge, Nat.mod_eq_of_lt ht]
    exact dif_pos i.2
  change Option.map _ (if _ then _ else none) = _ ↔ _
  split_ifs with h
  · obtain ⟨hi, ht⟩ := c.1 h.2
    rw [e hi ht]
    exact ⟨fun k => ⟨h.1, hi, ht, (Option.some.inj k).symm⟩, fun ⟨_, _, _, k⟩ => congrArg some k.symm⟩
  · exact ⟨nofun, fun ⟨x, y, z, _⟩ => (h ⟨x, c.2 ⟨y, z⟩⟩).elim⟩
theorem get_order (h : b = false → rid = 0) : (picker κ A).get (program (order κ A b rid)) = some (order κ A b rid) := by
  have : read κ A (program (order κ A b rid)) = order κ A b rid := by
    cases b
    · simp only [read, no_reads, h rfl]
      rfl
    · simp only [read, (reads_iff κ A rid (c := (⟨0, Nat.succ_pos _⟩, 0))).2 ⟨rfl, Nat.succ_pos _, Nat.succ_pos _, rfl⟩]
      rfl
  exact (if_pos (congrArg program this)).trans (congrArg some this)
theorem get_parse {x z} (h : (profile κ A).parse x = some z) :
    ∃ b rid, z.prog = program (order κ A b rid) ∧ (picker κ A).get z.prog = some (order κ A b rid) := by
  cases h
  exact ⟨_, _, rfl, get_order κ A _ _ (by cases x.2 <;> simp)⟩
theorem fields_le {x z} (h : (profile κ A).parse x = some z) : #z.fields ≤ 26 := by
  cases h
  exact (SeedEngine.Witness.Pair.card_fields (S := (Full.design κ A).setting) _ _ fun _ _ => rfl).trans_eq
    (congrArg (· + 1) (Fintype.card_fin 25))

/-! ## Parties take both requests -/

theorem takes_first (salt : Fin 25 → Digest) (i : Fin 25) (address) : ∀ z ∈ (profile κ A).parse (salt, none),
    z.Fits i (some (salt i)) () address fun _ _ => none := by
  rintro _ ⟨⟩
  refine ⟨mem_univ _, rfl, trivial, fun _ l => l.elim, fun s c a h => ?_, fun s c c' h => ?_⟩
  · exact nomatch (no_reads κ A 0 s c).symm.trans h
  · exact nomatch (congrArg Option.isSome (no_reads κ A 0 s c)).symm.trans h
/-- A party that holds the outputs of the first request under the digest `g` takes the second. -/
theorem takes_second (salt : Fin 25 → Digest) (g : Digest) (i : Fin 25) (address)
    (held : ∀ s o, ∀ u ∈ (program (order κ A false 0)).out s o, address g s o = u.tag.map (⟨rid, ·, u.wire.slot, u.knows⟩)) :
    ∀ z ∈ (profile κ A).parse (salt, some (rid, g)), z.Fits i (some (salt i)) () address fun _ _ => none := by
  have comes {s c a} (h : (program (order κ A true rid)).reads s c = some a) : origin κ A (order κ A true rid) c = (a.tag, a.slot) := by
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [origin, (Option.ite_none_right_eq_some.1 hv).2]
    rfl
  rintro _ ⟨⟩
  refine ⟨mem_univ _, rfl, trivial, fun _ l => l.elim, fun s c a h => ?_, fun s c c' h h' e => ?_⟩
  · have o := comes h
    obtain ⟨rfl, hi, ht, rfl⟩ := (reads_iff κ A rid).1 h
    refine (congrArg (address g .large) o).trans ?_
    have made : Makes (order κ A false 0).r (.part false c.1 ⟨c.2, ht⟩) := hi
    exact held _ _ _ (Proof.out_of (y := order κ A false 0) (s := .large) (x := .part false c.1 ⟨c.2, ht⟩) rfl (if_pos made))
  · obtain ⟨a, h⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨a', h'⟩ := Option.isSome_iff_exists.1 h'
    have k := (comes h).symm.trans ((congrArg Prod.snd e).trans (comes h'))
    obtain ⟨-, -, _, rfl⟩ := (reads_iff κ A rid).1 h
    obtain ⟨-, -, _, rfl⟩ := (reads_iff κ A rid).1 h'
    simp only [Prod.mk.injEq, Out.part.injEq, Fin.mk.injEq, true_and] at k
    exact Prod.ext k.1.1 (Fin.ext k.1.2)
end ExactSeeds.Robust.Witness.Nine
