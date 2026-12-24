import ExactSeeds.SlotBatch.Witness.Full
import ExactSeeds.SlotBatch.Proof.Prep.Table
/-! # Orders of Table 1 and a profile among 25 holders

A first request makes 36 kept parts, 36 fresh parts and 36 gates, and runs 36 attempts, four in each slot. A second request carries 36 kept
parts of another batch. Attempt `a` has its residues in slot `(a + turn) % 9`, and the profile takes `turn = 0`. The wire `x` and a
second sharing of `y` go out under lever (b) only. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Full
open Classical Finset Function Batch Lines Prep Prep.Design
open Common (Mat q)
open SeedEngine (Setting)
open SeedEngine.Witness (Digest)
open ExactSeeds.Witness (layouts)
open scoped BigOperators

variable (κ : Eight) (A : Mat) (lever : Bool)
/-- The first request, and the second, which carries the kept parts of another batch. -/
def request (second : Bool) : BatchReq 25 :=
  ⟨univ, none, if second then 0 else 36, 36, 36, (List.range 36).map fun i => ((if second then 1 else 0, i), (0, i))⟩
/-- The slots of Table 1. Each output goes out in one slot. The bits of `w₁` go out spread too, and so do the parts of nonces under lever (b). -/
def slots (r : BatchReq 25) (turn : ℕ) : (design κ A).Slots where
  place
    | .enter x => slot x.1.2.1
    | .node x => (circuit κ A).node x
    | .opens x => (pattern κ A).opening r x
    | .diff l => slot (l / 1536 + turn)
    | .power (P, _) l _ => slot (l / (layouts P).slots + l % (layouts P).slots)
    | .sum l => slot (9 * (l % 1536) / 1536)
  carried a := slot (a + turn)
  number := Sum.elim (fun c => slot c.2.1) fun x => slot (9 * (x.1 % 1536) / 1536)
  tie := Sum.elim (fun c => slot c.2.1) fun l => slot (9 * (l % 1536) / 1536)
  holds
    | .part fresh i t, s => s = slot (i + turn) ∨ lever ∧ s = slot (9 * (if fresh then 768 + t.val else t.val) / 1280)
    | .gate l, s => s = slot (9 * (l % 1536) / 1536)
    | .scaled l, s => lever ∧ s = slot (9 * (l % 1536) / 1536)
    | .w1 l e, s => s = slot (l / 1536) ∨ s = slot (4 * (l % 1536) + e)
    | .vector (P, _) l _, s | .zeta P l, s => s = slot (l / (layouts P).slots + l % (layouts P).slots)
    | .table P l .., s | .lam P l, s => s = slot (l / (layouts P).slots)
/-- The rule for slots, which spreads `x` and `y` under lever (b) only. -/
@[reducible] def ruled : (design κ A).Pattern := { pattern κ A with spread := if lever then (pattern κ A).spread else none }
/-- The holder with a number. -/
def holder (n : ℕ) : Fin 25 := ⟨n % 25, Nat.mod_lt _ (by decide)⟩
/-- Holder `i` deals entry `i` of each vector, and the leaders and the further sender of a gate turn from place to place. -/
def plain (second : Bool) (rid : Digest) (turn : ℕ) : (design κ A).Order where
  r := request second
  dealer d := d.2
  leader l := ⟨fun d => holder (l + d), fun a b h => Fin.ext (by
    have : a.val < 8 := a.2
    have : b.val < 8 := b.2
    have := congrArg Fin.val h
    simp only [holder] at this
    omega)⟩
  further l := holder (l + 8)
  source _ := rid
  frame := (room κ A).blank
  slots := slots κ A lever (request second) turn
def order (second : Bool) (rid : Digest) (turn : ℕ) : (design κ A).Order := (room κ A).framed (plain κ A lever second rid turn)
/-- The output that a carried wire comes from: the part that its address names, in the slot of its attempt. -/
def origin (y : (design κ A).Order) (c : Fin 55575 × Fin 1280) : Out 55575 × Fin 9 :=
  (((address y c).map (·.tag)).getD (.gate ⟨0, Nat.succ_pos _⟩), y.slots.carried c.1)
/-- Each name gives a request. -/
def profile : (design κ A).setting.Profile where
  parse x := let y := order κ A lever x.2.isSome ((x.2.map Prod.fst).getD 0) 0
    some ⟨program y, x.1, fun _ c => ((x.2.map Prod.snd).getD 0, origin κ A y c)⟩
  read _ _ i := if h : i < Fintype.card (design κ A).setting.Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
  used := univ
  rowed := univ
  width := 26

variable (b : Bool) (rid : Digest) (turn : ℕ)
theorem made_le (P) : made (request b) P ≤ 36 := by cases b <;> cases P <;> decide
theorem order_ok : (order κ A lever b rid turn).Ok where
  hides := ExactSeeds.Proof.rank25.1
  fits := ⟨fits κ A (made_le b), (by decide : 1536 * 36 ≤ 55575), fun P => (made_le b P).trans (by decide : 36 ≤ 55575),
    (by decide : 0 < 55575)⟩
  once k := by
    change (Protocol.partsOf (request b) k).Nodup
    cases b <;> cases k <;> decide
theorem apart (l d) : (plain κ A lever b rid turn).leader l d ≠ (plain κ A lever b rid turn).further l := fun h => by
  have : d.val < 8 := d.2
  have : (l.val + d.val) % 25 = (l.val + 8) % 25 := congrArg Fin.val h
  omega
theorem attempt {a : ℕ} {p} (h : (request b).attempts[a]? = some p) : a < 36 ∧ p = ((if b then 1 else 0, a), (0, a)) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨by simpa [request] using lt, by simp [request]⟩
/-- **The orders keep to Table 1.** -/
theorem table : (order κ A lever b rid turn).Table (ruled κ A lever) (circuit κ A).node where
  entered _ := ⟨rfl, rfl⟩
  bits := ⟨fun _ => rfl, fun _ => rfl⟩
  residues a p hp := by
    obtain ⟨-, rfl⟩ := attempt b hp
    refine ⟨fun l e => congrArg (fun n => slot (n + turn)) e, fun fresh i t e => .inl (congrArg (fun n => slot (n + turn)) ?_)⟩
    cases fresh <;> exact (Prod.mk.inj e).2
  ahead _ _ := ⟨_, fun _ => .inl rfl⟩
  digits _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  masks _ _ := ⟨⟨_, rfl⟩, rfl, fun _ _ => rfl⟩
  tops _ _ := ⟨.inl rfl, fun _ h => Option.some.inj h ▸ .inr rfl⟩
  gates _ := ⟨rfl, rfl⟩
  spread _ h :=
    let ⟨l, e⟩ := Option.ite_none_right_eq_some.1 h
    Option.some.inj e ▸ ⟨fun _ => ⟨⟨l, rfl⟩, rfl⟩, fun _ _ _ => .inr ⟨l, rfl⟩⟩
  packed := (room κ A).framed_packed _ (apart κ A lever b rid turn)
theorem columns : ∀ j : ZMod 25, #{d : Cols | d.2 = j} ≤ 2 := by decide
theorem shape : (program (order κ A lever b rid turn)).Shape (profile κ A lever) := by
  refine (room κ A).framed_shape Prep.Proof.inSlots (table κ A lever b rid turn) (fun p hp => ?_) (apart κ A lever b rid turn) rfl rfl
    (fun j => (numbers_le (plain κ A lever b rid turn) (order_ok κ A lever b rid turn).fits.1 (c := 2)
      (by convert columns j using 2; congr)).trans (show 11 * ((55575 / 25 + 1) * 2) + 55575 * 8 ≤ 2 ^ 20 by decide))
    ((if_pos rfl).mpr (by decide : 3 * 8 + 1 ≤ Fintype.card (Fin 25)))
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  have := List.mem_range.1 hi
  exact ⟨show i < 55575 by omega, show i < 55575 by omega⟩
theorem separates : (program (order κ A lever b rid turn)).Separates := Room.framed_separates _ _
theorem linked : (program (order κ A lever b rid turn)).Linked :=
  ⟨holder 0, mem_filter.2 ⟨mem_univ _, .inr (⟨0, Nat.succ_pos _⟩, (0 : Fin 8)), by
    rw [owner, if_pos (show 0 < 1536 * (order κ A lever b rid turn).r.gates from (by decide : 0 < 1536 * 36))]
    rfl⟩⟩
theorem last_eq : (program (order κ A lever b rid turn)).last = 142 := by
  have : (program (order κ A lever b rid turn)).height = 0 := sup_const (univ_nonempty_iff.2 ⟨.two⟩) 0
  rw [Setting.Program.last_eq_closing rfl, Setting.Program.closing, this]
  rfl

/-! ## The picker -/

/-- The order that a program names. It is the second one if the program carries its first coefficient, with the name in the address of
this coefficient. -/
def read (P : (design κ A).setting.Program) : (design κ A).Order :=
  let a := P.reads .large (⟨0, Nat.succ_pos _⟩, 0)
  order κ A lever a.isSome ((a.map (·.rid)).getD 0) 0
def picker : (design κ A).Picker where
  get P := if program (read κ A lever P) = P then some (read κ A lever P) else none
  ok P y e := by
    split_ifs at e with h
    cases e
    exact ⟨order_ok .., h⟩
theorem no_reads (s c) : (program (order κ A lever false rid turn)).reads s c = none := by
  refine congrArg (Option.map _) (if_neg fun ⟨_, lt, ne⟩ => ne ?_)
  change (if _ then ((request false).attempts.getD c.1 default).1.1 else ((request false).attempts.getD c.1 default).2.1) = 0
  rw [List.getD_eq_getElem _ _ (show c.1.val < (request false).attempts.length from lt)]
  simp [request]
/-- What the second request carries: the kept part with the number of the attempt, from the slot of the attempt. -/
theorem reads_iff {s c a} : (program (order κ A lever true rid turn)).reads s c = some a ↔ s = .large ∧ c.1.val < 36 ∧
    ∃ h : c.2.val < 768, a = ⟨rid, .part false c.1 ⟨c.2, h⟩, slot (c.1 + turn), ∅⟩ := by
  obtain ⟨i, t⟩ := c
  have p (hi : i.val < 36) : (order κ A lever true rid turn).r.attempts.getD i default = ((1, i.val), (0, i.val)) := by
    rw [List.getD_eq_getElem _ _ (show i.val < (order κ A lever true rid turn).r.attempts.length from hi)]
    exact List.getElem_map _ |>.trans (by simp)
  have c : Carries (order κ A lever true rid turn) (i, t) ↔ i.val < 36 ∧ t.val < 768 := and_congr_right fun hi => by
    simp only [p hi]
    split_ifs with h <;> simp [h]
  have e (hi : i.val < 36) (ht : t.val < 768) : address (order κ A lever true rid turn) (i, t) =
      some ⟨rid, .part false i ⟨t, ht⟩, (0 : Fin 9), ∅⟩ := by
    simp only [address, p hi, ht, if_true, decide_eq_false ht.not_ge, Nat.mod_eq_of_lt ht]
    exact dif_pos i.2
  change Option.map _ (if _ then _ else none) = _ ↔ _
  split_ifs with h
  · obtain ⟨hi, ht⟩ := c.1 h.2
    rw [e hi ht]
    exact ⟨fun k => ⟨h.1, hi, ht, (Option.some.inj k).symm⟩, fun ⟨_, _, _, k⟩ => congrArg some k.symm⟩
  · exact ⟨nofun, fun ⟨x, y, z, _⟩ => (h ⟨x, c.2 ⟨y, z⟩⟩).elim⟩
theorem get_order (h : b = false → rid = 0) : (picker κ A lever).get (program (order κ A lever b rid 0)) = some (order κ A lever b rid 0) := by
  have : read κ A lever (program (order κ A lever b rid 0)) = order κ A lever b rid 0 := by
    cases b
    · simp only [read, no_reads, h rfl]
      rfl
    · simp only [read, (reads_iff κ A lever rid 0 (c := (⟨0, Nat.succ_pos _⟩, 0))).2 ⟨rfl, Nat.succ_pos _, Nat.succ_pos _, rfl⟩]
      rfl
  exact (if_pos (congrArg program this)).trans (congrArg some this)
theorem get_parse {x z} (h : (profile κ A lever).parse x = some z) :
    ∃ b rid, z.prog = program (order κ A lever b rid 0) ∧ (picker κ A lever).get z.prog = some (order κ A lever b rid 0) := by
  cases h
  exact ⟨_, _, rfl, get_order κ A lever _ _ (by cases x.2 <;> simp)⟩
theorem rings : (design κ A).setting.Rings 256 (profile κ A lever).used := ⟨.inl rfl, fun r => r.elim⟩
theorem serves : (picker κ A lever).Serves (profile κ A lever) := by
  refine ⟨(by decide : 2 ≤ 26), ⟨.two, mem_univ _⟩, Subset.rfl, fun x z h => ?_⟩
  obtain ⟨b, rid, e, get⟩ := get_parse κ A lever h
  refine ⟨?_, get.trans_ne nofun, e ▸ shape .., e ▸ separates _ _ _ _ _ _⟩
  cases h
  exact (SeedEngine.Witness.Pair.card_fields (S := (design κ A).setting) _ _ fun _ _ => rfl).trans_eq
    (congrArg (· + 1) (Fintype.card_fin 25))
theorem least : ∀ c ∈ (profile κ A lever).used, q ^ 11 ≤ SeedEngine.residues ((design κ A).setting.ring c).Λ :=
  SeedEngine.Proof.least_paired (setting_paired κ A) (rings κ A lever)
end ExactSeeds.SlotBatch.Witness.Full
