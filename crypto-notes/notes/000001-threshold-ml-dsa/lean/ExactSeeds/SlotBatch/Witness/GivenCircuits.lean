import ExactSeeds.SlotBatch.Witness.JoinApprovers
/-! # Batches and key generation on nine slots, on given circuits

The data are those of `Full`, `Orders`, `Passes` and `KeyMet`, with given straight-line programs in place of the chosen ones. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness
open Common (Mat Rho q)

/-- A straight-line program with its claims for each batch and for key generation, and a number of approvers above eight. -/
class Given where
  batch (κ : Eight) (A : Mat) : Full.Circuit κ A
  key (κ : Eight) (expandA : Rho → Mat) : Prep.Key.Wide.Circuit κ expandA
  n : ℕ
  ok : 8 < n ∧ n ≤ 25
variable [Given]

namespace Given.Batches
open Classical Finset Function Batch Lines Prep Prep.Design
open SeedEngine (Setting)
open SeedEngine.Setting (Counts)
open SeedEngine.Witness (Digest)
open ExactSeeds.Witness (layouts chain25 chain25_forms)
open ExactSeeds.Prep.Sizes (schedule)
open Full (Cols setting bare rule narrow fits times_ok code code_injective request holder made_le attempt columns)
open scoped BigOperators ENNReal

variable (κ : Eight) (A : Mat)
abbrev circuit : Full.Circuit κ A := Given.batch κ A
@[reducible] def design : Design 25 :=
  { bare κ A with
    Node := (circuit κ A).Node, nodes := (circuit κ A).nodes, round := (circuit κ A).round, keeps := fun _ _ => True
    prods := (circuit κ A).prods, lin := (circuit κ A).lin, opens := (circuit κ A).opens, gives := (circuit κ A).gives }
@[reducible] def pattern : (design κ A).Pattern :=
  ⟨(rule κ A).part, (rule κ A).test, (rule κ A).group, (rule κ A).digit, (rule κ A).top, (rule κ A).spread⟩
instance : (design κ A).setting.Chosen := ⟨κ.plus⟩
theorem setting_ok : (design κ A).setting.Ok :=
  let h : (setting κ).Ok := base_ok κ.wide ..
  ⟨h.one, h.within, h.field, h.char, h.order, h.pointE, h.slotE, h.pointQ, h.slotQ, h.free, h.sizes⟩
theorem setting_paired : (design κ A).setting.Paired 256 :=
  let h : (setting κ).Paired 256 := base_paired κ.wide ..
  ⟨h.two, h.odd, h.star, h.digest, h.mac⟩
theorem design_ok : (design κ A).Ok :=
  ⟨setting_ok κ A, fun i => (chain25_forms i).1, fun _ => @ExactSeeds.Witness.circulant_part 25 1 _ _ _ _ _ (_), narrow κ A,
    ExactSeeds.Witness.layouts_cover, times_ok, (circuit κ A).computes⟩
theorem nodes_le : Fintype.card (circuit κ A).Node ≤ 9 * 1803711 := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := (circuit κ A).node) (t := univ) fun _ _ => mem_univ _]
  exact (sum_le_card_nsmul _ _ _ fun s _ => ((circuit κ A).small s).1).trans (by simp)
theorem places_le : @Fintype.card _ (design κ A).setting.places ≤ 2 ^ 30 := by
  have a : Fintype.card Part = 3 := by decide
  have b := nodes_le κ A
  change Fintype.card (Place 55575 Cols (circuit κ A).Node) ≤ _
  rw [Fintype.card_congr (proxy_equiv% ExactSeeds.Prep.Place 55575 Cols (circuit κ A).Node).symm]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, card_stock,
    Fintype.card_congr (proxy_equiv% ExactSeeds.Prep.Opening 55575).symm, sum_const, card_univ, smul_eq_mul, a, Fintype.card_bool,
    Fintype.card_option, ZMod.card]
  omega
/-- Eight bits or one residue share a slot of a bundle. -/
def lanes : Lanes (design κ A).setting :=
  { lanes := fun | .bit => 8 | _ => 1
    pos := fun | .bit => Nat.succ_pos _ | .large | .small => Nat.one_pos
    name := fun s => bundleName 143 (2 ^ 30) (code s)
    apart := fun h h' =>
      let ⟨a, b, c⟩ := bundleName_some h; let ⟨a', b', c'⟩ := bundleName_some h'
      ⟨code_injective (a.symm.trans a'), b.symm.trans b', c.symm.trans c'⟩
    way := fun
      | .bit, b, c => wayBits κ.wide _ _ _ _ _ b.1 c
      | .large, b, _ => wayResidue κ.wide _ _ _ _ _ true b.1
      | .small, b, _ => wayResidue κ.wide _ _ _ _ _ false b.1
    back := fun
      | .bit, b, c => backBits κ.wide b.1 c
      | .large, b, _ => backResidue κ.wide true b.1
      | .small, b, _ => backResidue κ.wide false b.1
    reads := by
      rintro s r i ⟨t, b⟩ h c hc c' hc' v
      obtain rfl : t = code s := (bundleName_some h).1
      cases s
      · exact back_wayBits κ.wide _ _ _ _ _ hc hc' v
      all_goals exact (if_pos ((Nat.lt_one_iff.1 hc).trans (Nat.lt_one_iff.1 hc').symm)).symm }
def room : Room (design κ A) where
  ok := setting_ok κ A
  many := (by decide : 2 * 8 + 1 ≤ Fintype.card (Fin 25))
  spare P h := SeedEngine.Witness.spare_25 _ P rfl (Fintype.card_fin 9) (Fintype.card_fin 25) h (Iio (12 : Fin 25)) mem_covers
  times := ⟨times_ok, (by decide : 49 + 4 ≤ 142)⟩
  rounds := (circuit κ A).rounds
  leaves := by
    rw [card_leaf, (card_num _).trans (by decide : 11 * (55575 * Fintype.card Cols) + 55575 * 8 = 31010850)]
    let m := SeedEngine.Witness.both.modulus
    exact (by decide : 31010850 * 23 + (∑ b : Bool, (m b).sums * (m b).nbits + ∑ b : Bool, (m b).sums * (m b).kbits) ≤ 2 ^ 30)
  pairs := (SeedEngine.Witness.card_line _).trans ((Nat.add_le_add (places_le κ A)
    (by decide : Fintype.card Empty + (2 + Fintype.card (Fin 25) * (SeedEngine.parts 30 + 1)) ≤ 2 ^ 30)).trans
      ((by decide : 2 ^ 30 + 2 ^ 30 ≤ 2 ^ 32).trans_eq (Fintype.card_fin _).symm))
  lanes := lanes κ A
  names _ _ hr _ hi := bundleName_ne (Nat.lt_succ_of_le hr) (hi.trans_le (places_le κ A))
variable (lever : Bool)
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
section
variable (b : Bool) (rid : Digest) (turn : ℕ)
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
theorem opens_le : #{o : Opening 55575 | (program (order κ A lever b rid 0)).Checked (.opens o)} ≤ 222561 :=
  (congrArg card (filter_congr fun o _ => (checked_iff (order κ A lever b rid 0) (.opens o)).trans
    (Iff.trans (by cases o <;> rfl) (checked_iff (Full.order κ A lever b rid 0) (.opens o)).symm))).trans_le (Full.opens_le κ A lever b rid)
end
/-- With no fold no coin can meet a node. -/
theorem node_le (b rid) : (program (order κ A lever b rid 0)).nodeChance ≤ 1 / 2 ^ 240 :=
  (sum_eq_zero fun c _ => by rw [show ((program (order κ A lever b rid 0)).blocks c).length = 0 from rfl]; simp).trans_le zero_le
/-- The honest environment for the first request, with any known streams and salts of corrupt holders. -/
def plan (known : (design κ A).setting.Table) (salt : Fin 25 → Digest) : (design κ A).setting.Plan where
  prog := program (order κ A lever false 0 0)
  known := known
  lasting _ _ := none
  priv _ := ()
  salt := salt
  name ν := (ν, none)
  source _ c := (0, origin κ A (order κ A lever false 0 0) c)
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := (Fintype.equivFin (design κ A).setting.Msg m : ℕ)
  lead := (0 : Fin 25)
  back := (room κ A).lanes.value (program (plain κ A lever false 0 0))
theorem plan_fits (known salt) : (plan κ A lever known salt).Fits (profile κ A lever) where
  parse _ _ := rfl
  fresh := no_reads κ A lever 0 0
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ _ := by
    have key {α : Type} [Fintype α] (a : α) : (if h : (Fintype.equivFin α a : ℕ) < Fintype.card α then
        some ((Fintype.equivFin α).symm ⟨_, h⟩) else none) = some a := (dif_pos (Fin.is_lt _)).trans (by simp)
    dsimp only [profile, plan]
    exact key m
  back p b h := ((room κ A).framed_back p b h).1
end Given.Batches

namespace Given.Keys
open Classical Finset Function KeyBatch Lines Prep.Key Prep.Key.Design Prep.Key.Framed
open SeedEngine (Setting)
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Key (schedule)
open ExactSeeds.Witness (chain25 chain25_forms)
open Prep.Key.Wide (Cols ground bare most coding)
open scoped BigOperators

variable (κ : Eight) (expandA : Rho → Mat) (again : Bool)
abbrev circuit : Prep.Key.Wide.Circuit κ expandA := Given.key κ expandA
/-- The design with its rounds and its straight-line program. -/
@[reducible] def design : Design :=
  { bare κ expandA with
    times := schedule, Node := (circuit κ expandA).Node, nodes := (circuit κ expandA).nodes, round := (circuit κ expandA).round
    prods := (circuit κ expandA).prods, lin := (circuit κ expandA).lin, opens := (circuit κ expandA).opens, again := again }
theorem design_ok : (design κ expandA again).Ok :=
  letI : (ground κ).Chosen := ⟨κ.plus⟩
  let s := base_ok κ.wide 19 0 71 (2 ^ 20) (Fin 25 → SeedEngine.Witness.Digest)
  { setting := @Setting.Ok.mk _ (_) s.one s.within s.field s.char s.order s.pointE s.slotE s.pointQ s.slotQ s.free s.sizes
    rows i := (chain25_forms i).1
    unit F := by cases F <;> exact @ExactSeeds.Witness.circulant_part 25 1 _ _ _ _ _ (_)
    most i := ⟨(chain25_forms i).2.1.trans_le (by decide : 8 ≤ 126), most i⟩
    fits := (by decide : 630 * 5 ≤ 25 * 126), times := (circuit κ expandA).times.1, computes := (circuit κ expandA).computes }
theorem paired : (design κ expandA again).setting.Paired 256 :=
  let p := base_paired κ.wide 19 0 71 (2 ^ 20) (Fin 25 → SeedEngine.Witness.Digest)
  ⟨p.two, p.odd, p.star, p.digest, p.mac⟩
/-- Eight bits share a slot of a bundle, and a residue has a slot of its own. -/
def lanes : Lanes (design κ expandA again).setting where
  lanes | .bit => 8 | _ => 1
  pos s := by cases s <;> exact Nat.succ_pos _
  name s := bundleName 71 (2 ^ 20) (Prep.Key.Wide.carried s)
  apart {s _ _ s' _ _ _} h h' := by
    obtain ⟨a, b, c⟩ := bundleName_some h
    obtain ⟨a', b', c'⟩ := bundleName_some h'
    refine ⟨?_, b.symm.trans b', c.symm.trans c'⟩
    have := a.symm.trans a'
    cases s <;> cases s' <;> first | rfl | cases this
  way
    | .bit, b, c => wayBits κ.wide 19 0 71 _ _ b.1 c
    | .large, b, _ => wayResidue κ.wide 19 0 71 _ _ true b.1
    | .small, b, _ => wayResidue κ.wide 19 0 71 _ _ false b.1
  back
    | .bit, b, c => backBits κ.wide b.1 c
    | .large, b, _ => backResidue κ.wide true b.1
    | .small, b, _ => backResidue κ.wide false b.1
  reads s r i b h c hc c' hc' v := by
    obtain ⟨t, b⟩ := b
    obtain rfl : t = Prep.Key.Wide.carried s := (bundleName_some h).1
    cases s
    · exact back_wayBits κ.wide 19 0 71 _ _ hc hc' v
    all_goals
      rw [if_pos ((Nat.lt_one_iff.1 hc).trans (Nat.lt_one_iff.1 hc').symm)]
      rfl
theorem places_le : @Fintype.card _ (design κ expandA again).setting.places ≤ 654520 := by
  have a := card_place (c := 6308) (g := 630) (n := 126) (ι := Cols) (Node := (circuit κ expandA).Node)
  have b := (circuit κ expandA).small.1
  have c : Fintype.card (In 126 Cols) = 289800 := by
    have : Fintype.card Family = 2 := rfl
    simp only [Fintype.card_prod, Fintype.card_fin, this, Fintype.card_option, ZMod.card]
  rw [c] at a
  exact a.trans (by omega)
theorem roomy : Roomy (design κ expandA again) (lanes κ expandA again) := by
  have nums : Fintype.card (design κ expandA again).setting.Num = 12600 :=
    (Prep.Key.Framed.card_num _).trans (by decide : 2 * (126 * Fintype.card Cols) = 12600)
  have places := places_le κ expandA again
  have rows : Fintype.card (design κ expandA again).setting.Line ≤ 659297 := by
    refine (SeedEngine.Witness.card_line _).trans ?_
    have b : Fintype.card (design κ expandA again).setting.Claim = 0 := Fintype.card_empty
    have c : Fintype.card (Fin 25) * (SeedEngine.parts 19 + 1) = 4775 := by decide
    change @Fintype.card _ (design κ expandA again).setting.places + (Fintype.card (design κ expandA again).setting.Claim +
      (2 + Fintype.card (Fin 25) * (SeedEngine.parts 19 + 1))) ≤ _
    omega
  refine ⟨(design_ok ..).setting, (by decide : 2 * 8 + 1 ≤ Fintype.card (Fin 25)), (circuit κ expandA).times,
    (circuit κ expandA).rounds, nums.trans_le (by decide), ?_,
    (if_pos rfl).mpr (by decide : 3 * 8 + 1 ≤ Fintype.card (Fin 25)),
    rows.trans (le_of_le_of_eq (by norm_num) (Fintype.card_fin (2 ^ 32)).symm), fun P all => SeedEngine.Witness.spare_25 _ P rfl
      (Fintype.card_fin 9) (Fintype.card_fin 25) all (Iio (12 : Fin 25)) mem_covers,
    fun s r hr i hi => bundleName_ne (Nat.lt_succ_of_le hr) (hi.trans_le (places.trans (by decide)))⟩
  rw [Prep.Key.Framed.card_leaf, nums]
  let a := SeedEngine.Witness.both.modulus
  exact (by decide : 12600 * 23 + (∑ b : Bool, (a b).sums * (a b).nbits + ∑ b : Bool, (a b).sums * (a b).kbits) ≤ 2 ^ 19)
variable (holds : Ring → Fin 2816 → Fin 9 → Prop)
/-- Places go to the slots in turn, and so do the groups of lines with their numbers and ties. -/
def slots : (design κ expandA again).Slots where
  place p := Fin.ofNat 9 (@Fintype.equivFin _ (design κ expandA again).setting.places p)
  number x := Fin.ofNat 9 x.2.1
  tie x := Fin.ofNat 9 x.2.1
  holds := holds
/-- The order in which each holder deals two columns of each group. -/
def order : (design κ expandA again).Order := framed (roomy κ expandA again) (fun d => d.2) (slots κ expandA again holds)
/-- Each list of salts names the program of this order. -/
def profile : (design κ expandA again).setting.Profile :=
  { parse x := some ⟨program (order κ expandA again holds), x, fun _ c => c.elim⟩
    read _ _ := (coding (design κ expandA again).setting.Msg).1.1
    used := univ, rowed := univ, width := 25 }
/-- The picker that knows this order. -/
def picker : (design κ expandA again).Picker where
  get P := if P = program (order κ expandA again holds) then some (order κ expandA again holds) else none
  ok P y e := by
    split_ifs at e with a
    cases e
    exact ⟨a.symm, ExactSeeds.Proof.rank25.1⟩
theorem picker_get : (picker κ expandA again holds).get (program (order κ expandA again holds)) = some (order κ expandA again holds) :=
  if_pos rfl
theorem shape : (program (order κ expandA again holds)).Shape (profile κ expandA again holds) :=
  framed_shape _ _ _ rfl rfl fun m => by cases m <;> exact Nat.lt_irrefl 23
theorem separates : (program (order κ expandA again holds)).Separates := framed_separates _ _ _
theorem fields_le (x) : #(Setting.Request.fields ⟨program (order κ expandA again holds), x, fun _ c => c.elim⟩) ≤ 25 :=
  (SeedEngine.Witness.Exact.fields_le (G := (design κ expandA again).setting) _ fun _ c => c.elim).trans_eq (Fintype.card_fin 25)
theorem serves : (picker κ expandA again holds).Serves (profile κ expandA again holds) :=
  ⟨(by decide : 2 ≤ 25), ⟨.two, mem_univ _⟩, Subset.rfl, fun x z e => by
    cases e
    exact ⟨fields_le .., (picker_get ..).trans_ne nofun, shape .., separates κ expandA again holds⟩⟩
theorem rings : (design κ expandA again).setting.Rings 256 (profile κ expandA again holds).used := ⟨.inl rfl, fun r => r.elim⟩
/-- A run has at most 70 rounds before Verdict. -/
theorem last_le : (program (order κ expandA again holds)).last ≤ 70 := framed_last (roomy κ expandA again) _ _
/-- The key goes out in the given slots. -/
theorem out_ne {s} (hs : s ≠ .bit) {x t} (h : holds s x t) : (program (order κ expandA again holds)).out s (x, t) ≠ none := by
  have e : (program (order κ expandA again holds)).out s (x, t) = Option.map _ (if holds s x t then Option.map _
    (out (order κ expandA again holds) s x) else none) := rfl
  rw [e, if_pos h]
  cases s
  exacts [absurd rfl hs, nofun, nofun]
/-- The honest run. -/
def plan : (design κ expandA again).setting.Plan where
  prog := program (order κ expandA again holds)
  known := Classical.arbitrary _
  lasting _ l := l.elim
  priv _ := ()
  salt := Classical.arbitrary _
  name := id
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ _ := 0
  write _ := (coding (design κ expandA again).setting.Msg).1.2
  lead := (0 : Fin 25)
  back := (lanes κ expandA again).value (first (roomy κ expandA again) (fun d => d.2) (slots κ expandA again holds))
theorem plan_fits : (plan κ expandA again holds).Fits (profile κ expandA again holds) :=
  ⟨fun _ _ => rfl, fun _ c => c.elim, fun _ _ => trivial, fun _ l => l.elim, fun _ l => l.elim,
    fun _ m _ _ _ => (coding (design κ expandA again).setting.Msg).2 m,
    fun _ _ h τ => framed_back (roomy κ expandA again) _ _ h τ⟩
end Given.Keys
end ExactSeeds.SlotBatch.Witness
