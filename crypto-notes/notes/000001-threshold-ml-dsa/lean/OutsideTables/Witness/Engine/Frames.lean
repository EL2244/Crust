import OutsideTables.Witness.Engine.Layouts
import OutsideTables.Witness.Rings
import OutsideTables.Proof.Engine.Deployed
import MoulinTables.Witness.Engine.Counted
import MoulinTables.Witness.Sampled

/-! # The premises of the joined claims are met on the rows of proofs/outside-tables.md

All helpers prepare and send. Bits have points in the field with 256 elements, and values modulo powers of 2 in a Galois ring of degree 8 modulo `2^22`. Both checks
run in degree 256. With 25 helpers, 8 of them corrupt, and nine slots, each kept or open place is packed, eight to a slot. -/
noncomputable section
namespace OutsideTables.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame
open MoulinCores (bits)
open MoulinCores.Run (Words)
open MoulinCores.Run.Witness (Packer)
open MoulinCores.Run.Witness.Nine (Small Big card_small card_big embed fifteen)
open MoulinCores.Wire.Witness (first first_up)
open MoulinTables (prime Fp ChainsFit devs)
open MoulinTables.Run.Witness (Cut down two_pow prCut prCut_one tower cardK Gates nodes counted)
open MoulinTables.Wire.Witness (inv_card)
open OutsideTables.Wire.Witness (grid grid_apart Four Six card_six circ circ_onto)
open OutsideTables.Witness (row sizes rows_ok)

namespace Plain
variable {p : Profile} {F : Frame p}
/-- The plan, for distinct pairs `e` and the bundles `u`. -/
def plan (e : Option F.Spot ↪ F.A × F.B) (u : Bundles F) : F.Plan where
  panel _ := univ
  rows := univ.toList
  pair x := ((e x).1, some (e x).2)
  scale _ _ := 1
  blocks _ := List.replicate F.top 8
  layout _ _ i := some i
  bundle := u.1
  pack := u.2
  spare := ((e none).1, none)
theorem products_le (x : F.Spot) : x.products ≤ products F := by
  have up {ι : Type} [Fintype ι] (g : ι → ℕ) (i : ι) : g i ≤ univ.sup g := le_sup (mem_univ i)
  rcases x with _ | ⟨_, _, x⟩ | ⟨_, _, x⟩ | ⟨_, x⟩ | ⟨_, x⟩ | (⟨_, _, x⟩ | ⟨_, _, x⟩ | ⟨_, x⟩) | _ | _ <;> simp only [Spot.products, products]
  · omega
  · have := up (fun x => (F.wide.gates.form x).prods.length) x; omega
  · have := up (fun x => (F.narrow.gates.form x).prods.length) x; omega
  · have := up (fun x => (F.kit.toss.form x).prods.length) x; omega
  · have := up (fun x => (F.kit.cells.form x).prods.length) x; omega
  · have := up (fun x => (F.wide.out x).prods.length) x; omega
  · have := up (fun x => (F.narrow.out x).prods.length) x; omega
  · have := up (fun x => (F.kit.low x).prods.length) x; omega
  all_goals omega
theorem exists_pairs (room : Roomy F) : Nonempty (Option F.Spot ↪ F.A × F.B) := Embedding.nonempty_of_card_le (by
  have := card_spots F; have := room.pairs
  rw [Fintype.card_option, Fintype.card_prod]; unfold rows at this; omega)
theorem plan_ok (many : 2 * p.h + 1 ≤ p.M) (room : Roomy F) (e : Option F.Spot ↪ F.A × F.B) (u : Bundles F) (o : F.Order)
    (hu : ∀ x b, u.1 x = some b → F.Spare ∧ o.Has x.item ∧ ∀ y, u.1 y = some b → y.round = x.round) : (plan e u).Ok o := by
  have card : #(univ : Finset p.Helper) = p.M := card_univ.trans (Fintype.card_fin _)
  have tall : F.top ≠ 0 := fun z => by
    have := room.levels; have : 1 ≤ rows F := by unfold rows; omega
    have : 1 ≤ products F := by unfold products; omega
    rw [z] at *; nlinarith
  refine ⟨fun _ _ => ⟨le_trans (by omega) (many.trans_eq card.symm), fun _ => many.trans_eq card.symm⟩, ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩,
    fun c => ⟨(List.length_replicate ..).le, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num⟩, fun c s => ?_, fun c a => ⟨⊤, ?_⟩, hu⟩
  · intro n
    have b : (plan e u).blocks c = List.replicate F.top 8 := rfl
    have le : n ≤ rows F * products F := (List.sum_le_card_nsmul _ (products F) fun x hx => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; split_ifs; exacts [products_le _, Nat.zero_le _]).trans (by
        rw [List.length_map, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((length_toList _).trans_le ((card_spots F).trans (Nat.le_add_right _ _))))
    rw [if_pos (by rw [b]; simpa using tall), b, List.prod_replicate]
    exact fun i hi => ⟨i, ⟨(hi.trans le).trans_lt room.levels, rfl⟩, fun m hm => Option.some.inj hm.2⟩
  · have : Subsingleton {x // o.Checks c x ∧ (plan e u).pair x = a} := ⟨fun l l' => Subtype.ext (Option.some.inj (e.injective (by
      have := Prod.mk.inj (l.2.2.trans l'.2.2.symm)
      exact Prod.ext this.1 (Option.some.inj this.2))))⟩
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    rw [Fintype.sum_subsingleton _ i] at hg
    exact Subtype.ext ((mul_one _).symm.trans hg)
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance : Finite F.Reply := Finite.of_equiv _ (proxy_equiv% F.Reply)
end Plain

/-! ## The frame, on `κ + 1` slots -/
variable (p : Profile) (κ : ℕ) [room : Fact (p.M + (κ + 1) ≤ 256)]
/-- Points and slots of bits. -/
def small : Spots p.Helper (Fin (κ + 1)) Small :=
  (exists_spots (H := p.Helper) (σ := Fin (κ + 1)) Small (by have := room.out; rw [card_small]; simpa using this) 0).choose
@[reducible] def words : Words p.Helper (Fin (κ + 1)) 21 := tower.words (small p κ) fifteen
/-- The points of this ring, modulo `2^m`. -/
def cut (m : ℕ) : Spots p.Helper (Fin (κ + 1)) (Cut (words p κ) m) := (tower.low.spots (small p κ)).map (down (words p κ) m)
@[reducible] def rings : Wire.Rings p where
  K := Big
  L := Four
  Tok := Six
  finT := .ofFinite _
  G₁ := Cut (words p κ) 17
  G₂ := Cut (words p κ) 16
  κ := κ + 1
  gridQ := grid (primeSpots Common.q p.M (κ + 1) (room.out.trans (by norm_num)))
  gridP := grid (primeSpots prime p.M (κ + 1) (room.out.trans (by norm_num)))
  gridK := grid ((small p κ).map embed)
  grid₁ := grid (cut p κ 17)
  grid₂ := grid (cut p κ 16)
  pr₁ := prCut _ (by norm_num)
  pr₂ := prCut _ (by norm_num)
  circ := circ
  senders _ _ := univ
theorem cardL : Fintype.card Four = prime ^ 4 := by rw [← Nat.card_eq_fintype_card, GaloisField.card prime 4 (by norm_num)]
theorem cardT : @Fintype.card Six (.ofFinite _) = prime ^ 6 := (@Nat.card_eq_fintype_card _ (.ofFinite _)).symm.trans card_six
theorem rings_ok (h : 2 * p.h + (κ + 1) ≤ p.M) : (rings p κ).Ok (bits 256) (1 / prime ^ 4) := by
  refine ⟨fun _ k => ?_, ⟨grid_apart _, grid_apart _, grid_apart _, grid_apart _, grid_apart _⟩,
    ⟨prCut_one (words p κ) (m := 17) (by norm_num), prCut_one (words p κ) (m := 16) (by norm_num)⟩, (algebraMap Fp Four).injective, circ_onto,
    inv_card cardK.ge, inv_card (cardT ▸ by norm_num), ?_, ?_⟩
  · refine le_trans (add_le_add (Nat.mul_le_mul_right _ (show k.degree ≤ 2 by cases k <;> simp [Wire.Kind.degree])) (card_le_univ _)) ?_
    simpa using h
  · have := inv_card (n := 2 ^ 256) le_rfl
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  · exact le_of_eq (by rw [show Fintype.card (rings p κ).L = prime ^ 4 from cardL, Nat.cast_pow])
/-- The frame, before bundles, levels and pairs are sized. -/
@[reducible] def frame (g : Gates) (family : Finset (Finset p.Helper)) : Frame p where
  wide := g.wide
  narrow := g.narrow
  kit := g.kit
  R := rings p κ
  nonceSlot a := Fin.ofNat (κ + 1) a
  apart := ⟨grid_apart _, grid_apart _⟩
  node := (exists_nodes Big nodes).choose
  nodes := (exists_nodes Big nodes).choose_spec.1
  E := Small
  ptsE := (small p κ).points
  slotE := (small p κ).slots.a
  isSlotE := (small p κ).slots.slot
  prE := first 2 8
  oneE := by simpa using first_up 2 8 1
  embE := embed
  pointsE := ⟨fun _ => rfl, fun _ => rfl⟩
  words := words p κ
  down₁ := down _ 17
  down₂ := down _ 16
  Bundle := Empty
  carrier := nofun
  family := family
  top := 0
  Dg := Digest
  Mac := Fin 256 → ZMod 2
  Str := ℕ
  A := Unit
  B := Unit

variable (g : Gates) (family : Finset (Finset p.Helper)) (t a : ℕ)
theorem frame_ok (many : 2 * p.h + 1 ≤ p.M) (seeds : p.seeds + 1 = p.M.choose p.h) : (resize (frame p κ g family) t a).Ok where
  circuits := g.ok
  majority := many
  seeds := seeds
  down₁ := ⟨fun _ => rfl, fun _ => rfl, two_pow _ _⟩
  down₂ := ⟨fun _ => rfl, fun _ => rfl, two_pow _ _⟩
/-- The sizes: digests of 64 bytes and MACs of 32 as in proofs/outside-serac.md, the fields of proofs/outside-tables.md, and strings that are numbers. -/
structure Sized {p : Profile} (F : Frame p) : Prop where
  hash : Fintype.card F.Dg = 2 ^ 512 ∧ Fintype.card F.Mac = 2 ^ 256
  fields : Fintype.card F.R.K = 2 ^ 256 ∧ residues F.words.check.Λ = 2 ^ 256 ∧ Fintype.card F.R.L = prime ^ 4 ∧ Fintype.card F.R.Tok = prime ^ 6
  strings : Nonempty (F.Str ≃ ℕ)
theorem sized : Sized (resize (frame p κ g family) t a) := by
  refine ⟨⟨Nat.card_eq_fintype_card.symm.trans ?_, Nat.card_eq_fintype_card.symm.trans ?_⟩,
    ⟨cardK, tower.high.residues_eq.trans card_big, cardL, cardT⟩, ⟨.refl _⟩⟩
  · change Nat.card (Fin 512 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  · change Nat.card (Fin 256 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
/-- The circuits keep to caps on bits, gates and layers: 55, 70 and 60 for a wide place, 63, 95 and 70 for a narrow one. The file proofs/frazil.md counts 55 and 74 gates. -/
def Counted {p : Profile} (F : Frame p) : Prop := F.wide.Counted 55 70 60 ∧ F.narrow.Counted 63 95 70 ∧ F.kit.Counted
theorem counted_ok : counted.wide.Counted 55 70 60 ∧ counted.narrow.Counted 63 95 70 ∧ counted.kit.Counted :=
  let c := MoulinTables.Run.circuitsCounted; ⟨c.1.choose_spec.2, c.2.1.choose_spec.2, c.2.2.choose_spec.2⟩

omit room g family t a in
/-- **A deployment exists** for each profile in bounds with up to 128 helpers, one seed for each set of `h ≥ 1`, and each number `κ` of slots with `2h + κ ≤ M`, for each way to
read replies. No place is packed. -/
theorem deployed (ok : p.Ok) (one : 1 ≤ p.h) (hκ : 1 ≤ κ) (many : 2 * p.h + κ ≤ p.M) (few : p.M ≤ 128) (seeds : p.seeds + 1 = p.M.choose p.h) :
    ∃ F : Frame p, Counted F ∧ Sized F ∧ F.R.κ = κ ∧ ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) (1 / prime ^ 4) := by
  obtain ⟨κ, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  haveI : Fact (p.M + (κ + 1) ≤ 256) := ⟨by omega⟩
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize (frame p κ counted ∅) t a) := ⟨_, _, roomy_resize _⟩
  obtain ⟨e⟩ := Plain.exists_pairs room
  have z := sized p κ counted ∅ t a
  have f := frame_ok p κ counted ∅ t a (by omega) seeds
  exact ⟨resize (frame p κ counted ∅) t a, counted_ok, z, rfl, fun read => ⟨fun _ => Plain.plan e (bare _), ok, rings_ok p κ many, f, one,
    fun o _ => Plain.plan_ok f.majority room e _ o nofun, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge⟩⟩
omit room g family t a p κ in
theorem someFrame : SomeFrame := fun M h κ N T most one hκ many few => by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  obtain ⟨F, -, z, c, e⟩ := deployed (row n h N T (h + 1) (h + 1) most) κ (OutsideTables.Witness.row_ok few le_rfl le_rfl (by omega)) one hκ many
    (few.trans (by norm_num)) (OutsideTables.Witness.row_seeds (by omega))
  exact ⟨_, F, rfl, rfl, rfl, rfl, c, rfl, by rw [row], z.hash.1, z.hash.2, e⟩
omit room g family t a p κ in
/-- The chains follow the rule of proofs/serac-keys.md at the least widths, for `h₁ = T₁ - h` and `h₂ = T₂ - h`. -/
def ByRule (h₁ h₂ : ℕ) (d : MoulinTables.Chains) : Prop := ChainsFit d ∧
  MoulinCores.Picked (2 ^ 17 * √((MoulinTables.Row.three.smooth₁ + 32 * 1183 ^ 2) / h₁)) d.first ∧
  MoulinCores.Picked (2 ^ 16 * √((MoulinTables.Row.three.smooth₂ + 1200 ^ 2) / h₂)) d.second
omit room g family t a κ in
theorem exists_byRule (ok : p.Ok) : ∃ d, ByRule (p.T₁ - p.h) (p.T₂ - p.h) d ∧ Profile.Ok { p with dev := devs 17 d } := by
  have a := ok.base.sizes
  have a₁ : p.h + 1 ≤ p.T₁ := a.2.2.1
  have a₂ : p.h + 1 ≤ p.T₂ := a.2.2.2
  obtain ⟨d, fit, x, y⟩ := MoulinTables.chainsExist .three (p.T₁ - p.h) (p.T₂ - p.h) (by omega) (MoulinTables.Sampled.panel_le ((ok.base.panels 0).1 0) a.1) (by omega)
    (MoulinTables.Sampled.panel_le ((ok.base.panels 0).2 0) a.1)
  have s := MoulinTables.Sampled.smooth_pos .three
  have u := MoulinTables.Witness.wide_enough (n := 17) (by omega) (by linarith [s.1]) x.2.2.1
  have v := MoulinTables.Witness.wide_enough (n := 16) (by omega) (by linarith [s.2]) y.2.2.1
  exact ⟨d, ⟨fit, x, y⟩, { ok.base with widths := ⟨u.1, v.1, u.2, v.2⟩ }, ok.nested, ok.keepers⟩
omit room g family t a p κ in
/-- **All premises of the joined claims hold together on each row of proofs/outside-tables.md,** at the widths of the chains that the rule picks, with counted circuits, `M - 2h` slots, each
number of holders, each threshold and each size of batches, in one deployment for all corrupt sets. No place is packed, and the reader may refuse all replies. -/
theorem joined_rows : ∀ s ∈ sizes, ∀ N T most : ℕ, ∃ d : MoulinTables.Chains, ByRule (s.2.2.1 - s.2.1) (s.2.2.2 - s.2.1) d ∧
    let p : Profile := { row (s.1 - 1) s.2.1 N T s.2.2.1 s.2.2.2 most with dev := devs 17 d }
    ∃ F : Frame p, Counted F ∧ Sized F ∧ F.R.κ = s.1 - 2 * s.2.1 ∧ ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) (1 / prime ^ 4) ∧
      ∀ (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder), C ⊆ C'.1 → #Cs < p.T →
        Joined Cs (Deployment.rules C C' ⟨plan, read⟩) (2 ^ 256) (bits 256) (1 / prime ^ 4) := by
  intro s hs N T most
  have one : 1 ≤ s.2.1 := by revert s; decide
  obtain ⟨ok, hM, many, few, -, seeds, -⟩ := rows_ok s hs N T most
  obtain ⟨d, fit, ok'⟩ := exists_byRule _ ok
  have h : (row (s.1 - 1) s.2.1 N T s.2.2.1 s.2.2.2 most).h = s.2.1 := rfl
  refine ⟨d, fit, ?_⟩
  intro p
  obtain ⟨F, a, b, c, e⟩ := deployed p (s.1 - 2 * s.2.1) ok' one (by omega) (show 2 * s.2.1 + _ ≤ s.1 - 1 + 1 by omega)
    (few.trans (by norm_num)) seeds
  exact ⟨F, a, b, c, fun read => (e read).imp fun _ y => ⟨y, (deploys _ _ _ _ _ _ y).1⟩⟩

/-! ## Nine slots, with packed places -/
section Nine
omit room g family t a p κ
variable (N T most : ℕ) (t a n : ℕ)
/-- The row of 25 helpers with 8 corrupt. -/
abbrev large : Profile := row 24 8 N T 11 17 most
instance : Fact ((large N T most).M + (8 + 1) ≤ 256) := ⟨(by decide : 24 + 1 + (8 + 1) ≤ 256)⟩
abbrev base := resize (frame (large N T most) 8 counted (wideCover ∅).family) t a
/-- The ways into bundles. Only bits and values modulo powers of 2 have places. -/
theorem bits_packs : ∃ P : Packer (base N T most t a).bits 8, P.Reads := by
  let θ := Module.finBasisOfFinrankEq (ZMod 2) Small (GaloisField.finrank 2 (by norm_num))
  refine ⟨⟨⟨Small, (small (large N T most) 8).points, (small (large N T most) 8).slots⟩, fun c => packOfHom (.id _) (fun _ => rfl) (fun _ => rfl) ?_ (θ c),
    fun c => (θ.coord c).toAddMonoidHom⟩, fun c c' v => ?_⟩
  · rintro _ ⟨v, rfl⟩ h
    rw [show v = 0 from ((base N T most t a).bits.pr_up v).symm.trans h, map_zero]
    rfl
  · change θ.repr (θ c' * ZMod.castHom (dvd_refl 2) Small v) c = _
    rw [show ZMod.castHom (dvd_refl 2) Small = algebraMap (ZMod 2) Small from Subsingleton.elim _ _, mul_comm, ← Algebra.smul_def, map_smul,
      θ.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases z : c = c'
    · simp [z]
    · simp [z, Ne.symm z]
def packer : ∀ s, Packer ((base N T most t a).kind s) 8
  | .bit => (bits_packs N T most t a).choose
  | .ring m => (tower.packs (small (large N T most) 8) fifteen card_small m).choose
  | .wide | .key | .guard => ⟨⟨Small, (small (large N T most) 8).points, (small (large N T most) 8).slots⟩, fun _ => default, 0⟩
/-- The frame with its sizes. -/
abbrev nine := repack (base N T most t a) (packer N T most t a) n
/-- The 25 helpers are enough for nine slots, and each set of 17 or more holds an anchor. -/
theorem spare : (nine N T most t a n).Spare := by
  have same {d d' : DecidableEq (Fin 25)} {j O} {S : Finset (Finset (Fin 25))} (z : @insert _ _ (@instInsert _ d) j O ∈ S) :
      @insert _ _ (@instInsert _ d') j O ∈ S := Subsingleton.elim d d' ▸ z
  refine ⟨(by decide : 2 * 8 + (8 + 1) ≤ 24 + 1), (by decide : 8 + 1 ≤ 8 + 1), (wide_ok ∅ (by simp)).2.2.2.2.1, fun (A : Finset (Fin 25)) (hA : 25 ≤ #A + 8) => ?_⟩
  have := card_add_card_compl A
  rw [Fintype.card_fin] at this
  obtain ⟨O, o₁, o₂, o₃⟩ := (wide_ok Aᶜ (by omega)).2.2.2.2.2
  exact ⟨O, fun j hj => by_contra fun z => disjoint_left.1 o₂ hj (mem_compl.2 z), o₁, fun j hj => same (o₃ j hj)⟩
omit t a n in
/-- **On nine slots a plan packs each place that is in use,** for 25 helpers with 8 corrupt, at the least widths. By hand, the frame in the proof names over `2^48` bundles at batches of 128. -/
theorem deployed_nine : ∃ F : Frame (large N T most), Counted F ∧ Sized F ∧ F.R.κ = 9 ∧
    ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) (1 / prime ^ 4) ∧ ∀ o x, o.Has x.item → ((plan o).bundle x).isSome := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (base N T most t a) := ⟨_, _, roomy_resize _⟩
  let F := base N T most t a
  let n := Fintype.card (Tag F) + F.depth + 1
  have room' : Roomy (nine N T most t a n) := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := Plain.exists_pairs room'
  have z := sized (large N T most) 8 counted (wideCover ∅).family t a
  obtain ⟨ok, -, many, -, -, seeds, -⟩ := rows_ok (25, 8, 11, 17) (by decide) N T most
  have f := frame_ok (large N T most) 8 counted (wideCover ∅).family t a many seeds
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 8) (by decide)
  obtain ⟨e'⟩ := exists_pairs room' ∅ ⟨s, hs⟩
  have g := counted.ok
  exact ⟨nine N T most t a n, counted_ok, ⟨z.hash, z.fields, z.strings⟩, rfl, fun read => ⟨fun o => Plain.plan e (bundles o),
    ⟨ok, rings_ok _ 8 (by decide : 2 * 8 + (8 + 1) ≤ 24 + 1), ⟨f.1, f.2, f.3, f.4, f.5⟩, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok many room' e _ o fun x b h =>
      ⟨spare N T most t a n, (bundle_spec (e := e') h).1, fun y hy => (bundle_spec (e := e') hy).2.2.1.trans (bundle_spec (e := e') h).2.2.1.symm⟩,
      Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge⟩,
    fun o x h => all_packed (F := F) (e := e') g.1.1 g.2.1.1 g.2.2.layered.1 g.2.2.layered.2 (by omega) (by omega) ((checked_iff x).2 h)⟩⟩
end Nine

omit room g family t a p κ in
/-- Numbers can name all replies, so each message that is zero at the places of the link has a string that a deployment reads as it. -/
theorem deployed_reads {p : Profile} (F : Frame p) (e : F.Str ≃ ℕ) : ∃ read, ∀ plan C C', ∃ write : (F.setting C C').Msg → F.Str,
    ∀ P r m, (∀ b, m (.coin b) = 0) → (Deployment.rules (F := F) C C' ⟨plan, read⟩).read P r (write m) = some m := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Option F.Reply, Surjective g := exists_surjective_nat _
  refine ⟨fun _ _ _ _ s => g (e s), fun plan C C' => ?_⟩
  let y (m : (F.setting C C').Msg) : F.Reply := ⟨fun x => m (.prog x), fun | false, i, n => m (.level .two i n) | true, i, n => m (.level (.more ()) i n),
    fun | false, s => m (.opened .two s) | true, s => m (.opened (.more ()) s), fun b => m (.bundle b)⟩
  refine ⟨fun m => e.symm (surjInv hg (some (y m))), fun P r m z => ?_⟩
  change Option.map _ (g (e (e.symm _))) = _
  rw [e.apply_symm_apply, surjInv_eq hg, Option.map_some]
  refine congrArg some (funext fun x => ?_)
  rcases x with _ | ⟨_, t, _⟩ | b | ⟨_, t⟩ | ⟨_, t, _⟩ | ⟨_, i⟩ | ⟨_ | c | _, _, _⟩ | ⟨_ | c | _, _⟩ | b
  exacts [rfl, t.1.elim, (z b).symm, t.1.elim, t.1.elim, absurd (i.2.trans_eq (by decide : SeedEngine.parts 0 = 0)) (Nat.not_lt_zero _), rfl, c.elim, rfl, rfl, c.elim, rfl, rfl]

end OutsideTables.Run.Witness
