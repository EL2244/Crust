import ExactSeeds.SlotBatch.Proof.Prep.Table
import SeedEngine.Witness.PackedHonest
/-! # A program that moves to nine slots, and controls on layouts

The program keeps products of drawn values and opens sums, for bits, values modulo 16 and residues. Written in the first slot it needs no
spare parties. Under the layout of `SeedEngine.Witness.PackedProgram` its places spread over all slots and travel in bundles. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Moved
open Classical Finset Function Common
open SeedEngine (Setting Sets Points)
open SeedEngine.Witness SeedEngine.Setting
open scoped BigOperators

/-- The program with all wires and masks in the first slot, and no bundle. -/
def flat (Z : Wide) : Z.setting.Program :=
  laid Z.core ⟨fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0⟩
variable {Z : Wide}
theorem core_loose (p : Z.Place) : ¬ Z.core.Loose p := fun ⟨_, _, _, h⟩ => by
  obtain ⟨x, _ | _⟩ := p <;> cases h
theorem flat_relaid : Relaid (flat Z) Z.program := by
  refine ⟨rfl, fun ⟨x, r⟩ => ?_, fun c => c.elim, fun _ c => c.elim, fun _ l => l.elim, fun ι => ι.2.elim, fun s o u h => ?_⟩
  · cases r
    exacts [fun a e => (form_in _ _ a e).symm, ⟨fun a e => (form_in _ _ a e).symm, rfl⟩]
  · cases h
    exact ⟨o, _, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem flat_values (many : 2 * Z.f + 1 ≤ Z.N) : OnValues (flat Z) (Z.core.natural Z.layout 0) := by
  have r : Relaid Z.core (flat Z) := Proof.relays _ _ _ core_loose
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := SeedEngine.plainRules _ _ _ _ 0 (Wide.shape many) Wide.plain
  exact ⟨r.separates ▸ Wide.separates, fun _ _ _ c => c.elim, r.splits ▸ h₁, r.ordered ▸ h₂, r.unread h₃, r.cancels h₄,
    fun h => absurd h Z.unlinked⟩

/-- **The premises of Lemma 1 are met by a program that moves.** Among 25 holders with `f = 8` and nine slots, for each corrupt set within a set
of eight, a program that is written in the first slot with no bundle meets the rules on values. The profile runs it with places in
each slot and all places in bundles, at check rings of `q¹¹` or more residues. -/
theorem nine_moved (C : Finset (Fin 25)) (plus : Sets (Fin 25) 8) (h : C ⊆ plus.1) :
    let Z := Wide.nine C plus h
    let M := Z.core.natural Z.layout 0
    Z.setting.Ok ∧ 2 ≤ Z.profile.width ∧ Z.profile.used.Nonempty ∧ Z.profile.rowed ⊆ Z.profile.used ∧
    (∀ x y, Z.profile.parse x = some y → y.prog = Z.program ∧ #y.fields ≤ Z.profile.width ∧ y.prog.Shape Z.profile ∧
      Relaid (flat Z) y.prog ∧ OnValues (flat Z) M) ∧ (∀ x, Z.profile.parse x ≠ none) ∧
    (∀ c ∈ Z.profile.used, SeedEngine.q ^ 11 ≤ SeedEngine.residues (Z.setting.ring c).Λ) ∧
    (∀ p, (flat Z).maskSlot p = Z.setting.base ∧ (flat Z).bundle p = none ∧ Z.program.bundle p ≠ none) ∧
    Fintype.card Z.setting.σ = 9 ∧ ∀ s, ∃ p, Z.program.Checked p ∧ Z.program.maskSlot p = s := by
  intro Z M
  refine ⟨Z.setting_ok, show 2 ≤ 256 by norm_num, ⟨.two, mem_univ _⟩, Subset.rfl, fun x y e => ?_, fun _ => nofun,
    SeedEngine.Proof.least Z.sized (Z.rings _), fun p => ⟨rfl, rfl, nofun⟩, Fintype.card_fin 9,
    fun s => ⟨(⟨.res, s, 0⟩, false), .inl ⟨_, _, rfl⟩, rfl⟩⟩
  cases e
  exact ⟨rfl, ((Exact.fields_le (G := Z.setting) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)).trans
    (show 25 ≤ 256 by norm_num), (Wide.good (Wide.nine_slots C plus h).1).shape, flat_relaid, flat_values (show 17 ≤ 25 by norm_num)⟩

/-- In a field, two slots give a holder two points for the same pieces, if the pieces lie at one set `{l}`. -/
theorem point_moves {H R : Type} [Fintype H] [Field R] (π : Points H R) {a b : R} (ha : π.Slot a) (hb : π.Slot b) (ne : a ≠ b)
    {j l : H} (jl : j ≠ l) (p : Sets H 1 → R) (hp : ∀ U, (U.1 = {l} → p U = 1) ∧ (U.1 ≠ {l} → p U = 0)) :
    π.point a p j ≠ π.point b p j := by
  have e (c : R) : π.point c p j = (π.x j - π.x l) * (c - π.x l)⁻¹ := by
    rw [Points.point, sum_eq_single_of_mem (⟨{l}, card_singleton l⟩ : Sets H 1) (by simpa using jl)
      fun U _ hU => by rw [(hp U).2 fun c => hU (Subtype.ext c), zero_mul], (hp _).1 rfl]
    simp [Points.phi]
  rw [e, e]
  exact fun h => ne (sub_left_injective (inv_injective (mul_left_cancel₀ (π.apart j l jl).ne_zero h)))
/-- Four holders with `f = 1` and two slots. -/
@[reducible] def four : Wide where
  N := 4
  f := 1
  κ := 2
  one := le_rfl
  room := by norm_num
  corrupt := ∅
  plus := ⟨{0}, rfl⟩
  within := empty_subset _
  family := ∅
/-- **Control: points read the slot.** Two sharings of one output, in a program and under another layout, hold one value on all streams and
replies. Yet on some streams a holder has two different points on them. -/
theorem points_differ : ∃ o u u', (flat four).out .res o = some u ∧ four.program.out .res o = some u' ∧
    SameWire (flat four) u.wire u'.wire ∧ ∃ j h e, (flat four).wire u.wire (some j) h e ≠ four.program.wire u'.wire (some j) h e := by
  refine ⟨(1, 0), _, _, rfl, rfl, fun _ _ => rfl, 0,
    ⟨fun U => (0, fun | ⟨.res, _⟩ => (if U.1 = {1} then 1 else 0 : ZMod SeedEngine.q) | _ => 0), fun _ c => c.elim, fun _ c => c.elim,
      fun _ c => c.elim⟩, 0, fun h => ?_⟩
  have cancel {a b c d e : (four.kind .res).P} (h : a + c + d + e = b + c + d + e) : a = b :=
    add_right_cancel (add_right_cancel (add_right_cancel h))
  refine point_moves (j := 0) (l := 1) four.spotsQ.points (four.spotsQ.slots.slot 0) (four.spotsQ.slots.slot 1)
    (sub_ne_zero.1 (four.spotsQ.slots.apart 0 1 (by decide)).ne_zero) (by decide) _ (fun U => ?_) (cancel h)
  constructor <;> intro c <;> simp [Wide.kept, Wire.held, Wire.add, Wire.mask, Wire.family, Wire.seeds, Wire.public', inSlot, c] <;> rfl

/-- **Control: a carried wire stands in the slot of its address.** If a kept or open place reads a carried wire as a summand in another slot
than that of its address, the program fails the tests of the engine. -/
theorem carried_elsewhere {G : Setting} [G.Chosen] {P : G.Program} {X : G.Profile} {p S φ how w s c e a}
    (role : P.role p = .kept S φ ∨ P.role p = .opened S φ how) (hw : w ∈ φ.lin) (reads : (w.carried s c e).isSome)
    (address : P.reads s c = some a) (ne : a.slot ≠ w.slot) : ¬ P.Shape X := fun h => by
  have fit := (h.places p).1
  unfold Program.Fitted at fit
  rcases role with r | r <;> rw [r] at fit <;> obtain ⟨b, hb, k⟩ := (fit.2.2.1.2 w hw).1 s c e reads <;>
    exact ne (Option.some.inj (address.symm.trans hb) ▸ k)
open Prep Prep.Design in
/-- **Control: an attempt takes the slot of the part that it carries.** If a difference of an attempt that carries a part stands in another
slot than that from which it carries, the program of the order fails the tests of the engine. -/
theorem difference_elsewhere {N : ℕ} {D : Design N} {y : D.Order} {X : D.setting.Profile} {x} {l : Fin D.n} (carries : Carries y x)
    (here : x.1.val = l / 1536) (ne : y.slots.place (.diff l) ≠ y.slots.carried x.1) : ¬ (program y).Shape X := fun h => by
  have lt : l < D.count y.r .round := by
    have := carries.1
    show _ < 1536 * _
    omega
  have reads {k : SeedEngine.Kind D.base.H D.base.σ} {α : Type} [Fintype α] (w : α → D.setting.Wire k) (c z) (a : α)
      (ha : ((w a).carried .large x 0).isSome) : ((linear w c z).carried .large x 0).isSome := by
    have m : a ∈ (univ : Finset α).toList := mem_toList.2 (mem_univ a)
    unfold linear
    generalize (univ : Finset α).toList = L at m
    induction L with
    | nil => cases m
    | cons b L ih =>
      rcases List.mem_cons.1 m with rfl | m
      · simp [Wire.add, Wire.map, ha]
      · exact Option.isSome_merge.trans (by rw [ih m, Bool.or_true])
  have d : ((diffWire y l).carried .large x 0).isSome := by
    have := reads (fun t : Fin 1280 => nonceWire y (⟨l / 1536, (Nat.div_le_self ..).trans_lt l.2⟩, t))
      (fun _ t => res (D.toQ (-16 * D.A.app (Pi.single t 1) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩))) (fun _ => res (D.toQ 4190208)) x.2 (by
        rw [show ((⟨l / 1536, _⟩, x.2) : Fin D.n × Fin 1280) = x from Prod.ext (Fin.ext here.symm) rfl, nonceWire, if_pos carries]
        simp [Wire.carry, Wire.single])
    exact Option.isSome_merge.trans (by rw [this, Bool.true_or])
  have role : (program y).role (.diff l) = .opened y.frame.narrow ⟨[], [inSlot (y.slots.place (.diff l)) (diffWire y l)]⟩ .bare :=
    congrArg (roleIn (G := D.setting) _) (if_pos lt)
  have fit := (h.places (.diff l)).1
  unfold Program.Fitted at fit
  rw [role] at fit
  obtain ⟨b, hb, k⟩ := (fit.2.2.1.2 _ (List.mem_singleton_self _)).1 .large x 0 d
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hb
  exact ne k.symm

/-- **Control: drops by stock are no drops in one order.** Take two lines, both kept and both in the stock of the second place. The first place
stays short while the second is filled, though in one order both would be filled. -/
theorem early_short : Batch.byStock [0, 1] id (fun _ => 1) 2 (fun _ => True) 0 = none ∧
    Batch.byStock [0, 1] id (fun _ => 1) 2 (fun _ => True) 1 = some 0 ∧
    Batch.pick 2 (fun _ => True) 0 = some 0 ∧ Batch.pick 2 (fun _ => True) 1 = some 1 := by
  simp [Batch.byStock, ExactSeeds.Batch.pick, List.range_succ]
end ExactSeeds.SlotBatch.Witness.Moved
