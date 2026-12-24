import ExactSeeds.SlotBatch.Witness.JoinSetup
/-! # Seventeen of 25 holders online, on nine slots

All 25 holders prepare packed batches, and any 17 of them sign. Nine approve with no round of their own. Runs fold on four levels modulo `p` and
three on bits, and no place of a run is packed. Batches and key generation are those of the instance with all holders online. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Fewer
open Classical Finset Function Common Joined Setup Module
open SlotRuns (Engine Rg Wire Place)
open Shares.Witness (K degree node byPairs blocks lay panel first embE card_K panel_subset card_panel)
open Prep.Design (program outWire)
open Join (cut cut_onto rank rank_lt rank_inj lanes lanes_pos)
open scoped BigOperators ENNReal

/-- The profile. The online set is not fixed, and two sets of 17 share more than eight holders. -/
@[reducible] def profile : Profile := ⟨25, 8, 25, 17, 9, design, false, true, false, false, false, fun O _ S => O ⊆ S⟩
theorem profile_valid : profile.Valid :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ _ => ⟨Subset.rfl, fun _ _ _ _ c a b =>
    lt_of_lt_of_le (by rw [c]; decide) (card_le_card (subset_inter a b))⟩, by decide⟩
variable (κ : Eight) (brief : Bool)
/-- The engine. All layouts are admitted, all online parties send Top, and panels of nine send Low, Band and Release. -/
def engine : Engine profile where
  plus := κ.plus
  E := SeedEngine.Witness.FieldE
  finE := Fintype.ofFinite _
  bit := algebraMap _ _
  prE := first
  ptsE := κ.wide.spotsE.points
  ptsP := (spots κ.wide false).points
  ptsQ := (spots κ.wide true).points
  Sl := Fin 9
  base := 0
  slotsE := κ.wide.spotsE.slots
  slotsP := (spots κ.wide false).slots
  slotsQ := (spots κ.wide true).slots
  K := K
  embE := embE
  embP := algebraMap Rg.short.V _
  embQ := algebraMap Rg.long.V _
  node := node
  Vd c := Fin (Join.kept brief c) → c.V
  cut := cut brief
  Dg := SeedEngine.Witness.Digest
  Mac := Fin 256 → ZMod 2
  most := 2 ^ 16
  deep := 4
  room := Join.room (2 ^ 16)
  Wt := (byPairs design).Wt
  wt := (byPairs design).wt
  wt' := (byPairs design).wt'
  weight := (byPairs design).weight
  left := (byPairs design).left
  right := (byPairs design).right
  admits _ := True
  laid := ⟨⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, trivial⟩⟩
  direct := false
  blocks _ := blocks
  levels one := if one then 3 else 4
  lay _ _ c _ := lay design c
  tops O _ _ := O
  lows O k := panel 9 O k
  bands O D k := panel 9 O #{i ∈ D | i < k}
  releases O i := panel 9 O i
  packs _ _ := False
  family := covers
  wide := 8
  θ b := basisE (lane b)
  coordE b := (basisE.coord (lane b)).toAddMonoidHom
  pos c D h y := (⟨rank D h y / lanes c, rank_lt c D h y _⟩, rank D h y % lanes c)

theorem panel_met {O : Finset (Fin 25)} (h : #O = 17) (k : ℕ) : (engine κ brief).Panel O (panel 9 O k) :=
  ⟨panel_subset _ _ _, (card_panel (n := 9) (by omega) k).ge⟩
theorem engine_valid : (engine κ brief).Valid where
  bits := Shares.Witness.first_bit
  nodes c := (Shares.Witness.exists_node c).choose_spec
  cut := cut_onto brief
  weights _ _ c d h _ := by
    have e (v : c.V) : (engine κ brief).emb c ((engine κ brief).up c v) = algebraMap c.V (K c) v :=
      RingHom.congr_fun (RingHom.ext_zmod (((engine κ brief).emb c).comp _) _) v
    simp only [e]
    exact (byPairs design).sound c d h
  joined _ := (byPairs design).joined
  folds _ one c h := by
    refine ⟨?_, ?_, ?_, ?_, fun _ _ => ⟨(Shares.Witness.lay_injective _ c).injOn, fun p _ => Shares.Witness.lay_lt c h p⟩⟩
    all_goals cases c <;> cases one <;> simp_all [engine, blocks]
  tops _ _ _ _ h _ := ⟨⟨Subset.rfl, lt_of_lt_of_eq (by decide : 8 < 17) h.symm⟩, fun _ => Subset.rfl⟩
  lows O k h := ⟨panel_met κ brief h k, nofun⟩
  bands _ _ _ h := panel_met κ brief h _
  releases _ _ h := panel_met κ brief h _
  packs _ _ h := h.elim
  coords b hb b' hb' v := by
    show basisE.coord (lane b) (basisE (lane b') * algebraMap _ _ v) = _
    rw [mul_comm, ← Algebra.smul_def, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    refine if_congr ?_ rfl rfl
    simp only [lane, Fin.mk.injEq, Nat.mod_eq_of_lt (show b < 8 from hb), Nat.mod_eq_of_lt (show b' < 8 from hb'), eq_comm]
  pos c D h y hy := ⟨(Nat.mod_lt _ (lanes_pos c)).trans_eq (by cases c <;> rfl), fun y' _ e p => rank_inj hy e (by
    have a : rank D h y / lanes c = rank D h y' / lanes c := congrArg (·.1.val) p
    have b : rank D h y % lanes c = rank D h y' % lanes c := congrArg (·.2) p
    rw [← Nat.div_add_mod (rank D h y) (lanes c), a, b, Nat.div_add_mod])⟩
theorem engine_sized : (engine κ brief).Sized where
  two := (card_K .two).ge
  short := card_K .short
  long := card_K .long
  digest := by change Fintype.card (Fin 512 → ZMod 2) = _; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  mac := by change Fintype.card (Fin 256 → ZMod 2) = _; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  most := le_rfl
theorem card_kept (c : Rg) : Fintype.card ((engine κ brief).Vd c) = c.size ^ Join.kept brief c := by
  change Fintype.card (Fin (Join.kept brief c) → ZMod c.size) = _
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
/-- **The engine fits** each corrupt set within a set of eight, with whole and with short verdicts. -/
theorem engine_fits : (engine κ brief).Fits κ.C (Engine.least brief) :=
  ⟨profile_valid, engine_valid .., κ.within, by cases brief <;> norm_num [Engine.least], fun c => by
    rw [card_kept]
    cases brief <;> cases c <;> norm_num [Engine.least, Join.kept]⟩

variable (A : Mat)
/-- The set-up at a matrix. -/
def setup : Setup profile (engine κ brief) where
  D := Full.design κ A
  X := Full.profile κ A false
  π := Full.picker κ A false
  online _ := none
  holder := .refl _
  slot := .refl _
  bits := .refl _
  digest := .refl _
  keyed := Join.keyed false
theorem setup_fits : (setup κ brief A).Fits A κ.C (Engine.least brief) where
  design := Full.design_ok ..
  matrix := rfl
  slots := rfl
  sets := ⟨rfl, (map_refl (s := κ.C)).symm, (map_refl (s := κ.plus.1)).symm⟩
  points _ := ⟨rfl, rfl, rfl⟩
  stands _ := ⟨rfl, rfl, rfl⟩
  rings := ⟨(by decide : 2 ≤ 26), ⟨.two, mem_univ _⟩, Subset.rfl, (engine_fits κ brief).size.1,
    fun c hc => (Join.least_le brief).trans (Full.least κ A false c hc)⟩
  programs x z h :=
    let ⟨a, b, c, d⟩ := (Full.serves κ A false).2.2.2 x z h
    ⟨a, b, c, d, by cases h; exact ⟨Full.linked .., rfl⟩⟩
theorem order_eq {x y} (h : (setup κ brief A).order x = some y) : ∃ b rid, y = Full.order κ A false b rid 0 := by
  obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, rid, -, get⟩ := Full.get_parse κ A false hz
  exact ⟨b, rid, Option.some.inj (hy.symm.trans get)⟩
theorem order_first (ν) : (setup κ brief A).order (ν, none) = some (Full.order κ A false false 0 0) :=
  Full.get_order κ A false false 0 fun _ => rfl
theorem order_second (ν rid g) : (setup κ brief A).order (ν, some (rid, g)) = some (Full.order κ A false true rid 0) :=
  Full.get_order κ A false true rid nofun
theorem key_row : (setup κ brief A).KeyRow (Join.pattern κ false A) where
  short _ := ⟨fun _ => trivial, fun _ => trivial⟩
  long := ⟨fun _ => .inl rfl, fun _ => .inl rfl⟩
  spread _ h := nomatch h
  lever := ⟨fun h => h.elim nofun fun ⟨_, p⟩ => p.elim, fun _ p => p.elim, fun _ p => p⟩

/-- Each list of attempts and gates of the first batch has slots that pass the test on sharings of a party that holds its outputs. -/
theorem admits_first (ν) {req : BatchReq 25} (e : req.attempts = (List.range 36).map fun i => ((0, i), (0, i))) (run rid)
    (o : (setup κ brief A).E.Result) (held : ∀ s z, (program (Full.order κ A false false 0 0)).out s z ≠ none → o.held s z ≠ none)
    (r : RunReq 25) (within : ∀ a ∈ r.attempts ++ r.gates, a.1 = 0 ∧ a.2 < 36) :
    ∃ l, Setup.Admits [(⟨(ν, none), run, rid, req, some o⟩ : (setup κ brief A).Book)] r l := by
  have passed {x : Name} (z : x.1 = 0) {Here} (h : Here (Full.order κ A false false 0 0)) : Setup.Passed (J := setup κ brief A)
      (Join.pattern κ false A) (Full.circuit κ A).node [⟨(ν, none), run, rid, req, some o⟩] x Here :=
    ⟨⟨(ν, none), run, rid, req, some o⟩, by rw [z]; rfl, o, rfl, Full.order κ A false false 0 0, order_first κ brief A ν,
      Full.order_ok κ A false false 0 0, Join.table κ false A false 0, held, h⟩
  have part (fresh : Bool) {i : ℕ} (hi : i < 36) (t : Fin 768) (ht : fresh → t.val < 512) :
      o.held .large (.part fresh ⟨i, show _ < 55575 by omega⟩ t, slot (i + 0)) ≠ none := by
    refine held _ _ ?_
    refine ((Prep.Proof.sharings _ _ (Full.order κ A false false 0 0) .large _ _).1.2 ⟨.inl rfl, ?_⟩)
    cases fresh
    · exact (if_pos hi).trans_ne nofun
    · exact (if_pos ⟨hi, ht rfl⟩).trans_ne nofun
  refine (Joined.Proof.admitted _ _ (setup κ brief A) (Join.pattern κ false A) (Full.circuit κ A).node _ r (engine_valid ..) rfl
    (fun _ => trivial) (key_row ..) (fun x hx => ?_) fun x hx => ?_).imp fun _ h => h.1
  · obtain ⟨z, lt⟩ := within x (List.mem_append_right _ hx)
    exact passed z lt
  · obtain ⟨z, lt⟩ := within x (List.mem_append_left _ hx)
    refine passed z ⟨⟨x.2, show _ < 55575 by omega⟩, rfl, lt, ((0, x.2), (0, x.2)), ?_, passed rfl lt, passed rfl lt, fun i => ?_,
      fun i => ?_⟩
    · rw [z]
      show req.attempts[x.2]? = _
      simp [e, lt]
    · exact ⟨_, rfl, o, rfl, _, congrArg (Option.map _) (dif_pos (show x.2 < 55575 by omega)), part false lt i nofun⟩
    · have hi : i.val < 512 := i.2
      refine ⟨_, rfl, o, rfl, .part true ⟨x.2, show _ < 55575 by omega⟩ ⟨i, by omega⟩, ?_, part true lt _ fun _ => hi⟩
      simp only [Setup.address, Setup.below]
      rw [dif_pos (show x.2 < (setup κ brief A).D.n from show _ < 55575 by omega), dif_pos (show i.val < 768 by omega)]
      rfl
end ExactSeeds.SlotBatch.Witness.Fewer
