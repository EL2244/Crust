import ExactSeeds.SlotBatch.Statement.Approvers
import ExactSeeds.SlotBatch.Witness.JoinMet
import ExactSeeds.SlotBatch.Witness.JoinSigns
import ExactSeeds.SlotBatch.Witness.JoinServes
import ExactSeeds.Proof.Usual
/-! # The instance among 25 holders on nine slots, with 17 approvers

The data are those of `JoinEngine`, `JoinSetup`, `JoinSession` and `JoinMet`, under a profile and in a session with 17 approvers. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Join.Approvers
open Classical Finset Function Common Module Joined Setup
open SlotRuns (Engine Rg Place Wire)
open Shares.Witness (K degree node byPairs blocks lay panel first embE card_K panel_subset card_panel)
open Prep.Design (program outWire)
open ExactSeeds.Proof (digest_fixedHash)
open Further (Regular)
open scoped BigOperators ENNReal

/-- The profile. A place of Low opens on a panel of nine, or on 17 senders if it is packed. -/
@[reducible] def profile (lever : Bool) : Profile := ⟨25, 8, 25, 25, 17, design, true, true, true, true, true,
  fun O k S => if lever then O ⊆ S ∨ 17 ≤ #S else panel 9 O k.val ⊆ S⟩
theorem profile_valid (lever : Bool) : (profile lever).Valid := by
  cases lever <;> refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun O k => ?_, by decide⟩
  · exact ⟨panel_subset _ _ _, fun _ _ _ _ h a b => lt_of_lt_of_le (card_panel (n := 9) (by change #O = 25 at h; omega) k).ge
      (card_le_card (subset_inter a b))⟩
  · refine ⟨.inl Subset.rfl, fun P hP P' hP' h a b => ?_⟩
    have big {S : Finset (Fin 25)} (c : O ⊆ S ∨ 17 ≤ #S) : 17 ≤ #S := c.elim (fun s => by
      have := card_le_card s; change #O = 25 at h; omega) id
    have := big a
    have := big b
    have := card_union_add_card_inter P P'
    have : #(P ∪ P') ≤ 25 := (card_le_univ _).trans_eq (Fintype.card_fin 25)
    change 8 < _
    omega

variable (κ : Eight) (lever brief : Bool)
/-- The engine. All layouts are admitted, and each slot fills its bundles from the first. -/
def engine : Engine (profile lever) where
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
  Vd c := Fin (kept brief c) → c.V
  cut := cut brief
  Dg := SeedEngine.Witness.Digest
  Mac := Fin 256 → ZMod 2
  most := 2 ^ 16
  deep := 4
  room := room (2 ^ 16)
  Wt := (byPairs design).Wt
  wt := (byPairs design).wt
  wt' := (byPairs design).wt'
  weight := (byPairs design).weight
  left := (byPairs design).left
  right := (byPairs design).right
  admits _ := True
  laid := ⟨⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, trivial⟩⟩
  direct := lever
  blocks _ := blocks
  levels one := if one then 3 else 4
  lay _ _ c _ := lay design c
  tops O _ k := panel 9 O k
  lows O k := panel 9 O k
  bands O D k := panel 9 O #{i ∈ D | i < k}
  releases O i := panel 9 O i
  packs c x := Engine.Packable (profile lever) c x ∧ (c = .long → lever)
  family := covers
  wide := 8
  θ b := basisE (lane b)
  coordE b := (basisE.coord (lane b)).toAddMonoidHom
  pos c D h y := (⟨rank D h y / lanes c, rank_lt c D h y _⟩, rank D h y % lanes c)

theorem engine_spare : (engine κ lever brief).Spare := by
  refine ⟨rfl, (by decide : 2 * 8 + Fintype.card (Fin 9) ≤ 25), (by decide : Fintype.card (Fin 9) ≤ 8 + 1),
    fun B hB => ((mem_covers B).1 hB).1, fun A hA => ?_⟩
  have split := card_inter_add_card_sdiff A (Iio (12 : Fin 25))
  change 25 ≤ #A + 8 at hA
  obtain ⟨O, hO, e, k⟩ : ∃ O ⊆ A, #O = 9 ∧ (O ⊆ Iio (12 : Fin 25) ∨ Disjoint O (Iio (12 : Fin 25))) := by
    rcases (by omega : 9 ≤ #(A ∩ Iio (12 : Fin 25)) ∨ 9 ≤ #(A \ Iio (12 : Fin 25))) with k | k <;>
      obtain ⟨O, hO, e⟩ := exists_subset_card_eq k
    exacts [⟨O, hO.trans inter_subset_left, e, .inl (hO.trans inter_subset_right)⟩,
      ⟨O, hO.trans sdiff_subset, e, .inr (disjoint_of_subset_left hO sdiff_disjoint)⟩]
  exact ⟨O, hO, e, fun j hj => (mem_covers _).2 ⟨by rw [card_insert_of_notMem hj, e], O, subset_insert _ _, e, k⟩⟩
theorem panel_met {O : Finset (Fin 25)} (h : #O = 25) (k : ℕ) : (engine κ lever brief).Panel O (panel 9 O k) :=
  ⟨panel_subset _ _ _, (card_panel (n := 9) (by omega) k).ge⟩
theorem engine_valid : (engine κ lever brief).Valid where
  bits := Shares.Witness.first_bit
  nodes c := (Shares.Witness.exists_node c).choose_spec
  cut := cut_onto brief
  weights _ _ c d h _ := by
    have e (v : c.V) : (engine κ lever brief).emb c ((engine κ lever brief).up c v) = algebraMap c.V (K c) v :=
      RingHom.congr_fun (RingHom.ext_zmod (((engine κ lever brief).emb c).comp _) _) v
    simp only [e]
    exact (byPairs design).sound c d h
  joined := nofun
  folds := nofun
  tops _ _ k _ h _ := ⟨panel_met κ lever brief h k, nofun⟩
  lows O k h := ⟨panel_met κ lever brief h k, fun _ S _ c => by
    cases lever
    · rwa [if_neg fun p => nomatch p.2 rfl] at c
    · rw [if_pos ⟨trivial, fun _ => rfl⟩] at c
      exact .inr (by change 25 < #S + Fintype.card (Fin 9) at c; rw [Fintype.card_fin] at c; omega)⟩
  bands _ _ _ h := panel_met κ lever brief h _
  releases _ _ h := panel_met κ lever brief h _
  packs _ _ h := ⟨engine_spare κ lever brief, h.1⟩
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
theorem engine_sized : (engine κ lever brief).Sized where
  two := (card_K .two).ge
  short := card_K .short
  long := card_K .long
  digest := by change Fintype.card (Fin 512 → ZMod 2) = _; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  mac := by change Fintype.card (Fin 256 → ZMod 2) = _; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  most := le_rfl
theorem card_kept (c : Rg) : Fintype.card ((engine κ lever brief).Vd c) = c.size ^ kept brief c := by
  change Fintype.card (Fin (kept brief c) → ZMod c.size) = _
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
/-- **The engine fits** each corrupt set within a set of eight, with whole and with short verdicts. -/
theorem engine_fits : (engine κ lever brief).Fits κ.C (Engine.least brief) :=
  ⟨profile_valid lever, engine_valid .., κ.within, by cases brief <;> norm_num [Engine.least], fun c => by
    rw [card_kept]
    cases brief <;> cases c <;> norm_num [Engine.least, kept]⟩
theorem wide : Approving (profile lever) 17 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ExactSeeds.Proof.designDelta.2.trans_lt (by norm_num), rfl, rfl, rfl, rfl⟩
theorem runs_met : RunsMet (engine κ lever brief) κ.C lever brief where
  fits := engine_fits ..
  sized := engine_sized ..
  levels := ⟨le_rfl, fun one => by cases one; exacts [(le_rfl : 4 ≤ 4), (by decide : 3 ≤ 4)]⟩
  slots := ⟨Fintype.card_fin 9, fun _ => trivial, rfl, covers_nonempty⟩
  packs _ _ := Iff.rfl
  short h := by subst h; exact ⟨card_kept .., card_kept .., card_kept ..⟩

variable (A : Mat)
/-- The set-up at a matrix. -/
def setup : Setup (profile lever) (engine κ lever brief) where
  D := Full.design κ A
  X := Full.profile κ A lever
  π := Full.picker κ A lever
  online _ := some univ
  holder := .refl _
  slot := .refl _
  bits := .refl _
  digest := .refl _
  keyed := keyed lever
theorem setup_fits : (setup κ lever brief A).Fits A κ.C (Engine.least brief) where
  design := Full.design_ok ..
  matrix := rfl
  slots := rfl
  sets := ⟨rfl, (map_refl (s := κ.C)).symm, (map_refl (s := κ.plus.1)).symm⟩
  points _ := ⟨rfl, rfl, rfl⟩
  stands _ := ⟨rfl, rfl, rfl⟩
  rings := ⟨(by decide : 2 ≤ 26), ⟨.two, mem_univ _⟩, Subset.rfl, (engine_fits κ lever brief).size.1,
    fun c hc => (least_le brief).trans (Full.least κ A lever c hc)⟩
  programs x z h :=
    let ⟨a, b, c, d⟩ := (Full.serves κ A lever).2.2.2 x z h
    ⟨a, b, c, d, by cases h; exact ⟨Full.linked .., rfl⟩⟩
theorem order_eq {x y} (h : (setup κ lever brief A).order x = some y) : ∃ b rid, y = Full.order κ A lever b rid 0 := by
  obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, rid, -, get⟩ := Full.get_parse κ A lever hz
  exact ⟨b, rid, Option.some.inj (hy.symm.trans get)⟩
theorem order_first (ν) : (setup κ lever brief A).order (ν, none) = some (Full.order κ A lever false 0 0) :=
  Full.get_order κ A lever false 0 fun _ => rfl
theorem order_second (ν rid g) : (setup κ lever brief A).order (ν, some (rid, g)) = some (Full.order κ A lever true rid 0) :=
  Full.get_order κ A lever true rid nofun
/-- The rule for slots, which spreads `x` and `y` under lever (b) only. -/
@[reducible] def pattern : (Full.design κ A).Pattern := Full.ruled κ A lever
theorem table (b rid) : (Full.order κ A lever b rid 0).Table (pattern κ lever A) (Full.circuit κ A).node := Full.table κ A lever b rid 0
theorem key_row : (setup κ lever brief A).KeyRow (pattern κ lever A) where
  short _ := ⟨fun _ => trivial, fun _ => trivial⟩
  long := ⟨fun _ => .inl rfl, fun _ => .inl rfl⟩
  spread z h := by
    obtain ⟨l, e⟩ := Option.ite_none_right_eq_some.1 h
    cases e
    exact ⟨fun k _ e => .inr ⟨l, k, e, rfl⟩, fun i _ e => .inr ⟨l, i, e, rfl⟩⟩
  lever := ⟨fun h => (if_pos (h.elim id fun ⟨_, p⟩ => p.2 rfl)).trans_ne nofun, fun _ p => p.2 rfl, fun _ p => p.1⟩

/-- Each list of attempts and gates of the first batch has slots that pass the test on sharings of a party that holds its outputs. -/
theorem admits_first (ν) {req : BatchReq 25} (e : req.attempts = (List.range 36).map fun i => ((0, i), (0, i))) (run rid)
    (o : (setup κ lever brief A).E.Result) (held : ∀ s z, (program (Full.order κ A lever false 0 0)).out s z ≠ none → o.held s z ≠ none)
    (r : RunReq 25) (within : ∀ a ∈ r.attempts ++ r.gates, a.1 = 0 ∧ a.2 < 36) :
    ∃ l, Setup.Admits [(⟨(ν, none), run, rid, req, some o⟩ : (setup κ lever brief A).Book)] r l := by
  have passed {x : Name} (z : x.1 = 0) {Here} (h : Here (Full.order κ A lever false 0 0)) : Setup.Passed (J := setup κ lever brief A)
      (pattern κ lever A) (Full.circuit κ A).node [⟨(ν, none), run, rid, req, some o⟩] x Here :=
    ⟨⟨(ν, none), run, rid, req, some o⟩, by rw [z]; rfl, o, rfl, Full.order κ A lever false 0 0, order_first κ lever brief A ν,
      Full.order_ok κ A lever false 0 0, table κ lever A false 0, held, h⟩
  have part (fresh : Bool) {i : ℕ} (hi : i < 36) (t : Fin 768) (ht : fresh → t.val < 512) :
      o.held .large (.part fresh ⟨i, show _ < 55575 by omega⟩ t, slot (i + 0)) ≠ none := by
    refine held _ _ ?_
    refine ((Prep.Proof.sharings _ _ (Full.order κ A lever false 0 0) .large _ _).1.2 ⟨.inl rfl, ?_⟩)
    cases fresh
    · exact (if_pos hi).trans_ne nofun
    · exact (if_pos ⟨hi, ht rfl⟩).trans_ne nofun
  refine (Joined.Proof.admitted _ _ (setup κ lever brief A) (pattern κ lever A) (Full.circuit κ A).node _ r (engine_valid ..) rfl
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
      rw [dif_pos (show x.2 < (setup κ lever brief A).D.n from show _ < 55575 by omega), dif_pos (show i.val < 768 by omega)]
      rfl
variable (msg : Bytes)
/-- The request for a run on the 36 attempts and gates of the first batch, with all holders online and 17 approvers. -/
def asked : RunReq 25 := ⟨msg, univ, {j | j.val < 17}, (List.range 36).map (0, ·), (List.range 36).map (0, ·), false⟩
/-- A result that holds the outputs of the first batch and no others. -/
def exact : (setup κ lever brief A).E.Result :=
  ⟨Classical.arbitrary _, 0, fun s z => ((program (Full.order κ A lever false 0 0)).out s z).map fun _ => ⟨none, 0, none⟩⟩
theorem exists_plan : ∃ l, Admits [(⟨(0, none), 0, Classical.arbitrary _, Full.request false, some (exact κ lever brief A)⟩ :
    (setup κ lever brief A).Book)] (asked msg) l :=
  admits_first κ lever brief A 0 rfl 0 _ _ (fun _ _ h => by simpa [exact] using h) _ fun a ha => by
    simp only [asked, List.mem_append, List.mem_map, List.mem_range, or_self] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    exact ⟨rfl, hi⟩
/-- A session on the first request, in slots that the parties hold. -/
def session : (setup κ lever brief A).Session where
  table := Classical.arbitrary _
  streams := Classical.arbitrary _
  key := 0
  y := Full.order κ A lever false 0 0
  name ν := (ν, none)
  write := (Full.plan κ A lever (Classical.arbitrary _) 0).write
  back := (Full.plan κ A lever (Classical.arbitrary _) 0).back
  O := univ
  S := {j | j.val < 17}
  msg := msg
  plan := (exists_plan κ lever brief A msg).choose
theorem read_write (P r) (m : (Full.design κ A).setting.Msg) :
    (Full.profile κ A lever).read P r (Fintype.equivFin (Full.design κ A).setting.Msg m : ℕ) = some m := by
  have key {α : Type} [Fintype α] (a : α) : (if h : (Fintype.equivFin α a : ℕ) < Fintype.card α then
      some ((Fintype.equivFin α).symm ⟨_, h⟩) else none) = some a := (dif_pos (Fin.is_lt _)).trans (by simp)
  dsimp only [Full.profile]
  exact key m
/-- **The session fits** as if no holder were corrupt. -/
theorem session_fits : (session κ lever brief A msg).Fits ∅ 36 := by
  have all : (setup κ lever brief A).preparers (session κ lever brief A msg).y = univ := filter_true_of_mem fun _ _ => mem_univ _
  refine ⟨fun ν => ⟨_, rfl, fun _ _ => rfl, Full.get_order κ A lever false 0 fun _ => rfl, rfl⟩, fun r m _ _ _ => ?_,
    (Full.plan_fits κ A lever (Classical.arbitrary _) 0).back, fun c w t need => ?_, disjoint_empty_right _, ?_, ⟨rfl, le_rfl, le_rfl⟩,
    (by decide : 0 < 36), le_rfl, (by norm_num : 36 ≤ 2 ^ 16), le_rfl⟩
  · exact read_write κ lever A _ r m
  · have held := (exists_plan κ lever brief A msg).choose_spec c w t need
    unfold Setup.Holds at held
    rcases e : Wire.batch c w with _ | b <;> rw [e] at held
    · exact (if_pos rfl).mpr held
    obtain ⟨B, hB, o, ho, z, hz, some⟩ := held
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hB)
    cases ho
    exact (if_neg nofun).mpr ⟨z, hz, fun n => some (congrArg (Option.map _) n)⟩
  · rw [all]
    exact ⟨Fintype.card_fin 25, Subset.rfl, Fintype.card_fin 25, subset_univ _,
      (by decide : #({j | j.val < 17} : Finset (Fin 25)) = 17)⟩

theorem short_wide {G : Engine (profile lever)} {J : Setup (profile lever) G} (y : J.D.Order) (B : Batch.Program 25) (r : BatchReq 25)
    (h : ((Batch.openings B r).toOuterMeasure {o | ¬ ∀ i < 36, o.Gives B 0 r .low i}).toReal ≤ 90 / 2 ^ 70)
    (eB : J.D.batch = B) (er : y.r = r) : Setup.short y 36 ≤ 90 / 2 ^ 70 := (short_eq y 36 eB er).trans_le h
theorem short_le : Setup.short (session κ lever brief A msg).y 36 ≤ 90 / 2 ^ 70 := short_wide lever _ _ _ (short_full κ A) rfl rfl
/-- **The set-up meets all premises** at each matrix. -/
theorem setup_met : (setup κ lever brief A).Met A κ.C lever brief where
  fits := ⟨setup_fits .., Prep.Proof.deals _ _ (Full.design_ok ..)⟩
  rings := ⟨Full.setting_paired .., Full.rings .., (by decide : 26 ≤ 2 ^ 32)⟩
  size := ⟨Full.places_le .., le_rfl, fun _ _ h => by cases h; exact ⟨(Full.last_eq ..).le, fun _ f => f rfl⟩⟩
  pool := ⟨(.low, false), fun x y h => by
    obtain ⟨b, rid, rfl⟩ := order_eq κ lever brief A h
    exact ⟨by cases b; exacts [(le_rfl : 81 * 95 ≤ 7695), (by decide : 81 * 74 ≤ 7695)], fun u e => by simp [setup, Full.paired, e]⟩⟩
  opens x y h := by
    obtain ⟨b, rid, rfl⟩ := order_eq κ lever brief A h
    exact Full.opens_le κ A lever b rid
  family B := by rw [show B.map (setup κ lever brief A).holder.toEmbedding = B from map_refl]; rfl
  table := by
    let d := Full.drops κ A
    let k := (Full.circuit κ A).keeps
    refine ⟨pattern κ lever A, (Full.circuit κ A).node, ⟨d.1, d.2, d.3, d.4⟩, ⟨k.1, k.2, k.3, k.4⟩, key_row .., nofun, ?_,
      fun s => (congrArg card (filter_congr_decidable ..)).ge.trans
        (((Full.circuit κ A).small s).1.trans (by decide : 1803711 ≤ 2 ^ 21)), fun x y h => ?_⟩
    · cases lever
      exacts [⟨fun h => (h rfl).elim, nofun⟩, ⟨fun _ => rfl, fun _ => nofun⟩]
    · obtain ⟨b, rid, rfl⟩ := order_eq κ lever brief A h
      exact ⟨table .., by cases b <;> rfl⟩
  key h w t k := by
    subst h
    cases w <;> first | exact k.elim | exact k.resolve_right fun c => nomatch c.1
  memory h x y e := by
    subst h
    obtain ⟨b, rid, rfl⟩ := order_eq κ false brief A e
    refine ⟨fun _ _ c => Bool.noConfusion c.1, fun o s s' n a a' => ?_⟩
    rcases o with _ | _ | _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ | _
    · exact (a.resolve_right fun c => nomatch c.1).trans (a'.resolve_right fun c => nomatch c.1).symm
    · exact Eq.trans a (Eq.symm a')
    · exact (n _ _ rfl).elim
    all_goals first | exact Eq.trans a (Eq.symm a') | exact nomatch a.1
  session msg := ⟨session κ lever brief A msg, rfl, session_fits .., short_le ..⟩
  admits := by
    obtain ⟨req, e, a⟩ : ∃ req, (setup κ lever brief A).request (0, none) 0 (fun _ => none) = some req ∧
        req.attempts = (List.range 36).map fun i => ((0, i), (0, i)) := by
      unfold Setup.request
      rw [order_first]
      exact ⟨_, rfl, rfl⟩
    exact ⟨(0, none), _, order_first .., req, e, le_rfl, admits_first κ lever brief A 0 a⟩
  carries := ⟨(0, some (0, 0)), _, order_second .., fun p hp => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    exact one_ne_zero⟩
variable (again : Bool) (expandA : Rho → Mat)
/-- Key generation and batches among the 25 holders. -/
def suite : Suite (profile lever) (engine κ lever brief) where
  K := Prep.Key.Wide.design κ expandA again
  X := Prep.Key.Wide.profile κ expandA again (given lever)
  π := Prep.Key.Wide.picker κ expandA again (given lever)
  holder := .refl _
  slot := .refl _
  J := setup κ lever brief
  keyed := keyed lever
theorem suite_fits : (suite κ lever brief again expandA).Fits expandA κ.C (Engine.least brief) where
  design := Prep.Key.Wide.design_ok ..
  matrix := rfl
  sets := ⟨rfl, (map_refl (s := κ.C)).symm, (map_refl (s := κ.plus.1)).symm⟩
  points _ := ⟨rfl, rfl⟩
  stands _ := ⟨rfl, rfl⟩
  keyed := ⟨fun _ => rfl, fun x z h c w s k o a => by
    cases h
    refine Prep.Key.Wide.out_ne κ expandA again (given lever) ?_ ⟨c, w, rfl, a, k⟩
    cases c
    exacts [by cases w <;> exact k.elim, nofun, nofun]⟩
  rings := ⟨(by decide : 2 ≤ 25), ⟨.two, mem_univ _⟩, Subset.rfl, (engine_fits κ lever brief).size.1, fun c hc => (least_le brief).trans
    (SeedEngine.Proof.least_paired (Prep.Key.Wide.paired κ expandA again) (Prep.Key.Wide.rings κ expandA again (given lever)) c hc)⟩
  programs x z h :=
    let ⟨a, b, c, d⟩ := (Prep.Key.Wide.serves κ expandA again (given lever)).each x z h
    ⟨a, b, c, d, by cases h; exact ⟨rfl, rfl⟩⟩
/-- **The suite meets all premises.** -/
theorem suite_met : (suite κ lever brief again expandA).Met expandA κ.C lever brief again where
  fits := suite_fits ..
  rings := ⟨Prep.Key.Wide.paired .., Prep.Key.Wide.rings .., (by decide : 25 ≤ 2 ^ 32)⟩
  counts := ⟨rfl, rfl, rfl, (Prep.Key.Wide.places_le κ expandA again).trans (by decide)⟩
  inputs := ⟨fun ν => ⟨ν, _, rfl, rfl⟩, fun x z h => by
    cases h
    exact ⟨Prep.Key.Wide.last_le .., fun _ f => f rfl, fun _ => Prep.Key.Framed.framed_packed _ _ _⟩⟩
  plan := ⟨_, Prep.Key.Wide.plan_fits κ expandA again (given lever)⟩
  family := ⟨fun B => by rw [show B.map (suite κ lever brief again expandA).holder.toEmbedding = B from map_refl]; rfl, fun A B => by
    rw [show B.map (((suite κ lever brief again expandA).J A).holder.symm.trans
      (suite κ lever brief again expandA).holder).toEmbedding = B from map_refl]
    rfl⟩
  batches := setup_met κ lever brief

theorem levels_le (one : Bool) : (engine κ lever brief).levels one ≤ 4 := by
  cases one
  exacts [(le_rfl : 4 ≤ 4), (by decide : 3 ≤ 4)]
theorem calls_le : calls (session κ lever brief A msg) 4 ≤ 2 ^ 64 := by
  have := Full.last_eq κ A lever false 0 0
  change ((program (Full.order κ A lever false 0 0)).last + 16 + 36 * (4 + 7)) * (25 + 1) ≤ _
  omega
theorem runs_node : (engine κ lever brief).nodeChance ≤ 1 / 2 ^ 240 := by
  have two : Fintype.card ((engine κ lever brief).K .two) = 2 ^ 256 := Shares.Witness.card_K .two
  rw [Engine.nodeChance, two, (engine_sized κ lever brief).short, show (engine κ lever brief).deep = 4 from rfl]
  norm_num
/-- At counts up to `2⁶⁴`, the loss of the session is under `2⁻⁸⁵` with short verdicts, and under `2⁻¹¹⁹` with whole ones. -/
theorem loss_lt {m : ℕ} (hm : m ≤ 2 ^ 64) : (session κ lever brief A msg).loss (flat m) 36 (Engine.least brief) < 2 * machinery brief := by
  have cap : (flat m).Capped (setup κ lever brief A) brief := by
    refine ⟨(Full.bound_small κ A lever _ ?_ ?_ ?_ ?_ ?_).1, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;>
      simp only [flat, Counts.runs, Engine.Counts.calls] <;> omega
  have h₁ := Joined.Proof.size _ _ _ 256 _ brief (Full.setting_paired κ A) (Full.rings κ A lever) Subset.rfl (engine_sized ..) cap
  have h₂ : 0 ≤ (engine κ lever brief).bound (flat m).runs (Engine.least brief) := by
    unfold Engine.bound Engine.perCall
    positivity
  have h₃ : (program (Full.order κ A lever false 0 0)).nodeChance.toReal ≤ 1 / 2 ^ 240 :=
    (ENNReal.toReal_mono (by finiteness) (Full.node_le κ A lever false 0)).trans_eq (by simp)
  have h₄ := mul_le_mul_of_nonneg_left (runs_node κ lever brief) (Nat.cast_nonneg (α := ℝ) 36)
  have h₅ : machinery brief + 1 / 2 ^ 240 + (36 : ℕ) * (1 / 2 ^ 240) < 2 * machinery brief := by cases brief <;> norm_num [machinery]
  exact (add_le_add (add_le_add ((le_add_of_nonneg_right h₂).trans h₁.le) h₃) h₄).trans_lt h₅
theorem approvingMet : ApprovingMet := by
  intro lever brief again
  refine ⟨profile lever, wide lever, fun expandA C few => ?_⟩
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 8) few (by decide : 8 ≤ Fintype.card (Fin 25))
  have runs := runs_met ⟨C, ⟨U, card⟩, sub⟩ lever brief
  have met := suite_met ⟨C, ⟨U, card⟩, sub⟩ lever brief again expandA
  have spare := (runs.fits.engine.packs .two (.top 0 0) ((runs.packs ..).2 ⟨rfl, nofun⟩)).1
  refine ⟨_, _, runs, met, Joined.Witness.setUpServes _ _ _ (by decide : 8 + 2 ≤ 25) (by decide : 25 ≤ 32) runs.sized.most met.fits.sets.1
    (fun A => (met.batches A).fits.1.sets.1) ?_ (fun A => ?_) (fun B b => ?_) met.family.1 met.family.2⟩
  · obtain ⟨x, z, e, -⟩ := met.inputs.1 (Classical.arbitrary _)
    exact ⟨x, e.trans_ne nofun⟩
  · obtain ⟨x, y, e, -⟩ := (met.batches A).carries
    exact ⟨x, fun k => by simp [Setup.order, k] at e⟩
  · rw [spare.keys B b, runs.slots.1]
    decide
theorem signsStock : SignsStock := fun lever brief => by
  refine ⟨profile lever, engine nobody lever brief, setup nobody lever brief, wide lever, runs_met .., fun A => ⟨setup_met .., fun msg =>
    ⟨session nobody lever brief A msg, rfl, session_fits .., fun rho s r k₁ k₂ u => ?_⟩⟩⟩
  refine (MeasureTheory.measure_mono fun H (slow : (session nobody lever brief A msg).delivers H ∅ (rho, A) s < 0.018) => ?_).trans
    (ExactSeeds.Proof.usualRate (rho, A) s msg k₁ k₂ u)
  have rate := Joined.Proof.releases H _ _ _ ∅ (rho, A) s (session nobody lever brief A msg) 36 _ _ _ (setup_fits ..)
    (engine_fits ..) (session_fits ..) k₁ k₂ (sign_keeps H _ _ (levels_le _ _ _)) (digest_fixedHash ..)
  refine ⟨_, digest_fixedHash .., ?_⟩
  have h₁ := short_le nobody lever brief A msg
  have h₂ := loss_lt nobody lever brief A msg (calls_le nobody lever brief A msg)
  have h₃ : 2 * machinery brief ≤ 1 / 2 ^ 30 := by clear * -; cases brief <;> norm_num [machinery]
  have d : (profile lever).σ.delta ≤ _ := design_delta.2
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg A
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg A
  have e : (0.018 + (0.195356 * (2 / 3 / 2 ^ 70) + 1 / 2 ^ 80 + 90 / 2 ^ 70 + 1 / 2 ^ 30) : ℝ) ≤ 0.019 := by norm_num
  rw [Regular] at r
  change Further.chance H A s _ - (_ + ExactSeeds.wide _ A) - _ - _ ≤ _ at rate
  refine lt_of_le_of_lt (sub_le_iff_le_add.1 (sub_le_iff_le_add.1 (sub_le_iff_le_add.1 rate))) ?_
  linarith
end ExactSeeds.SlotBatch.Witness.Join.Approvers
