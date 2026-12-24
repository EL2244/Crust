import ExactSeeds.SlotBatch.Witness.JoinFewer
import ExactSeeds.SlotBatch.Witness.JoinSigns
import ExactSeeds.SlotBatch.Witness.JoinMet
import ExactSeeds.SlotBatch.Witness.JoinServes
/-! # The premises can be met, and a signature comes out, with 17 of 25 holders online -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Fewer
open Classical Finset Function Common Joined Setup Module
open SlotRuns (Engine Rg Wire Place)
open Shares.Witness (K degree node byPairs blocks lay panel first embE card_K panel_subset card_panel)
open Prep.Design (program outWire)
open Join (cut cut_onto rank rank_lt rank_inj lanes lanes_pos)
open Join (flat calls sign_keeps nobody exists_regular rate_ge)
open Prep.Key
open ExactSeeds.Proof (digest_fixedHash)
open scoped BigOperators ENNReal

variable (κ : Eight) (brief : Bool) (A : Mat) (msg : Bytes)
/-- The request for a run on the 36 attempts and gates of the first batch, with 17 holders online and nine approvers. -/
def asked : RunReq 25 := ⟨msg, {j | j.val < 17}, {j | j.val < 9}, (List.range 36).map (0, ·), (List.range 36).map (0, ·), false⟩
/-- A result that holds the outputs of the first batch and no others. -/
def exact : (setup κ brief A).E.Result :=
  ⟨Classical.arbitrary _, 0, fun s z => ((program (Full.order κ A false false 0 0)).out s z).map fun _ => ⟨none, 0, none⟩⟩
theorem exists_plan : ∃ l, Admits [(⟨(0, none), 0, Classical.arbitrary _, Full.request false, some (exact κ brief A)⟩ :
    (setup κ brief A).Book)] (asked msg) l :=
  admits_first κ brief A 0 rfl 0 _ _ (fun _ _ h => by simpa [exact] using h) _ fun a ha => by
    simp only [asked, List.mem_append, List.mem_map, List.mem_range, or_self] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    exact ⟨rfl, hi⟩
/-- A session on the first request, in slots that the parties hold. -/
def session : (setup κ brief A).Session where
  table := Classical.arbitrary _
  streams := Classical.arbitrary _
  key := 0
  y := Full.order κ A false false 0 0
  name ν := (ν, none)
  write := (Full.plan κ A false (Classical.arbitrary _) 0).write
  back := (Full.plan κ A false (Classical.arbitrary _) 0).back
  O := {j | j.val < 17}
  S := {j | j.val < 9}
  msg := msg
  plan := (exists_plan κ brief A msg).choose
/-- **The session fits** as if no holder were corrupt. -/
theorem session_fits : (session κ brief A msg).Fits ∅ 36 := by
  have all : (setup κ brief A).preparers (session κ brief A msg).y = univ := filter_true_of_mem fun _ _ => mem_univ _
  refine ⟨fun ν => ⟨_, rfl, fun _ _ => rfl, Full.get_order κ A false false 0 fun _ => rfl, rfl⟩, fun r m _ _ _ => ?_,
    (Full.plan_fits κ A false (Classical.arbitrary _) 0).back, fun c w t need => ?_, disjoint_empty_right _, ?_, ⟨rfl, le_rfl, le_rfl⟩,
    (by decide : 0 < 36), le_rfl, (by norm_num : 36 ≤ 2 ^ 16), le_rfl⟩
  · exact Join.read_write κ false A _ r m
  · have held := (exists_plan κ brief A msg).choose_spec c w t need
    unfold Setup.Holds at held
    rcases e : Wire.batch c w with _ | b <;> rw [e] at held
    · exact (if_pos rfl).mpr held
    obtain ⟨B, hB, o, ho, z, hz, some⟩ := held
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hB)
    cases ho
    exact (if_neg nofun).mpr ⟨z, hz, fun n => some (congrArg (Option.map _) n)⟩
  · rw [all]
    exact ⟨Fintype.card_fin 25, subset_univ _, (by decide : #({j | j.val < 17} : Finset (Fin 25)) = 17),
      (by decide : ({j | j.val < 9} : Finset (Fin 25)) ⊆ ({j | j.val < 17} : Finset (Fin 25))),
      (by decide : #({j | j.val < 9} : Finset (Fin 25)) = 9)⟩

theorem short_wide {G : Engine profile} {J : Setup profile G} (y : J.D.Order) (B : Batch.Program 25) (r : BatchReq 25)
    (h : ((Batch.openings B r).toOuterMeasure {o | ¬ ∀ i < 36, o.Gives B 0 r .low i}).toReal ≤ 90 / 2 ^ 70)
    (eB : J.D.batch = B) (er : y.r = r) : Setup.short y 36 ≤ 90 / 2 ^ 70 := (Join.short_eq y 36 eB er).trans_le h
theorem short_le : Setup.short (session κ brief A msg).y 36 ≤ 90 / 2 ^ 70 := short_wide _ _ _ (Join.short_full κ A) rfl rfl
/-- **The set-up meets all premises** at each matrix. -/
theorem setup_met : (setup κ brief A).Met A κ.C false brief where
  fits := ⟨setup_fits .., Prep.Proof.deals _ _ (Full.design_ok ..)⟩
  rings := ⟨Full.setting_paired .., Full.rings .., (by decide : 26 ≤ 2 ^ 32)⟩
  size := ⟨Full.places_le .., le_rfl, fun _ _ h => by cases h; exact ⟨(Full.last_eq ..).le, fun _ f => f rfl⟩⟩
  pool := ⟨(.low, false), fun x y h => by
    obtain ⟨b, rid, rfl⟩ := order_eq κ brief A h
    exact ⟨by cases b; exacts [(le_rfl : 81 * 95 ≤ 7695), (by decide : 81 * 74 ≤ 7695)], fun u e => by simp [setup, Full.paired, e]⟩⟩
  opens x y h := by
    obtain ⟨b, rid, rfl⟩ := order_eq κ brief A h
    exact Full.opens_le κ A false b rid
  family B := by rw [show B.map (setup κ brief A).holder.toEmbedding = B from map_refl]; rfl
  table := by
    let d := Full.drops κ A
    let k := (Full.circuit κ A).keeps
    refine ⟨Join.pattern κ false A, (Full.circuit κ A).node, ⟨d.1, d.2, d.3, d.4⟩, ⟨k.1, k.2, k.3, k.4⟩, key_row .., nofun, ?_,
      fun s => (congrArg card (filter_congr_decidable ..)).ge.trans
        (((Full.circuit κ A).small s).1.trans (by decide : 1803711 ≤ 2 ^ 21)), fun x y h => ?_⟩
    · exact ⟨fun h => (h rfl).elim, nofun⟩
    · obtain ⟨b, rid, rfl⟩ := order_eq κ brief A h
      exact ⟨Join.table .., by cases b <;> rfl⟩
  key _ w t k := by
    cases w <;> first | exact k.elim | exact k.resolve_right fun c => nomatch c.1
  memory _ x y e := by
    obtain ⟨b, rid, rfl⟩ := order_eq κ brief A e
    refine ⟨fun _ _ c => Bool.noConfusion c.1, fun o s s' n a a' => ?_⟩
    rcases o with _ | _ | _ | ⟨⟨_, _⟩, _⟩ | _ | _ | _ | _
    · exact (a.resolve_right fun c => nomatch c.1).trans (a'.resolve_right fun c => nomatch c.1).symm
    · exact Eq.trans a (Eq.symm a')
    · exact (n _ _ rfl).elim
    all_goals first | exact Eq.trans a (Eq.symm a') | exact nomatch a.1
  session msg := ⟨session κ brief A msg, rfl, session_fits .., short_le ..⟩
  admits := by
    obtain ⟨req, e, a⟩ : ∃ req, (setup κ brief A).request (0, none) 0 (fun _ => none) = some req ∧
        req.attempts = (List.range 36).map fun i => ((0, i), (0, i)) := by
      unfold Setup.request
      rw [order_first]
      exact ⟨_, rfl, rfl⟩
    exact ⟨(0, none), _, order_first .., req, e, le_rfl, admits_first κ brief A 0 a⟩
  carries := ⟨(0, some (0, 0)), _, order_second .., fun p hp => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    exact one_ne_zero⟩
theorem levels_le (one : Bool) : (engine κ brief).levels one ≤ 4 := by
  cases one
  exacts [(le_rfl : 4 ≤ 4), (by decide : 3 ≤ 4)]
theorem calls_le : calls (session κ brief A msg) 4 ≤ 2 ^ 64 := by
  have := Full.last_eq κ A false false 0 0
  change ((program (Full.order κ A false false 0 0)).last + 16 + 36 * (4 + 7)) * (25 + 1) ≤ _
  omega
theorem runs_node : (engine κ brief).nodeChance ≤ 1 / 2 ^ 240 := by
  have two : Fintype.card ((engine κ brief).K .two) = 2 ^ 256 := Shares.Witness.card_K .two
  rw [Engine.nodeChance, two, (engine_sized κ brief).short, show (engine κ brief).deep = 4 from rfl]
  norm_num
/-- At counts up to `2⁶⁴`, the loss of the session is under `2⁻⁸⁵` with short verdicts, and under `2⁻¹¹⁹` with whole ones. -/
theorem loss_lt {m : ℕ} (hm : m ≤ 2 ^ 64) : (session κ brief A msg).loss (flat m) 36 (Engine.least brief) < 2 * machinery brief := by
  have cap : (flat m).Capped (setup κ brief A) brief := by
    refine ⟨(Full.bound_small κ A false _ ?_ ?_ ?_ ?_ ?_).1, ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩ <;>
      simp only [flat, Counts.runs, Engine.Counts.calls] <;> omega
  have h₁ := Joined.Proof.size _ _ _ 256 _ brief (Full.setting_paired κ A) (Full.rings κ A false) Subset.rfl (engine_sized ..) cap
  have h₂ : 0 ≤ (engine κ brief).bound (flat m).runs (Engine.least brief) := by
    unfold Engine.bound Engine.perCall
    positivity
  have h₃ : (program (Full.order κ A false false 0 0)).nodeChance.toReal ≤ 1 / 2 ^ 240 :=
    (ENNReal.toReal_mono (by finiteness) (Full.node_le κ A false false 0)).trans_eq (by simp)
  have h₄ := mul_le_mul_of_nonneg_left (runs_node κ brief) (Nat.cast_nonneg (α := ℝ) 36)
  have h₅ : machinery brief + 1 / 2 ^ 240 + (36 : ℕ) * (1 / 2 ^ 240) < 2 * machinery brief := by cases brief <;> norm_num [machinery]
  exact (add_le_add (add_le_add ((le_add_of_nonneg_right h₂).trans h₁.le) h₃) h₄).trans_lt h₅
section Keys
variable (again : Bool) (expandA : Rho → Mat)
/-- Key generation and batches among the 25 holders. -/
def suite : Suite profile (engine κ brief) where
  K := Wide.design κ expandA again
  X := Wide.profile κ expandA again (Join.given false)
  π := Wide.picker κ expandA again (Join.given false)
  holder := .refl _
  slot := .refl _
  J := setup κ brief
  keyed := Join.keyed false
theorem suite_fits : (suite κ brief again expandA).Fits expandA κ.C (Engine.least brief) where
  design := Wide.design_ok ..
  matrix := rfl
  sets := ⟨rfl, (map_refl (s := κ.C)).symm, (map_refl (s := κ.plus.1)).symm⟩
  points _ := ⟨rfl, rfl⟩
  stands _ := ⟨rfl, rfl⟩
  keyed := ⟨fun _ => rfl, fun x z h c w s k o a => by
    cases h
    refine Wide.out_ne κ expandA again (Join.given false) ?_ ⟨c, w, rfl, a, k⟩
    cases c
    exacts [by cases w <;> exact k.elim, nofun, nofun]⟩
  rings := ⟨(by decide : 2 ≤ 25), ⟨.two, mem_univ _⟩, Subset.rfl, (engine_fits κ brief).size.1, fun c hc => (Join.least_le brief).trans
    (SeedEngine.Proof.least_paired (Wide.paired κ expandA again) (Wide.rings κ expandA again (Join.given false)) c hc)⟩
  programs x z h :=
    let ⟨a, b, c, d⟩ := (Wide.serves κ expandA again (Join.given false)).each x z h
    ⟨a, b, c, d, by cases h; exact ⟨rfl, rfl⟩⟩
/-- **The suite meets all premises.** -/
theorem suite_met : (suite κ brief again expandA).Met expandA κ.C false brief again where
  fits := suite_fits ..
  rings := ⟨Wide.paired .., Wide.rings .., (by decide : 25 ≤ 2 ^ 32)⟩
  counts := ⟨rfl, rfl, rfl, (Wide.places_le κ expandA again).trans (by decide)⟩
  inputs := ⟨fun ν => ⟨ν, _, rfl, rfl⟩, fun x z h => by
    cases h
    exact ⟨Wide.last_le .., fun _ f => f rfl, fun _ => Framed.framed_packed _ _ _⟩⟩
  plan := ⟨_, Wide.plan_fits κ expandA again (Join.given false)⟩
  family := ⟨fun B => by rw [show B.map (suite κ brief again expandA).holder.toEmbedding = B from map_refl]; rfl, fun A B => by
    rw [show B.map (((suite κ brief again expandA).J A).holder.symm.trans
      (suite κ brief again expandA).holder).toEmbedding = B from map_refl]
    rfl⟩
  batches := setup_met κ brief

end Keys

/-- The profile among 25 holders with 17 online, and an engine of runs on nine slots. It folds, it packs nothing, and under `brief` its
verdicts are short. -/
def Few (Γ : Profile) (G : Engine Γ) (C : Finset G.H) (brief : Bool) : Prop :=
  (Γ.N = 25 ∧ Γ.M = 25 ∧ Γ.T = 17 ∧ Γ.f = 8 ∧ Γ.approvers = 9) ∧ Γ.σ = design ∧ Γ.fixed = false ∧ Γ.fast = false ∧ Γ.carry = true ∧
  G.Fits C (Engine.least brief) ∧ G.Sized ∧ G.kappa = 9 ∧ G.deep ≤ 4 ∧ (∀ one, G.levels one ≤ 4) ∧ (∀ L, G.admits L) ∧
  (∀ c x, ¬ G.packs c x) ∧
  (brief → Fintype.card (G.Vd .two) = 2 ^ 160 ∧ Fintype.card (G.Vd .short) = 1021 ^ 16 ∧ Fintype.card (G.Vd .long) = q ^ 7)
theorem few : Few profile (engine κ brief) κ.C brief :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, engine_fits .., engine_sized .., Fintype.card_fin 9, le_rfl, levels_le κ brief,
    fun _ => trivial, fun _ _ h => h, by
      rintro rfl
      simp only [card_kept]
      exact ⟨rfl, rfl, rfl⟩⟩
/-- **All premises on the whole protocol can be met with 17 of 25 holders online,** with whole and with short verdicts, in both ways to give out
the key, for each function in place of ExpandA and each corrupt set. No run of the whole game is shown. -/
theorem whole_met (brief again : Bool) (expandA : Rho → Mat) (C : Finset (Fin 25)) (h : #C ≤ 8) :
    ∃ (G : Engine profile) (S : Suite profile G), Few profile G C brief ∧ S.Met expandA C false brief again ∧ S.Served := by
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 8) h (by decide : 8 ≤ Fintype.card (Fin 25))
  have met := suite_met ⟨C, ⟨U, card⟩, sub⟩ brief again expandA
  exact ⟨_, _, few .., met, Joined.Witness.setUpServes _ _ _ (by decide) (by decide) le_rfl rfl (fun _ => rfl)
    ⟨fun _ => 0, nofun⟩
    (fun _ => ⟨(0, none), nofun⟩) (fun B b => ((mem_covers B).1 b).1 ▸ by decide) met.family.1 met.family.2⟩
/-- **A signature comes out.** All 25 holders are honest and prepare one batch of 36 attempts, and 17 of them run on it. At some matrix this
gives a signature with chance at least 0.176, for every hash and message and each short key with `s₁ = 0`. -/
theorem can_sign (brief : Bool) : ∃ (G : Engine profile) (A : Mat) (J : Setup profile G), Few profile G ∅ brief ∧ J.Met A ∅ false brief ∧
    ∀ msg, ∃ x : J.Session, x.msg = msg ∧ #x.O = 17 ∧ x.Fits ∅ 36 ∧
      ∀ (H : Bytes → Out) (rho : Rho) (s : Pair), s.1 = 0 → size s.2 ≤ 4 → 0.176 ≤ x.delivers H ∅ (rho, A) s := by
  obtain ⟨A, r⟩ := exists_regular
  refine ⟨engine nobody brief, A, setup nobody brief A, few .., setup_met .., fun msg =>
    ⟨session nobody brief A msg, rfl, (session_fits ..).sets.2.2.1, session_fits .., ?_⟩⟩
  rintro H rho ⟨_, s₂⟩ rfl k
  have rate := Joined.Proof.releases H _ _ _ ∅ (rho, A) (0, s₂) (session nobody brief A msg) 36 _ _ _ (setup_fits ..)
    (engine_fits ..) (session_fits ..) (by simp [size]) k (sign_keeps H _ _ (levels_le _ _)) (digest_fixedHash ..)
  exact (rate_ge r H _ k ((short_le ..).trans (by norm_num))
    ((loss_lt _ _ _ _ (calls_le ..)).le.trans (by cases brief <;> norm_num [machinery]))).trans rate
end ExactSeeds.SlotBatch.Witness.Fewer
