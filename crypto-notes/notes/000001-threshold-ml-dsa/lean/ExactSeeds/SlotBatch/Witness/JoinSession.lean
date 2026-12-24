import ExactSeeds.SlotBatch.Witness.JoinSetup
import ExactSeeds.SlotBatch.Witness.Passes
/-! # A session of honest parties fits, and the set-up among 25 holders meets all premises -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Join
open Classical Finset Function Common Joined Setup
open SlotRuns (Engine Wire)
open Prep.Design (program)
open scoped BigOperators ENNReal

variable (κ : Eight) (lever brief : Bool) (A : Mat) (msg : Bytes)
/-- The request for a run on the 36 attempts and gates of the first batch, with all holders online and nine approvers. -/
def asked : RunReq 25 := ⟨msg, univ, {j | j.val < 9}, (List.range 36).map (0, ·), (List.range 36).map (0, ·), false⟩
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
  S := {j | j.val < 9}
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
      (by decide : #({j | j.val < 9} : Finset (Fin 25)) = 9)⟩

theorem short_of {N : ℕ} (B : Batch.Program N) (r : BatchReq N) {k : ℕ} (e : Batch.made r .low = k)
    (h : mean (Batch.openings B r) (fun o => ind (¬ ∀ P, ∀ i < Batch.made r P, o.Gives B 0 r P i)) ≤ 90 / 2 ^ 70) :
    ((Batch.openings B r).toOuterMeasure {o | ¬ ∀ i < k, o.Gives B 0 r .low i}).toReal ≤ 90 / 2 ^ 70 := by
  rw [← mean_ind]
  exact (ENNReal.toReal_mono (by finiteness) ((mean_ind_mono _ fun o _ ho all => ho fun i hi => all .low i (e ▸ hi)).trans h)).trans_eq
    (by simp)
theorem short_eq {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (y : J.D.Order) (k : ℕ) {B r} (eB : J.D.batch = B) (er : y.r = r) :
    Setup.short y k = ((Batch.openings B r).toOuterMeasure {o | ¬ ∀ i < k, o.Gives B 0 r .low i}).toReal := by
  subst eB er; rfl
theorem short_wide {G : Engine (profile lever)} {J : Setup (profile lever) G} (y : J.D.Order) (B : Batch.Program 25) (r : BatchReq 25)
    (h : ((Batch.openings B r).toOuterMeasure {o | ¬ ∀ i < 36, o.Gives B 0 r .low i}).toReal ≤ 90 / 2 ^ 70)
    (eB : J.D.batch = B) (er : y.r = r) : Setup.short y 36 ≤ 90 / 2 ^ 70 := (short_eq y 36 eB er).trans_le h
theorem short_full : ((Batch.openings (Full.design κ A).batch (Full.request false)).toOuterMeasure
    {o | ¬ ∀ i < 36, o.Gives (Full.design κ A).batch 0 (Full.request false) .low i}).toReal ≤ 90 / 2 ^ 70 :=
  short_of (N := 25) _ _ rfl (Full.gives κ A false)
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
theorem premisesMet : PremisesMet := fun lever brief => ⟨profile lever, wide lever, fun C few => by
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 8) few (by decide : 8 ≤ Fintype.card (Fin 25))
  exact ⟨_, setup ⟨C, ⟨U, card⟩, sub⟩ lever brief, runs_met .., setup_met _ lever brief⟩⟩
end ExactSeeds.SlotBatch.Witness.Join
