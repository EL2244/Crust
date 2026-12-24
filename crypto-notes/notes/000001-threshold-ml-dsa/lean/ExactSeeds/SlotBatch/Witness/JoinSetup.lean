import ExactSeeds.SlotBatch.Witness.JoinEngine
import ExactSeeds.SlotBatch.Witness.Orders
import ExactSeeds.SlotBatch.Proof.Joined.Admitted
import ExactSeeds.SlotBatch.Proof.Prep.ComputedDeals
import ExactSeeds.Proof.Delta
/-! # Batches and runs on nine slots fit together -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Join
open Classical Finset Function Common Joined
open SlotRuns (Engine Rg Wire)
open Prep.Design (program outWire)
open scoped BigOperators

variable (κ : Eight) (lever brief : Bool)
/-- The key stands in all slots modulo `p` and in the first slot modulo `q`. Under lever (b) each polynomial modulo `q` also stands in the slots whose
ranges of places meet it. -/
def keyed : (c : Rg) → Wire c → Fin 9 → Prop
  | .short, .key₁ _, _ | .short, .key₂ _, _ => True
  | .long, .key₁ i, t => t = 0 ∨ lever ∧ ∃ i' : Fin (5 * 256), i.divNat = i'.divNat ∧ t = slot (9 * i' / 1280)
  | .long, .key₂ k, t => t = 0 ∨ lever ∧ ∃ k' : Fin (6 * 256), k.divNat = k'.divNat ∧ t = slot (9 * k' / 1536)
  | _, _, _ => False
theorem least_le : Engine.least brief ≤ q ^ 11 := by cases brief <;> norm_num [Engine.least]
theorem wide : Wide (profile lever) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ExactSeeds.Proof.designDelta.2.trans_lt (by norm_num), rfl, rfl, rfl, rfl⟩
theorem covers_nonempty : covers.Nonempty :=
  ⟨Iio 10, (mem_covers _).2 ⟨by decide, Iio 9, by decide, by decide, .inl (by decide)⟩⟩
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
end ExactSeeds.SlotBatch.Witness.Join
