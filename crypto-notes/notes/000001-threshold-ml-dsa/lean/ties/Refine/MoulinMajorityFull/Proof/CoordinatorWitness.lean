import Refine.MoulinMajorityFull.Proof.CoordinatorCodedBase
import Refine.MoulinMajorityFull.Proof.CoordinatorCodedPlan
import Refine.MoulinMajorityFull.Proof.CoordinatorWitnessModel
import Refine.MoulinMajorityFull.Proof.CoordinatorWitnessSpec
open Refine.MoulinMajorityFull.Witness MoulinMajority
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Coordinator
namespace Wt
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Witness
open Moulin.Engine (nth)
variable {sd : Party three → Bytes} {mu : Finset (Party three)}

@[reducible] def ext : MoulinMajority.Rust.Ext := { toTables := tables, heldTimes := fun a b => ring.center (a * b), heldLeast := ring.center, calls := .of _ }
theorem held : ring.HeldLaws ext := .of_center _ (fun _ _ => rfl) fun _ => rfl
theorem valid_key (pk) : ext.valid pk = true ↔ kit.K.key pk := iff_of_true rfl trivial
theorem code_safe (n) (hn : n ≤ 1) : Goes tables (act sd mu) [] (drive ofResult (fun _ => code (X := ext) j1) (resumed kit.K) kit.K.key n)
    fun x _ => x ≠ .error .other := by
  refine goes_start _ (fun _ => code (X := ext) j1) _ _ _ ?_
  obtain ⟨P, eP, rP⟩ : ∃ P, (code (X := ext) j1).plan #(three.members 0) (three.threshold 0) 4 = .ok P ∧ (code (X := ext) j1).read 0 P = {} := by
    rw [card_zero]
    obtain ⟨a, ea, ha⟩ := Aeneas.Std.WP.spec_imp_exists (Cd.usizeOf_spec (x := 3) (by decide))
    obtain ⟨b, eb, hb⟩ := Aeneas.Std.WP.spec_imp_exists (Cd.usizeOf_spec (x := 4) (by decide))
    obtain ⟨_, e, P, rfl, -, r, -⟩ := Aeneas.Std.WP.spec_imp_exists (Plan.plan_meets.new three (partyAtPoint j1 0) a a b (by omega) le_rfl (by omega))
    exact ⟨(P, none), by simp only [code, show three.threshold 0 = 3 from rfl, ea, eb, Aeneas.Std.bind_tc_ok, e], r⟩
  rw [eP, Cd.ofResult_ok, pure_bind]
  refine (Safe.map _ ?_).goes _
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact safe_pure _
  erw [lifetime]
  refine (safe_game _).bind fun b => ?_
  unfold round
  refine (safe_result _).bind fun ⟨y, p'⟩ => ?_
  have p₀ (z) : ((code (X := ext) j1).read (act sd mu).key.committee P).pick (act sd mu).key.committee z = ({ allowed := (three.members 0).sort (· ≤ ·) }, some set₀) := by
    rw [show (act sd mu).key.committee = 0 from rfl, rP]; exact pick₀ z
  haveI : Nonempty (Search three) := ⟨textSearch⟩
  simp only [p₀, exists_const]
  split_ifs with c₁ c₂ c₃
  · have := c₂.2.1; rw [show (act sd mu).key.committee = 0 from rfl, card_zero] at this; omega
  · exact safe_broke
  swap; · exact safe_broke
  split
  swap; · exact safe_pure _
  refine (safe_result _).bind fun _ => safe_ite safe_broke ((safe_batch ..).bind fun ⟨y, s, r⟩ => ?_)
  have tail {g : Told → List (Party three) × Told} (p) : Safe tables (act sd mu) (do
      let p ← y.elim (pure p) fun y => ofResult ((code (X := ext) j1).note p y)
      let (p', l, r') ← lifetime ofResult (code (X := ext) j1) (resumed kit.K (act sd mu) (committee, report) 4) (act sd mu) (committee, report) 0 p
      pure (p', (y.map g).toList ++ l, r ++ r') : Host three (Lifetime three)) :=
    Safe.bind (by cases y; exacts [safe_pure _, safe_result _]) fun _ => Safe.bind (safe_pure _) fun _ => safe_pure _
  dsimp only
  split
  exacts [(safe_result _).bind tail, (safe_pure _).bind tail]
theorem met_of (h : CodedOnCode) (n) (hn : n ≤ 1) {good : (G : Setup) → Driven G → Prop}
    (m : Goes tables (act sd mu) [] (drive ofModel (model kit.K) (fun _ _ _ _ _ _ => throw Quit.broke) kit.K.key n)
      (Gives fun r l => good three r ∧ Tame tables key committee l)) : PlayMet n good := fun hw => by
  refine ⟨three, kit, ext, j1, Unit, ans tables (act sd mu), (), kit_ok, valid_key, held, ans_at _ _, ?_, fun e u => ?_⟩
  · have t := Holds.tracks (R := fun x => ∃ r, x.1 = .ok r ∧ good three r) (fun _ _ u ⟨z, m, b⟩ => ⟨z, u m, b⟩)
      (by rintro ⟨_, s⟩ l ⟨r, rfl, g, tm⟩; exact ⟨⟨r, rfl, g⟩, nofun, tm.clear.1⟩) (h three kit ext j1 kit_ok hw valid_key held n) (m _) []
    exact ((t.and (code_safe n hn _)).mono fun y _ u => u.1.resolve_right u.2).dist
  · obtain ⟨_, -, -, tm⟩ := (m _).logged e u
    exact tm.clear
end Wt
theorem kitMet : KitMet := ⟨_, kit, Wt.ext, j1, kit_ok, Wt.valid_key, Wt.held⟩
theorem startMet_of (h : CodedOnCode) : StartMet := Wt.met_of h 0 (by decide) (Wt.model_zero (sd := fun _ => []) (mu := ∅))
theorem silentMet_of (h : CodedOnCode) : SilentMet := Wt.met_of h 1 le_rfl (Wt.model_one (sd := fun _ => []))
theorem nameMet_of (h : CodedOnCode) : BlameMet := Wt.met_of h 1 le_rfl Wt.model_name
end Coordinator
end Refine.MoulinMajorityFull
