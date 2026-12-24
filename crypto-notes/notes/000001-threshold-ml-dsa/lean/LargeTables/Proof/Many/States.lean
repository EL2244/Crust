import LargeTables.Proof.Many.Simple
import LargeTables.Proof.Join.Mid.Pass

/-! # Passes, as changes of the three functionalities -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}

variable {X i} {s : F.Homes k} {f t w : F.setting.Func} {j : p.Party} {n : ℕ} {rid g : F.Dg} {B : F.setting.Record}
theorem given_congr {o : F.Order} {P} (h : X.program o = some P) (a : p.Party) (st) {held held' : F.Dg → F.setting.Outs}
    (e : ∀ g ∈ source o, held g = held' g) : P.given a st held = P.given a st held' := by
  funext ρ x
  unfold Program.given
  split
  · rfl
  · next c => rw [e _ (by rcases carried_of h c with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)]
  · rfl
theorem put_apply {γ : Type} (v : p.Party → ℕ → γ) (b : γ) (a : p.Party) (m : ℕ) :
    Setting.put (G := F.setting) v j n b a m = if a = j ∧ m = n then b else v a m := by
  simp only [Setting.put, update_apply]
  by_cases ha : a = j
  · subst ha; simp only [if_true, true_and, update_apply]
  · simp only [ha, if_false, false_and]
def mark (f : F.setting.Func) (j : p.Party) (n : ℕ) (g : F.Dg) : F.setting.Func := { f with passed := Setting.put (G := F.setting) f.passed j n (some g) }
def shut (f : F.setting.Func) (rid g : F.Dg) (B : F.setting.Record) (o : p.Party → F.setting.Outs) : F.setting.Func :=
  { f with records := update f.records rid (some { B with first := some g }), made := update f.made g (some o) }
theorem Inv.mark (I : Inv X s f) (h₁ : f.joined j n = some rid) (h₂ : f.records rid = some B) (h₃ : B.first = some g) : Inv X s (mark f j n g) := by
  refine { I with passed := fun a m g' e => ?_ }
  simp only [Many.mark, put_apply] at e
  split at e
  · next c => obtain ⟨rfl, rfl⟩ := c; cases e; exact ⟨rid, B, h₁, h₂, h₃⟩
  · exact I.passed a m g' e
theorem Copy.mark (c : Copy i s f t) : Copy i s (mark f j n g) (mark t j n g) := { c with passed := by simp only [Many.mark, c.passed] }
theorem Part.skip (c : Part i s f w) (h : ¬ Runs s f i j n) : Part i s (mark f j n g) w := by
  refine { c with passed := fun a m => ?_ }
  rw [c.passed]
  show _ = if Runs s f i a m then Setting.put (G := F.setting) f.passed j n (some g) a m else none
  rw [put_apply]
  split_ifs with h₁ h₂
  · exact absurd (h₂.1 ▸ h₂.2 ▸ h₁) h
  all_goals rfl
theorem Part.mark (c : Part i s f w) (h : Runs s f i j n) : Part i s (mark f j n g) (mark w j n g) := by
  refine { c with passed := fun a m => ?_ }
  show Setting.put (G := F.setting) w.passed j n (some g) a m = if Runs s f i a m then Setting.put (G := F.setting) f.passed j n (some g) a m else none
  rw [put_apply, put_apply, c.passed]
  split_ifs with h₁ h₂
  · rfl
  · exact absurd (h₁.1 ▸ h₁.2 ▸ h) h₂
  all_goals rfl
section Shut
variable (h₂ : f.records rid = some B) (h₃ : B.first = none) {o : p.Party → F.setting.Outs}
theorem shut_self : (shut f rid g B o).records rid = some { B with first := some g } := update_self rid _ f.records
include h₂
theorem shut_record {rid' B'} (e : (shut f rid g B o).records rid' = some B') :
    (rid' = rid ∧ B' = { B with first := some g }) ∨ (rid' ≠ rid ∧ f.records rid' = some B') := by
  by_cases h : rid' = rid
  · subst h; simp only [Many.shut, update_self] at e; exact .inl ⟨rfl, (Option.some.inj e).symm⟩
  · simp only [Many.shut, update_of_ne h] at e; exact .inr ⟨h, e⟩
theorem runs_shut {r a m} : Runs s (shut f rid g B o) r a m ↔ Runs s f r a m := by
  constructor
  · rintro ⟨d, D, y, e₁, e₂, e₃, e₄⟩
    rcases shut_record h₂ e₂ with ⟨rfl, rfl⟩ | ⟨-, e⟩
    exacts [⟨_, B, y, e₁, h₂, e₃, e₄⟩, ⟨d, D, y, e₁, e, e₃, e₄⟩]
  · rintro ⟨d, D, y, e₁, e₂, e₃, e₄⟩
    by_cases h : d = rid
    · subst h; cases h₂.symm.trans e₂; exact ⟨d, _, y, e₁, shut_self, e₃, e₄⟩
    · exact ⟨d, D, y, e₁, (update_of_ne h ..).trans e₂, e₃, e₄⟩
include h₃
theorem owned_shut {r g'} : Owned s (shut f rid g B o) r g' ↔ Owned s f r g' ∨ (g' = g ∧ ∃ y, B.x = .inl y ∧ s.owner y = some r) := by
  constructor
  · rintro ⟨d, D, y, e₂, e₃, e₄, e₅⟩
    rcases shut_record h₂ e₂ with ⟨rfl, rfl⟩ | ⟨-, e⟩
    exacts [.inr ⟨(Option.some.inj e₅).symm, y, e₃, e₄⟩, .inl ⟨d, D, y, e, e₃, e₄, e₅⟩]
  · rintro (⟨d, D, y, e₂, e₃, e₄, e₅⟩ | ⟨rfl, y, e₃, e₄⟩)
    · have h : d ≠ rid := by rintro rfl; cases h₂.symm.trans e₂; cases h₃.symm.trans e₅
      exact ⟨d, D, y, (update_of_ne h ..).trans e₂, e₃, e₄, e₅⟩
    · exact ⟨rid, _, y, shut_self, e₃, e₄, rfl⟩
theorem Inv.shut (I : Inv X s f) (h₄ : f.made g = none) : Inv X s (shut f rid g B o) := by
  have mono {g'} (h : f.made g' ≠ none) : (Many.shut f rid g B o).made g' ≠ none := by
    simp only [Many.shut]; rw [update_of_ne (by rintro rfl; exact h h₄)]; exact h
  have fresh {d D} (e : f.records d = some D) : D.first ≠ some g := fun c => by
    obtain ⟨-, -, -, -, -, -, n⟩ := I.record d D e
    exact (n g c).1 h₄
  refine { I with
    record := fun d D e => ?_, made := fun g' e => ?_, joined := fun a m d e => ?_, passed := fun a m g' e => ?_,
    runs := fun r a m e => (runs_shut h₂).2 (I.runs r a m e), stage := fun r a g' e => (owned_shut h₂ h₃).2 (.inl (I.stage r a g' e)) }
  · rcases shut_record h₂ e with ⟨rfl, rfl⟩ | ⟨hd, e'⟩
    · obtain ⟨y, r, a₁, a₂, a₃, a₄, -⟩ := I.record d B h₂
      refine ⟨y, r, a₁, a₂, a₃, fun g' e => (owned_shut h₂ h₃).2 (.inl (a₄ g' e)), fun g' e => ?_⟩
      cases e
      refine ⟨by simp only [Many.shut, update_self]; nofun, fun d' D' e₁ e₂ => ?_⟩
      rcases shut_record h₂ e₁ with ⟨c, -⟩ | ⟨-, c⟩
      exacts [c, absurd e₂ (fresh c)]
    · obtain ⟨y, r, a₁, a₂, a₃, a₄, a₅⟩ := I.record d D e'
      refine ⟨y, r, a₁, a₂, a₃, fun g' e => (owned_shut h₂ h₃).2 (.inl (a₄ g' e)), fun g' e => ⟨mono (a₅ g' e).1, fun d' D' e₁ e₂ => ?_⟩⟩
      rcases shut_record h₂ e₁ with ⟨-, rfl⟩ | ⟨-, c⟩
      · cases e₂; exact absurd e (fresh e')
      · exact (a₅ g' e).2 d' D' c e₂
  · by_cases h : g' = g
    · exact ⟨rid, _, shut_self, congrArg some h.symm⟩
    · simp only [Many.shut, update_of_ne h] at e
      obtain ⟨d, D, e₁, e₂⟩ := I.made g' e
      have hd : d ≠ rid := by rintro rfl; cases h₂.symm.trans e₁; cases h₃.symm.trans e₂
      exact ⟨d, D, (update_of_ne hd ..).trans e₁, e₂⟩
  · refine ⟨?_, (I.joined a m d e).2⟩
    simp only [Many.shut, update_apply]
    split
    exacts [nofun, (I.joined a m d e).1]
  · obtain ⟨d, D, e₁, e₂, e₃⟩ := I.passed a m g' e
    have hd : d ≠ rid := by rintro rfl; cases h₂.symm.trans e₂; cases h₃.symm.trans e₃
    exact ⟨d, D, e₁, (update_of_ne hd ..).trans e₂, e₃⟩
theorem Copy.shut (c : Copy i s f t) {B' o'} (b : Alike B' B) (b' : ¬ Ours i s B.x → B' = B ∧ o' = o)
    (sh : (fun j ρ x => (o' j ρ x).map (·.1)) = fun j ρ x => (o j ρ x).map (·.1)) : Copy i s (shut f rid g B o) (shut t rid g B' o') := by
  refine { c with records := fun d => ?_, made := fun g' => ?_ }
  · simp only [Many.shut, update_apply]
    split
    · exact .some ⟨⟨b.1, b.2.1, rfl, b.2.2.2⟩, fun h => by rw [(b' (b.1 ▸ h)).1]⟩
    · exact c.records d
  · rw [owned_shut h₂ h₃]
    simp only [Many.shut, update_apply]
    split
    · next e => exact ⟨congrArg some sh, fun h => by rw [(b' fun a => h (.inr ⟨e, a⟩)).2]⟩
    · exact ⟨(c.made g').1, fun h => (c.made g').2 fun a => h (.inl a)⟩
theorem Part.shutSkip (c : Part i s f w) (I : Inv X s f) (h₄ : f.made g = none) (h : ¬ Ours i s B.x) : Part i s (shut f rid g B o) w := by
  refine { c with joined := fun a m => ?_, passed := fun a m => ?_, records := fun d => ?_, made := fun g' => ?_ }
  · rw [runs_shut h₂]; exact c.joined a m
  · rw [runs_shut h₂]; exact c.passed a m
  · rw [c.records]
    simp only [Many.shut, update_apply]
    split
    · next e => rw [e, h₂, Option.filter_some, Option.filter_some, if_neg (by simpa using h), if_neg (by simpa using h)]
    · rfl
  · rw [c.made, owned_shut h₂ h₃, or_iff_left fun a => h a.2]
    split
    · next a =>
      obtain ⟨d, D, y, e₁, -, -, e₂⟩ := a
      obtain ⟨-, -, -, -, -, -, n⟩ := I.record d D e₁
      simp only [Many.shut]; rw [update_of_ne (by rintro rfl; exact (n _ e₂).1 h₄)]
    · rfl
theorem Part.shut (c : Part i s f w) (h : Ours i s B.x) : Part i s (shut f rid g B o) (shut w rid g B o) := by
  refine { c with joined := fun a m => ?_, passed := fun a m => ?_, records := fun d => ?_, made := fun g' => ?_ }
  · rw [runs_shut h₂]; exact c.joined a m
  · rw [runs_shut h₂]; exact c.passed a m
  · simp only [Many.shut, update_apply]
    split
    · rw [Option.filter_some, if_pos (by simpa using h)]
    · exact c.records d
  · rw [owned_shut h₂ h₃]
    simp only [Many.shut, update_apply]
    split
    · next e => rw [if_pos (.inr ⟨e, h⟩)]
    · next e => rw [c.made]; simp only [e, false_and, or_false]
end Shut

end LargeTables.Run.Many
