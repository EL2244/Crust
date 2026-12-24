import RobustTables.Proof.Batches.Leaves.Plan
import Common.Tools.Prog

/-! # The parties of batches reach their hashes through any code -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Finset Function Classical SeedEngine SeedEngine.Setting
open RobustTools RobustTools.Extra
variable {G : SeedEngine.Setting} [G.Chosen] {E : RobustTools.Extra G} (X : G.Profile) {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}
  (hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)) (hash' : E.Hash → Prog Q R G.Dg) (f : (x : Q) → Prog Q' R' (R x))

theorem via_ite' {α : Type} (c : Prop) [Decidable c] (x y : Prog Q R α) : (if c then x else y).via f = if c then x.via f else y.via f := by split_ifs <;> rfl
theorem commits_via (m : E.Mem) (i n check u x) : (commits' X hash' (parties X hash) m i n check u x).via f =
    commits' X (fun z => (hash' z).via f) (parties X fun z => (hash z).via f) m i n check u x := by
  simp only [commits', via_ite', parties, via_bind, via_via, via_pure]
theorem latches_via (strict : Prop) (m : E.Mem) (a) : (latches hash' strict m a).via f = latches (fun z => (hash' z).via f) strict m a := by
  simp only [latches, via_map, via_via]
theorem front_via (strict : Prop) (c : E.Call) (s : E.Mem × E.Held) : (front X hash hash' (parties X hash) strict c s).via f =
    front X (fun z => (hash z).via f) (fun z => (hash' z).via f) (parties X fun z => (hash z).via f) strict c s := by
  obtain ⟨m, x⟩ := s
  have run {α : Type} (o : Option (Course G)) (no : α) (k : Course G → Prog Q R α) (k' : Course G → Prog Q' R' α) (h : ∀ u, (k u).via f = k' u) :
      (o.elim (pure no) k).via f = o.elim (pure no) k' := by cases o; exacts [rfl, h _]
  have core {α : Type} (o : Option G.Live) (no : α) (k : G.Live → Prog Q R α) (k' : G.Live → Prog Q' R' α) (h : ∀ u, (k u).via f = k' u) :
      (o.elim (pure no) k).via f = o.elim (pure no) k' := by cases o; exacts [rfl, h _]
  rcases c with (z | z) | c
  · exact via_map ..
  · exact via_map ..
  cases c with
  | fix k k' => rfl
  | draw i => simp only [Extra.front, parties, via_map, via_ite', via_sample, via_pure]
  | start i y priv =>
    simp only [Extra.front, via_bind]
    refine congrArg₂ (· >>= ·) ?_ (funext ?_)
    · simp only [parties]
      split
      · rfl
      · simp only [via_ite', via_bind, via_pure]
    · rintro ⟨_ | ⟨n, y, rid⟩, x⟩
      · rfl
      · simp only [via_map, commits_via]
  | root i n ρ => exact run _ _ _ _ fun u => by simp only [via_ite', via_pure]
  | list i n l =>
    refine run _ _ _ _ fun u => ?_
    simp only [via_ite', via_bind, via_via, via_pure, via_map, latches_via]
    refine if_congr Iff.rfl (congrArg₂ (· >>= ·) rfl (funext fun r => if_congr Iff.rfl rfl (if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_)))) rfl
    refine congrArg₂ (· >>= ·) (latches_via hash' f strict _ (.note ..)) (funext fun h => congrArg₂ (· >>= ·) ?_ rfl)
    exact core _ _ _ _ fun L => by simp only [via_map, via_via]
  | reply i n e =>
    refine run _ _ _ _ fun u => ?_
    simp only [via_ite', via_bind, via_pure]
    refine if_congr Iff.rfl (if_congr Iff.rfl rfl (congrArg₂ (· >>= ·) ?_ (funext ?_))) rfl
    · exact core _ _ _ _ fun L => by simp only [via_map, via_via]
    · rintro ⟨_ | ⟨v, _ | y⟩, x⟩
      · rfl
      · simp only [via_map, commits_via]
      · rfl
  | ready i n pre =>
    refine run _ _ _ _ fun u => ?_
    simp only [via_ite', via_bind, via_pure, latches_via]
    exact if_congr Iff.rfl (congrArg₂ (· >>= ·) (latches_via hash' f strict _ (.test ..)) (funext fun r => by split_ifs <;> rfl)) rfl
  | «open» i n => exact run _ _ _ _ fun u => by simp only [via_ite', via_pure, via_map, parties]
  | pads i n r => exact run _ _ _ _ fun u => by simp only [via_ite', via_pure]; rfl
  | entry i n => exact run _ _ _ _ fun u => by simp only [via_ite', via_pure]
  | result i n => rfl
/-- The parties over any code for the hashes are the parties over the hashes, with these calls answered by the code. -/
theorem front_eq (c : E.Call) (s : E.Mem × E.Held) : front X hash hash' (parties X hash) False c s =
    (Batch.Leaves.parties E X c s).via fun | .inl z => hash z | .inr z => hash' z := by
  rw [Batch.Leaves.parties, front_via]
  simp only [via_call]

end RobustTables.Whole.Knit.Hop
