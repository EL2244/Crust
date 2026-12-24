import Block.Active.Statement.Lower
import Block.Joined.Proof.Toss.Top
/-! # A session is joined only on the command that names it -/
noncomputable section
namespace MoulinBlock.Active.Lower
open Common Common.Threshold Common.Channels Moulin Classical Block Block.Joined Block.Joined.Toss
variable [p : Params] {Q : Caps} {X : Set ℕ}

def joins (X : Set ℕ) : (IdealSigner.Oracle ⊕ Block.Ask) ⊕ Act rounds Block.Val F → Bool
  | .inl (.inr (.join sid)) => decide (sid ∉ X)
  | _ => false
open Block.Machine Prog.Calls in
theorem step_joins (i n : ℕ) (m : Machine) (x) (hx : ∀ c old, x = .inl (.other (.coin c old)) → c ∈ X) :
    (m.step i n x).Calls (joins X) 0 := by
  have ha (z) : (joins X (.inl (.inl z))).toNat ≤ 0 := le_rfl
  have hb (y) : (joins X (.inr y)).toNat ≤ 0 := le_rfl
  have f (m : Machine) (sid t new) : (m.fetch sid t new).Calls (joins X) 0 := ⟨le_rfl, fun _ => trivial⟩
  have k (m : Machine) (sid t L) : (m.keying i n sid t L).Calls (joins X) 0 := (calls_keying ha hb i n m sid t L).mono (by simp)
  have o := calls_ora ha; have d := calls_act hb
  cases x with
  | inl x =>
    simp only [Block.Machine.step]; unfold Block.Machine.start
    split
    · refine bind_le (f _ _ _ _) (fun r => ?_) (b := 0) le_rfl
      split; exacts [k _ _ _ _, trivial]
    · trivial
    · refine Prog.Calls.ite (bind_le (f _ _ _ _) (fun r => ?_) (b := 0) le_rfl) trivial
      split; exacts [k _ _ _ _, trivial]
    · exact Prog.Calls.ite ⟨by simp [joins, hx _ _ rfl], fun _ => trivial⟩ trivial
    · rename_i old _ _
      cases m.stored old with
      | none => trivial
      | some y =>
        refine bind_le (f _ _ _ _) (fun r => ?_) (b := 0) le_rfl
        split; exacts [calls_batch ha hb i n _ _ _ _ _ _, trivial]
    · exact Prog.Calls.ite (calls_online ha hb i n _ _ _ _ _ _) trivial
    · trivial
    · trivial
  | inr x =>
    simp only [Block.Machine.step]
    split
    · exact k _ _ _ _
    · unfold Block.Machine.join
      split
      · refine calls_given (u := 0) (v := 0) _ (d _) (Prog.Calls.bind (f _ _ _ _) (b := 0) fun r => ?_)
        split
        · exact bind_le (o _) (fun _ => pure _ 0) le_rfl
        · trivial
      · exact calls_given (u := 0) (v := 0) _ (d _) (Prog.Calls.bind (o _) (b := 0) fun _ =>
          Prog.Calls.ite (pure _ 0) (calls_quiet _ 0))
      · trivial
    · exact calls_batch ha hb i n m _ _ _ _ _
    · exact calls_online ha hb i n m _ _ _ _ _
    · exact calls_gather ha n m _ _ _ _ _
    · trivial
def Under (X : Set ℕ) (z z' : Held Q) : Prop := z'.1.1.joined ⊆ z.1.1.joined ∪ X
theorem Under.refl (z : Held Q) : Under X z z := Set.subset_union_left
theorem Under.trans (s t v : Held Q) (h : Under X s t) (h' : Under X t v) : Under X s v :=
  Set.Subset.trans h' (Set.union_subset h Set.subset_union_right)
theorem ideal_under (bad : ℕ → Prop) (c : Option ℕ) {y : (scheme Q).Ask}
    (hy : ∀ sid, y = .inl (.join sid) → sid ∈ X ∨ ∀ i ∈ c, bad i) (z : Held Q) :
    Leaves (fun r => Under X z r.2) ((scheme Q).ideal bad c y z) := by
  obtain ⟨⟨b, s⟩, B⟩ := z
  rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩ | sid | sid) | y | y
  · show (b.name Q bad sid t N).joined ⊆ _
    simp only [Prep.name]; split_ifs <;> exact Set.subset_union_left
  · cases c with
    | none => exact .refl _
    | some i =>
      simp only [Prep.answer]
      cases b.may bad i sid t new with
      | none => exact .refl _
      | some N => exact leaves_map (leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => Set.subset_union_left)
  · simp only [Prep.answer]
    split_ifs with h
    · obtain h' | h' := hy sid rfl
      · exact Set.insert_subset (.inr h') Set.subset_union_left
      · obtain ⟨i, hi, hn⟩ := h; exact absurd (h' i hi) hn
    · exact .refl _
  · simp only [Prep.answer]
    split_ifs
    exacts [fun _ => Set.subset_union_left, .refl _]
  · cases c with
    | none => exact .refl _
    | some i => dsimp only; split_ifs <;> exact Set.subset_union_left
  · exact Set.subset_union_left
theorem step_under (bad : ℕ → Prop) (i n : ℕ) (x) (u) (m : Machine) (z : Held Q) (hx : ∀ c old, x = .inl (.other (.coin c old)) → c ∈ X) :
    Leaves (fun r => Under X z r.2) (((scheme Q).step i n x u m).serve ((scheme Q).link bad i) z) := by
  show Leaves _ (((m.step i n x).via (protocol Q).route).serve _ z)
  rw [serve_via]
  refine serve_keeps_calls Under.refl Under.trans (fun y z hy => ?_) (step_joins i n m x hx) z
  rcases y with (y | y) | y
  · exact fun _ => .refl _
  · refine leaves_bind (ideal_under bad _ (y := .inl y) (fun sid e => .inl ?_) z) fun _ h => h
    cases e; simpa [joins] using hy
  · exact leaves_bind (ideal_under bad _ (y := .inr (.inl y)) nofun z) fun _ h => h
theorem model_under {x : Move (scheme Q)} (hx : ∀ c, onScheme Q x = .join c → c ∈ X) (g : Config (scheme Q)) :
    Leaves (fun r => Under X g.shared r.2.shared) ((model Q).answer x g) := by
  cases x with
  | oracle z => exact fun _ => .refl _
  | corrupt i => simp only [Model.answer]; split_ifs <;> exact .refl _
  | step i n y =>
    exact leaves_ite (fun _ => leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun u _ =>
      leaves_bind (step_under _ i n y u _ _ fun c old e => hx c (by subst e; rfl)) fun _ h => h) (.refl _)
  | ideal c y => exact leaves_ite (fun h => leaves_map (ideal_under _ _ (fun _ _ => .inr h) _)) (.refl _)
theorem gate_under (live : Lives) {x : Move (scheme Q)} (hx : ∀ c, onScheme Q x = .join c → c ∈ X) (g : Config (scheme Q)) :
    Leaves (fun r => Under X g.shared r.2.shared) (gate Q live (model Q).answer x g) := by
  cases x with
  | oracle z => exact model_under hx g
  | corrupt i => exact model_under hx g
  | step i n y => simp only [gate]; split_ifs; exacts [model_under hx g, .refl _]
  | ideal c y => simp only [gate]; split_ifs; exacts [model_under hx g, .refl _]
end MoulinBlock.Active.Lower
