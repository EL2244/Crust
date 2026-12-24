import LargeTables.Proof.Join.Bad.Tables
import LargeTables.Proof.Join.Bad.Late
import LargeTables.Proof.Join.Bad.True
import LargeTables.Proof.Join.Bad.Mass
import LargeTables.Proof.Join.Keeps.Facts

/-! # What stays true when the state and the table grow -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}
variable {c : ℕ} {s s' : F.Home} {f f' : F.setting.Func} {T T' : Tb F}

/-- Outputs and entries stay. -/
def Ext (f : F.setting.Func) (T : Tb F) (f' : F.setting.Func) (T' : Tb F) : Prop :=
  (∀ g o, f.made g = some o → f'.made g = some o) ∧ ∀ z v, T z = some v → T' z = some v
namespace Ext
variable (e : Ext f T f' T')
include e
theorem made {g} (h : (f.made g).isSome) : f'.made g = f.made g := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 h; rw [ho, e.1 g o ho]
theorem outs {g} (h : (f.made g).isSome) (i) : f'.outs i g = f.outs i g := by simp only [Func.outs, e.made h]
theorem weights {g} (h : (weightsAt T g).isSome) : weightsAt T' g = weightsAt T g := by
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 h; rw [ho]; exact e.2 (keyed (.weights g)) o ho
theorem ready {k g₁ g₂} (h : Ready f T k g₁ g₂) : Ready f' T' k g₁ g₂ :=
  ⟨e.made h.1 ▸ h.1, fun hk => let ⟨g, a, b, w⟩ := h.2 hk; ⟨g, a, e.made b ▸ b, e.weights w ▸ w⟩⟩
theorem list {k g₁ g₂} (h : Ready f T k g₁ g₂) : trueList key f' T' k g₁ g₂ = trueList key f T k g₁ g₂ := by
  funext i
  by_cases hk : k = 1
  · simp only [trueList, hk, if_true, e.outs h.1]
  · obtain ⟨g, rfl, b, w⟩ := h.2 hk
    simp only [trueList, Option.getD_some, e.outs h.1, e.outs b, e.weights w]
theorem slots {k g₁ g₂} (h : Ready f T k g₁ g₂) : trueSlots key f' T' k g₁ g₂ = trueSlots key f T k g₁ g₂ := by
  funext a; simp only [trueSlots, e.list h]
theorem slotsAt {g} (h : (f.made g).isSome) : slotsAt f' g = slotsAt f g := by funext ρ x a; simp only [Frame.slotsAt, e.outs h]
theorem opened {g} (h : (f.made g).isSome) : trueOpened f' g = trueOpened f g := by simp only [trueOpened, e.outs h]
theorem lucky {g} (h : (f.made g).isSome) : Lucky key f' g = Lucky key f g := by
  have a : gapOf key f' g = gapOf key f g := by funext x; simp only [gapOf, e.slotsAt h, e.opened h]
  funext w; simp only [Lucky, a, maskLong, maskRes, e.slotsAt h]
theorem clear {g Old U} (h : (f.made g).isSome) (a : Clear key f U g Old) : Clear key f' U g Old :=
  ⟨e.opened h ▸ a.name, a.chain, e.lucky (key := key) h ▸ a.weights⟩
end Ext
theorem Adds.ext {S} (a : Adds S T T') (h : ∀ g o, f.made g = some o → f'.made g = some o) : Ext f T f' T' := ⟨h, a.1⟩
theorem Adds.or {S S' T''} (a : Adds S T T') (b : Adds S' T' T'') : Adds (fun z => S z ∨ S' z) T T'' :=
  ⟨fun z v h => b.1 z v (a.1 z v h), fun z h => (b.2 z fun i => h (.inr i)).trans (a.2 z fun i => h (.inl i))⟩

theorem made_of_passed {M k₀} (h : Reach C C' X M k₀ (s, f)) (ok : Setup F X C C') (hw : Rewrites C' M.change) {o g} (a : Passed f o g) : (f.made g).isSome := by
  obtain ⟨rid, B, x, hB, -, hg⟩ := a
  obtain ⟨w, y, e⟩ := h.filled ok hw hB hg
  exact e ▸ rfl

/-- The data of the stage of j are true. -/
structure Told (key : KeyOnly.Key) (f : F.setting.Func) (T : Tb F) (j : p.Party) (x : F.Stage) : Prop where
  own : ∀ l o₁ o₂ y, x = .listed l o₁ o₂ y → Ready f T l.number l.first l.second ∧ y = trueList key f T l.number l.first l.second j
  shown : ∀ l, labelOf x = some l → ∀ k v, l.shown[k]? = some v → Ready f T (k + 1) l.first l.second ∧ v = trueSlots key f T (k + 1) l.first l.second
  below : ∀ l o₁ o, x = .opened l o₁ o → ∀ i, o.number i ≠ 2 ^ 64 - 1
theorem Told.ext {j x} (h : Told key f T j x) (e : Ext f T f' T') : Told key f' T' j x :=
  ⟨fun l a b y hx => let ⟨r, t⟩ := h.own l a b y hx; ⟨e.ready r, t.trans (congrFun (e.list r) j).symm⟩,
    fun l hl k v hv => let ⟨r, t⟩ := h.shown l hl k v hv; ⟨e.ready r, t.trans (e.slots r).symm⟩, h.below⟩
theorem Inv.told (h : Inv C C' X key c s f T) (j) : Told key f T j (s.stage j) := ⟨h.own j, h.shown j, h.below j⟩

/-- The invariant after a step. -/
theorem Inv.next (h : Inv C C' X key c s f T) (e : Ext f T f' T') (reach : Reach C C' X (star C' false key) (shownKey key) (s', f'))
    (named : ∀ rid B, f'.records rid = some B → nameAt T' B.x = some rid) (leads : ∀ rid B g, f'.records rid = some B → B.first = some g → Leads T' rid g)
    (up : ∀ j, level (s.stage j) ≤ level (s'.stage j))
    (macs : ∀ l i j y, macAt T' l i j y ≠ none → macAt T l i j y ≠ none ∨ l.number < level (s'.stage j) ∨
      (Ready f' T' l.number l.first l.second ∧ y = trueList key f' T' l.number l.first l.second i))
    (told : ∀ j, s'.stage j = s.stage j ∨ Told key f' T' j (s'.stage j))
    (top : ∀ rid B g o x, f'.records rid = some B → B.x = .inl (.second g o, x) → ∀ i, o.number i ≠ 2 ^ 64 - 1)
    (clear : ∀ g, Passed f' .first g → ∃ Old, #Old ≤ c ∧ Clear key f' T' g Old) (sound : Sound key false f' s') : Inv C C' X key c s' f' T' := by
  have t (j) : Told key f' T' j (s'.stage j) := (told j).elim (fun a => a ▸ (h.told j).ext e) id
  refine ⟨reach, named, leads, fun l i j y a => (macs l i j y a).elim (fun b => ?_) id, fun j => (t j).own, fun j => (t j).shown, fun j => (t j).below, top, clear, sound⟩
  rcases h.macs l i j y b with b | ⟨r, b⟩
  · exact .inl (b.trans_le (up j))
  · exact .inr ⟨e.ready r, b.trans (congrFun (e.list r) i).symm⟩

/-- A step that leaves records and outputs. -/
theorem Inv.same {S} (h : Inv C C' X key c s f T) (a : Adds S T T') (reach : Reach C C' X (star C' false key) (shownKey key) (s', f'))
    (records : f'.records = f.records) (made : f'.made = f.made) (up : ∀ j, level (s.stage j) ≤ level (s'.stage j))
    (macs : ∀ l i j y, S (keyed (.mac l i j y)) → l.number < level (s'.stage j) ∨ (Ready f T' l.number l.first l.second ∧ y = trueList key f T' l.number l.first l.second i))
    (told : ∀ j, s'.stage j = s.stage j ∨ Told key f T' j (s'.stage j))
    (clear : ∀ g, Passed f .first g → ∃ Old, #Old ≤ c ∧ Clear key f T' g Old) (sound : Sound key false f s') : Inv C C' X key c s' f' T' := by
  have e₀ : Ext f T' f' T' := ⟨fun g o i => made ▸ i, fun _ _ i => i⟩
  have L : Leads T' = Leads T' := rfl
  have ps : Passed f' = Passed f := by funext o g; simp only [Passed, records]
  have so : trueOpened f' = trueOpened f := by funext g; simp only [trueOpened, Func.outs, made]
  have sl : slotsAt f' = slotsAt f := by funext g ρ x z; simp only [slotsAt, Func.outs, made]
  refine h.next (a.ext fun g o i => made ▸ i) reach (fun rid B i => a.1 _ _ (h.named rid B (records ▸ i))) (fun rid B g i k => (h.leads rid B g (records ▸ i) k).mono a) up
    (fun l i j y n => ?_) (fun j => (told j).imp_right (·.ext e₀)) (fun rid B g o x i => h.top rid B g o x (records ▸ i)) (fun g i => ?_) ?_
  · by_cases k : S (keyed (.mac l i j y))
    · exact .inr ((macs l i j y k).imp id fun ⟨r, b⟩ => ⟨e₀.ready r, b.trans (congrFun (e₀.list r) i).symm⟩)
    · exact .inl (by rwa [macAt, ← a.2 _ k])
  · obtain ⟨Old, n, k⟩ := clear g (ps ▸ i)
    have ga : gapOf key f' = gapOf key f := by funext g e; simp only [gapOf, so, sl]
    exact ⟨Old, n, ⟨so ▸ k.name, k.chain, by simpa only [Lucky, ga, maskLong, maskRes, sl] using k.weights⟩⟩
  · simpa only [Sound, records, ps, so, sl] using sound
/-- The same, if the stages and the flags stay too, and no MAC is read. -/
theorem Inv.quiet {S} (h : Inv C C' X key c s f T) (a : Adds S T T') (reach : Reach C C' X (star C' false key) (shownKey key) (s', f'))
    (records : f'.records = f.records) (made : f'.made = f.made) (stage : s'.stage = s.stage) (seeded : s'.seeded = s.seeded) (split : s'.split = s.split)
    (book : s'.desk.book.key = s.desk.book.key) (macs : ∀ l i j y, ¬ S (keyed (.mac l i j y)))
    (clear : ∀ g, Passed f .first g → ∃ Old, #Old ≤ c ∧ Clear key f T' g Old) : Inv C C' X key c s' f' T' :=
  h.same a reach records made (fun j => by rw [stage]) (fun l i j y k => (macs l i j y k).elim) (fun j => .inl (by rw [stage])) clear
    (by simpa only [Sound, seeded, split, book] using h.sound)
theorem Inv.still {S} (h : Inv C C' X key c s f T) (a : Adds S T T') (hS : ∀ z, S z → ¬ Counted z) :
    ∀ g, Passed f .first g → ∃ Old, #Old ≤ c ∧ Clear key f T' g Old := fun g i => let ⟨Old, n, k⟩ := h.clear g i; ⟨Old, n, k.adds a hS⟩

/-- The chance that the invariant fails, if it holds whenever the table stays clear. -/
theorem Inv.chance {β : Type} (ok : Setup F X C C') (h : Inv C C' X key c s f T) (μ : PMF β) (tab : β → Tb F) {E : β → Prop} {b : ℝ≥0∞}
    (good : ∀ r ∈ μ.support, (∀ g, Passed f .first g → ∃ Old, #Old ≤ c ∧ Clear key f (tab r) g Old) → E r)
    (mass : ∀ g Old, #Old ≤ c → Clear key f T g Old → mean μ (fun r => ind ¬ Clear key f (tab r) g Old) ≤ b) : mean μ (fun r => ind ¬ E r) ≤ b := by
  by_cases hp : ∃ g, Passed f .first g
  · obtain ⟨g, hg⟩ := hp
    obtain ⟨Old, n, k⟩ := h.clear g hg
    refine (mean_mono μ fun r hr => ind_mono fun ne cl => ne (good r hr fun g' hg' => ?_)).trans (mass g Old n k)
    exact ⟨Old, n, h.reach.one_first ok hg hg' ▸ cl⟩
  · exact (mean_le μ fun r hr => (ind_neg fun ne => ne (good r hr fun g hg => (hp ⟨g, hg⟩).elim)).le).trans zero_le

end LargeTables.Run.Over.Bad
