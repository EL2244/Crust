import Ogive.Proof.Three.HideCode
import Ogive.Proof.Three.TidyBlocks
/-! # Three signers on the box of terms: changes of the books -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms
variable {Γ : Setting} {G : Tb Γ} {β β' : Books Γ} {e e' : Extra Γ} {s : St Γ} {a : Rho × Mat} {h : Hd Γ}

/-- The records that the box reads only grow. -/
structure More (β : Books Γ) (e : Extra Γ) (β' : Books Γ) (e' : Extra Γ) : Prop where
  (pools : Ext β.pools β'.pools) (opens : Ext β.opens β'.opens) (lists : Ext β.lists β'.lists) (gave : Ext β.gave β'.gave)
  (live : ∀ d, (β.live d).isSome → (β'.live d).isSome) (plan : Ext e.plan e'.plan) (lbs : Ext e.lbs e'.lbs)
theorem More.of_eq (h₁ : β'.pools = β.pools := by rfl) (h₂ : β'.opens = β.opens := by rfl) (h₃ : β'.lists = β.lists := by rfl) (h₄ : β'.gave = β.gave := by rfl)
    (h₅ : β'.live = β.live := by rfl) (h₆ : e'.plan = e.plan := by rfl) (h₇ : e'.lbs = e.lbs := by rfl) : More β e β' e' :=
  ⟨h₁ ▸ .rfl, h₂ ▸ .rfl, h₃ ▸ .rfl, h₄ ▸ .rfl, h₅ ▸ fun _ => id, h₆ ▸ .rfl, h₇ ▸ .rfl⟩
theorem More.sent (m : More β e β' e') {i lb} : Sent e i lb → Sent e' i lb := fun ⟨d, c, x, y⟩ => ⟨d, c, m.lbs _ _ x, y⟩
theorem More.open (m : More β e β' e') (h : Hd Γ) : Open β e h → Open β' e' h := by
  cases h <;> try exact id
  case sd => exact fun ⟨w, x⟩ => ⟨w, m.plan _ _ x⟩
  case str _ _ x => cases x <;> first | exact id | exact Or.imp_right m.lists.isSome
  case toss => exact m.pools.isSome
  case gate => exact Or.imp_right fun ⟨pid, a, o, x, y⟩ => ⟨pid, a, o, m.opens _ _ x, y⟩
  case «seal» => exact Or.imp_right m.sent
theorem More.seen (m : More β e β' e') (b : Gated Γ) : Seen β b → Seen β' b := fun ⟨o, P, x, y, z⟩ => ⟨o, P, m.opens _ _ x, seat_ext m.pools y, z⟩
theorem More.filed (m : More β e β' e') : Filed β e h → Filed β' e' h := by
  cases h <;> try exact id
  case cmt => exact fun ⟨P, x, y⟩ => ⟨P, m.pools _ _ x, y⟩
  case shf => exact fun ⟨x, i, l, y, z⟩ => ⟨m.live _ x, i, l, m.lists _ _ y, z⟩
  case msk => exact fun ⟨d, c, y, l, h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨d, c, y, l, m.lbs _ _ h₁, h₂, m.gave _ _ h₃, h₄, m.lists _ _ h₅, h₆⟩
  case bld => exact fun ⟨i, d, c, l, h₁, h₂, h₃, h₄⟩ => ⟨i, d, c, l, m.lbs _ _ h₁, h₂, m.lists _ _ h₃, h₄⟩
theorem Core.more (c : Core G β e s) (m : More β e β' e') : Core G β' e' s := c.mono m.open m.seen
theorem hid_congr (p : e'.plan = e.plan) (l : e'.lbs = e.lbs) : Hid e h → Hid e' h := by
  cases h <;> try exact id
  · simp only [Hid, p]; exact id
  · simp only [Hid, Sent, l]; exact id
/-- Guard on books with more records, but the same plans and labels. -/
theorem Guard.more (g : Guard G β e s) (m : More β e β' e') (p : e'.plan = e.plan := by rfl) (l : e'.lbs = e.lbs := by rfl) : Guard G β' e' s :=
  (g.core.more m).guard fun h x => hid_congr p l (g.shut h x).2
theorem Blocks.congr (b : Blocks β e) (h₁ : β'.pools = β.pools := by rfl) (h₂ : β'.opens = β.opens := by rfl) (h₃ : e'.plan = e.plan := by rfl) : Blocks β' e' := by
  obtain ⟨x, y, z, w⟩ := b
  constructor <;> simp only [h₁, h₂, h₃, Books.Complete] <;> assumption
theorem WiredBlocks.congr (w : WiredBlocks G β e s) (h₁ : β'.pools = β.pools := by rfl) (h₂ : β'.opens = β.opens := by rfl) (h₃ : β'.sent = β.sent := by rfl)
    (h₄ : β'.asked = β.asked := by rfl) (h₅ : e'.plan = e.plan := by rfl) : WiredBlocks G β' e' s := by
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆⟩ := w
  constructor <;> simp only [h₁, h₂, h₃, h₄, h₅, Books.Complete] <;> assumption
theorem WiredLists.congr (w : WiredLists G β e s a) (h₀ : β'.pools = β.pools := by rfl) (h₁ : β'.key = β.key := by rfl) (h₂ : β'.lists = β.lists := by rfl)
    (h₃ : β'.stages = β.stages := by rfl) (h₄ : β'.gave = β.gave := by rfl) (h₅ : β'.sealed = β.sealed := by rfl) (h₆ : e'.digs = e.digs := by rfl)
    (h₇ : e'.lbs = e.lbs := by rfl) : WiredLists G β' e' s a := by
  cases β; cases β'; cases e; cases e'
  dsimp only at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  subst h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨w.1, w.2, w.3, w.4, w.5, w.6⟩
/-- A result that fails no check. -/
theorem not_odd (f : e.Fine) : ¬ e.odd := f.1
theorem via_oddly {α : Type} (y : α) : (oddly β e y).via tr = pure (y, β, { e with odd := True }) := rfl
end Ogive.Three.Proof.Hide
