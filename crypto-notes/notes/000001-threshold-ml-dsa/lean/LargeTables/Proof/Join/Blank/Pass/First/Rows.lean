import LargeTables.Proof.Join.Blank.Pass.First.Bits

/-! # The rows of masks on both sides -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {X : F.Rules}

theorem sum_lead (ok : Setup F X C C') (row : F.Keys ⊕ Fin 12) {β : Type} [AddCommGroup β] {G G' : p.Party → β} {δ : β}
    (h : ∀ j ∉ C', G' j = G j + if Leads F C' row j then δ else 0) :
    ∑ j ∈ univ \ C', (if j ∈ F.dealers row then G' j else 0) = ∑ j ∈ univ \ C', (if j ∈ F.dealers row then G j else 0) + δ := by
  have ne : (F.dealers row \ C').Nonempty := by
    rw [← card_pos]
    have := le_card_sdiff C' (F.dealers row)
    rw [ok.frame.dealers.1 row, ok.sets.2] at this; omega
  obtain ⟨j₀, h₀⟩ := min_of_nonempty ne
  have m₀ := mem_sdiff.1 (mem_of_min h₀)
  have l (j) : Leads F C' row j ↔ j = j₀ := by
    rw [Leads, h₀]; exact ⟨fun e => (WithTop.coe_inj.1 e).symm, fun e => e ▸ rfl⟩
  have e : δ = ∑ j ∈ univ \ C', if j = j₀ then δ else 0 := by rw [sum_ite_eq' , if_pos (mem_sdiff.2 ⟨mem_univ _, m₀.2⟩)]
  conv_rhs => rw [e, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [h j (mem_sdiff.1 hj).2, l]
  by_cases c : j = j₀
  · subst c; simp [m₀.1]
  · simp [c]

variable (ok : Setup F X C C') {s : Pair} {μ b : Sums} {a a' : p.Party → F.setting.Priv} (h : ∀ j ∉ C', Masked C' s j μ b (a j) (a' j))
include ok h
theorem feed_sum {ρ : Rg} (row) (g : F.setting.Priv →+ F.σ → (F.kind ρ).P) {δ} (e : ∀ j ∉ C', g (a' j) = g (a j) + if Leads F C' row j then δ else 0) :
    ∑ j ∈ univ \ C', F.feed row g j (a' j) = ∑ j ∈ univ \ C', F.feed row g j (a j) + δ := by
  have f (x : F.setting.Priv) (j) : F.feed row g j x = if j ∈ F.dealers row then g x else 0 := by rw [feed]; split_ifs <;> rfl
  simpa only [f] using sum_lead ok row e
theorem row_long (t) : ∑ j ∈ univ \ C', F.feed (ρ := .long) (.inl t) (F.readLong t) j (a' j) = ∑ j ∈ univ \ C', F.feed (ρ := .long) (.inl t) (F.readLong t) j (a j) +
    fun z => F.long.inn fun l => (lifted s (t, z, F.downL.lane l) : ℤ) :=
  feed_sum ok h _ _ fun j hj => funext fun z => by
    have e (l) := ((h j hj).1 (t, z, F.downL.lane l)).1
    by_cases c : Leads F C' (.inl t) j <;> simp only [c, if_true, if_false] at e ⊢
    · exact (congrArg F.long.inn (funext e)).trans (map_add ..)
    · simpa [readLong] using congrArg F.long.inn (funext e)
theorem row_res (t l) : ∑ j ∈ univ \ C', F.feed (ρ := .res) (.inl t) (F.readRes t l) j (a' j) = ∑ j ∈ univ \ C', F.feed (ρ := .res) (.inl t) (F.readRes t l) j (a j) +
    fun z => ((lifted s (t, z, l) : ℤ) : F.res.P) :=
  feed_sum ok h _ _ fun j hj => funext fun z => by
    have e := ((h j hj).1 (t, z, l)).2
    by_cases c : Leads F C' (.inl t) j <;> simp only [c, if_true, if_false] at e ⊢ <;> simp [readRes, e]
theorem sum_long (k) : ∑ j ∈ univ \ C', F.feed (ρ := .long) (.inr k) (F.sumLong k) j (a' j) = ∑ j ∈ univ \ C', F.feed (ρ := .long) (.inr k) (F.sumLong k) j (a j) +
    fun _ => ((b k : F.long.P) - μ k) :=
  feed_sum ok h _ _ fun j hj => funext fun z => by
    have e := (h j hj).2 k
    by_cases c : Leads F C' (.inr k) j <;> simp only [c, if_true, if_false] at e ⊢ <;> simp [sumLong, e]
theorem sum_res (k) : ∑ j ∈ univ \ C', F.feed (ρ := .res) (.inr k) (F.sumRes k) j (a' j) = ∑ j ∈ univ \ C', F.feed (ρ := .res) (.inr k) (F.sumRes k) j (a j) +
    fun _ => ((b k : F.res.P) - μ k) :=
  feed_sum ok h _ _ fun j hj => funext fun z => by
    have e := (h j hj).2 k
    by_cases c : Leads F C' (.inr k) j <;> simp only [c, if_true, if_false] at e ⊢ <;> simp [sumRes, e]

end LargeTables.Run.Blank
