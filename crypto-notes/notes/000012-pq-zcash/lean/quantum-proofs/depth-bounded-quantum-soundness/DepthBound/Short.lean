import DepthBound.Reach
/-! Lemma 7 for outputs whose length depends on the position. -/
open Finset Classical
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y Last Wit : Type} {h R : ℕ} {F : Format Pos X Sym Dg Y h R} {N : X → Pos → Dg → Prop}
  {tr : Pos → Y → Y} {Γ Γ' : DB X Y} {z : X}

theorem shortDB_id (Γ : DB X Y) : F.shortDB (fun _ y => y) Γ = Γ := funext fun x => by simp [Format.shortDB]
theorem short_id (H : X → Y) : F.short (fun _ y => y) H = H := rfl
/-- The oracle proof that is given long challenges and uses their short parts. -/
def Iop.wide (P : Iop F Last Wit) (tr : Pos → Y → Y) : Iop F Last Wit where
  acc f y := P.acc f fun r => tr (F.e r) (y r)
  rel := P.rel
  ext f y := P.ext f fun r => tr (F.e r) (y r)
theorem Iop.ShortErrors.wide [Fintype Y] {P : Iop F Last Wit} {ε : ℝ} (k : P.ShortErrors tr ε) :
    (P.wide tr).RoundErrors ε := by
  obtain ⟨B, few, wit⟩ := k
  exact ⟨fun r τ => univ.filter fun y => tr (F.e r) y ∈ B r (τ.1, fun r' => tr (F.e r') (τ.2 r')), fun _ _ => few _ _,
    fun f y l a n => wit f _ l a fun r c => n r (mem_filter.2 ⟨mem_univ _, c⟩)⟩

variable (ht : ∀ a y, F.dig (tr a y) = F.dig y)
include ht
theorem reach_short : F.Reach N (F.shortDB tr Γ) z = F.Reach N Γ z := funext fun x => propext ⟨fun k => by
    induction k with
    | top => exact .top
    | down _ b c ih =>
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 b
      exact ih.down e (ht _ _ ▸ c), fun k => by
    induction k with
    | top => exact .top
    | down _ b c ih => exact ih.down (by rw [Format.shortDB, b]; rfl) ((ht _ _).symm ▸ c)⟩
theorem same_short (s : Same F N z Γ Γ') : Same F N z (F.shortDB tr Γ) (F.shortDB tr Γ') := by
  simp only [Same, reach_short ht]
  exact ⟨s.1, fun x k o => by rw [Format.shortDB, Format.shortDB, s.2 x k o]⟩
theorem cl_short (c : CL F (F.shortDB tr Γ)) : CL F Γ := by
  obtain ⟨x, x', _, _, a, b, c, d, e⟩ := c
  obtain ⟨y, c', rfl⟩ := Option.map_eq_some_iff.1 c
  obtain ⟨y', d', rfl⟩ := Option.map_eq_some_iff.1 d
  exact ⟨x, x', y, y', a, b, c', d', by rwa [ht, ht] at e⟩

theorem fail_bad_short [Fintype Y] [Nonempty Y] {B Φ} (lk : Links F N) {P : Iop F Last Wit} {ε : ℝ}
    (l : (P.wide tr).Lucky ε B) {π : Record Pos X Y Last} (a : Opens N P π)
    (m : ∀ a ∈ π.I, F.shortDB tr Γ (π.x a) = some (π.y a)) (f : P.Fail N π (F.shortDB tr Γ))
    (hΦ : ∀ S, (∀ a ∈ π.I, F.Below a (F.e 0) → S (π.x a)) → Φ S) : Bad F B N Φ Γ := by
  by_cases n : CL F Γ
  · exact Or.inl n
  let π' : Record Pos X Y Last := { π with y := fun b => (Γ (π.x b)).getD (π.y b) }
  have m' : ∀ b ∈ π.I, Γ (π.x b) = some (π'.y b) ∧ tr b (π'.y b) = π.y b := fun b hb => by
    obtain ⟨y, e, k⟩ := Option.map_eq_some_iff.1 (m b hb)
    simp only [π', e, Option.getD_some, true_and]
    rwa [a.tag b hb] at k
  have ch : (fun r => tr (F.e r) (π'.y (F.e r))) = fun r => π.y (F.e r) := funext fun r => (m' _ (a.chal r)).2
  have a' : Opens N (P.wide tr) π' := ⟨a.chal, a.chain, a.stmt, a.tag,
    fun b hb o => by rw [← ht b, (m' b hb).2]; exact a.link b hb o, fun g e => by
      show P.acc g (fun r => tr (F.e r) (π'.y (F.e r))) _
      rw [ch]; exact a.acc g e⟩
  refine fail_bad lk l a' (fun b hb => (m' b hb).1) (f.imp (fun c => ?_) fun c => ?_) hΦ
  · simpa only [Format.Complete, reach_short ht] using c
  · have e : F.syms N (F.shortDB tr Γ) (π.x F.root) = F.syms N Γ (π.x F.root) := by
      unfold Format.syms Format.asg; rw [reach_short ht]
    rw [Iop.extract, (opens_read lk a m fun c => n (cl_short ht c)).2.2, e, ← ch] at c
    rw [Iop.extract, (opens_read lk a' (fun b hb => (m' b hb).1) n).2.2]
    exact c

end DepthBound
