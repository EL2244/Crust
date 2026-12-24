import Block.Joined.Statement.Joined
/-! # The outputs of a session list the public signs that its program read -/
noncomputable section
namespace Block.Joined.Toss
open Classical
open MoulinBlock.Engine (Consistent Account Secrets Results Tossed)
open Block.Joined.Layout

theorem unlisted_listed {ι : Type} [Fintype ι] (g : ι → Moulin.Fp) (i : ι) : unlisted (listed g) i = g i := by
  unfold unlisted listed
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact (Fintype.equivFin ι i).2), List.getElem_ofFn,
    Function.comp_apply]
  exact congrArg g ((Fintype.equivFin ι).symm_apply_apply i)
theorem coin_outs (P : Placing) (V : View) : coinOf (V.outs P).told = V.pub := by
  funext l k
  unfold coinOf View.outs
  dsimp only
  rw [unlisted_listed, Sum.elim_inr]
  dsimp only
  cases V.pub l k
  · exact decide_eq_false (by rw [Bool.toNat_false, Nat.cast_zero]; exact zero_ne_one)
  · exact decide_eq_true (by rw [Bool.toNat_true, Nat.cast_one])
theorem coin_steps {G : Moulin.Engine.Setup} (P : Placing) (dst : Option ℕ) (f : ℕ) : ∀ n (V : View) h₀ seen (out : Results) last,
    (steps (G := G) P dst f n V).Ran h₀ seen (some out) last → coinOf out.told = V.pub := by
  induction f with
  | zero => intro n V h₀ seen out last h; obtain rfl := Option.some.inj h.2.1; exact coin_outs P V
  | succ f ih =>
    intro n V h₀ seen out last h
    rw [steps] at h
    obtain ⟨g, y, vals, rest, -, -, h⟩ := h
    dsimp only at h
    split_ifs at h
    all_goals first | exact (ih _ _ _ _ _ _ h).trans rfl | exact nomatch h.2.1

theorem coin_layout {G : Moulin.Engine.Setup} (P : Placing) (k r dst cells g y h₀ seen) (out : Results) (last)
    (h : ((P.layout (G := G) k r dst).run cells g y).Ran h₀ seen (some out) last) : coinOf out.told = signsOf y := by
  simp only [Placing.layout] at h
  split_ifs at h
  exacts [(coin_steps _ _ _ _ _ _ _ _ _ h).trans rfl, nomatch h.2.1]

variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem coin_of_consistent {coins : Tossed (Z.setup C R)} {a : Account (Z.setup C R)} {u : Secrets} {out : Results}
    (h : Consistent layout coins a u out) : coinOf out.told = signsOf a.signs := by
  have hr := h.2.1.2.2.2.2.2
  rw [h.1] at hr
  exact coin_layout _ _ _ _ _ _ _ _ _ _ _ hr
end Block.Joined.Toss
