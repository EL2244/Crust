import Cost.Statement.KeptBlocks
import Cost.Proof.Control.Size
/-! # The claims on kept states and on shapes of sponges -/
noncomputable section
open Classical Common
namespace Cost.Kept
open Val
open Data (code)

/-- The program draws on no path. -/
def Drawless {Q α : Type} {R : Q → Type} : Prog Q R α → Prop
  | .ret _ => True | .draw .. => False | .ask _ k => ∀ r, Drawless (k r)
theorem drawless_map {Q α β : Type} {R : Q → Type} (f : α → β) (p : Prog Q R α) : Drawless (f <$> p) ↔ Drawless p := by
  induction p with
  | ret a => exact Iff.rfl
  | draw l k _ => exact Iff.rfl
  | ask x k ih => exact forall_congr' ih
theorem drawless_of_plain {Q α : Type} {R : Q → Type} {o : Q → Bool} (p : Prog Q R α) : ∀ k, Law.Plain o p k → Drawless p := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw l k _ => exact fun _ h => h
  | ask x k ih => exact fun _ h r => ih r _ (h.2.2 r)
theorem fixed_live {Q' β : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {E : Library} {ρ : ℕ} {w : Table} {P : β → ℕ → Prop}
    (inj : Function.Injective (code : Q' → Val)) (hw : Truly E R' ρ w) (all : ∀ x : Q', w (.inl (code x)) ≠ none) (p : Run β) :
    ∀ m, Ends R' E ρ P p m → Drawless (p.via (R' := Two R' fun _ => Val) fun
      | .inl v => if h : Codes Q' v then code <$> call (R := Two R' fun _ => Val) (Sum.inl h.choose) else pure (num 0)
      | .inr z => call (R := Two R' fun _ => Val) (Sum.inr z)) → fixed w p ≠ none := by
  induction p with
  | ret a => exact fun _ _ _ => nofun
  | draw l k _ => exact fun _ _ h => h.elim
  | ask x k ih =>
    intro m h d
    obtain v | ⟨j, v⟩ := x
    · obtain ⟨c, h⟩ := h
      obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 (c.choose_spec ▸ all c.choose : w (.inl v) ≠ none)
      obtain ⟨x, u, ex, rfl, le⟩ := hw.2 v r e
      obtain rfl : x = c.choose := inj (ex.trans c.choose_spec.symm)
      simp only [fixed, e, Option.bind_some]
      refine ih _ _ (h _ ex u le) ?_
      simp only [Prog.via, dif_pos c] at d
      exact d u
    · obtain ⟨r, e, hr⟩ := hw.1 j v
      simp only [fixed, show w (.inr (j, v)) = some r from e, Option.bind_some]
      exact ih _ _ (h r hr) (d r)
theorem valued : Valued := by
  intro I Q α I' Q' α' R R' _ _ _ _ _ _ _ _ _ _ _ E M o o' k ρ b τ s w inj hp hq hw all x hx
  obtain ⟨f, pl, e⟩ := hp x s hx
  have d : Drawless ((M.layer E o : Layer I R α I' R' α').host x s) := e ▸ (drawless_map _ f).2 (drawless_of_plain f k pl)
  simp only [Reduction.layer, hx, if_true] at d
  have := fixed_live inj hw all _ _ (hq x hx) ((drawless_map _ _).1 d)
  simpa [value] using this
theorem tables : Tables := fun Q' R' _ _ E ρ h => by
  refine ⟨fun | .inl v => if c : Codes Q' v then some (code (h c.choose).choose) else none
              | .inr z => some (E.law z.1 z.2).support_nonempty.choose, ⟨fun j v => ⟨_, rfl, (E.law j v).support_nonempty.choose_spec⟩,
    fun v r e => ?_⟩, fun x => ?_⟩
  · by_cases c : Codes Q' v
    · simp only [dif_pos c, Option.mem_def, Option.some.injEq] at e
      exact ⟨_, _, c.choose_spec, e, e ▸ (h c.choose).choose_spec⟩
    · simp [dif_neg c] at e
  · simp [dif_pos (show Codes Q' (code x) from ⟨x, rfl⟩)]
theorem drawing : Drawing := fun _ _ _ _ => rfl
end Cost.Kept

namespace Cost.Circuit
open Val Shape
open Data (code)
theorem code_pos (y : Bytes) : ∃ n, code y = num (n + 1) := by
  refine ⟨Nat.ofDigits 256 (y.map Fin.val ++ [1]) - 1, congrArg num (Nat.succ_pred_eq_of_pos ?_).symm⟩
  rw [Nat.ofDigits_append]; simp
theorem strings : Strings := fun ρ σ t u e x hx r => by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain rfl | ne := eq_or_ne i 0
  · exact Nat.le_of_succ_le_succ (out_size r).le
  · have hw : t.width = 0 := by simpa [ne] using (Option.filter_eq_some_iff.1 hi).2
    obtain ⟨n, en⟩ := code_pos x
    rw [en] at hx
    cases t with
    | known v => cases (hx : _ = v); simp [Shape.width, Val.nat, Nat.size_eq_zero] at hw
    | node a b => exact hx.elim
    | cell w a b => cases (hw : w = 0); simp [Shape.Holds, Nat.size_eq_zero] at hx
    | table T u => cases (hx.1 : _ = T); simp [Shape.width, Val.nat, Nat.size_eq_zero] at hw
theorem tags : Tags := fun ρ σ h =>
  h (.node (.known (.num 0)) (.cell 1 (.known (.num 0)) (.cell 0 (.known (.num 1)) (.known (.num 0))))) _ rfl (.inl []) ⟨rfl, Nat.size_one.le⟩ (0 : Out)
end Cost.Circuit
