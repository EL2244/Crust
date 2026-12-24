import Block.Joined.Proof.Names.RunSpec
import Block.Joined.Proof.Names.RunCount
import Block.Joined.Statement.Fits
/-! # A layout on a sound placing meets the engine's conditions -/
open Moulin.Proof
noncomputable section
namespace Block.Joined.Names
open Classical Finset Function Block.Joined.Layout Shared.Games
open MoulinUnaided.Box hiding whole slots plain
open MoulinBlock.Engine (Form Cell Heard Layout Rounds Task one normCap)
open MoulinUnaided.Proof.Names (spotNo_at)
variable {G : Moulin.Engine.Setup} {P : Placing} {k : Layout.Kind}

def inside (P : Placing) : Submodule Moulin.Fp Form where
  carrier := {f | ∀ v, f.1 v ≠ 0 → v.elim (·.1.val < P.cts) (·.1.val < P.pairs.length)}
  add_mem' {f g} hf hg v h := by
    by_cases h0 : f.1 v = 0
    · exact hg v fun h1 => h ((congrArg₂ (· + ·) h0 h1).trans (add_zero 0))
    · exact hf v h0
  zero_mem' v h := absurd rfl h
  smul_mem' c f hf v h := hf v fun h0 => h ((congrArg (c * ·) h0).trans (mul_zero c))
theorem one_inside {v} (h : v.elim (·.1.val < P.cts) (·.1.val < P.pairs.length)) :
    one v ∈ inside P := fun w hw => by
  obtain rfl : w = v := by_contra fun e => hw (Pi.single_eq_of_ne e _)
  exact h
theorem pair_lt (hP : P.Ok k) {p : Pr} (hp : p.Uses k) : (P.pair p).val < P.pairs.length :=
  (List.getElem?_eq_some_iff.1 (hP.paired p hp).2).1
theorem form_inside (hP : P.Ok k) (f : Lin) : P.form k f ∈ inside P := by
  have e : (inside P).mkQ ∘ₗ P.form k = 0 := lin_ext (fun a => ?_) ?_
  · exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun e f)
  · refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [Placing.form, lift_atom]
    rcases a with x | p | ⟨e, p⟩
    · dsimp only; split_ifs with h; exacts [one_inside (hP.inside x h), zero_mem _]
    · dsimp only; split_ifs with h; exacts [one_inside (pair_lt hP h), zero_mem _]
    · exact zero_mem _
  · refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [Placing.form, lift_one]
    exact fun v h => absurd rfl h
theorem within_mono {β : Type} {ok : Form → Prop} {p : Rounds G β} : ∀ {n n'}, p.Within ok n → n ≤ n' → p.Within ok n' := by
  induction p with
  | done b => exact fun _ _ => trivial
  | step toss say v c ih => exact fun h e => ⟨h.1.trans e, h.2.1, fun x => ih x (h.2.2 x) (by omega)⟩
def later (k : Layout.Kind) (n : ℕ) : ℕ := #{x : Lab | n ≤ x.round k}
theorem card_split {ι : Type} {_ : Fintype ι} (f : ι → ℕ) (p : ι → Prop) (n : ℕ) {_ : DecidablePred fun x => p x ∧ f x = n} :
    #{x | p x ∧ f x = n} + #{x | n + 1 ≤ f x} ≤ #{x | n ≤ f x} := by
  rw [← card_union_of_disjoint]
  · refine card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hx with h | h
    · exact (mem_filter.1 h).2.2.ge
    · exact Nat.le_of_succ_le (mem_filter.1 h).2
  · exact disjoint_filter.2 fun x _ h h' => by have := h.2; omega
theorem order_le (V : View) (n : ℕ) : (V.order P n).length + later V.k (n + 1) ≤ later V.k n := by
  rw [View.order, List.length_mergeSort, length_toList]
  exact card_split (Lab.round V.k) V.Shows n
theorem within_steps (hP : P.Ok k) (dst : Option ℕ) : ∀ f n (V : View), V.k = k →
    (steps P dst f n V : Rounds G _).Within (· ∈ inside P) (later k n)
  | 0, _, _, _ => trivial
  | f + 1, n, V, hk => by
    have hl := order_le (P := P) V n
    rw [hk] at hl
    refine ⟨by rw [List.length_map]; omega, fun y hy => ?_, fun h => ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact hk ▸ form_inside hP _
    · dsimp only
      split_ifs
      · exact within_mono (within_steps hP dst f (n + 1) _ hk) (by rw [List.length_map]; omega)
      · trivial
theorem lists_steps (dst : Option ℕ) : ∀ f n (V : View), 5 ≤ n → (steps P dst f n V : Rounds G _).Lists false
  | 0, _, _, _ => fun _ => rfl
  | f + 1, n, V, hn => by
    refine ⟨rfl, by simp [show n ≠ 4 by omega], fun h => ?_⟩
    dsimp only
    split_ifs
    · exact lists_steps dst f (n + 1) _ (by omega)
    · exact fun _ => rfl
theorem base_apart (k : Layout.Kind) : Injective k.base := by
  intro p q e
  cases k <;> rcases p with (⟨_, _⟩ | _ | _) | _ <;> rcases q with (⟨_, _⟩ | _ | _) | _ <;>
    simp_all [Kind.base, Fin.ext_iff]
  omega
theorem base_uses (t : Task G) (p : Place) : ((kindOf t).base p).Uses (kindOf t) := by
  obtain ⟨_ | ⟨S, home, no, K⟩ | _⟩ := t
  · exact .inl rfl
  · rcases p with (_ | _ | x) | _
    · exact (nofun : Kind.block ≠ .keygen)
    · exact ⟨trivial, (by decide : 3 * 0 < 2946)⟩
    · exact .inr (.inl ⟨x, rfl⟩)
    · exact rfl
  · rcases p with (_ | _ | x) | l
    · exact (nofun : Kind.reshare ≠ .keygen)
    · exact ⟨trivial, (by decide : 2 * 0 < 2946)⟩
    · exact .inr (.inl ⟨x, rfl⟩)
    · exact .inr (.inr ⟨rfl, l, rfl⟩)
theorem fits (P : Placing) (t : Task G) (hP : P.Ok (kindOf t)) (r : Moulin.Proof.Row) :
    (P.layout (kindOf t) r t.to : Layout G).Fits t where
  pairs := hP.pairs
  norm a := (hP.norm a).trans (mul_le_mul_of_nonneg_right (by
    generalize Layout.block _ = b
    cases b <;> norm_num [normCap]) (sum_nonneg fun _ _ => sq_nonneg _))
  short h := hP.short fun e => by rw [e] at h; cases h
  base := ⟨fun p q e => by
      have h := base_apart _ (hP.apart (base_uses t _) (base_uses t _) e)
      exact (Sum.map_injective.2 ⟨LeftInverse.injective spotNo_at, injective_id⟩) h,
    fun p => hP.inside _ (base_uses t _)⟩
  shown p c := fun ⟨s, hs, e⟩ => by
    obtain rfl : P.pair (.sign s) = p := congrArg Prod.fst e
    exact pair_lt hP (p := .sign s) ⟨hs, hs⟩
  within cells g y := by
    show Rounds.Within _ (ite _ _ _) _
    split_ifs
    · exact within_mono (within_steps hP _ _ _ _ rfl) ((card_le_univ _).trans (card_lab.trans_le (by norm_num)))
    · trivial
  lists cells g y := by
    show Rounds.Lists (ite _ _ _) _
    split_ifs
    · obtain ⟨f, hf⟩ : ∃ f, (kindOf t).last - 3 = f + 1 := by cases kindOf t <;> exact ⟨_, rfl⟩
      rw [hf]
      refine ⟨rfl, by simp, fun h => ?_⟩
      dsimp only
      split_ifs
      · exact lists_steps _ f 5 _ le_rfl
      · exact fun _ => rfl
    · exact nofun
theorem layoutsFit (h : PlacingOk) : LayoutsFit := fun _ t r _ => fits _ t (h _) r
end Block.Joined.Names
