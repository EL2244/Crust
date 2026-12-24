import Graupel.Adaptive.Keygen.Proof.ManyRounds.ByRunsGap
import Graupel.Adaptive.Keygen.Proof.Rounds.Costs
/-! # The guess among runs: the claims -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.ByRuns
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Common.Channels (win)
open Moulin.Engine (Crs distM)
open Net (Seat Base Far string)
open Rounds (Joint Tag bottom)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {T N n Q : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {α : Type}

variable {shown : J.KeyName → Prop}
theorem Discreet.map {β : Type} {C} {X : Prog (Move T J F) (Move.Ans T J F) α} (f : α → β) (e : Discreet T J F shown C X) :
    Discreet T J F shown C (f <$> X) := by
  induction X generalizing C with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (e b)
  | ask x k ih => exact ⟨e.1, fun r => ih r (e.2 r)⟩
theorem discreet_narrowed (A : Adversary T J F) (z) : Discreet T J F shown ∅ (narrowed T J F shown A z) := by
  refine Discreet.map _ ?_
  generalize (∅ : Finset Party) = C
  generalize A z = X
  induction X generalizing C with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b C
  | ask x k ih =>
    by_cases q : Fitting T J F shown C x
    · rcases x with _ | i | _ | (_ | _ | _ | _ | _ | _ | t | _ | _) <;> first | exact ⟨trivial, fun r => ih r _⟩ | skip
      all_goals
        simp only [Prog.serve, if_pos q]
        exact ⟨q, fun r => ih r C⟩
    · rcases x with _ | i | _ | (_ | _ | _ | _ | _ | _ | t | _ | _) <;> first | exact absurd trivial q | skip
      all_goals
        simp only [Prog.serve, if_neg q]
        exact ih (some none) C
theorem narrowed_calls {A : Adversary T J F} {o : Move T J F → Bool} {k s} (u : Law.Calls o (A s) k) : Law.Calls o (narrowed T J F shown A s) k := by
  refine Law.calls_map.2 (Keygen.Whole.Counting.serve_one (fun x C => ?_) u _)
  rcases x with _ | i | _ | (_ | _ | _ | _ | _ | _ | t | _ | _) <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | skip
  all_goals
    dsimp only
    split_ifs
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem filters : Filters := fun _ _ _ _ _ _ _ _ _ A _ _ _ _ _ _ _ u _ => ⟨discreet_narrowed A,
  fun s => narrowed_calls (u.oracles s), fun s => narrowed_calls (u.hashes s), fun s => narrowed_calls (u.later s), fun s => narrowed_calls (u.early s)⟩
theorem win_cells (p : Wire.Code J.late Prop) (y : Sheet J × Tosses.State (J.plan ∅)) :
    win (bottom J) (Rounds.cells J p) y = win (ro (Wire.Cell.law J.late)) p fun z => y.1 (.inl z) := by
  rw [win, win, Rounds.cells, lawWith_via, ← lawWith_abs (h' := ro (Wire.Cell.law J.late)) (fun y : Sheet J × Tosses.State (J.plan ∅) => fun z => y.1 (.inl z))
    (fun x ⟨Y, w⟩ => ?_) p y, mean_map]
  rw [lawWith_call]
  simp only [Keygen.Links.both, PMF.map_comp]
  rcases e : Y (.inl x) with _ | v
  · rw [show Rounds.ground J (.inl x) Y = _ from ro_none _ e, ro_none _ (T := fun z => Y (.inl z)) e, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun z => ?_))
    dsimp only [comp]
    by_cases q : z = x
    · subst q; simp only [update_self]
    · have ne : (Sum.inl z : Wire.Cell J.late ⊕ Tag J) ≠ .inl x := fun f => q (Sum.inl.inj f)
      simp only [update_of_ne ne]
      unfold update
      split_ifs
      rfl
  · rw [show Rounds.ground J (.inl x) Y = _ from ro_some _ e, ro_some _ (T := fun z => Y (.inl z)) e, PMF.pure_map]; rfl
attribute [local irreducible] Moulin.Engine.crs won in
theorem uncaps : Uncaps := fun T N J loads E F c n Q A qH q M m h1 h2 h3 u shown hidden fair big => by
  let h : Seat N := ⟨0, by omega⟩
  let φ : Verdict T J F (Rounds.Nonces N × Forgery types) := fun f v t => win (ro (Wire.Cell.law J.late)) (won T J F c f v) t
  have form (Q) : ENNReal.ofReal (forge T J loads F c n Q A) = mean (distM 0 Moulin.Engine.crs) fun s =>
      loose n Q loads s φ (A s) (.start J) (outset T J F) := by
    rw [forge_eq]
    exact congrArg _ (funext fun s => (mean_lawWith_serve ..).trans (congrArg _ (funext fun r => win_cells ..)))
  have p0 : (0 : ℝ) ≤ 2 * M / 2 ^ 256 := by positivity
  have f0 : 0 ≤ forge T J loads F c n n A := Env.pr_nonneg ..
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg f0 p0), ENNReal.ofReal_add f0 p0, form, form, ← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  obtain ⟨s, rfl⟩ : ∃ s' : Crs (Far N h), string s' = s := ⟨⟨s.a, s.ka, s.ca, s.cb, s.cm, s.Ae, s.W⟩, rfl⟩
  have ok : Sane n h shown (.start J) (outset T J F) := ⟨⟨fun _ _ m => absurd m List.not_mem_nil, nofun, nofun, fun _ => Nat.zero_le _⟩,
    fun _ q => absurd rfl q, ⟨List.nodup_nil, nofun⟩, fun _ _ _ _ _ => hidden⟩
  replace fair := fair (string s)
  have few : Law.Calls isPass (A (string s)) M := (Rounds.fewer (o := isPass)
    (fun x => by cases x <;> first | exact Nat.zero_le _ | exact le_rfl) (u.later _))
  have one (f v t) : φ f v t ≤ 1 := Channels.win_le_one ..
  have gap {Q} (big : n ≤ Q) := gap_le (s := s) (loads := loads) (L := []) big _ fair few ok
  simp only [hits, List.map_nil, List.sum_nil, zero_add] at gap
  have two : ENNReal.ofReal (2 * M / 2 ^ 256) = M / 2 ^ 256 + M / 2 ^ 256 := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat, two_mul, ENNReal.add_div]
  rw [two, ← add_assoc]
  refine (near_both one _ [] _ _).1.trans (add_le_add ?_ (gap big))
  rw [cap_eq big _ fair ok]
  exact (near_both one _ [] _ _).2.trans (add_le_add_right (gap le_rfl) _)
theorem holds_of {b : Net.Bound} (e : ManyRounds.Holds b) : Holds b :=
  fun T N J loads E F c n Q A qH q M m h1 h2 h3 u shown ε hidden fair big ε0 blind right =>
  (uncaps T N J loads E F c n Q A qH q M m h1 h2 h3 u shown hidden fair big).trans ((add_comm ..).trans_le (add_le_add_right
    (e T N J loads E F c n n A qH q M m h1 h2 h3 u ε ε0 blind right) _))
theorem fromStandard_of (e : ManyRounds.FromStandard) : FromStandard := fun x u =>
  ⟨fun y v => holds_of ((e x u).1 y v), fun p pre S a b => holds_of ((e x u).2 p pre S a b)⟩
end Graupel.Adaptive.Keygen.ManyRounds.ByRuns
