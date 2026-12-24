import Graupel.Adaptive.Keygen.Witness.CommitteeSpec
import Graupel.Adaptive.Keygen.Witness.ManyAll
import Graupel.Adaptive.Keygen.Proof.Committees.Splits
/-! # Many committees: the witnesses -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Committees.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole.Start (merge merge_none)
open Graupel.Keygen.Whole.Mirror (map_same)
open Net (Base Tables tables)
open Many (Stand plainly)
open scoped ENNReal
variable {K : ℕ} {T N : Fin K → ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {k : Fin K}

/-- The game holds the state of Many in committee k, and the layer holds its list of falls. -/
def Twin (v : Stand (T k) (N k) D F × Tables (N k)) (u : List Party × Halls T N loads D F c × Answers) : Prop :=
  u.1 = v.1.2.1 ∧ (u.2.1 k).1 = v.1 ∧ v.2 = merge u.2.2 (u.2.1 k).2 ∧ Few v.1
theorem twin_step (z x v u) (e : Twin v u) : Coupled (fun r r' => False ∨ r.1 = r'.1 ∧ Twin r.2 r'.2) 1 0
    (under (ro (tables (N k))) (plainly loads c n (reading (N k) z)) x v)
    (under (under (ro dist) (answer T N loads D F c n z)) (capped T N D F k) x u) := by
  obtain ⟨v, X⟩ := v
  obtain ⟨L, u, t⟩ := u
  obtain ⟨e₀, e₁, e₂, few⟩ := e
  dsimp only at e₀ e₁ e₂ few
  have pass (L' : List Party) (q : ∀ i, x = .fall i → Many.Falls (T k) (N k) v.2.1 i)
      (keep : ∀ r ∈ (lawWith (ro (tables (N k))) (plainly loads c n (reading (N k) z) x v) X).support, L' = r.1.2.2.1)
      (form : capped T N D F k x L = (·, L') <$> call (R := Move.Ans T N D F) ⟨k, x⟩) :
      Coupled (fun r r' => False ∨ r.1 = r'.1 ∧ Twin r.2 r'.2) 1 0 (under (ro (tables (N k))) (plainly loads c n (reading (N k) z)) x (v, X))
        (under (under (ro dist) (answer T N loads D F c n z)) (capped T N D F k) x (L, u, t)) := by
    have hall := law_hall (n := n) z x (u k) t
    rw [e₁, ← e₂] at hall
    obtain same | ⟨⟨i, a, b⟩, -⟩ := loosely_eq (loads := loads) (c := c) (n := n) (s := reading (N k) z) (x := x) few X
    swap; · exact absurd (q i a) b
    have same := same.symm.trans hall
    rw [under, under, form, lawWith_map, lawWith_call, near_eq, PMF.map_comp, PMF.map_comp]
    refine (congrArg (Coupled _ 1 0 · _) ((congrArg (PMF.map _) same).trans (PMF.map_comp ..))).mpr (map_same _ fun r hr => ?_)
    have mem := (congrArg (_ ∈ PMF.support ·) same).mpr ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
    exact .inr ⟨rfl, keep _ mem, show (update u k r.1.2 k).1 = r.1.2.1 by rw [update_self],
      congrArg (fun y : Hall _ _ loads D F c => merge r.2 y.2) (update_self k r.1.2 u).symm, plainly_few few mem⟩
  by_cases q : ∃ i, x = .fall i
  · obtain ⟨i, rfl⟩ := q
    obtain ⟨w, L₀, S⟩ := v
    subst e₀
    by_cases f : Many.Falls (T k) (N k) L i
    · refine pass (L ++ [i]) (fun _ e => by cases e; exact f) (fun r hr => ?_) (if_pos f)
      rw [Many.plainly_fall, if_pos f] at hr
      rw [mem_lawWith_pure.1 hr]
    · rw [under, under, Many.plainly_fall, if_neg f, show capped T N D F k (.fall i) L = pure (none, L) from if_neg f]
      exact Eq.mpr (congrArg₂ (Coupled _ 1 0) (PMF.pure_map ..) (PMF.pure_map ..)) (Coupled.pure (.inr ⟨rfl, rfl, e₁, e₂, few⟩))
  · refine pass L (fun i e => absurd ⟨i, e⟩ q) (fun r hr => e₀.trans ?_) (by cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ q)
    obtain ⟨w, L₀, S⟩ := v
    rcases x with y | i | ⟨j, y⟩ | j | ⟨j, i, y, held⟩ | ⟨e, d⟩ | d | j
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
    · exact absurd ⟨_, rfl⟩ q
    · rw [Many.plainly_within] at hr
      rcases e : S[j]?.filter _ with _ | u <;> rw [e] at hr
      · rw [mem_lawWith_pure.1 hr]
      · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
    · rw [Many.plainly_coin] at hr
      split_ifs at hr
      · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
      · rw [mem_lawWith_pure.1 hr]
    · rw [Many.plainly_pass] at hr
      split_ifs at hr
      · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; rfl
      · rw [mem_lawWith_pure.1 hr]
    · rw [mem_lawWith_pure.1 hr]
theorem contains : Contains := fun K T N loads D E F c n k h1 _ l _ A => by
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ forge T N loads D F c n _ from Env.pr_nonneg ..), Many.forge_eq, forge_eq, mean_filled l]
  refine mean_mono _ fun s _ => le_mean _ fun z _ => ?_
  have go := Keygen.Whole.Mirror.run (Lost := fun _ => False) (fun _ _ q => q.elim)
    (twin_step (loads := loads) (c := c) (n := n) (k := k) (filled s z)) (A s) (s := (Many.start, fun _ => none))
    (t := ([], fun _ => .start .., fun _ => none)) ⟨rfl, rfl, merge_none.symm, zero_lt_two.trans_le h1, nofun⟩
  rw [reading_filled l] at go
  rw [run, embedded, mean_lawWith_map, mean_lawWith_serve, reading_filled l]
  refine (go _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨⟨i, f⟩, v, X⟩ ⟨_, L, u, t⟩ (e | ⟨⟨⟩, -, e₁, e₂, few⟩)
  · exact e.elim
  dsimp only at e₁ e₂ few
  subst e₁ e₂
  refine le_of_eq_of_le ?_ (mean_lawWith_map ..).ge
  refine Eq.trans ?_ (mean_congr _ fun y _ => congrArg ind (propext ⟨fun q => ⟨few.1, q⟩, And.right⟩))
  show mean (lawWith _ (Option.elim (u k).1.2.2[i]? _ _) (merge t (u k).2)) _ = mean (lawWith _ (Option.elim (u k).1.2.2[i]? _ _) t) _
  cases (u k).1.2.2[i]? with
  | none => exact (mean_pure ..).trans (mean_pure (_, t) fun r : Prop × Answers => ind r.1).symm
  | some y => exact mean_later ..
theorem won : Won := fun K T N _ D E F c n k h1 h2 h3 h4 msg =>
  (Many.Control.claims.2.1 _ _ D E F c n h1 h2 h3 h4 msg).trans_le (contains K T N _ D E F c n k h1 h2 h3 h4 _)
theorem fall_eq (z) (u : Halls T N loads D F c) {i : Party} (a : i.val < N k) (b : i ∉ (u k).1.2.1) :
    ∃ y u', answer T N loads D F c n z ⟨k, .fall i⟩ u = pure (some y, u') ∧ (u' k).1.2.1 = (u k).1.2.1 ++ [i] := by
  have e := loosely_fall (loads := loads) (c := c) (n := n) (reading (N k) z) (u k).1.1 (u k).1.2.1 (u k).1.2.2 i
  rw [if_pos ⟨a, b⟩] at e
  refine ⟨(u k).1.2.2.map fun v => (free loads c i v.2).1, update u k (((u k).1.1, (u k).1.2.1 ++ [i],
    (u k).1.2.2.map fun v => (v.1, (free loads c i v.2).2)), (u k).2), ?_, by rw [update_self]⟩
  show _ <$> _ <$> (loosely loads c n (reading (N k) z) (.fall i) ((u k).1.1, (u k).1.2.1, (u k).1.2.2)).serve _ _ = _
  rw [e]; rfl
theorem served : Served := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ z u _ a b => fall_eq z u a b
theorem falls_law (z) (L : List Party) (u : Halls T N loads D F c) (t) (nodup : ((u k).1.2.1 ++ L).Nodup) (low : ∀ i ∈ L, i.val < N k) :
    ∀ r ∈ (lawWith (under (ro dist) (answer T N loads D F c n z)) (L.mapM fun i => call (R := Move.Ans T N D F) ⟨k, .fall i⟩) (u, t)).support,
      (r.2.1 k).1.2.1 = (u k).1.2.1 ++ L := fun r hr => by
  induction L generalizing u t r with
  | nil => rw [mem_lawWith_pure.1 hr, List.append_nil]
  | cons i L ih =>
    obtain ⟨y, u', e, f⟩ := fall_eq (n := n) z u (low i List.mem_cons_self)
      fun q => (List.nodup_append.1 nodup).2.2 i q i List.mem_cons_self rfl
    rw [List.mapM_cons] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call, under, e] at ha
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    rw [mem_lawWith_pure.1 hb] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    exact (ih u' t (by rw [f]; simpa using nodup) (fun j q => low j (List.mem_cons_of_mem _ q)) a ha).trans (by rw [f]; simp)
theorem voids : Voids := fun K T N loads D E F c n k _ _ _ _ L B nodup low many => by
  refine le_antisymm (ENNReal.ofReal_eq_zero.1 ?_) (Env.pr_nonneg ..)
  rw [forge_eq]
  refine (mean_congr _ fun z _ => (mean_congr _ fun r hr => ?_).trans (mean_const ..)).trans (mean_const ..)
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  have lost : Lost k y.2 := lawWith_inv (stays z) _ (show Lost k a.2 from many.trans_eq (congrArg List.length
    (falls_law (k := k) z L (fun _ => .start ..) _ nodup low a ha)).symm) y hy
  exact (mean_lawWith_map ..).trans ((mean_congr _ fun _ _ => ind_neg fun l => l.1.not_ge lost).trans (mean_const ..))
theorem fall_pure (z) (u : Halls T N loads D F c) (j : Fin K) (i : Party) :
    ∃ y v, answer T N loads D F c n z ⟨j, .fall i⟩ u = pure (y, update u j v) := by
  obtain ⟨y, e0⟩ : ∃ y, loosely loads c n (reading (N j) z) (.fall i) ((u j).1.1, (u j).1.2.1, (u j).1.2.2) = pure y :=
    ⟨_, loosely_fall ..⟩
  refine ⟨y.1, (y.2, (u j).2), ?_⟩
  show _ <$> _ <$> (loosely loads c n (reading (N j) z) (.fall i) ((u j).1.1, (u j).1.2.1, (u j).1.2.2)).serve _ _ = _
  rw [e0]; rfl
theorem falls_other {j : Fin K} (ne : j ≠ k) (z) (L : List Party) (u : Halls T N loads D F c) (t) :
    ∀ r ∈ (lawWith (under (ro dist) (answer T N loads D F c n z)) (L.mapM fun i => call (R := Move.Ans T N D F) ⟨j, .fall i⟩) (u, t)).support,
      r.2.1 k = u k ∧ r.2.2 = t := fun r hr => by
  induction L generalizing u t r with
  | nil => rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, rfl⟩
  | cons i L ih =>
    obtain ⟨y, v, e⟩ := fall_pure (n := n) z u j i
    rw [List.mapM_cons] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call, under, e] at ha
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    rw [mem_lawWith_pure.1 hb] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    have := ih (update u j v) t a ha
    exact ⟨this.1.trans (update_of_ne ne.symm ..), this.2⟩

theorem beside_le {j : Fin K} (ne : j ≠ k) (h1 : 2 ≤ T k) (l : N k ≤ 128) (L : List Party) (A : Many.Adversary (T k) (N k) D F) :
    Many.forge (T k) (N k) loads D F c n A ≤ forge T N loads D F c n (fun z =>
      (L.mapM fun i => call (R := Move.Ans T N D F) ⟨j, .fall i⟩) >>= fun _ => embedded T N D F k A z) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ forge T N loads D F c n _ from Env.pr_nonneg ..), Many.forge_eq, forge_eq, mean_filled l]
  refine mean_mono _ fun s _ => le_mean _ fun z _ => ?_
  rw [run, mean_lawWith_seq]
  refine le_mean _ fun a ha => ?_
  obtain ⟨e1, e2⟩ := falls_other (k := k) ne _ L _ _ a ha
  obtain ⟨a0, u0, t0⟩ := a
  dsimp only at e1 e2
  subst e2
  have go := Keygen.Whole.Mirror.run (Lost := fun _ => False) (fun _ _ q => q.elim)
    (twin_step (loads := loads) (c := c) (n := n) (k := k) (filled s z)) (A s) (s := (Many.start, fun _ => none))
    (t := ([], u0, fun _ => none)) ⟨rfl, congrArg Prod.fst e1, merge_none.symm.trans (congrArg (fun y : Hall _ _ loads D F c => merge (fun _ => none) y.2) e1.symm), zero_lt_two.trans_le h1, nofun⟩
  rw [reading_filled l] at go
  dsimp only
  rw [embedded, mean_lawWith_map, mean_lawWith_serve, reading_filled l]
  refine (go _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨⟨i, f⟩, v, X⟩ ⟨_, L, u, t⟩ (e | ⟨⟨⟩, -, e₁, e₂, few⟩)
  · exact e.elim
  dsimp only at e₁ e₂ few
  subst e₁ e₂
  refine le_of_eq_of_le ?_ (mean_lawWith_map ..).ge
  refine Eq.trans ?_ (mean_congr _ fun y _ => congrArg ind (propext ⟨fun q => ⟨few.1, q⟩, And.right⟩))
  show mean (lawWith _ (Option.elim (u k).1.2.2[i]? _ _) (merge t (u k).2)) _ = mean (lawWith _ (Option.elim (u k).1.2.2[i]? _ _) t) _
  cases (u k).1.2.2[i]? with
  | none => exact (mean_pure ..).trans (mean_pure (_, t) fun r : Prop × Answers => ind r.1).symm
  | some y => exact mean_later ..
theorem beside : Beside := fun _ _ _ _ _ _ _ _ _ _ h1 _ l _ _ ne L A => beside_le ne h1 l L A
theorem claims : Claims := ⟨contains, won, served, voids, beside⟩
end Graupel.Adaptive.Keygen.Committees.Control
