import Graupel.Adaptive.Keygen.Witness.HouseSpec
import Graupel.Adaptive.Keygen.Witness.WholeAll
import Graupel.Adaptive.Keygen.Proof.Whole.Houses
/-! # Many committees on real messages: the witnesses -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Houses.Control
open Classical Finset Function Common Common.Threshold Common.Channels
open Graupel.Keygen.Whole.Start (merge merge_none)
open Graupel.Keygen.Whole.Mirror (map_same)
open Net (Seat Base)
open Committees (mean_filled reading_filled)
open scoped ENNReal
set_option exponentiation.threshold 600
set_option linter.unusedSectionVars false
variable {K : ℕ} {T N : Fin K → ℕ} {J : (k : Fin K) → Rounds.Joint (N k)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {c : Count} {n Q : ℕ} {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀} {k : Fin K} (d : (k : Fin K) → Drawn n κ (N k))
  (z : Moulin.Engine.Crs (Base 128))

/-- The game holds the state of Whole in committee k, and the layer holds its list of falls. -/
def Twin (v : Inside (T k) (J k) F n × Tab (Two (RoundsKeyed.Cell.Ans (N := N k)) fun _ : K₀ × Made.Label κ (N k) => Key))
    (u : List Party × Halls T N J F n κ × Answers) : Prop :=
  u.1 = listed v.1 ∧ (u.2.1 k).1 = v.1 ∧ v.2 = joined u.2.2 (u.2.1 k).2 ∧ (listed v.1).length < T k
theorem twin_step (x v u) (e : Twin v u) : Coupled (fun r r' => False ∨ r.1 = r'.1 ∧ Twin r.2 r'.2) 1 0
    (under (ro (ν κ (N k))) (tight (T := T k) (J := J k) (F := F) loads Q (d k) (Committees.reading _ z)) x v)
    (under (under (ro dist) (answer T N J loads F n Q κ d z)) (capped T N J F n κ k) x u) := by
  obtain ⟨v, X⟩ := v
  obtain ⟨L, u, t⟩ := u
  obtain ⟨e₀, e₁, e₂, few⟩ := e
  dsimp only at e₀ e₁ e₂ few
  subst e₀ e₁ e₂
  have pass (L' : List Party) (same : step (T k) (J k) loads F n Q κ (d k) (Committees.reading _ z) x (u k).1 =
        tight loads Q (d k) (Committees.reading _ z) x (u k).1)
      (keep : RoundsKeyed.Stays (fun _ => True) (fun r => L' = listed r.2 ∧ (listed r.2).length < T k)
        (tight loads Q (d k) (Committees.reading _ z) x (u k).1))
      (form : capped T N J F n κ k x (listed (u k).1) = (·, L') <$> call (R := Move.Ans T N J F n κ) ⟨k, x⟩) :
      Coupled (fun r r' => False ∨ r.1 = r'.1 ∧ Twin r.2 r'.2) 1 0
        (under (ro (ν κ (N k))) (tight loads Q (d k) (Committees.reading _ z)) x ((u k).1, joined t (u k).2))
        (under (under (ro dist) (answer T N J loads F n Q κ d z)) (capped T N J F n κ k) x (listed (u k).1, u, t)) := by
    rw [under, under, form, lawWith_map, lawWith_call, near_eq, same, law_kept, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine map_same _ fun r hr => .inr ⟨rfl, (mem_kept keep hr).1, ?_, ?_, (mem_kept keep hr).2⟩
    · exact congrArg Prod.fst (update_self k (r.1.1.2, r.1.2) u)
    · exact congrArg (fun y : Hall _ _ F n κ => joined r.2 y.2) (update_self k (r.1.1.2, r.1.2) u).symm
  by_cases q : ∃ j, x = .fall j
  · obtain ⟨j, rfl⟩ := q
    by_cases f : Many.Falls (T k) (N k) (listed (u k).1) j.party
    · refine pass _ (by rw [step_fall, tight_fall, if_pos f, if_pos ⟨f.1, f.2.1⟩]) ?_ (if_pos f)
      rw [tight_fall, if_pos f]; exact ⟨rfl, f.2.2⟩
    · rw [under, under, tight_fall, if_neg f, show capped T N J F n κ k (.fall j) _ = pure (none, _) from if_neg f]
      exact Eq.mpr (congrArg₂ (Coupled _ 1 0) (PMF.pure_map ..) (PMF.pure_map ..)) (Coupled.pure (.inr ⟨rfl, rfl, rfl, rfl, few⟩))
  · have nf (j) : x ≠ .fall j := fun e => q ⟨j, e⟩
    exact pass _ (step_eq _ _ nf _) ((tight_still _ _ nf _).mono fun _ e => ⟨e.symm, e ▸ few⟩)
      (by cases x <;> first | rfl | exact absurd rfl (nf _))
omit d z in
theorem contains : Contains := fun K T N J loads E F c n Q K₀ _ _ κ k h1 _ l A => by
  beta_reduce
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ forge T N J loads F c n Q κ _ from Env.pr_nonneg ..), entire_eq, forge_eq, mean_apiece _ k]
  refine mean_mono _ fun a _ => le_mean _ fun f _ => ?_
  rw [mean_filled l]
  refine mean_mono _ fun s _ => le_mean _ fun z _ => ?_
  obtain ⟨d, rfl, e⟩ : ∃ d : (k : Fin K) → Drawn n κ (N k), a = d k ∧ update f k a = d := ⟨update f k a, by rw [update_self], rfl⟩
  rw [e]
  have go := Keygen.Whole.Mirror.run (Lost := fun _ => False) (fun _ _ q => q.elim)
    (twin_step (loads := loads) (Q := Q) (k := k) d (Committees.filled s z)) (A (s, shown N n κ d k))
    (s := ((Hall.start (T k) (J k) F n κ).1, fun _ => none)) (t := ([], fun _ => .start .., fun _ => none))
    ⟨rfl, rfl, merge_none.symm.trans (congrArg (merge · _) merge_none.symm), zero_lt_two.trans_le h1⟩
  rw [reading_filled l] at go
  rw [run, embedded, mean_lawWith_map, mean_lawWith_serve, reading_filled l]
  refine (go _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro ⟨y, v, X⟩ ⟨_, L, u, t⟩ (e | ⟨⟨⟩, -, e₁, e₂, few⟩)
  · exact e.elim
  dsimp only at e₁ e₂ few ⊢
  subst e₁ e₂
  rw [law_kept, mean_map]
  exact mean_mono _ fun _ _ => ind_mono fun q => ⟨few, q⟩
omit d z in
theorem won : Won := fun K T N J _ E F c n Q K₀ _ _ κ k h1 h2 h3 z when msg a b e f =>
  (Entire.Control.claims.1 _ _ _ E F c n Q K₀ κ z when msg h1 h2 h3 a b e f).trans_le (contains K T N J _ E F c n Q K₀ κ k h1 h2 h3 _)
theorem fall_eq (l : N k ≤ 128) (u : Halls T N J F n κ) {j : Seat (N k)} (b : j.party ∉ listed (u k).1) :
    ∃ y u', answer T N J loads F n Q κ d z ⟨k, .fall j⟩ u = pure (some y, u') ∧ listed (u' k).1 = j.party :: listed (u k).1 := by
  exact ⟨_, update u k ((felled (d k) j (u k).1).2, (u k).2),
    by rw [answer, step_fall, if_pos ⟨(Net.party_val l j).trans_lt j.2, b⟩]; rfl, by rw [update_self]; rfl⟩
omit d z in
theorem served : Served := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l d z u _ b => fall_eq d z l u b
theorem falls_law (l : N k ≤ 128) (L : List (Seat (N k))) (u : Halls T N J F n κ) (t) (nodup : L.Nodup) (new : ∀ j ∈ L, j.party ∉ listed (u k).1) :
    ∀ r ∈ (lawWith (under (ro dist) (answer T N J loads F n Q κ d z)) (L.mapM fun j => (fun _ => ()) <$>
      call (R := Move.Ans T N J F n κ) ⟨k, .fall j⟩) (u, t)).support, L.length + (listed (u k).1).length ≤ (listed (r.2.1 k).1).length := fun r hr => by
  induction L generalizing u t r with
  | nil => rw [mem_lawWith_pure.1 hr]; simp
  | cons i L ih =>
    obtain ⟨y, u', e, f⟩ := fall_eq (loads := loads) (Q := Q) d z l u (new i List.mem_cons_self)
    rw [List.mapM_cons] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨a, ha', rfl⟩ := mem_lawWith_map.1 ha
    rw [lawWith_call, under, e] at ha'
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha'
    rw [mem_lawWith_pure.1 hb] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    have := ih u' t nodup.of_cons (fun j m q => by
      rw [f] at q
      rcases List.mem_cons.1 q with q | q
      · have : j = i := Fin.ext ((Net.party_val l j).symm.trans ((congrArg Fin.val q).trans (Net.party_val l i)))
        exact (List.nodup_cons.1 nodup).1 (this ▸ m)
      · exact new j (List.mem_cons_of_mem _ m) q) a ha
    rw [f] at this
    simp only [List.length_cons] at this ⊢
    omega
omit d z in
theorem voids : Voids := fun K T N J loads E F c n Q K₀ _ _ κ k _ _ l L B nodup many => by
  refine le_antisymm (ENNReal.ofReal_eq_zero.1 ?_) (Env.pr_nonneg ..)
  rw [forge_eq]
  refine (mean_congr _ fun d _ => (mean_congr _ fun z _ => (mean_congr _ fun r hr => ?_).trans (mean_const ..)).trans (mean_const ..)).trans
    (mean_const ..)
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  have lost : Lost k y.2 := lawWith_inv (stays_lost d z) _ (show Lost k a.2 from many.trans ((Nat.le_add_right ..).trans
    (falls_law d z l L (fun _ => .start ..) _ nodup (fun _ _ => nofun) a ha))) y hy
  exact (mean_congr _ fun _ _ => ind_neg fun q => q.1.not_ge lost).trans (mean_const ..)
omit d z in
theorem claims : Claims := ⟨contains, won, served, voids⟩
end Graupel.Adaptive.Keygen.Houses.Control
