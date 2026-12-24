import Graupel.Keygen.Joins.Proof.Engine.Link
/-! # Key generation before any later game: each call keeps the relation -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Bridge
open Classical Finset Function Common
open _root_.Graupel.Keygen.Joins (After Naming Formed inside)
open _root_.Graupel.Keygen.Whole.Order _root_.Graupel.Keygen.Whole.Bridge

variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {D α : Type} (F : After D α)
  (P : Public) (κ : Made) (I : Whole.Ideal) (R : Others) (K : Party × Party → Key)
/-- The results of one call agree, unless a party has stored on a state that is not sound. -/
def Agree {ρ : Type} (r : (ρ × Stage F) × Answers) (r' : (ρ × (Kit × Bool × Run) × Under F) × Answers) : Prop :=
  Good T N C loads F (total P κ I R) K (lifted C κ) (r.1.2, r.2) →
    Spoilt T N C P κ I R r.1.2.2.1 ∨ r.1.1 = r'.1.1 ∧ Tie T N C F P κ I R K (r.1.2, r.2) (r'.1.2, r'.2)
/-- One call under the two hosts. -/
abbrev Joint (c : Call F ⊕ Names) (n : Option Names) (s : Run) (g : Rest F) (u : Under F) (t : Answers) : Prop :=
  Coupled (Agree T N C loads F P κ I R K) 1 0
    (lawWith (ro dist) (fixed T N C loads F (total P κ I R) (lifted C κ) c (n, s, g)) (sow P t))
    (lawWith (ro dist) (both T N C loads F K c ((chosenKit P κ I R, n.isSome, mirror N C P κ I R n s), u)) t)
variable {T N C loads F P κ I R K} {n : Option Names} {s : Run} {g : Rest F} {u : Under F}
  {t : Answers} (hg : Good T N C loads F (total P κ I R) K (lifted C κ) ((n, s, g), sow P t)) (hu : Games T N C F P κ I R K s g.2 u)
include hg hu

theorem joint_name (σ : Names) : Joint T N C loads F P κ I R K (.inr σ) n s g u t := by
  rw [Joint, fixed_name, both_name]
  refine Coupled.pure fun _ => .inr ⟨rfl, ?_⟩
  cases n with
  | some _ => exact ⟨rfl, rfl, hu⟩
  | none =>
    refine ⟨rfl, rfl, ?_⟩
    rcases hu with hu | hu
    · exact .inl hu
    · obtain ⟨j, -, hj⟩ := hg.order.someone hu.1
      cases (hg.early rfl j).symm.trans hj
omit hg in
theorem joint_stream (z : Oracle ⊕ Stream) : Joint T N C loads F P κ I R K (.inl (.inr (.inl z))) n s g u t := by
  rw [Joint, fixed_call, both_stream, ← via_call (plant _)]
  exact coupled_code P _ _ _ t fun _ _ _ _ => .inr ⟨rfl, rfl, rfl, hu⟩
omit hg in
theorem joint_later (m : F.Q) : Joint T N C loads F P κ I R K (.inl (.inl m)) n s g u t := by
  have e : u.2 = g.2.2 := by rcases hu with ⟨-, -, rfl⟩ | ⟨-, -, _, _, rfl, -⟩ <;> rfl
  rw [Joint, fixed_later, both_later, e]
  conv => enter [5, 2, 2]; rw [← plant_onOracle P]
  refine coupled_code P _ _ _ t fun a _ _ _ => .inr ⟨rfl, rfl, rfl, ?_⟩
  rcases hu with ⟨a, b, rfl⟩ | ⟨a, b, d, S, rfl, c⟩
  exacts [.inl ⟨a, b, rfl⟩, .inr ⟨a, b, d, S, rfl, c⟩]
theorem joint_step (ho : Orders) (hf : Fit T N C) (hc : ∀ k, |I.prepared.centre k| ≤ 1 / 2) (hI : I.Close κ.value) (i : Party)
    (r : Reply) (d : D) : Joint T N C loads F P κ I R K (.inl (.inr (.inr (i, r, d)))) n s g u t := by
  by_cases hi : i ∈ honest N C
  swap
  · rw [Joint, fixed_step, if_pos hi, both_other _ _ _ _ hi]
    exact Coupled.pure fun _ => .inr ⟨rfl, rfl, rfl, hu⟩
  rw [Joint, fixed_honest s n g hi, both_step _ _ _ _ hi]
  rcases n with _ | σ
  · have e (v : View) : v.take (s.round i) r = none := by rw [hg.early rfl i]; cases r <;> rfl
    rw [step_none (s := s.holding ..) (e _), step_none (s := mirror ..) (e _)]
    refine Coupled.pure fun _ => .inr ⟨rfl, rfl, rfl, ?_⟩
    have a : afterStep T N C K (chosenKit P κ I R) (mirror N C P κ I R none s) u i d false (mirror N C P κ I R none s) = u :=
      if_neg (by cases (mirror N C P κ I R none s).stored <;> simp)
    show Games T N C F P κ I R K s g.2 (afterStep T N C K _ _ u i d false (mirror N C P κ I R none s))
    rwa [a]
  rw [show mirror N C P κ I R (some σ) s = rekey (s.holding N C (some σ) (total P κ I R)) R.keys from rfl, step_rekey, via_map,
    Functor.map_map]
  refine coupled_code P _ _ _ t fun y t' hy good => ?_
  have st : Stepped T N C loads (s.holding N C (some σ) (total P κ I R)) i r (sow P t') y := (stepped hy).1
  have m : rekey y.2 R.keys = mirror N C P κ I R (some σ) { y.2 with held := 0 } := by
    rw [rekey, st.fixed.2.2.2]; rfl
  obtain ⟨f, o, g⟩ := g
  rcases hu with ⟨hb, ho', rfl⟩ | ⟨hb, fine, c, S, rfl, ho', hS, gives⟩
  · obtain rfl : o = none := ho'
    rcases early (s := s.holding ..) hb st with ⟨e, e'⟩ | ⟨e, a, e', e''⟩
    · have same : (raisedNote T N C F (lifted C κ i) i (s.round i) d y (f, none, g)).2 = (none, g) := by
        obtain ⟨_ | _ | _, y⟩ := y
        · rfl
        · unfold raisedNote; dsimp only; split_ifs <;> rfl
        · cases e'
      refine .inr ⟨rfl, rfl, by rw [← m], .inl ⟨e, congrArg Prod.fst same, ?_⟩⟩
      dsimp only
      rw [same, e']
      exact if_neg fun c => absurd c.2 (by rw [show (rekey y.2 R.keys).stored = none from e]; nofun)
    have hb' : y.2.stored.isSome := by rw [e'']; rfl
    have v : (s.holding N C (some σ) (total P κ I R)).view i = y.2.at N C 31 := by
      have := (good.settled ho hf hb').common 31 (by omega) le_rfl i hi
      rw [Run.view, e, show (s.holding N C (some σ) (total P κ I R)).sent = y.2.sent by rw [e'']]
      exact (congrArg (Option.getD · _) this).trans rfl
    by_cases fine : Sound T N C P κ I R { y.2 with held := 0 }
    swap
    · exact .inl ⟨hb', fine⟩
    have gives := gives_first (T := T) (s := { y.2 with held := 0 }) (s' := rekey y.2 R.keys) hc hI fine.1 good.keys rfl rfl d
    have shares := good.shares ho hf hb'
    obtain ⟨y₁, y⟩ := y
    dsimp only at e' e'' hb' v gives shares m ⊢
    subst e'
    have z : afterStep T N C K (chosenKit P κ I R) (rekey (s.holding N C (some σ) (total P κ I R)) R.keys)
        (.naming (chosenKeys P κ I), g) i d true (rekey y R.keys) = storeIt T N C K i (.storing (chosenKeys P κ I)
          (naming T N C (chosenKit P κ I R) (rekey y R.keys) (y.at N C 31) d) ∅, g) := by
      rw [afterStep, if_pos rfl, if_pos ⟨Option.isNone_iff_eq_none.2 hb, hb'⟩, ← v]; rfl
    refine .inr ⟨rfl, rfl, by rw [← m], .inr ⟨hb', fine, _, {i}, z.trans ((if_pos ⟨hi, notMem_empty i⟩).trans ?_), rfl, fun j => ?_, gives⟩⟩
    · refine Prod.ext rfl (congrArg (F.store · g) ?_)
      show (⟨_, _, _⟩ : Keygen.Joins.Stored D) = ⟨_, f, _⟩
      congr 1
      · exact (gives.2.2 i).trans (by rw [v]; rfl)
      · exact gives.2.1.trans shares.symm
    · rw [mem_singleton]
      refine ⟨fun c => by rw [c, e'']; exact update_self .., fun k => by_contra fun c => ?_⟩
      have k' : s.round j = 32 := (round_other st c).symm.trans k
      have : s.stored.isSome := (hg.order.stored j (hg.last j k') k').1
      rw [hb] at this; cases this
  · obtain rfl : o = some c.origin := ho'
    have a (b) : afterStep T N C K (chosenKit P κ I R) (rekey (s.holding N C (some σ) (total P κ I R)) R.keys)
        (.storing (chosenKeys P κ I) c S, g) i d b (rekey y.2 R.keys) =
          if b then storeIt T N C K i (.storing (chosenKeys P κ I) c S, g) else (.storing (chosenKeys P κ I) c S, g) := by
      rw [afterStep, if_neg (c := _ ∧ _) fun c => absurd hb (by rw [show s.stored = none from Option.isNone_iff_eq_none.1 c.1]; nofun)]
    refine .inr ⟨rfl, rfl, by rw [← m], .inr ?_⟩
    dsimp only
    rw [a]
    rcases late hg.order (hg.settled ho hf hb) hb hi st with rfl | ⟨l, rfl | rfl⟩
    · exact ⟨hb, fine, c, S, rfl, rfl, hS, gives⟩
    · refine ⟨hb, fine, c, S, rfl, rfl, fun j => (hS j).trans ?_, gives⟩
      by_cases e : j = i
      · subst e; exact iff_of_false l (by simp)
      · simp only [update_of_ne e]; rfl
    · refine ⟨hb, fine, c, insert i S, (if_pos rfl).trans ((if_pos ⟨hi, fun k => l ((hS i).1 k)⟩).trans ?_), rfl, fun j => ?_,
        gives⟩
      · refine Prod.ext rfl (congrArg (F.store · g) ?_)
        show (⟨_, _, _⟩ : Keygen.Joins.Stored D) = ⟨_, f, _⟩
        congr 1
        · exact gives.2.2 i
        · exact gives.2.1.trans (hg.shares ho hf hb).symm
      · rw [mem_insert, hS]
        by_cases e : j = i
        · subst e; exact iff_of_true (.inl rfl) (update_self ..)
        · simp only [update_of_ne e, e, false_or]; rfl
end Graupel.Keygen.Whole.Joins.Bridge
