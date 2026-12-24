import OutsideTables.Proof.Wire.Ties.Rel
import OutsideTables.Proof.Wire.Gates.Shape

/-! # On the middle board a guess is rarely true -/
noncomputable section
namespace OutsideTables.Wire.Ties
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Costs costs_iff Blur)
open MoulinCores.Wire.Locks (lazy_or)
open MoulinTables (Item)
open MoulinTables.Wire.Locks (reads_off reads_each test_stays leaves_bind leaves_all)
open Gates (price leaves_ite leaves_map mean_le_costs)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ} {α β : Type}

/-! ## The log -/
theorem opened_hear (S : Side R) (z) : (S.hear z).opened = S.opened := by unfold Side.hear; split_ifs <;> rfl
theorem log_hear (S : Side R) (z) : ∀ g ∈ S.log, g ∈ (S.hear z).log := by
  unfold Side.hear; split_ifs
  exacts [fun _ => id, fun _ => List.mem_cons_of_mem _]
theorem opened_hears (l : List (Oracle R)) (S : Side R) : (l.foldl Side.hear S).opened = S.opened := by
  induction l generalizing S with
  | nil => rfl
  | cons z l ih => exact (ih _).trans (opened_hear S z)
theorem log_hears (l : List (Oracle R)) (S : Side R) : ∀ g ∈ S.log, g ∈ (l.foldl Side.hear S).log := by
  induction l generalizing S with
  | nil => exact fun _ => id
  | cons z l ih => exact fun g h => ih _ g (log_hear S z g h)
theorem mid_log (x : Post R) (s : Board R × Side R) : Leaves (fun r => r.2.2.log = ((asked x).foldl Side.hear s.2).log) (mid C Cs cap x s) := by
  have pl (x : Post R) : Leaves (fun r => r.2.2.log = ((asked x).foldl Side.hear s.2).log) (plain C Cs cap x s) := leaves_bind (leaves_all _) fun _ _ => rfl
  rcases x with _ | _ | _ | _ | _ | ⟨j, l | _ | _ | ⟨l, i, π, v, e⟩ | _⟩ | _ | _
  case send.list => exact leaves_ite (leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => rfl) (pl _)
  case send.answer =>
    refine leaves_ite (leaves_bind (leaves_all _) fun _ _ => leaves_ite ?_ ?_) (pl _)
    · refine leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => leaves_ite ?_ ?_
      exacts [leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => rfl, leaves_bind (leaves_all _) fun _ _ => rfl]
    · exact leaves_bind (leaves_all _) fun _ _ => leaves_bind (leaves_all _) fun _ _ => rfl
  all_goals exact pl _

/-! ## A drawn key has shown -/
/-- The keys that are drawn lie in `U`. -/
def Within (U : Set (Secret p)) (F : Cells R) : Prop := ∀ c, F (.inl c) ≠ none → c ∈ U
/-- Cells other than keys, and keys in `W`. -/
def Among (W : Set (Secret p)) (z : Fine R) : Prop := ∀ c, z = .inl c → c ∈ W
theorem reads_up (W : Set (Secret p)) (q : Work R α) : MoulinCores.Wire.Locks.Reads (Among W) (up q) := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨nofun, ih⟩
theorem reads_keys {γ : Type} [Zero γ] (y : Item) (f : p.Helper → Secret p) (g : p.Helper → Code R γ) (h : ∀ a W, f a ∈ W → MoulinCores.Wire.Locks.Reads (Among W) (g a)) :
    MoulinCores.Wire.Locks.Reads (Among (named C y f)) (keys C y g) := reads_each fun t => by
  split_ifs with c
  exacts [trivial, h _ _ ⟨t, c, rfl⟩]
theorem reads_key {W : Set (Secret p)} {c : Secret p} (h : c ∈ W) : MoulinCores.Wire.Locks.Reads (Among W) (key c : Code R _) :=
  ⟨fun _ e => by cases e; exact h, fun _ => trivial⟩
theorem within_run {U W : Set (Secret p)} {F : Cells R} {q : Code R α} (h : MoulinCores.Wire.Locks.Reads (Among W) q) (u : Within U F) {r} (hr : r ∈ (right q F).support) :
    Within (U ∪ W) r.2 := fun c n => by
  by_cases m : c ∈ W
  exacts [.inr m, .inl (u c (by rwa [← reads_off h hr fun a => m (a c rfl)]))]
theorem within_seq {U W : Set (Secret p)} {F : Cells R} {q : Code R α} {f : α → Code R β} {P : β × Cells R → Prop} (h : MoulinCores.Wire.Locks.Reads (Among W) q) (u : Within U F)
    (k : ∀ a F', Within (U ∪ W) F' → ∀ r ∈ (right (f a) F').support, P r) : ∀ r ∈ (right (q >>= f) F).support, P r := fun r hr => by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  exact k _ _ (within_run h u hy) r hr
theorem within_up {γ : Type} {U : Set (Secret p)} {F : Cells R} (q : Work R (γ × Board R)) (S : Side R) (u : Within U F) (s : U ⊆ S.opened) :
    ∀ r ∈ (right ((fun r => (r.1, r.2, S)) <$> up q) F).support, Within r.1.2.2.opened r.2 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  exact fun c n => s ((within_run (reads_up ∅ q) u hy c n).resolve_right id)
theorem mid_within (x : Post R) (s : Board R × Side R) (F : Cells R) (u : Within s.2.opened F) :
    ∀ r ∈ (right (mid C Cs cap x s) F).support, Within r.1.2.2.opened r.2 := by
  have pl (x : Post R) : ∀ r ∈ (right (plain C Cs cap x s) F).support, Within r.1.2.2.opened r.2 := within_up _ _ u (opened_hears _ _).ge
  rcases x with _ | _ | _ | _ | _ | ⟨j, l | _ | _ | ⟨l, i, π, v, e⟩ | _⟩ | _ | _
  case send.list =>
    rw [mid]
    split_ifs
    · exact within_seq (reads_keys _ (.seed l.coin) _ fun _ _ => reads_key) u fun _ _ u => within_up _ _ u subset_rfl
    · exact pl _
  case send.answer =>
    rw [mid]
    split_ifs
    swap
    · exact pl _
    refine within_seq (reads_up ∅ _) u fun _ _ u => ?_
    have tok {γ : Type} {f : (p.Place → R.Tok) → Wrap R → (p.Place → Bool → R.K) → Code R γ} {P : γ × Cells R → Prop} {U F}
        {g : (p.Place → R.Tok) → Work R (Wrap R)} (u : Within U F)
        (k : ∀ a w z F, Within (U ∪ named C (.attempt (l.at i).attempt) (.tok (l.at i).attempt) ∪ ∅ ∪ ∅) F → ∀ r ∈ (right (f a w z) F).support, P r) :
        ∀ r ∈ (right (keys C (.attempt (l.at i).attempt) (fun a => (key (.tok (l.at i).attempt a) : Code R R.Tok)) >>= fun a => up (g a) >>= fun w =>
          sample (unif (p.Place → Bool → R.K)) >>= f a w) F).support, P r :=
      within_seq (reads_keys _ (.tok (l.at i).attempt) _ fun _ _ => reads_key) u fun _ _ u => within_seq (reads_up ∅ _) u fun _ _ u =>
        within_seq (W := ∅) (fun _ => trivial) u fun _ _ u => k _ _ _ _ u
    split_ifs
    · refine tok u fun _ _ _ _ u => within_seq (reads_keys _ (.two (l.at i).attempt · _) _ fun _ _ => reads_key) u fun _ _ u => within_up _ _ u ?_
      simp only [Set.union_empty]; exact subset_rfl
    · exact tok u fun _ _ _ _ u => within_up _ _ u (by simp only [Set.union_empty]; exact subset_rfl)
    · exact within_seq (W := ∅) (fun _ => trivial) u fun _ _ u => within_up _ _ u (by simp only [Set.union_empty]; exact subset_rfl)
  all_goals exact pl _

/-! ## The risk -/
theorem unif_le {γ : Type} [Fintype γ] [Nonempty γ] {ε : ℝ} (h : 1 / (Fintype.card γ : ℝ) ≤ ε) (x : γ) : unif γ x ≤ .ofReal ε := by
  rw [PMF.uniformOfFintype_apply]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
theorem law_le {ε ε' : ℝ} (ok : R.Ok ε ε') (c : Secret p) (x : c.Val R) : c.law R x ≤ .ofReal ε := by
  cases c
  exacts [unif_le ok.large.2.1 x, unif_le ok.large.1 x, unif_le (le_trans (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]) ok.large.2.2.1) x]
theorem hear_risk {ε ε' : ℝ} (ok : R.Ok ε ε') (S : Side R) (F : Cells R) (u : Within S.opened F) (z) :
    lazy (Fine.law R) (anyTrue (S.hear z).log) F True ≤ lazy (Fine.law R) (anyTrue S.log) F True + .ofReal ε := by
  unfold Side.hear
  split_ifs with c
  · exact le_self_add
  have n : F (.inl (guess z).1) = none := by_contra fun n => c (u _ n)
  refine (lazy_or _ _ F).trans ?_
  rw [add_comm]
  gcongr
  rw [Blur.lazy_ro, ← mean_ind_true, mean_map, mean_lawWith_map, key, lawWith_call, ro_none _ n, mean_map]
  exact (mean_ind_eq _ _).trans_le (law_le ok _ _)
theorem hears_risk {ε ε' : ℝ} (ok : R.Ok ε ε') (l : List (Oracle R)) (S : Side R) (F : Cells R) (u : Within S.opened F) :
    lazy (Fine.law R) (anyTrue (l.foldl Side.hear S).log) F True ≤ lazy (Fine.law R) (anyTrue S.log) F True + l.length * .ofReal ε := by
  induction l generalizing S with
  | nil => simp
  | cons z l ih =>
    refine (ih _ (by rwa [opened_hear])).trans ((add_le_add (hear_risk ok S F u z) le_rfl).trans_eq ?_)
    rw [List.length_cons, Nat.cast_succ]; ring
theorem asked_le (x : Post R) : (asked x).length ≤ price x := by cases x <;> simp [asked, price]

theorem rare : Rare := fun p R C Cs cap E ε ε' g u ok calls => by
  have cost : Costs price E (g + (p.h + 1) * u) :=
    ((costs_iff.2 calls.1).add ((costs_iff.2 calls.2).times (p.h + 1))).mono (fun x => by cases x <;> simp [price]) le_rfl
  have := mean_le_costs (h := under (ro (Fine.law R)) (mid C Cs cap)) (Ψ := risk) (δ := .ofReal ε) (Inv := fun s => Within s.1.2.opened s.2)
    (fun x s i r hr => ?_) (fun x s i => ?_) cost (s := (({}, {}), fun _ => none)) fun _ h => (h rfl).elim
  · refine this.trans_eq ?_
    rw [show risk (R := R) (({}, {}), fun _ => none) = 0 from by simp [risk, anyTrue, MoulinCores.Wire.Locks.lazy_pure], zero_add]
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact mid_within x s.1 s.2 i y hy
  · rw [under, mean_map]
    refine le_trans (le_of_eq (mean_congr (g' := fun r => lazy (Fine.law R) (anyTrue ((asked x).foldl Side.hear s.1.2).log) r.2 True) _ fun r hr => ?_)) ?_
    · exact congrArg (fun l => lazy (Fine.law R) (anyTrue l) r.2 True) (lawWith_leaves (mid_log x s.1) _ r hr)
    · rw [test_stays]
      exact (hears_risk ok _ _ _ i).trans (add_le_add le_rfl (by gcongr; exact asked_le x))

end OutsideTables.Wire.Ties
