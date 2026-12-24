import RobustTables.Witness.Signs.Chance
import RobustTables.Witness.Rows.RuleRun

/-! # The books after three steps, and the chance that a given attempt is audited -/
noncomputable section
namespace RobustTables.Witness.Signs
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Rows
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Q : ℕ} {next : Books p → Turn p}

/-- One step of the coordinator. -/
def turn (k : Public) (Q : ℕ) (next : Books p → Turn p) (B : Books p) : X.Office (Books p) :=
  if B.Admits X Q (next B) then match next B with
    | .batch b size => B.afterBatch X b <$> (prepare k.1.2 b size).run
    | .list l plan => B.afterList l <$> serve k B.sum l plan
    | .rest => pure B
  else pure B
/-- A session is a step and a shorter session. -/
theorem session_succ (k : Public) (n : ℕ) (B : Books p) : session (X := X) k Q next (n + 1) B = turn k Q next B >>= session k Q next n := by
  rw [session, turn]
  split
  · split <;> simp only [*]
  · rfl
variable (X Q next) in
/-- What an admitted step leaves: the books after a batch, with the attempts outside its audited set, or the books after a list. No step forgets a batch. -/
structure Turned (B B' : Books p) : Prop where
  batch : ∀ b size, next B = .batch b size → B.Admits X Q (.batch b size) → ∃ r, B' = B.afterBatch X b r ∧ ∀ x, r = .ok x →
    ∃ K ⊆ (X.attempts b).toFinset, #K = size ∧ x.map (·.attempt) = (X.attempts b).filter (· ∉ K)
  list : ∀ l plan, next B = .list l plan → B.Admits X Q (.list l plan) → ∃ r, B' = B.afterList l r
  keeps : B.batches ⊆ B'.batches
/-- Each end of a step is of this kind. -/
theorem turn_turned (h : Laid X) {ok} (k : Public) (B : Books p) : Holds ok (Turned X Q next B) (turn (X := X) k Q next B) := by
  refine holds_under (ok := free) ?_ fun _ _ _ => trivial
  unfold turn
  split
  · next a =>
    split
    · next b size e =>
      rw [e] at a
      refine Holds.map (Holds.mono (prepare_gives _ (size := size) (by rw [List.toFinset_card_of_nodup (h.apart b).1]; exact a.2.2.1)) fun r hr =>
        ⟨fun b' size' e' _ => ?_, fun _ _ e' => (by rw [e] at e'; cases e'), by cases r <;> exact List.subset_cons_self ..⟩)
      rw [e] at e'; cases e'
      exact ⟨r, rfl, by rintro x rfl; exact hr⟩
    · next l plan e =>
      refine Holds.map (Holds.any _ fun r => ⟨fun _ _ e' => (by rw [e] at e'; cases e'), fun l' plan' e' _ => ?_, by cases r <;> exact List.Subset.refl _⟩)
      rw [e] at e'; cases e'
      exact ⟨r, rfl⟩
    · next e => rw [e] at a; exact a.elim
  · next a => exact ⟨fun _ _ e a' => (a (e ▸ a')).elim, fun _ _ e a' => (a (e ▸ a')).elim, List.Subset.refl _⟩

variable (X Q next) in
/-- The first batch ends with all of `C` late and nobody named, and two steps follow. -/
def Three (C : Finset p.Party) (b : Name) (B : Books p) : Prop := ∃ e : Event p, e.named = ∅ ∧ C ⊆ e.late ∧
  ∃ B', Turned X Q next (({} : Books p).afterBatch X b (.error e)) B' ∧ Turned X Q next B' B
/-- The books after three steps, where all cheaters among the first preparers are silent. -/
theorem session_three (h : Laid X) {C : Finset p.Party} (hC : C.Nonempty) (k : Public) {b size} (e : next {} = .batch b size) (a : Books.Admits {} X Q (.batch b size))
    (sub : C ⊆ X.crew b) : Holds (fun x r => ∀ j : C, Mute X j.1 x r) (Three X Q next C b) (session k Q next 3 {}) := by
  rw [session_succ, turn, e, if_pos a]
  refine Holds.bind (P := fun B => ∃ e : Event p, e.named = ∅ ∧ C ⊆ e.late ∧ B = ({} : Books p).afterBatch X b (.error e)) (Holds.map ((holds_all fun j : C =>
    holds_under (prepare_ends (sub j.2) k.1.2 size) fun _ _ m => m j).mono fun r hr => ?_)) ?_
  · obtain ⟨j, hj⟩ := hC
    obtain ⟨e, rfl, -, z⟩ := hr ⟨j, hj⟩
    exact ⟨e, z, fun i hi => by obtain ⟨_, ⟨⟩, m, -⟩ := hr ⟨i, hi⟩; exact m, rfl⟩
  · rintro _ ⟨e, z, l, rfl⟩
    rw [session_succ]
    refine (turn_turned h k _).bind fun B' t => ?_
    rw [session_succ]
    exact (turn_turned h k _).bind fun B u => ⟨e, z, l, B', t, u⟩
/-- The books at each end of three steps beside silent cheaters. -/
theorem ends_three (h : Laid X) {C : Finset p.Party} (hC : C.Nonempty) (C' H ν) {key : Key} (hk : KeyTest key.2) {b size} (e : next {} = .batch b size)
    (a : Books.Admits {} X Q (.batch b size)) (sub : C ⊆ X.crew b) : ∀ r ∈ (ends C (mute X) C' Q H ν key next 3).support, Three X Q next C b r.1.1 := by
  unfold ends closed
  refine Holds.fixed _ (Holds.aside _ (Holds.aside _ (Holds.aside _ (Holds.bind (P := fun r : (Books p × X.Net (mute X).σ) × X.State => Three X Q next C b r.1.1) ?_
    fun ⟨_, _⟩ hr => Holds.seq _ fun _ => Holds.pure hr))))
  rw [Firm.played, together, coordinator, serve_seq, order, serve_call, network, aloud, signers, play, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, serve_seq, serve_call]
  refine (key_shown C' Q hk _).bind fun r hr => Holds.served (P := fun r : Books p × X.Net (mute X).σ => Three X Q next C b r.1) _ ?_ _
  simp only [LawfulMonad.bind_assoc, pure_bind, hr]
  exact Holds.seq _ fun _ => Holds.seq _ fun _ =>
    Holds.serve (fun x N => holds_all fun j : C => network_mute j.2 (mute_quiet j.1) x N) (session_three h hC _ e a sub) _

/-! ## The audited attempt -/
theorem mean_single {A : Finset ℕ} (hA : #A = 36) (a : ℕ) : mean (subsets A 1) (fun K => ind (a ∈ K)) ≤ 36⁻¹ := by
  have ne : (A.powersetCard 1).Nonempty := powersetCard_nonempty.2 (by omega)
  rw [subsets, dif_pos ne]
  refine (mean_ind_mono _ (E' := fun K => K = {a}) fun K hK m => ?_).trans ?_
  · obtain ⟨x, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 ((PMF.mem_support_uniformOfFinset_iff ..).1 hK)).2
    rw [mem_singleton.1 m]
  · rw [mean_ind_eq, PMF.uniformOfFinset_apply, card_powersetCard, hA]
    split_ifs <;> simp
/-- Steps that may end with an event: the mean counts ordinary ends alone. -/
theorem most_work {α β : Type} (w : X.Work α) {f : α → X.Work β} {φ : β → ℝ≥0∞} {v : ℝ≥0∞} (h : ∀ a, most (f a).run (Except.rec (fun _ => 0) φ) ≤ v) :
    most (w >>= f).run (Except.rec (fun _ => 0) φ) ≤ v := most_seq fun | .ok a => h a | .error _ => zero_le
/-- A batch that audits one of 36 attempts leaves out a given one with a chance of at most `1/36`. -/
theorem most_prepare (h : Laid X) (A : Mat) (b : Name) {a} (ha : a ∈ X.attempts b) :
    most (prepare (X := X) A b 1).run (Except.rec (fun _ => 0) fun x => ind (a ∉ x.map (·.attempt))) ≤ 36⁻¹ := by
  unfold prepare
  refine most_work _ fun _ => most_work _ fun _ => most_work _ fun _ => most_work _ fun _ => ?_
  rw [does, ExceptT.run_bind_lift]
  refine most_step (mean_single (h.apart b).2 a) fun K => ?_
  refine most_work _ fun _ => most_work _ fun _ => most_work _ fun _ => most_work _ fun _ => most_work _ fun _ => most_work _ fun _ => most_work _ fun _ => ?_
  refine most_le (Holds.mono (Gives.mapM (fun a => .seq _ fun _ => Holds.pure rfl) _) fun | .ok x, e => ?_ | .error _, _ => zero_le)
  exact ind_mono fun m => by_contra fun n => m (e ▸ List.mem_filter.2 ⟨ha, decide_eq_true n⟩)
/-- The batch `b` has ended with no event and has not given the attempt `a`. -/
def Audited (b a : Name) (B : Books p) : Prop := ∃ x, (b, .inr x) ∈ B.batches ∧ a ∉ x.map (·.attempt)
/-- The chance of this event, from the books on. -/
def audit (b a : Name) (B : Books p) : ℝ≥0∞ := if b ∈ B.batches.map (·.1) then ind (Audited b a B) else 36⁻¹
/-- No step raises this chance in the mean. -/
theorem most_turn (h : Laid X) (one : ∀ B b size, next B = .batch b size → size = 1) {b a} (ha : a ∈ X.attempts b) (k : Public) (B : Books p) :
    most (turn (X := X) k Q next B) (audit b a) ≤ audit b a B := by
  unfold turn
  split
  · next ad =>
    split
    · next b' size e =>
      rw [e] at ad
      obtain rfl := one _ _ _ e
      rw [most_map]
      by_cases c : b' = b
      · subst c
        have old {x} : (b', Sum.inr x) ∉ B.batches := fun m => ad.1 (List.mem_map_of_mem m)
        rw [audit, if_neg ad.1]
        refine (most_mono (Holds.any _ ?_)).trans (most_prepare h k.1.2 b' ha)
        rintro (e | x) <;> simp [audit, Audited, Books.afterBatch, Books.suffer, old]
      · refine most_le (Holds.any _ ?_)
        rintro (e | x) <;> simp [audit, Audited, Books.afterBatch, Books.suffer, Ne.symm c]
    · rw [most_map]; exact most_le (Holds.any _ fun r => by cases r <;> exact le_rfl)
    · exact le_rfl
  · exact le_rfl
/-- Where each batch audits one of 36 attempts, a given attempt is audited with a chance of at most `1/36`. -/
theorem audited_le (h : Laid X) (one : ∀ B b size, next B = .batch b size → size = 1) {b a} (ha : a ∈ X.attempts b) (C C' : Finset p.Party) (Z : X.Cheats) (H ν key n) :
    mean (ends C Z C' Q H ν key next n) (fun r => ind (Audited b a r.1.1)) ≤ 36⁻¹ := by
  have run (k : Public) (n : ℕ) (B : Books p) : most (session (X := X) k Q next n B) (fun B => ind (Audited b a B)) ≤ audit b a B := by
    induction n generalizing B with
    | zero =>
      show ind _ ≤ _
      unfold audit
      split_ifs with c
      exacts [le_rfl, (ind_neg fun ⟨x, m, _⟩ => c (List.mem_map_of_mem m)).trans_le zero_le]
    | succ n ih => rw [session_succ]; exact most_step (most_turn h one ha k B) ih
  refine (mean_ends C C' Q Z H ν next n fun r => ind (Audited b a r.1.1)).trans ((most_served _ _ (fun r : Books p × X.Net Z.σ => ind (Audited b a r.1)) _).trans
    ((most_served _ _ (fun B => ind (Audited b a B)) _).trans (most_seq ?_)))
  rintro (_ | k)
  · exact (ind_neg fun ⟨x, m, _⟩ => nomatch m).trans_le zero_le
  · exact (run k n {}).trans (if_neg List.not_mem_nil).le

end RobustTables.Witness.Signs
