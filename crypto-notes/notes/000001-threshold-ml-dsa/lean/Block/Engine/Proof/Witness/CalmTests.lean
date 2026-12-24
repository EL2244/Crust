import Block.Engine.Proof.SoundLaneSum
import Block.Engine.Proof.Witness.CalmFacts
import Block.Engine.Proof.Witness.CalmPlan
open MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (cell_uncell)
export MoulinUnaided.Engine (Witness.Calm.sum_rank)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Calm
open Classical Finset
variable {G : Setup} {X : Crew G} {D : Scene G}

theorem exact_inl (L : Layout G) (fresh : Spot → Fq) (x : Spot) : L.exact fresh (.inl x) = fresh x := by
  unfold Layout.exact
  rw [Sum.elim_inl]
theorem shares_inl (j) (x : Spot) : shares X D j (.inl x) = cell (D.phase (X.τ j).x x.1) x.2 := by
  unfold shares
  rw [Sum.elim_inl]
theorem shares_inr (j p c) : shares X D j (.inr (p, c)) = (if p.val % #D.t.old = #{i ∈ D.t.old | i < j} ∧
    ¬ D.L.Shown D.t p c then read3 X D p c else 0) - cell ((X.τ j).hm D p) c := by
  unfold shares
  rw [Sum.elim_inr]
theorem val_inl (x : Spot) : X.val D (.inl x) = X.fresh D x := exact_inl _ _ _
structure Fair (X : Crew G) (D : Scene G) : Prop where
  (own : OwnR) (sums : Sums) (start : Start D) (ranged : ∀ j ∈ D.t.old, (X.τ j).Ranged j)
structure Even (X : Crew G) (D : Scene G) : Prop where
  (own : OwnR) (sums : Sums) (start : Start D) (sized : ∀ j ∈ D.t.old, (X.τ j).Sized j)
  (pads : ∑ j ∈ D.t.old, (X.τ j).pad = 0)
theorem Fair.even (h : Fair X D) : Even X D :=
  ⟨h.own, h.sums, h.start, fun j hj => (h.ranged j hj).toSized, sum_eq_zero fun j hj => (h.ranged j hj).pad⟩
variable (h : Even X D)
include h
theorem Even.old : D.t.old.Nonempty := old_nonempty h.start.1 h.start.2.1
theorem Even.fits : D.L.Fits D.t := h.start.2.2.1.1
theorem Even.shaped {A : Scene G} (hs : A.s = D.s) (ht : A.t = D.t) {n : ℕ} {γ : O} (hγ : n = 8 → γ = chal X D)
    {x : MoulinBlock.Engine.Field G} (hx : x.step = n) : In x.stride (∑ i ∈ D.t.old, (X.τ i).sent A i γ x) ∧
      ∀ j ∈ D.t.old, x.Of j → ∑ i ∈ D.t.old, (X.τ i).sent A i γ x = (X.τ j).sent A j γ x := by
  have e (i) : (X.τ i).sent A i γ x = (X.τ i).sent A i (chal X D) x := by
    by_cases h8 : n = 8
    · rw [hγ h8]
    · exact sent_gamma _ _ _ _ _ (by omega)
  simp only [e]
  refine (h.sums G D (fun i => (X.τ i).sent A i (chal X D)) (keys X) h.start.1 h.start.2.1 h.fits).1 (fun j hj => ?_) x
  exact (h.own G A j _ _ h.start.1 (ht ▸ h.start.2.1) (hs ▸ h.start.2.2.2.2) (ht ▸ hj) (h.sized j hj)).1
theorem Even.items {j : Party G} (hj : j ∈ D.t.old) : let A := last X D; let m := msg X D j; let k := keys X j
    Shaped j m ∧ Item1 A j m k ∧ Item2 A m k ∧ Item3 A j m k ∧ Item4 A m k ∧
    (∀ i ∈ A.cts, read A j m k (.ph i) = A.phase (X.τ j).x i) ∧ (∀ p ∈ A.pairs, cell (hm A j m k p) = cell ((X.τ j).hm A p)) ∧
    ((X.τ j).E4 (chal X D) → A.Binds {j} 1 (chal X D) m ((X.τ j).z (chal X D)) → Lines A j m (chal X D) ((X.τ j).pr A)) ∧
    ∀ r, lk A m k r = (X.τ j).w (.lk r) :=
  h.own G (last X D) j _ _ h.start.1 h.start.2.1 h.start.2.2.2.2 hj (h.sized j hj)
omit h in
def audited (X : Crew G) (D : Scene G) : Var → Fq :=
  D.L.exact fun x => ∑ j ∈ D.t.old, cell (read (last X D) j (msg X D j) (keys X j) (.ph x.1)) x.2
theorem Even.audited_eq {v : Var} (hv : InRun D.L v) : audited X D v = X.val D v := by
  have e (k) (hk : k ∈ D.cts) (c) : ∑ j ∈ D.t.old, cell (read (last X D) j (msg X D j) (keys X j) (.ph k)) c =
      X.fresh D (k, c) := sum_congr rfl fun j hj => congrArg (cell · c) ((h.items hj).2.2.2.2.2.1 k hk)
  rcases v with ⟨k, c⟩ | ⟨p, c⟩
  · exact e k (mem_filter.2 ⟨mem_univ _, hv⟩) c
  · have hp := Sound.pair_cts h.fits (p := p) (mem_filter.2 ⟨mem_univ _, hv⟩)
    exact congrArg₂ (· * ·) (e _ hp.1 c) (e _ hp.2 c)
theorem Even.core : (last X D).E1 ∧ (∀ p ∈ D.pairs, ∀ c, cell (products #D.t.old (∑ j ∈ D.t.old, msg X D j (.x p))) c =
      audited X D (.inr (p, c)) + ∑ j ∈ D.t.old, cell (hm (last X D) j (msg X D j) (keys X j) p) c) ∧
    ((∀ l, ((last X D).lane l).2 = ((last X D).lane l).1.on (audited X D) + ((last X D).lane l).1.2 ∧
      ∀ v, ((last X D).lane l).1.1 v ≠ 0 → InRun D.L v) → (last X D).E7) := by
  obtain ⟨h14, h3, h20⟩ := (h.sums G (last X D) (msg X D) (keys X) h.start.1 h.start.2.1 h.fits).2.1
    (fun f _ => summed X D f) fun j hj => ⟨(h.items hj).2.1, (h.items hj).2.2.1⟩
  exact ⟨h14, h3 fun j hj => (h.items hj).2.2.2.1,
    h20 (fun f _ => summed X D f) fun j hj => (h.items hj).2.2.2.2.1⟩
theorem Even.t14 : (X.after (X.after D 0 1) 0 2).E1 := by
  have e (r) : (X.after (X.after D 0 1) 0 2).V (.line (.ko r)) = (last X D).V (.line (.ko r)) :=
    (alike_second X D).V _ (by simp [Field.step])
  intro r
  have := (h.core).1 r
  simp only [Scene.Ω, ← e] at this ⊢
  exact this
theorem Even.read3_eq {p : Fin 728} (hp : p.val < D.L.pairs.length) (c : Cell) :
    read3 X D p c = X.val D (.inr (p, c)) + ∑ j ∈ D.t.old, cell ((X.τ j).hm D p) c := by
  have hp' : p ∈ D.pairs := mem_filter.2 ⟨mem_univ _, hp⟩
  have e (j) : (X.τ j).sent (early X D) j 0 (.x p) = msg X D j (.x p) :=
    (sent_congr _ _ (alike_early X D) _ le_rfl).trans (sent_gamma _ _ _ _ _ (by simp [Field.step]))
  simp only [read3, e]
  rw [(h.core).2.1 p hp' c, h.audited_eq (v := .inr (p, c)) hp]
  exact congrArg _ (sum_congr rfl fun j hj => congrFun ((h.items hj).2.2.2.2.2.2.1 p hp') c)
theorem Even.shown_eq : (fun p c => if D.L.Shown D.t p c then read3 X D p c else 0) = X.shown D := by
  funext p c
  unfold Crew.shown
  split_ifs with hs
  · rw [h.read3_eq (h.fits.shown _ _ hs), sum_eq_zero, add_zero]
    exact fun j _ => by rw [Tape.hm, cell_uncell, if_pos hs]
  · rfl
theorem Even.sum_shares {v : Var} (hv : InRun D.L v) (hs : ∀ p c, v = .inr (p, c) → ¬ D.L.Shown D.t p c) :
    ∑ j ∈ D.t.old, shares X D j v = X.val D v := by
  rcases v with x | ⟨p, c⟩
  · rw [val_inl, Crew.fresh]
    exact sum_congr rfl fun j _ => shares_inl j x
  · rw [sum_congr rfl fun j _ => shares_inr j p c, sum_sub_distrib]
    simp only [hs p c rfl, not_false_eq_true, and_true]
    rw [sum_rank (Nat.mod_lt _ (card_pos.2 h.old)), h.read3_eq hv, add_sub_cancel_right]
abbrev Fine (D : Scene G) (f : Form) : Prop := (∀ v, f.1 v ≠ 0 → InRun D.L v) ∧ Clear D.L D.t f
theorem Even.on_shares {f : Form} (hf : Fine D f) : f.on (∑ j ∈ D.t.old, shares X D j) = f.on (X.val D) :=
  on_congr fun v hv => by
    rw [Finset.sum_apply]
    exact h.sum_shares (hf.1 v hv) fun p c e hs => hv (e ▸ hf.2 p c hs)
omit h in
theorem all_and {β : Type} {p p' : Form → Prop} {F : Rounds G β} : All p F → All p' F → All (fun f => p f ∧ p' f) F := by
  induction F with
  | done b => exact fun _ _ => trivial
  | step a b v k ih => exact fun h h' => ⟨fun f hf => ⟨h.1 f hf, h'.1 f hf⟩, fun x => ih x (h.2 x) (h'.2 x)⟩
theorem Even.fine (shown : Fin 728 → Cell → Fq) (g : Coin) (z : Signs) : All (Fine D) (program D.L shown g z) :=
  all_and (all_of_within (h.fits.within shown g z)) (h.start.2.2.1.2.choose_spec.clear shown g z)
theorem Even.t16 (h1 : ∀ j ∈ D.t.old, E2 D.L.block 1 ((X.τ j).pr (early X D))) :
    E2 D.L.block #D.t.old (∑ j ∈ D.t.old, (X.τ j).pr (early X D)) :=
  ((h.sums G D (msg X D) (keys X) h.start.1 h.start.2.1 h.fits).2.2 _).1 h1
theorem Even.t18 (h1 : ∀ j ∈ D.t.old, (X.τ j).E4 (chal X D) ∧ (X.late D).Binds {j} 1 (chal X D)
      ((X.τ j).sent (X.late D) j (chal X D)) ((X.τ j).z (chal X D))) :
    (last X D).E5 (chal X D) ∧ (last X D).E6 (∑ j ∈ D.t.old, (X.τ j).pr (early X D)) := by
  refine ((h.sums G (last X D) (msg X D) (keys X) h.start.1 h.start.2.1 h.fits).2.2 _).2 _
    (fun f _ => summed X D f) fun j hj => ⟨(h.items hj).1, ?_⟩
  rw [pr_congr (X.τ j) (D := early X D) (D' := last X D) rfl rfl rfl rfl]
  refine (h.items hj).2.2.2.2.2.2.2.1 (h1 j hj).1 ?_
  rw [msg, ← sent_eq _ _ ((alike_late X D).mono (by omega))]
  exact (binds_congr (D := X.late D) (D' := last X D) rfl rfl _ _ _ _ _).1 (h1 j hj).2
theorem Even.t20 : (last X D).E7 := by
  have hl : (last X D).lane = Sound.lanes (last X D) (X.shown D) (X.ran D).2.2 := rfl
  have hin : ∀ y ∈ (X.ran D).2.2, Sound.Inside (last X D) y.1 := fun y hy =>
    (truly_all _ _ _ _ (h.fine _ _ _) _ y hy).1
  refine (h.core).2.2 fun l => ?_
  have hv (v) (hv : ((last X D).lane l).1.1 v ≠ 0) : InRun D.L v := by
    by_contra hn
    exact hv (Sound.lane_zero (D := last X D) h.fits hl hin l hn)
  refine ⟨?_, hv⟩
  rw [on_congr fun v hv' => h.audited_eq (hv v hv'), ← sub_eq_zero, hl]
  show Sound.gapOn (X.val D) _ = 0
  rw [Sound.map_lanes, Sound.sum_filter_zero, sum_eq_zero, add_zero]
  · intro i _
    by_cases hi : i.val < (X.ran D).2.2.length
    · have := truly_true _ _ _ _ _ _ (List.getElem_mem hi)
      rw [List.getD_eq_getElem _ _ hi, show Sound.gapOn (X.val D) _ = 0 from sub_eq_zero.2 this, smul_zero]
    · rw [List.getD_eq_default _ _ (not_lt.1 hi), map_zero, smul_zero]
  · intro x hx
    rw [Sound.gapOn_one, Crew.shown, if_pos (show D.L.Shown D.t x.1 x.2 from hx), sub_self, smul_zero]
end MoulinBlock.Engine.Witness.Calm
