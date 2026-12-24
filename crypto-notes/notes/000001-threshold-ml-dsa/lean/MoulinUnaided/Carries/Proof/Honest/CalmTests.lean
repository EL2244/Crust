import MoulinUnaided.Carries.Proof.Honest.CalmFacts
import MoulinUnaided.Carries.Proof.Honest.Carry
import MoulinUnaided.Proof.EngineWitness.CalmTests
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Calm
open Classical Finset
variable {G : Setup} {X : Crew G} {D : Scene G}

theorem shares_inlC (j) (x : Spot) : sharesC X D j (.inl x) = cell (D.phase (X.τ j).x x.1) x.2 := by
  unfold sharesC
  rw [Sum.elim_inl]
theorem shares_inrC (j p c) : sharesC X D j (.inr (p, c)) = if D.L.Shown D.t p c then 0 else (X.τ j).slots (earlyC X D) j p c -
    if p.val % #D.t.old = #{i ∈ D.t.old | i < j} then cell ((Q : ℤ) • carryOf X D p) c else 0 := by
  unfold sharesC
  rw [Sum.elim_inr]
structure FairC (X : Crew G) (D : Scene G) : Prop where
  (own : OwnRC) (sums : Sums) (start : Start D) (ranged : ∀ j ∈ D.t.old, (X.τ j).Ranged j)
structure EvenC (X : Crew G) (D : Scene G) : Prop where
  (own : OwnRC) (sums : Sums) (start : Start D) (sized : ∀ j ∈ D.t.old, (X.τ j).Sized j)
  (pads : ∑ j ∈ D.t.old, (X.τ j).pad = 0)
theorem FairC.even (h : FairC X D) : EvenC X D :=
  ⟨h.own, h.sums, h.start, fun j hj => (h.ranged j hj).toSized, sum_eq_zero fun j hj => (h.ranged j hj).pad⟩
variable (h : EvenC X D)
include h
theorem EvenC.old : D.t.old.Nonempty := old_nonempty h.start.1 h.start.2.1
theorem EvenC.fits : D.L.Fits D.t := h.start.2.2.1.1
theorem EvenC.shaped {A : Scene G} (hs : A.s = D.s) (ht : A.t = D.t) {n : ℕ} {γ : O} (hγ : n = 8 → γ = chal X D)
    {x : Moulin.Engine.Field G} (hx : x.step = n) : In x.stride (∑ i ∈ D.t.old, (X.τ i).sentC A i γ x) ∧
      ∀ j ∈ D.t.old, x.Of j → ∑ i ∈ D.t.old, (X.τ i).sentC A i γ x = (X.τ j).sentC A j γ x := by
  have e (i) : (X.τ i).sentC A i γ x = (X.τ i).sentC A i (chal X D) x := by
    by_cases h8 : n = 8
    · rw [hγ h8]
    · exact sent_gammaC _ _ _ _ _ (by omega)
  simp only [e]
  refine (h.sums G D (fun i => (X.τ i).sentC A i (chal X D)) (keys X) h.start.1 h.start.2.1 h.fits).1 (fun j hj => ?_) x
  exact (h.own G A j _ _ h.start.1 (ht ▸ h.start.2.1) (hs ▸ h.start.2.2.2.2) (ht ▸ hj) (h.sized j hj)).1
theorem EvenC.items {j : Party G} (hj : j ∈ D.t.old) : let A := lastC X D; let m := msgC X D j; let k := keys X j
    Shaped j m ∧ Item1 A j m k ∧ Item2 A m k ∧ True ∧ Item4 A m k ∧
    (∀ i ∈ A.cts, read A j m k (.ph i) = A.phase (X.τ j).x i) ∧ True ∧
    ((X.τ j).E4 (chal X D) → A.Binds {j} 1 (chal X D) m ((X.τ j).z (chal X D)) → Lines A j m (chal X D) ((X.τ j).pr A)) ∧
    ∀ r, lk A m k r = (X.τ j).w (.lk r) :=
  h.own G (lastC X D) j _ _ h.start.1 h.start.2.1 h.start.2.2.2.2 hj (h.sized j hj)
omit h in
def auditedC (X : Crew G) (D : Scene G) : Var → Fq :=
  D.L.exact fun x => ∑ j ∈ D.t.old, cell (read (lastC X D) j (msgC X D j) (keys X j) (.ph x.1)) x.2
theorem EvenC.audited_eq {v : Var} (hv : InRun D.L v) : auditedC X D v = X.val D v := by
  have e (k) (hk : k ∈ D.cts) (c) : ∑ j ∈ D.t.old, cell (read (lastC X D) j (msgC X D j) (keys X j) (.ph k)) c =
      X.fresh D (k, c) := sum_congr rfl fun j hj => congrArg (cell · c) ((h.items hj).2.2.2.2.2.1 k hk)
  rcases v with ⟨k, c⟩ | ⟨p, c⟩
  · exact e k (mem_filter.2 ⟨mem_univ _, hv⟩) c
  · have hp := Sound.pair_cts h.fits (p := p) (mem_filter.2 ⟨mem_univ _, hv⟩)
    exact congrArg₂ (· * ·) (e _ hp.1 c) (e _ hp.2 c)
theorem EvenC.core : (lastC X D).E1 ∧ True ∧
    ((∀ l, ((lastC X D).lane l).2 = ((lastC X D).lane l).1.on (auditedC X D) + ((lastC X D).lane l).1.2 ∧
      ∀ v, ((lastC X D).lane l).1.1 v ≠ 0 → InRun D.L v) → (lastC X D).E7) := by
  obtain ⟨h14, -, h20⟩ := (h.sums G (lastC X D) (msgC X D) (keys X) h.start.1 h.start.2.1 h.fits).2.1
    (fun f _ => summedC X D f) fun j hj => ⟨(h.items hj).2.1, (h.items hj).2.2.1⟩
  exact ⟨h14, trivial,
    h20 (fun f _ => summedC X D f) fun j hj => (h.items hj).2.2.2.2.1⟩
theorem EvenC.t14 : (X.afterC (X.afterC D 0 1) 0 2).E1 := by
  have e (r) : (X.afterC (X.afterC D 0 1) 0 2).V (.line (.ko r)) = (lastC X D).V (.line (.ko r)) :=
    (alike_secondC X D).V _ (by simp [Field.step])
  intro r
  have := (h.core).1 r
  simp only [Scene.Ω, ← e] at this ⊢
  exact this
theorem EvenC.read3_eq {p : Fin 192} (hp : p.val < D.L.pairs.length) (c : Cell) :
    read3C X D p c = X.val D (.inr (p, c)) := by
  have hp' : p ∈ (lastC X D).pairs := mem_filter.2 ⟨mem_univ _, hp⟩
  have e (j) : (X.τ j).sentC (earlyC X D) j 0 (.x p) = (lastC X D).digits j ((X.τ j).term (lastC X D) j) p :=
    sent_congrC _ _ (alike_earlyC X D) _ le_rfl
  have e' (j) : (X.τ j).slots (earlyC X D) j p c = cell ((X.τ j).term (lastC X D) j p - (X.τ j).pm p + (X.τ j).ow (lastC X D) p) c := by
    rw [slots_alike _ _ (alike_earlyC X D), Tape.slots, if_pos hp']
  have hT := Sum.card_old (D := lastC X D) h.start.1 h.start.2.1
  have hj := Sum.joined (D := lastC X D) (m := msgC X D) (k := keys X) h.start.1 h.start.2.1 (fun f _ => summedC X D f)
    (fun j hj => ⟨(h.items hj).2.1, (h.items hj).2.2.1⟩) (p := p)
  have ph (i) (hi : i ∈ D.cts) : Sum.phs (lastC X D) (msgC X D) (keys X) i = ∑ j ∈ D.t.old, (lastC X D).phase (X.τ j).x i :=
    sum_congr rfl fun j hj => (h.items hj).2.2.2.2.2.1 i hi
  have hc := Sound.pair_cts (D := lastC X D) h.fits hp'
  have lks : ∑ j ∈ (lastC X D).t.old, (lastC X D).J (keys X j).sk (lk (lastC X D) (msgC X D j) (keys X j)) p =
      ∑ j ∈ D.t.old, (lastC X D).J ((X.τ j).w .sk) (fun r => (X.τ j).w (.lk r)) p :=
    sum_congr rfl fun j hj => congrArg ((lastC X D).J ((X.τ j).w .sk) · p) (funext (h.items hj).2.2.2.2.2.2.2.2)
  rw [← Sum.J_sum, Scene.dot, ph _ hc.1, ph _ hc.2, lks] at hj
  have room := room_of (D := lastC X D) hT.2 h.sized p
  have key := term_sum (D := lastC X D) h.old (fun j p => (lastC X D).J ((X.τ j).w .sk) (fun r => (X.τ j).w (.lk r)) p -
    (X.τ j).ow (lastC X D) p + (X.τ j).pm p) hp' (sp := _) (by
      rw [sum_add_distrib, sum_sub_distrib, ← add_assoc, ← add_sub_assoc]
      exact (hj.sub (Cong.refl _ _)).add (Cong.refl _ _))
    (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) room)
  have fin {S M W κ A B : O} (h : S = A * B - W + M + κ) : S - M + W - κ = A * B := by rw [h]; ring
  simp only [read3C, carryOf, e, e']
  rw [← cell_sum, ← cell_sub, sum_add_distrib, sum_sub_distrib]
  refine (congrArg (cell · c) (fin key)).trans ?_
  rw [cell_mul, cell_sum, cell_sum]; rfl
theorem EvenC.shown_eq : (fun p c => if D.L.Shown D.t p c then read3C X D p c else 0) = X.shown D := by
  funext p c
  unfold Crew.shown
  split_ifs with hs
  · exact h.read3_eq (h.fits.shown _ _ hs) c
  · rfl
theorem EvenC.sum_shares {v : Var} (hv : InRun D.L v) (hs : ∀ p c, v = .inr (p, c) → ¬ D.L.Shown D.t p c) :
    ∑ j ∈ D.t.old, sharesC X D j v = X.val D v := by
  rcases v with x | ⟨p, c⟩
  · rw [val_inl, Crew.fresh]
    exact sum_congr rfl fun j _ => shares_inlC j x
  · rw [sum_congr rfl fun j _ => (shares_inrC j p c).trans (if_neg (hs p c rfl)), sum_sub_distrib,
      sum_rank (Nat.mod_lt _ (card_pos.2 h.old))]
    exact h.read3_eq hv c
theorem EvenC.on_shares {f : Form} (hf : Fine D f) : f.on (∑ j ∈ D.t.old, sharesC X D j) = f.on (X.val D) :=
  on_congr fun v hv => by
    rw [Finset.sum_apply]
    exact h.sum_shares (hf.1 v hv) fun p c e hs => hv (e ▸ hf.2 p c hs)
theorem EvenC.fine (shown : Fin 192 → Cell → Fq) (g : Coin) : All (Fine D) (program D.L shown g) :=
  all_and (all_of_within (h.fits.within shown g)) (h.start.2.2.1.2.choose_spec.clear shown g)
theorem EvenC.t16 (h1 : ∀ j ∈ D.t.old, E2 1 ((X.τ j).pr (earlyC X D))) :
    E2 #D.t.old (∑ j ∈ D.t.old, (X.τ j).pr (earlyC X D)) :=
  ((h.sums G D (msgC X D) (keys X) h.start.1 h.start.2.1 h.fits).2.2 _).1 h1
theorem EvenC.t18 (h1 : ∀ j ∈ D.t.old, (X.τ j).E4 (chal X D) ∧ (X.lateC D).Binds {j} 1 (chal X D)
      ((X.τ j).sentC (X.lateC D) j (chal X D)) ((X.τ j).z (chal X D))) :
    (lastC X D).E5 (chal X D) ∧ (lastC X D).E6 (∑ j ∈ D.t.old, (X.τ j).pr (earlyC X D)) := by
  refine ((h.sums G (lastC X D) (msgC X D) (keys X) h.start.1 h.start.2.1 h.fits).2.2 _).2 _
    (fun f _ => summedC X D f) fun j hj => ⟨(h.items hj).1, ?_⟩
  rw [pr_congr (X.τ j) (D := earlyC X D) (D' := lastC X D) rfl rfl rfl rfl]
  refine (h.items hj).2.2.2.2.2.2.2.1 (h1 j hj).1 ?_
  rw [msgC, ← sent_eqC _ _ ((alike_lateC X D).mono (by omega))]
  exact (binds_congr (D := X.lateC D) (D' := lastC X D) rfl rfl _ _ _ _ _).1 (h1 j hj).2
theorem EvenC.t20 : (lastC X D).E7 := by
  have hl : (lastC X D).lane = Sound.lanes (lastC X D) (X.shown D) (X.ran D).2.2 := rfl
  have hin : ∀ y ∈ (X.ran D).2.2, Sound.Inside (lastC X D) y.1 := fun y hy =>
    (truly_all _ _ _ _ (h.fine _ _) _ y hy).1
  refine (h.core).2.2 fun l => ?_
  have hv (v) (hv : ((lastC X D).lane l).1.1 v ≠ 0) : InRun D.L v := by
    by_contra hn
    exact hv (Sound.lane_zero (D := lastC X D) h.fits hl hin l hn)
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
end MoulinUnaided.Engine.Witness.Calm
