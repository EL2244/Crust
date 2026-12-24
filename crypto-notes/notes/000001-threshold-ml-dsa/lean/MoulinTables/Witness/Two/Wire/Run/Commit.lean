import MoulinTables.Witness.Two.Wire.Run.Hosts
import MoulinTables.Witness.Wire.Run.Commit

/-! # Commit on messages gives the sums of the ideal step, and the clerk keeps the messages -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores.Wire.Witness.Run (Joint)
open MoulinTables.Wire.Witness (joint_left joint_each each_update mem_each)
variable {p : Profile} {R : Rings p} {α β : Type} {C C' : Finset p.Party} {ε : ℝ}

/-- The noise on the panels of `j`. -/
def Cut (a : Name) (j : p.Party) (y y' : Pair) : Prop :=
  (∀ i, y.1 i = if j ∈ p.wide a i then y'.1 i else 0) ∧ ∀ i, y.2 i = if j ∈ p.narrow a i then y'.2 i else 0
theorem joint_noise (hR : R.Ok ε) (m : Named R) (a : Name) (x : Pair) (j : p.Party) :
    Joint (Cut a j) ((m.split C' a).noise a x j) (m.noise C' a x j) := by
  have one (c : Prop) [Decidable c] (l l' : PMF ℤ) (e : l = l') : Joint (fun u v => u = if c then v else 0) (if c then l else pure 0) l' := by
    split_ifs
    · exact e ▸ .same l
    · exact .indep fun u hu _ _ => (PMF.mem_support_pure_iff ..).1 hu
  refine (joint_each fun i => one _ _ _ ?_).bind fun u u' e => (joint_each fun i => one _ _ _ ?_).bind fun v v' e' => .pure ⟨e, e'⟩
  · congr 4
    simp only [Named.split, Named.share₁, Points.fill, Pi.zero_apply, Int.cast_zero, zero_mul, zero_add]
    rw [mul_assoc (R.pr₁ _), mul_comm (R.pr₁ _), ← hR.linear.1, ← map_add]
    refine congrArg (fun z => (ZMod.val (R.pr₁ z) : ℝ)) ?_
    simp only [map_mul, map_intCast, map_natCast]; ring
  · congr 4
    simp only [Named.split, Named.share₂, Points.fill, Pi.zero_apply, Int.cast_zero, zero_mul, zero_add]
    rw [mul_assoc (R.pr₂ _), mul_comm (R.pr₂ _), ← hR.linear.2.2.1, ← map_add]
    refine congrArg (fun z => (ZMod.val (R.pr₂ z) : ℝ)) ?_
    simp only [map_mul, map_intCast, map_natCast]; ring

variable (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (C C') (Q : ℕ)
/-- The book after a call of Commit. -/
def afterCommit (B : Book p) (a : Name) (s : Split p) : Book p :=
  if .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ s.Sums C a then { B with committed := insert a B.committed, tries := B.tries + 1 } else B
/-- The message of Commit with the noise `y`. -/
def commitOf (W : Desk R) (V : Vault p) (a : Name) (j : p.Party) (y : Pair) : (Label.commit a).Msg R × Bare R :=
  sentAt g C C' (jobAt key W V [] y) j (.commit a)
variable {key}
theorem law_commit {k} (a : Name) (j : p.Party) (W : Desk R) (V : Vault p) (hk : W.book.key = some k) (hm : W.at' (some (.attempt a)) = {}) :
    lawWith (wire H g key C C' Q) (play (.inr (.commit j a))) (W, V) = let B := afterCommit C Q W.book a (Named.split (R := R) C' {} a)
      if W.Waits j a ∧ a ∈ B.committed then ((({} : Named R)).noise C' a (V.attempts a).x j).map fun y =>
        (some ⟨.commit a, commitOf C C' g key W V a j y⟩, { W with book := B, committed := insert (j, a) W.committed }, V)
      else .pure (none, W, V) := by
  rw [play, lawWith_call, wire, move]
  by_cases w : W.Waits j a
  swap
  · simp only [w, false_and, if_false, fixed_pure]
  have b : lawWith (faint H key) (Book.step C C' Q (.commit a (Named.split (R := R) C' {} a)) W.book) V =
      (lawWith (faint H key) (Book.step C C' Q (.commit a (Named.split (R := R) C' {} a)) W.book) V).map
        fun o => ((o.1.1, afterCommit C Q W.book a (Named.split (R := R) C' {} a)), V) := by
    simp only [Book.step, hk, Book.act, afterCommit]
    split_ifs
    · simp only [lawWith_map, vault, lawWith_call, faint, Stays, Bool.false_eq_true, if_false, PMF.pure_map]
    · simp only [lawWith_pure, PMF.pure_map]
  simp only [w, true_and, if_true, hm]
  rw [fixed_bind, fixed_beside, hm, b, PMF.bind_map]
  simp only [comp_def]
  rw [PMF.bind_const]
  split_ifs
  · rw [fixed_bind, fixed_sample, ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun y => ?_)
    rw [fixed_bind]
    erw [fixed_send g C C' (jobAt key W V [] y) H j (.commit a)]
    rw [PMF.pure_bind, fixed_pure]
    rfl
  · rw [fixed_pure]
/-- The Commits of a list of parties, on an attempt that counts as committed. -/
theorem joint_commits (hR : R.Ok ε) {k} (a : Name) (V : Vault p) (W₀ : Desk R) (L : List p.Party) (nd : L.Nodup) (T : Tally R) (W : Desk R)
    (hk : W.book.key = some k) (hm : W.at' (some (.attempt a)) = {}) (ha : a ∈ W.book.committed) (hs : W.setting [] = W₀.setting [])
    (hw : ∀ j ∈ L, W.Waits j a) (ν : p.Party → PMF Pair) (hν : ∀ j ∈ L, ν j = (Named.split (R := R) C' {} a).noise a (V.attempts a).x j) :
    Joint (fun y r => ∃ Y : p.Party → Pair, (∀ j ∈ L, Cut a j (y j) (Y j)) ∧ (∀ j ∉ L, y j ∈ (ν j).support) ∧ r.1.book = T.book ∧
        (∀ j, r.1.msg (.commit a) j = if j ∈ L then commitOf C C' g key W₀ V a j (Y j) else T.msg (.commit a) j) ∧
        (∀ b ≠ a, r.1.msg (.commit b) = T.msg (.commit b)) ∧ r.2 = ({ W with committed := W.committed ∪ {x | x.1 ∈ L ∧ x.2 = a} }, V))
      (each p.N ν) (lawWith (wire H g key C C' Q) (commits a L T) (W, V)) := by
  induction L generalizing T W ν with
  | nil =>
    rw [commits, lawWith_pure]
    exact .indep fun y hy r hr => ⟨0, by simp, fun j _ => mem_each hy j, by rw [(PMF.mem_support_pure_iff ..).1 hr]; simp⟩
  | cons j L ih =>
    have same : afterCommit C Q W.book a (Named.split (R := R) C' {} a) = W.book := if_neg fun h => h.2.1 ha
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    rw [commits, lawWith_seq, law_commit C C' H g Q a j W V hk hm, each_update ν j, hν j (by simp)]
    simp only [same]
    rw [if_pos ⟨hw j (by simp), ha⟩, PMF.bind_map]
    refine (joint_noise hR {} a _ j).bind fun y y' c => ?_
    simp only [comp_apply]
    refine (ih nd _ { W with committed := insert (j, a) W.committed } hk hm ha hs (fun i hi => ⟨(hw i (by simp [hi])).1, ?_⟩) _
      fun i hi => (update_of_ne (fun e : i = j => hj (e ▸ hi)) ..).trans (hν i (by simp [hi]))).mono fun z r ⟨Y, h1, h2, h3, h4, h5, h6⟩ => ?_
    · rintro (e | e)
      exacts [hj ((Prod.mk.inj e).1 ▸ hi), (hw i (by simp [hi])).2 e]
    have zj : z j = y := by simpa using h2 j hj
    refine ⟨update Y j y', fun i hi => ?_, fun i hi => ?_, h3, fun i => ?_, fun b hb => ?_, ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · rwa [update_self, zj]
      · rw [update_of_ne fun e : i = j => hj (e ▸ hi)]; exact h1 i hi
    · simp only [List.mem_cons, not_or] at hi
      simpa only [update_of_ne hi.1] using h2 i hi.2
    · rw [h4 i]
      by_cases e : i = j
      · subst e
        simp only [if_neg hj, List.mem_cons, true_or, if_true, update_self, Tally.add, commitOf, jobAt, hs]
      · simp only [List.mem_cons, e, false_or, update_of_ne e, Tally.add, update_self]
    · rw [h5 b hb]
      exact update_of_ne (fun e => hb (Label.commit.inj e)) ..
    · rw [h6]
      refine Prod.ext ?_ rfl
      show Desk.mk _ _ _ = Desk.mk _ _ _
      congr 1; ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_setOf_eq, List.mem_cons, Prod.ext_iff]; tauto
/-- With no Commit to send, nothing changes. -/
theorem law_idle {k} (a : Name) (L : List p.Party) (T : Tally R) (W : Desk R) (V : Vault p) (hk : W.book.key = some k) (hm : W.at' (some (.attempt a)) = {})
    (h : ∀ j ∈ L, ¬ (W.Waits j a ∧ a ∈ (afterCommit C Q W.book a (Named.split (R := R) C' {} a)).committed)) :
    lawWith (wire H g key C C' Q) (commits a L T) (W, V) = .pure (T, W, V) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [commits, lawWith_seq, law_commit C C' H g Q a j W V hk hm]
    simp only
    rw [if_neg (h j (by simp)), PMF.pure_bind]
    exact ih fun i hi => h i (by simp [hi])

variable {C C' g}
theorem bits_values (V : Vault p) (σ : Setting R) (κ y) : (⟨σ, values key V, κ, y⟩ : Job R).Bits := fun a t => by
  simp only [values]; split_ifs <;> simp
/-- Rows, tables and bundles read the named values and the bits of the attempt alone. -/
theorem rows_congr {J J' : Job R} {a : Name} (hn : J.setting.named (.attempt a) = J'.setting.named (.attempt a)) (hb : J.values.bit a = J'.values.bit a)
    (j : p.Party) : (sentAt g C C' J j (.commit a)).1.2.2 = (sentAt g C C' J' j (.commit a)).1.2.2 ∧
      (sentAt g C C' J j (.commit a)).2 = (sentAt g C C' J' j (.commit a)).2 := by
  have e (O) : (term C' J.setting J.values (J.noise j) (secretsAt g (.commit a)) j (.commit a) O).2.2 =
      (term C' J'.setting J'.values (J'.noise j) (secretsAt g (.commit a)) j (.commit a) O).2.2 := by simp only [term, hn, hb]
  refine ⟨?_, ?_⟩
  · show (padded g C C' J j (.commit a)).2.2 + (streamsAt g C C' J j (.commit a)).1.2.2 =
      (padded g C C' J' j (.commit a)).2.2 + (streamsAt g C C' J' j (.commit a)).1.2.2
    congr 1
    funext t l
    show ite _ ((term C' J.setting J.values (J.noise j) _ j (.commit a) _).2.2 t l + _) _ =
      ite _ ((term C' J'.setting J'.values (J'.noise j) _ j (.commit a) _).2.2 t l + _) _
    rw [e]
  · show bareAt g C C' J j (.commit a) + _ = bareAt g C C' J' j (.commit a) + _
    simp only [bareAt, hn]; rfl
/-- The messages sum to the reply of the ideal step. -/
theorem sum_commits (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) {a : Name} (h1 : ∀ i, p.wide a i ⊆ p.preparers)
    (h2 : ∀ i, p.narrow a i ⊆ p.preparers) {W : Desk R} (hz : ∀ y, W.at' y = {}) (hk : W.book.key = some key.pub) (V : Vault p) {y Y : p.Party → Pair}
    (c : ∀ j ∈ p.preparers \ C, Cut a j (y j) (Y j)) (o : ∀ j ∉ p.preparers \ C, y j = 0) {T : Tally R}
    (hT : ∀ j ∈ p.preparers \ C, T.msg (.commit a) j = commitOf C C' g key W V a j (Y j)) :
    ((T.sum C (.commit a) p.preparers).1, (T.sum C (.commit a) p.preparers).2.1) =
      (modq (∑ j, y j).1 - (V.attempts a).mask, modq (∑ j, y j).2 + key.1.2.app (V.attempts a).mask) := by
  let J : Job R := ⟨W.setting [], values key V, 0, Y⟩
  have s (O) (hO : O ⊆ p.preparers) := sum_padded (g := g) (J := J) hp hR hC hf ⟨hz _, fun _ => hz _⟩ (l := .commit a) (bits_values V _ _ _)
    (P := p.preparers \ C) (O := O) (fun j hj => ⟨(mem_sdiff.1 hj).2, trivial⟩) (sdiff_subset_sdiff hO Subset.rfl)
  have z (j) : (streamsAt g C C' J j (.commit a)).1.1 = 0 ∧ (streamsAt g C C' J j (.commit a)).1.2.1 = 0 := by
    simp only [streamsAt]; split_ifs
    · exact ⟨funext fun i => ite_self _, funext fun i => ite_self _⟩
    · exact ⟨rfl, rfl⟩
  have e : T.sum C (.commit a) p.preparers =
      ∑ j ∈ p.preparers \ C, padded g C C' J j (.commit a) + ∑ j ∈ p.preparers \ C, (streamsAt g C C' J j (.commit a)).1 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j hj => by rw [hT j hj]; rfl
  have e1 : (T.sum C (.commit a) p.preparers).1 = (∑ j ∈ p.preparers \ C, padded g C C' J j (.commit a)).1 := by
    rw [e]; exact add_eq_left.2 ((Prod.fst_sum).trans (sum_eq_zero fun j _ => (z j).1))
  have e2 : (T.sum C (.commit a) p.preparers).2.1 = (∑ j ∈ p.preparers \ C, padded g C C' J j (.commit a)).2.1 := by
    rw [e]; exact add_eq_left.2 ((congrArg Prod.fst Prod.snd_sum).trans (Prod.fst_sum.trans (sum_eq_zero fun j _ => (z j).2)))
  have cut (O) (hO : O ⊆ p.preparers) (u U : p.Party → ℤ) (a : ∀ j ∈ p.preparers \ C, u j = if j ∈ O then U j else 0)
      (b : ∀ j ∉ p.preparers \ C, u j = 0) : ∑ j ∈ O \ C, (U j : Fq) = (∑ j, u j : ℤ) := by
    rw [← sum_subset (subset_univ (O \ C)) fun j _ hj => ?_, Int.cast_sum]
    · exact sum_congr rfl fun j hj => by rw [a j (sdiff_subset_sdiff hO Subset.rfl hj), if_pos (mem_sdiff.1 hj).1]
    · by_cases m : j ∈ p.preparers \ C
      · rw [a j m, if_neg fun h => hj (mem_sdiff.2 ⟨h, (mem_sdiff.1 m).2⟩)]
      · exact b j m
  rw [e1, e2]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := congrFun (congrArg Prod.fst (s _ (h1 i))) i
    simp only [Sums.entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_true] at this
    refine this.trans ?_
    simp only [Job.total, Job.sums, J, values, Pi.sub_apply, modq, Prod.fst_sum, Finset.sum_apply]
    rw [cut _ (h1 i) (fun j => (y j).1 i) _ (fun j hj => (c j hj).1 i) fun j hj => by rw [o j hj]; rfl]
  · have := congrFun (congrArg (·.2.1) (s _ (h2 i))) i
    simp only [Sums.entry, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_true] at this
    refine this.trans ?_
    simp only [Job.total, Job.sums, J, values, Pi.add_apply, modq, Prod.snd_sum, Finset.sum_apply, Desk.setting, hk, Option.map_some, Option.getD_some]
    rw [cut _ (h2 i) (fun j => (y j).2 i) _ (fun j hj => (c j hj).2 i) fun j hj => by rw [o j hj]; rfl]; rfl

end MoulinTables.Two.Wire.Witness
