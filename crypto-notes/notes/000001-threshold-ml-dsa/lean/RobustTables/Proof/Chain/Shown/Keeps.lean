import RobustTables.Proof.Chain.Shown.Plan
import RobustTables.Proof.Run.Fold
import RobustTables.Proof.Run.Inner

/-! # The run for `u` with attempts left out: what the caller of the inner game keeps -/
noncomputable section
namespace RobustTables.Shown
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course Run
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open Run.Fold hiding Inv
variable {U : Sets p.Party p.f} {val : Under → Under} {key : Key} {s s' : X.State} {br : Prop} {D : Cut} {P P' : Pub Y C} {F : X.Front} {v : Under}

/-- An attempt lies in one batch. -/
def Parted (X : Firm p) : Prop := ∀ b, ∀ a ∈ X.attempts b, X.batch (.attempt a) = b
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem parted {ε} (ok : X.Ok ε) : Parted X := fun b a h => by
  obtain ⟨y, m, d⟩ := List.mem_filterMap.1 h
  cases y <;> cases d
  exact ((ok.items b).2 _).1 m
/-- A set that stands is kept. -/
theorem leaving_kept (x : Y.Calls C) {b} (h : D b ≠ none) : leaving D x b = D b := by
  obtain ⟨K, e⟩ := Option.ne_none_iff_exists'.1 h
  have one (b' K') : update D b' (some ((D b').getD K')) b = D b := by
    by_cases q : b = b'
    · subst q; rw [update_self, e]; rfl
    · exact update_of_ne q ..
  unfold leaving
  split
  exacts [one _ _, one _ _, rfl]
theorem left_kept (hX : Parted X) (x : Y.Calls C) {b a} (h : D b ≠ none) (ha : a ∈ X.attempts b) : Omitted X (leaving D x) a ↔ Omitted X D a := by
  simp only [Omitted, hX b a ha, leaving_kept x h]
/-- Only an offer on a batch makes an offer stand there. -/
theorem offers_grow {c : Ask Y C} {w : Pub Y C × Priv Y C} : ∀ r ∈ (world U val c w).support, ∀ b, r.2.1.offers b ≠ none → w.1.offers b ≠ none ∨ ∃ o, c.x = .offer b o := by
  intro r hr b h
  obtain ⟨F, v, x⟩ := c
  by_cases q : ∃ b o, x = .offer b o
  · obtain ⟨b', o, rfl⟩ := q
    by_cases e : b = b'
    · exact .inr ⟨o, e ▸ rfl⟩
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine .inl (lawWith_leaves (P := fun r : (Unit × Passed Y) × Pub Y C => r.2.offers b ≠ none → w.1.offers b ≠ none) ?_ _ q hq h)
    simp only [front, steps]
    split
    · exact fun _ k => by simpa only [update_of_ne e] using k
    · exact id
  obtain ⟨o, e⟩ := Option.ne_none_iff_exists'.1 h
  have same (v' : Under) : steps F v x w.1 = steps F v' x w.1 := by
    cases x with
    | offer b o => exact (q ⟨b, o, rfl⟩).elim
    | ask z => cases z <;> simp only [steps]
    | _ => simp only [steps]
  refine .inl fun no => ?_
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have one (v' : Under) : o.2.1 = v' := by
    have m := steps_moved (F := F) (v := v') (P := w.1) x
    rw [← same v'] at m
    exact (((lawWith_leaves m _ y hy).offers b o e).resolve_left fun k => nomatch no.symm.trans k).1
  have := congrFun (congrArg (·.s.1) ((one ⟨0, 0, 0⟩).symm.trans (one ⟨0, (1, 0), 0⟩))) 0
  exact zero_ne_one this

/-- The offers hold the values and names that runs read, each chosen set comes from a pass, and a broken run is marked. -/
structure Inv (key : Key) (s : X.State) (br : Prop) (D : Cut) (P : Pub Y C) : Prop where
  kept : Kept C key s
  held : ∀ b o, P.offers b = some o → o.2.1.s = key.2 ∧ ∀ a ∈ X.attempts b, (unnamed s.1 D).names (some (.attempt a)) = some (o.2.2 a) ∧
    ((trueUnder key s.2.2).less X D).x a = o.2.1.x a ∧ ((trueUnder key s.2.2).less X D).r a = o.2.1.r a
  cut : ∀ b, P.offers b ≠ none → D b ≠ none
  chosen : ∀ b K, s.1.chosen b = some K → ∃ u, (b, u) ∈ P.passes ∧ u.first.2 = K
  broken : br → P.Broken

theorem Inv.move {x : X.Move} (h : Inv key s br D P) (k : Kept C key s') (st : Stays x s s')
    (pass : ∀ j b K, x = .pass j b K → ∃ u, (b, u) ∈ P.passes ∧ u.first.2 = K) : Inv key s' br D P := by
  refine ⟨k, fun b o e => ⟨(h.held b o e).1, fun a ha => ?_⟩, h.cut, fun b K e => ?_, h.broken⟩
  · obtain ⟨h1, h2, h3⟩ := (h.held b o e).2 a ha
    by_cases q : Omitted X D a
    · simp only [unnamed, Under.less, if_pos q] at h1 h2 h3 ⊢
      exact ⟨h1, h2, h3⟩
    simp only [unnamed, Under.less, if_neg q] at h1 h2 h3 ⊢
    have := st.nonces a (h.kept.named _ (by simp [h1]))
    exact ⟨st.names _ _ h1, by simpa only [trueUnder, this] using h2, by simpa only [trueUnder, this] using h3⟩
  · rcases st.chosen with c | ⟨j, b', K', rfl, c⟩
    · exact h.chosen b K (c ▸ e)
    · rw [c] at e
      by_cases q : b = b'
      · subst q
        rw [update_self] at e
        exact pass j b K (by rw [Option.some.inj e])
      · exact h.chosen b K ((update_of_ne q ..).symm.trans e)
theorem Inv.leave (hX : Parted X) (h : Inv key s br D P) (x : Y.Calls C) : Inv key s br (leaving D x) P := by
  refine ⟨h.kept, fun b o e => ⟨(h.held b o e).1, fun a ha => ?_⟩, fun b e => (leaving_kept x (h.cut b e)).trans_ne (h.cut b e), h.chosen, h.broken⟩
  simpa only [unnamed, Under.less, left_kept hX x (h.cut b (e.trans_ne nofun)) ha] using (h.held b o e).2 a ha
theorem Inv.step {y} (h : Inv key s br D P) (m : Moved (unnamed s.1 D) ((trueUnder key s.2.2).less X D) P P' y) (cut : ∀ b, P'.offers b ≠ none → D b ≠ none) :
    Inv key s br D P' := by
  refine ⟨h.kept, fun b o e => ?_, cut, fun b K e => (h.chosen b K e).imp fun u k => ⟨m.passes k.1, k.2⟩, fun k => ?_⟩
  · rcases m.offers b o e with e | ⟨e, n⟩
    · exact h.held b o e
    · exact ⟨by rw [e]; rfl, fun a ha => ⟨n a ha, by rw [e], by rw [e]⟩⟩
  · obtain ⟨b, u, hu, k⟩ := h.broken k
    exact ⟨b, u, m.passes hu, k.imp (fun ⟨G, e, k⟩ => ⟨G, m.ground b G e, k⟩) fun ⟨u', e, k⟩ => ⟨u', m.passes e, k⟩⟩
theorem Inv.reply (h : Inv key s br D P) {b o} (e : P.offers b = some o) {a} (ha : a ∈ X.attempts b) :
    (if Omitted X D a then 0 else (s.2.2.nonces a).reply) = Run.reply o.2.1 a := by
  obtain ⟨h0, h1⟩ := h.held b o e
  rw [Run.reply, ← (h1 a ha).2.1, ← (h1 a ha).2.2, h0]
  simp only [Under.less]
  split_ifs
  · funext i
    have z (m : ℕ) (y : Vec m ℤ) : cross (0 : Vec m ℤ) y = 0 := by
      funext c; simp [cross, Negacyclic.mul, Negacyclic.elt]
    simp [product, z]
  · rw [h.kept.reply]; rfl
theorem Inv.breaks (h : Inv key s br D P) {b u G} (hu : (b, u) ∈ P.passes) (e : P.ground b = some G) : Inv key s (br ∨ BreaksRead s D b u) D P := by
  refine ⟨h.kept, h.held, h.cut, h.chosen, fun k => k.elim h.broken fun k => ⟨b, u, hu, k.imp (fun ⟨a, ha, no, k⟩ => ⟨G, e, a, ha, ?_⟩) fun ⟨K, hK, k⟩ => ?_⟩⟩
  · unfold Pub.ground at e
    split at e
    · rename_i o _ ho
      rw [← Option.some.inj e, ← h.reply ho ha, if_neg no]; exact k
    · cases e
  · obtain ⟨u', h1, rfl⟩ := h.chosen b K hK
    exact ⟨u', h1, k⟩
theorem Inv.agree (h : Inv key s br D P) : Agree id (unnamed s.1 D) (unnamed s.1 D) ((trueUnder key s.2.2).less X D) P :=
  ⟨rfl, rfl, fun j b k => h.kept.crew j b (.inr k), fun b o e => ⟨(h.held b o e).1.symm, fun a ha =>
    ⟨((h.held b o e).2 a ha).2.1, ((h.held b o e).2 a ha).2.2, by simp only [Front.at', ((h.held b o e).2 a ha).1, Option.getD_some]⟩⟩⟩
theorem Inv.agree_blank (h : Inv key s br D P) : Agree blank (unnamed s.1 D) (unnamed (noteOf s).front D) (Under.less ⟨0, 0, -(noteOf s).e⟩ X D) P :=
  ⟨rfl, rfl, fun j b k => h.kept.crew j b (.inr k), fun b o e => ⟨rfl, fun a ha =>
    ⟨ite_self _, by
      show _ = -Run.reply o.2.1 a
      rw [← h.reply e ha]
      simp only [Under.less]
      split_ifs
      exacts [neg_zero.symm, rfl], by simp only [Front.at', ((h.held b o e).2 a ha).1, Option.getD_some]⟩⟩⟩

end RobustTables.Shown
