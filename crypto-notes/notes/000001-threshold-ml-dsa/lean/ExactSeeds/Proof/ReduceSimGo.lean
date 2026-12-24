import ExactSeeds.Proof.ReduceSimLoop
/-! # The relation after a batch has gone on -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open LowerBounds.Exact (plainWorld)
variable {X : Ctx} {L : Ledger X} {y : Nonces} {m : Name → Option Gate} {x : Sim X.ρ} {o : Online.State Online.Truth}
  {b : ℕ} {r : BatchReq X.Γ.N} {z : X.ρ.Z} {named : ℕ → Vec 6 ℤ}

/-- An attempt whose kept part may be carried stands before the step on its nonce. -/
theorem stage_free (w : L.Wf) {a : Name} (h : L.Owns a) (h1 : L.spoils a.1 = none) (h2 : L.shift a true = none) :
    (L.stage a).Free := by
  have e1 : L.mark a true = none := not_not.1 fun n => w.mark_shift n h2
  have e2 : L.low a = none := not_not.1 fun n =>
    let ⟨g, e⟩ := Option.ne_none_iff_exists'.1 n; (w.low a g e).2.1 e1
  have e3 : L.response a = none := not_not.1 fun n => (w.response a n).1.mark e1
  simp only [Ledger.stage, h, h1, e1, e2, e3, ne_eq, not_true, or_self, if_false]
  split_ifs <;> trivial
/-- The attempts of the new batch are ready. -/
theorem stage_new (w : L.Wf) (h : L.Allowed (.go b r z named)) {a : Name} (q : a.1 = b) (l : a.2 < r.attempts.length) :
    (L.record (.go b r z named) ()).stage a = .ready := by
  obtain ⟨b', i⟩ := a
  obtain rfl : b = b' := q.symm
  have u : ¬ L.used b := fun u => (w.used b u).1 h.1
  have e0 : L.spoils b = none := not_not.1 fun n => w.spoils b n h.1
  have e1 : L.mark (b, i) true = none := w.unused_mark u rfl
  have e2 : L.low (b, i) = none := not_not.1 fun n => w.low_settled n (w.unused_settled u rfl)
  have e3 : L.response (b, i) = none := not_not.1 fun n => (w.response _ n).1.mark e1
  have o : (L.record (.go b r z named) ()).Owns (b, i) := ⟨_, Ledger.go_owner_new L (h.2.2.1 .kept) l⟩
  exact (if_neg (by simp only [not_or, not_not]; exact ⟨e0, o, e3⟩)).trans <| (if_neg (not_not.2 e2)).trans <|
    (if_neg (not_not.2 e1)).trans <| (if_neg (not_not.2 (w.unused_mark u rfl))).trans <|
    if_neg (not_not.2 (w.unused_settled u rfl))
/-- An older attempt closes if the batch carries its kept part, and else keeps its stage. -/
theorem stage_old (w : L.Wf) {a : Name} (q : a.1 ≠ b) : (L.record (.go b r z named) ()).stage a =
    if ∃ k ∈ partsOf r .kept, L.owner k = some a then .closed else L.stage a := by
  have own : (L.record (.go b r z named) ()).Owns a ↔ ∃ k, k ∉ partsOf r .kept ∧ L.owner k = some a :=
    exists_congr fun k => by
      rw [Ledger.go_owner]
      split_ifs with c
      · exact ⟨fun e => absurd (congrArg Prod.fst (Option.some.inj e)).symm q, fun e => absurd c e.1⟩
      · exact ⟨fun e => ⟨c, e⟩, fun e => e.2⟩
  split_ifs with c
  · obtain ⟨k, hk, e⟩ := c
    refine if_pos (.inr (.inl ?_))
    rw [own]
    rintro ⟨k', hk', e'⟩
    exact hk' ((w.owner k' a e').2 ▸ (w.owner k a e).2.symm ▸ hk)
  · have : (L.record (.go b r z named) ()).Owns a ↔ L.Owns a :=
      own.trans (exists_congr fun k => ⟨fun e => e.2, fun e => ⟨fun hk => c ⟨k, hk, e⟩, e⟩⟩)
    simp only [Ledger.stage, this]
    rfl

/-- The simulator's state before the loop over the attempts. -/
def simOpen (x : Sim X.ρ) (b : ℕ) (z : X.ρ.Z) (named : ℕ → Vec 6 ℤ) : Sim X.ρ :=
  { x with z := update x.z b (some z), named := fun g => if g.1 = b then named g.2 else x.named g }
theorem withBatch_ne {n : ℕ} (ys : Fin n → Vec 5 ℤ) {a : Name} (q : a.1 ≠ b) : withBatch y b ys a = y a :=
  dif_neg fun h => q h.1
theorem withBatch_self {n : ℕ} (ys : Fin n → Vec 5 ℤ) {a : Name} (q : a.1 = b) (l : a.2 < n) :
    withBatch y b ys a = ys ⟨a.2, l⟩ := dif_pos ⟨q, l⟩
/-- The relation holds again, whatever the new nonces are. -/
theorem SimRel.go (R : SimRel L y m x o) (w : L.Wf) (h : L.Allowed (.go b r z named)) (ys : Fin r.attempts.length → Vec 5 ℤ) :
    SimRel (L.record (.go b r z named) ()) (withBatch y b ys) m (simAfter b r.attempts 0 (simOpen x b z named))
      (gameAfter r.attempts (simOpen x b z named) o ys) := by
  set x' := simAfter b r.attempts 0 (simOpen x b z named) with hx
  have iold {a : Name} (q : a.1 ≠ b) : x'.index a = x.index a := if_neg fun c => q c.1
  have inew {a : Name} (q : a.1 = b) (l : a.2 < r.attempts.length) : x'.index a = o.attempts.length + a.2 := by
    rw [← R.next]; exact if_pos ⟨q, Nat.zero_le _, by simpa using l⟩
  have lt {a : Name} (t : L.Att a) : x.index a < o.attempts.length :=
    let ⟨_, _, _, q, _⟩ := R.entry a t; (List.getElem?_eq_some_iff.1 q).1
  have sb {a : Name} (s : L.settled a ≠ none) : a.1 ≠ b := (w.settled a s).1.ne h.1
  have nam (g : Name) : x'.named g = (L.record (.go b r z named) ()).named g := by
    show (if g.1 = b then named g.2 else x.named g) = _
    split_ifs with q
    · obtain ⟨_, i⟩ := g; cases q; exact (Ledger.go_named_self L).symm
    · rw [Ledger.go_named_ne L q, R.named]
  refine ⟨?_, fun a a' t t' e => ?_, fun a t => ?_, fun k => ?_, fun b' => ?_, nam, fun a msg v e => ?_, R.shifted, R.marked,
    fun a side v c s φ e => ?_, R.shut, fun a g msg v e e' => ?_, R.shown, fun a g msg v V mm e e' e'' => ?_, R.response, R.log⟩
  · show x.next + _ = _
    simp [gameAfter, length_shutAll, R.next]
  · rcases (Ledger.go_att L).1 t with ⟨q, l⟩ | ⟨q, s⟩ <;> rcases (Ledger.go_att L).1 t' with ⟨q', l'⟩ | ⟨q', s'⟩
    · rw [inew q l, inew q' l'] at e
      exact Prod.ext (q.trans q'.symm) (Nat.add_left_cancel e)
    · rw [inew q l, iold q'] at e
      have := lt s'; omega
    · rw [inew q' l', iold q] at e
      have := lt s; omega
    · rw [iold q, iold q'] at e; exact R.inj a a' s s' e
  · rcases (Ledger.go_att L).1 t with ⟨q, l⟩ | ⟨q, t⟩
    · refine ⟨[], 0, [], ?_, fun msg v e => absurd q (sb (by rw [show L.settled a = _ from e]; simp))⟩
      rw [inew q l, stage_new w h q l, withBatch_self ys q l]
      simp only [gameAfter]
      rw [List.getElem?_append_right (by rw [length_shutAll]; omega), length_shutAll, Nat.add_sub_cancel_left,
        List.getElem?_ofFn, dif_pos l]
      rfl
    · obtain ⟨ct, c, msg, e, e'⟩ := R.entry a t
      refine ⟨ct, c, msg, ?_, e'⟩
      have iff : (∃ p ∈ r.attempts, (simOpen x b z named).owner p.1 = some (x.index a)) ↔
          ∃ k ∈ partsOf r .kept, L.owner k = some a := by
        refine ⟨fun ⟨p, hp, e⟩ => ⟨p.1, List.mem_map_of_mem hp, ?_⟩, fun ⟨k, hk, e⟩ => ?_⟩
        · obtain ⟨a', e1, e2⟩ := Option.map_eq_some_iff.1 ((R.owner p.1).symm.trans e)
          rw [e1, R.inj a' a (w.owner _ _ e1).1 t e2]
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
          exact ⟨p, hp, (R.owner p.1).trans (by rw [e]; rfl)⟩
      rw [iold q, stage_old w q, withBatch_ne ys q]
      simp only [gameAfter]
      rw [List.getElem?_append_left (by rw [length_shutAll]; exact lt t), shutAll_get, e, Option.map_some]
      simp only [iff]
      split_ifs <;> rfl
  · show (if k ∈ partsOf r .kept then some (x.next + (partsOf r .kept).idxOf k) else x.owner k) = _
    rw [Ledger.go_owner]
    split_ifs with c
    · rw [Option.map_some, inew rfl (of_mem_kept c).1, R.next]
    · rw [R.owner]
      rcases e : L.owner k with _ | a
      · rfl
      · rw [Option.map_some, Option.map_some, iold ((w.owner k a e).1.ne h.1)]
  · show update x.z b (some z) b' = _
    by_cases q : b' = b
    · subst q; rw [update_self, Ledger.go_batch_self]; rfl
    · rw [update_of_ne q, Ledger.go_batch_ne L q, R.z]
  · rw [withBatch_ne ys (sb (by rw [show L.settled a = _ from e]; simp))]
    exact R.top a msg v e
  · have q : a.1 ≠ b := sb (w.mark_settled (side := side) (by rw [show L.mark a side = _ from e]; simp))
    rw [R.marks a side v c s φ e]
    simp only [Ledger.markAns, withBatch_ne ys q]
    rfl
  · have q : a.1 ≠ b := sb (by rw [show L.settled a = _ from e']; simp)
    have q' : g.1 ≠ b := (w.low a g e).2.2.1.ne h.1
    obtain ⟨mm, e1, e2⟩ := R.opened a g msg v e e'
    refine ⟨mm, e1, e2.trans (congrArg some ?_)⟩
    have : (L.record (.go b r z named) ()).openedV (withBatch y b ys) a g (X.chal msg v).2 mm =
        L.openedV y a g (X.chal msg v).2 mm := by
      funext k; simp only [Ledger.openedV, withBatch_ne ys q, Ledger.go_named_ne L q']
    simp only [Ledger.window, this]
    rfl
  · have q' : g.1 ≠ b := (w.low a g e).2.2.1.ne h.1
    rw [← R.whole a g msg v V mm e e' e'']
    funext k
    simp only [simBand, nam, Ledger.go_named_ne L q', R.named]
    rfl

/-- A batch goes on alike on both sides. -/
theorem simStep_go (e : Rho → Mat) (b : ℕ) (r : BatchReq X.Γ.N) (z : X.ρ.Z) (named : ℕ → Vec 6 ℤ) :
    SimStep X e (.go b r z named) := by
  rintro L ⟨y, m⟩ ⟨x, o⟩ w h R
  let D (p : Name × Name) : PMF (Vec 5 ℤ) := do
    let k ← (L.owner p.1).elim (nonce 3) fun a => pure (keptOf (y a))
    pure (join k (← nonce 2))
  have ht : ∀ p ∈ r.attempts, Steps X (simOpen x b z named) o p (D p) := fun p hp => by
    rcases q : L.owner p.1 with _ | a
    · exact .inl ⟨(R.owner p.1).trans (by rw [q]; rfl), by simp only [D, q]; rfl⟩
    · obtain ⟨c, s, s'⟩ := h.2.2.2.2.1 p.1 (List.mem_map_of_mem hp) a q
      obtain ⟨ct, c', msg, e', -⟩ := R.entry a (w.owner _ _ q).1
      refine .inr ⟨x.index a, _, _, msg, (R.owner p.1).trans (by rw [q]; rfl), e', stage_free w ⟨_, q⟩ s s', c, ?_⟩
      simp only [D, q, Option.elim, pure_bind]
      rfl
  have hi : ∀ p ∈ r.attempts, ∀ p' ∈ r.attempts, ∀ i, (simOpen x b z named).owner p.1 = some i →
      (simOpen x b z named).owner p'.1 = some i → p.1 = p'.1 := fun p _ p' _ i q q' => by
    obtain ⟨a, e1, e2⟩ := Option.map_eq_some_iff.1 ((R.owner p.1).symm.trans q)
    obtain ⟨a', e1', e2'⟩ := Option.map_eq_some_iff.1 ((R.owner p'.1).symm.trans q')
    rw [← (w.owner _ _ e1).2, ← (w.owner _ _ e1').2, R.inj a a' (w.owner _ _ e1).1 (w.owner _ _ e1').1 (e2.trans e2'.symm)]
  have key := lawWith_loop e b D r.attempts 0 (simOpen x b z named) o (h.2.2.1 .kept) ht hi
  have e1 : eager X (.go b r z named) L (y, m) =
      (each r.attempts.length fun i => D r.attempts[i]).map fun ys => ((), withBatch y b ys, m) := PMF.map_comp ..
  have e2 : opOf (X.sim e) X.online (.go b r z named) L (x, o) = (each r.attempts.length fun i => D r.attempts[i]).map
      fun ys => ((), simAfter b r.attempts 0 (simOpen x b z named), gameAfter r.attempts (simOpen x b z named) o ys) := by
    simp only [opOf, rawOp]
    rw [lawWith_map]
    refine (congrArg (fun p => PMF.map _ (PMF.map _ p)) key).trans ?_
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [e1, e2]
  exact Coupled.map ((Coupled.refl _).mono (fun ys ys' q => by subst q; exact ⟨rfl, R.go w h ys⟩) le_rfl le_rfl)
end ExactSeeds.Proof.Reduce
