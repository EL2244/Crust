import ExactSeeds.Proof.ReduceTrueFacts
import Common.Ladder.Proof.Convolve
/-! # A batch goes on, on the true wires and on the table -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx} {L : Ledger X} {h : Held X.ρ} {y : Nonces} {T : Tab (Cell.V (X := X))}

/-! ## The draws of a batch fill its cells -/

theorem lays_kept (b n : ℕ) : Lays Cell.law {c | ∃ i, c = .kept (b, i)} (readMany n (fun _ => sample (nonce 3)) 0)
    (readMany n (fun i => cell (X := X) (.kept (b, i))) 0) fun v T => ∀ i, if i < n then T (.kept (b, i)) = some (v i) else v i = 0 :=
  (Lays.many (ν := Cell.law) (Post := fun i v T => T (.kept (b, i)) = some v) 0 (fun i => {Cell.kept (b, i)})
    (fun i j e => by simpa using e) (fun _ _ _ _ e w => w _ _ e)
    fun i => Lays.call (ν := Cell.law) (Cell.kept (b, i))).mono
    (Set.iUnion_subset fun i => by rintro _ rfl; exact ⟨i, rfl⟩) fun _ _ => id
theorem lays_fresh (b n : ℕ) : Lays Cell.law {c | ∃ i, c = .fresh (b, i)} (readMany n (fun _ => sample (nonce 2)) 0)
    (readMany n (fun i => cell (X := X) (.fresh (b, i))) 0) fun v T => ∀ i, if i < n then T (.fresh (b, i)) = some (v i) else v i = 0 :=
  (Lays.many (ν := Cell.law) (Post := fun i v T => T (.fresh (b, i)) = some v) 0 (fun i => {Cell.fresh (b, i)})
    (fun i j e => by simpa using e) (fun _ _ _ _ e w => w _ _ e)
    fun i => Lays.call (ν := Cell.law) (Cell.fresh (b, i))).mono
    (Set.iUnion_subset fun i => by rintro _ rfl; exact ⟨i, rfl⟩) fun _ _ => id
theorem lays_gate (x : Name) : Lays Cell.law {c | ∃ p, c = .gate x p} (sample (unif Gate))
    (each (6 * 256) fun p => cell (X := X) (.gate x p)) fun v T => ∀ p, T (.gate x p) = some (v p) := fun T e => by
  have s : (each (6 * 256) fun _ => (sample (unif (Fin 1024)) : Prog Empty (fun _ => Unit) _)).Same (sample (unif Gate)) := by
    rw [← Common.Ladder.each_unif]; exact same_each fun _ => .refl _
  rw [← s]
  exact (Lays.each (ν := Cell.law) (Post := fun p v T => T (.gate x p) = some v) (fun p => {Cell.gate x p})
    (fun i j e => by simpa using e) (fun _ _ _ _ e w => w _ _ e)
    fun p => Lays.call (ν := Cell.law) (Cell.gate x p)).mono
    (Set.iUnion_subset fun i => by rintro _ rfl; exact ⟨i, rfl⟩) (fun _ _ => id) T e
theorem lays_gates (b n : ℕ) : Lays Cell.law {c | ∃ i p, c = .gate (b, i) p} (readMany n (fun _ => sample (unif Gate)) 0)
    (gatesT (X := X) b n) fun v T => ∀ i, if i < n then ∀ p, T (.gate (b, i) p) = some (v i p) else v i = 0 := by
  refine (Lays.many (ν := Cell.law) (Post := fun i v T => ∀ p, T (.gate (b, i) p) = some (v p)) 0
    (fun i => {c | ∃ p, c = Cell.gate (b, i) p}) (fun i j e => Set.disjoint_left.2 ?_)
    (fun i v _ _ e w p => w (.gate (b, i) p) (v p) (e p)) fun i => lays_gate (b, i)).mono
    (Set.iUnion_subset fun i => by rintro _ ⟨p, rfl⟩; exact ⟨i, p, rfl⟩) fun _ _ => id
  rintro _ ⟨p, rfl⟩ ⟨p', e'⟩
  cases e'; exact e rfl
theorem lays_mask (x : Name) (P : Part) : Lays Cell.law {c | ∃ j, c = .mask x P j}
    (readMany (X.Γ.σ.count P) (fun _ => sample (unif Fp)) 0) (maskT (X := X) x P) fun v T => MaskIn T x P v :=
  (Lays.many (ν := Cell.law) (Post := fun j v T => T (.mask x P j) = some v) 0 (fun j => {Cell.mask x P j})
    (fun i j e => by simpa using e) (fun _ _ _ _ e w => w _ _ e)
    fun j => Lays.call (ν := Cell.law) (Cell.mask x P j)).mono
    (Set.iUnion_subset fun i => by rintro _ rfl; exact ⟨i, rfl⟩) fun _ _ => id
theorem lays_masks (b : ℕ) (r : BatchReq X.Γ.N) : Lays Cell.law {c | ∃ x P j, c = .mask x P j ∧ x.1 = b} (masks X.Γ.σ r)
    (masksT b r) fun v T => MaskedIn T b r v := by
  have d (x : Name) {P P' : Part} (e : P ≠ P') : Disjoint {c : Cell X | ∃ j, c = .mask x P j} {c | ∃ j, c = .mask x P' j} :=
    Set.disjoint_left.2 (by rintro _ ⟨j, rfl⟩ ⟨j', e'⟩; cases e'; exact e rfl)
  have l (x : Name) (P : Part) : TabLasting fun v (T : Tab (Cell.V (X := X))) => MaskIn T x P v := fun _ _ _ e w => e.within w
  rw [masksT_pick, masks_pick]
  refine (Lays.many 0 (fun i => {c | ∃ P j, c = .mask (b, i) P j}) (fun i j e => Set.disjoint_left.2 ?_) (fun i => ?_)
    fun i => (Lays.bind (Set.disjoint_union_right.2 ⟨d _ (by decide), d _ (by decide)⟩) (l _ _) (lays_mask (b, i) .low) fun l' =>
      Lays.bind (d _ (by decide)) (l _ _) (lays_mask (b, i) .kept) fun k =>
        (lays_mask (b, i) .fresh).map (pickOn (hasSlots r i) l' k)).mono ?_ fun _ _ => id).mono ?_ fun _ _ => id
  · rintro _ ⟨P, p, rfl⟩ ⟨P', p', e'⟩
    cases e'; exact e rfl
  · rintro v T T' ⟨l, hl, k, hk, f, e, hf⟩ w
    exact ⟨l, hl.within w, k, hk.within w, f, e, hf.within w⟩
  · rintro c (⟨j, e⟩ | ⟨j, e⟩ | ⟨j, e⟩) <;> exact ⟨_, j, e⟩
  · exact Set.iUnion_subset fun i _ ⟨P, j, e⟩ => ⟨_, P, j, e, rfl⟩

/-! ## The nonces of the new attempts -/

theorem Stored.kept (s : Stored L h y T) {x : Name} (m : L.Made .kept x) : T (.kept x) = some (h.kept x) := by
  obtain ⟨r, e, o⟩ := m
  obtain ⟨z, n, q⟩ := Ledger.req_eq_some.1 e
  obtain ⟨_, _, _, l⟩ := s.laid _ r z n q
  exact ((if_pos o).mp (l.drawn.kept x.2)).trans (congrArg some (l.kept x.2).symm)
theorem Stored.fresh (s : Stored L h y T) {x : Name} (m : L.Made .fresh x) : T (.fresh x) = some (h.fresh x) := by
  obtain ⟨r, e, o⟩ := m
  obtain ⟨z, n, q⟩ := Ledger.req_eq_some.1 e
  obtain ⟨_, _, _, l⟩ := s.laid _ r z n q
  exact ((if_pos o).mp (l.drawn.fresh x.2)).trans (congrArg some (l.fresh x.2).symm)
variable {b : ℕ} {r : BatchReq X.Γ.N} {z : X.ρ.Z} {n : ℕ → Vec 6 ℤ} {k : ℕ → Vec 3 ℤ} {f : ℕ → Vec 2 ℤ} {g : ℕ → Gate}
theorem go_nonces (w : L.Wf) (s : Stored L h y T) (al : L.Allowed (.go b r z n)) {T' : Tab (Cell.V (X := X))}
    (e : TabWithin T T') (d : DrawnIn T' b r k f g) : Gives Cell.law T' (noncesT L y b r)
      (withBatch y b fun i : Fin r.attempts.length => (heldA h b r n k f g).nonce (b, i)) := by
  refine Gives.map (Gives.each fun i => ?_) _
  have p : (heldA h b r n k f g).parts (b, i) = r.attempts[i] := (if_pos rfl).trans (List.getD_eq_getElem _ _ i.2)
  have ck : ∀ x ∈ partsOf r .kept, T' (.kept x) = some ((heldA h b r n k f g).kept x) := fun x m => by
    have o := al.2.2.2.1 .kept x m
    split_ifs at o with c
    · obtain ⟨_, j⟩ := x
      obtain rfl : _ = b := c
      exact ((if_pos o).mp (d.kept j)).trans (congrArg some (if_pos rfl).symm)
    · exact (e _ _ (s.kept o.1)).trans (congrArg some (if_neg c).symm)
  have cf : ∀ x ∈ partsOf r .fresh, T' (.fresh x) = some ((heldA h b r n k f g).fresh x) := fun x m => by
    have o := al.2.2.2.1 .fresh x m
    split_ifs at o with c
    · obtain ⟨_, j⟩ := x
      obtain rfl : _ = b := c
      exact ((if_pos o).mp (d.fresh j)).trans (congrArg some (if_pos rfl).symm)
    · exact (e _ _ (s.fresh o.1)).trans (congrArg some (if_neg c).symm)
  rw [Held.nonce, p]
  refine Gives.bind ?_ ((Gives.call (cf _ (fresh_mem i.2))).bind (Gives.pure _ _))
  rcases o : L.owner r.attempts[i].1 with _ | a
  · exact Gives.call (ck _ (kept_mem i.2))
  · obtain ⟨t, q⟩ := w.owner _ a o
    have : keptOf (y a) = (heldA h b r n k f g).kept r.attempts[i].1 := by
      rw [s.nonce a t, Held.nonce, keptOf_join, s.parts t, q]
      exact (if_neg (q ▸ (w.kept a t).1.ne al.1)).symm
    exact this ▸ Gives.pure _ _
end ExactSeeds.Proof.Reduce
