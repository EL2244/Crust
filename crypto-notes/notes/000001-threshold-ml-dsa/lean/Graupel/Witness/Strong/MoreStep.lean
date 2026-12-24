import Graupel.Proof.HeadPoly
import Graupel.Proof.LastMessage.MirLeft
import Graupel.Proof.LastMessage.SignCore
import Graupel.Proof.LastMessage.SignLabel
import Graupel.Proof.LastMessage.SignLock
import Graupel.Proof.LastMessage.SignSet
import Graupel.Proof.LastMessage.SignTable
import Graupel.Proof.TwoRowsLimbs
import Graupel.Proof.TwoUpHeldTop
import Graupel.Proof.TwoWholeWideCountShares
import Graupel.Proof.TwoWholeWideJoinTop
import Graupel.Proof.TwoWholeWideMoreCount
import Graupel.Proof.TwoWholeWideWaitAll
/-! # Graupel: what one step hashes, and which attempts a signing run holds -/
noncomputable section
namespace Graupel.Control.More
open Classical Finset Function Common Common.Threshold
open Graupel.LastMessage (Stays)
open Graupel.Mirror (lists put_run stays_then stays_over stays_hash stays_digest)
variable {E : Evaluator} {F : Primitives E} {l l' : Seen E} {rid : Digest} {t t' : Task} {s : State E} {r : ℕ}

variable (F) in
/-- The hashed inputs l tie the batch rid to the task t. -/
def Binds (l : Seen E) (rid : Digest) (t : Task) : Prop := ∃ k L coin bl, let tid := F.hash (.task k t)
  let sid := F.hash (.batch tid L coin)
  .task k t ∈ l ∧ .batch tid L coin ∈ l ∧ .blocks sid bl ∈ l ∧ rid = F.hash (.blocks sid bl)
theorem Binds.more (h : Binds F l rid t) (sub : l ⊆ l') : Binds F l' rid t :=
  let ⟨k, L, coin, bl, a, b, c, d⟩ := h; ⟨k, L, coin, bl, sub a, sub b, sub c, d⟩
theorem Binds.unique (apart : Apart F l) (h : Binds F l rid t) (h' : Binds F l rid t') : t = t' := by
  obtain ⟨_, _, _, _, a, b, c, d⟩ := h
  obtain ⟨_, _, _, _, a', b', c', d'⟩ := h'
  exact (HashInput.task.inj (apart _ a _ a' (HashInput.batch.inj (apart _ b _ b'
    (HashInput.blocks.inj (apart _ c _ c' (d.symm.trans d'))).1)).1)).2
variable (F) in
def RunHashed (l : Seen E) : Run E → Prop
  | .coinCommitted t _ tid .. | .coinOpened t _ tid .. => ∃ k, .task k t ∈ l ∧ tid = F.hash (.task k t)
  | _ => True
variable (F) in
def BatchHashed (l : Seen E) (rid : Digest) : Option (Batch E) → Prop
  | some (.committed t _) => Binds F l rid t
  | some (.ready t v b _) => Binds F l rid t ∧ .bodies rid b ∈ l ∧ v = F.hash (.bodies rid b)
  | _ => True
variable (F) in
/-- The digests that a party keeps are hashes of inputs on the list. -/
def Hashed (s : State E) (l : Seen E) : Prop := (∀ r, RunHashed F l (s.run r)) ∧ ∀ rid, BatchHashed F l rid (s.batch rid)
theorem Hashed.more (h : Hashed F s l) (sub : l ⊆ l') : Hashed F s l' := by
  refine ⟨fun r => ?_, fun rid => ?_⟩
  · have := h.1 r
    cases e : s.run r <;> rw [e] at this <;> first | trivial | exact this.imp fun _ u => ⟨sub u.1, u.2⟩
  · have := h.2 rid
    rcases e : s.batch rid with _ | _ | _ | _ <;> rw [e] at this
    exacts [trivial, this.more sub, ⟨this.1.more sub, sub this.2.1, this.2.2⟩, trivial]
theorem Hashed.put (h : Hashed F s l) {u : Run E} (a : RunHashed F l u := by trivial) : Hashed F (s.put r u) l :=
  ⟨fun r' => by
    rcases eq_or_ne r' r with rfl | z
    exacts [put_run.symm ▸ a, (congrArg (RunHashed F l) (update_of_ne z u s.run)).mpr (h.1 r')], h.2⟩
theorem Hashed.store (h : Hashed F s l) {u : Batch E} (a : BatchHashed F l rid (some u) := by trivial) :
    Hashed F (s.store rid u) l := ⟨h.1, fun r' => by
  rcases eq_or_ne r' rid with rfl | z
  exacts [(congrArg (BatchHashed F l r') (update_self r' _ s.batch)).mpr a,
    (congrArg (BatchHashed F l r') (update_of_ne z _ s.batch)).mpr (h.2 r')]⟩

/-- The run is between steps W1 and W3. -/
def Late : Run E → Prop | .opened .. | .told .. => True | _ => False
/-- The run is not before step W2, if it was started on a request. -/
def Past : Run E → Prop | .told .. | .idle => True | _ => False
/-- The attempts of a signing run. -/
def Holds : Run E → Attempt → Prop
  | .opened _ _ _ _ _ kept, a => (kept a).isSome
  | .told _ _ _ live, a => (live a).isSome
  | _, _ => False
variable (F) in
structure Went (s : State E) (r : ℕ) (x : Input) (y : Output × State E) (l : Seen E) : Prop where
  hashed : Hashed F y.2 l
  first : ∀ v k k', y.1 = .openers v k k' → ∃ t rid I msg v₀ b kept μ, x = .sign t.signers rid I msg ∧
    s.batch rid = some (.ready t v₀ b kept) ∧ .request v₀ I μ ∈ l ∧ v = F.hash (.request v₀ I μ)
  late : Late (y.2.run r) → (Late (s.run r) ∧ ∀ a, Holds (y.2.run r) a → Holds (s.run r) a) ∨
    ∃ S rid I msg v k k', x = .sign S rid I msg ∧ y.1 = .openers v k k' ∧ ∀ a, Holds (y.2.run r) a → a ∈ I
  second : ∀ z, y.1 = .valueShares z → Late (s.run r) ∧ ¬ Past (s.run r) ∧ Past (y.2.run r)
  past : Late (s.run r) → Past (s.run r) → Past (y.2.run r)
  third : ∀ z, y.1 = .responseShares z → Late (s.run r) ∧ ∃ v', x = .values v' ∧ ∀ a, (v' a).isSome → Holds (s.run r) a
variable {x : Input}
theorem Went.refuse (h : Hashed F s l) : Went F s r x (.refused, s) l :=
  ⟨h, nofun, fun u => .inl ⟨u, fun _ => id⟩, nofun, fun _ => id, nofun⟩
/-- A step that answers no round of signing, and leaves the run idle or was not in a signing run. -/
theorem Went.quiet {o : Output} {s' : State E} {u : Run E} (h : Hashed F s' l) (e : s'.run r = u) (a : ¬ Late u)
    (b : u = .idle ∨ ¬ Late (s.run r)) (c : (∀ v k k', o ≠ .openers v k k') ∧ (∀ z, o ≠ .valueShares z) ∧
      ∀ z, o ≠ .responseShares z := by exact ⟨nofun, nofun, nofun⟩) : Went F s r x (o, s') l :=
  ⟨h, fun _ _ _ z => (c.1 _ _ _ z).elim, fun z => (a (e ▸ z)).elim, fun _ z => (c.2.1 _ z).elim,
    fun z _ => b.elim (fun w => (e.trans w).symm ▸ trivial) fun w => (w z).elim, fun _ z => (c.2.2 _ z).elim⟩
theorem step_went (g : (z : Oracle) → z.Ans) (h : Hashed F s l) (r : ℕ) (x : Input) :
    Stays (Mirror.answers F g) lists (Went F s r x) (step s r x) l := by
  have stop {x l'} (sub : l ⊆ l') : Went F s r x (.dropped, s.put r .idle) l' :=
    .quiet (h.more sub).put put_run id (.inl rfl)
  have drop {x l' rid} (sub : l ⊆ l') : Went F s r x (.dropped, (s.put r .idle).store rid .dropped) l' :=
    .quiet (h.more sub).put.store put_run id (.inl rfl)
  have same := List.Subset.refl l
  unfold step
  dsimp only
  split
  case h_1 e =>
    split_ifs
    swap; · exact .refuse h
    exact stays_then fun _ _ a => stays_hash (stays_then fun _ _ b => stays_then fun _ _ c =>
      Went.quiet ((h.more fun _ m => c (b (.tail _ (a m)))).put ⟨_, c (b (.head _)), rfl⟩) put_run id (.inr (e ▸ id)))
  case h_2 e =>
    split_ifs
    exacts [Went.quiet (h.put (by have := h.1 r; rw [e] at this; exact this)) put_run id (.inr (e ▸ id)), stop same]
  case h_3 e =>
    split_ifs
    swap; · exact stop same
    refine stays_then fun y _ a => ?_
    cases y
    · exact stop a
    refine stays_then fun _ _ b => stays_then fun _ _ c => stays_hash (stays_then fun _ _ d => stays_hash ?_)
    have sub : l ⊆ _ := fun _ m => d (.tail _ (c (b (a m))))
    split_ifs
    swap; · exact stop (List.subset_cons_of_subset _ sub)
    obtain ⟨k, m, rfl⟩ : RunHashed F l (.coinOpened ..) := e ▸ h.1 r
    exact stays_then fun _ _ f => Went.quiet ((h.more fun _ z => f (.tail _ (sub z))).put.store
      ⟨k, _, _, _, f (.tail _ (sub m)), f (.tail _ (d (.head _))), f (.head _), rfl⟩) put_run id (.inr (e ▸ id))
  case h_4 rid b e =>
    split
    · next e' =>
      split_ifs
      swap; · exact drop same
      have sub := List.subset_cons_self (HashInput.bodies rid b) l
      have old : BatchHashed F l rid (some (.committed ..)) := e' ▸ h.2 rid
      exact stays_hash (Went.quiet ((h.more sub).put.store ⟨Binds.more old sub, .head _, rfl⟩) put_run id (.inl rfl))
    · exact .refuse h
  case h_5 signers rid I msg e =>
    split
    · next t view b kept e' =>
      split_ifs with u
      swap; · exact .refuse h
      refine stays_digest (stays_hash (stays_then fun y l' sub => ?_))
      have new := h.more fun _ m => sub (.tail _ m)
      refine ⟨new.put.store (e' ▸ new.2 rid :), fun _ _ _ z => ?_, fun _ => .inr ⟨_, _, _, _, _, _, _, rfl, rfl, fun a z => ?_⟩,
        nofun, fun z => (e ▸ z : Late .idle).elim, nofun⟩
      · cases z; exact ⟨t, rid, I, msg, view, b, kept, _, by rw [u.1], e', sub (.head _), rfl⟩
      · by_contra n
        simp [State.store, put_run, Holds, n] at z
    · exact .refuse h
  case h_6 t rid view μ b kept o e =>
    split_ifs
    rotate_left
    · exact drop same
    · exact .refuse h
    refine stays_then fun c _ a => ?_
    split_ifs
    · exact drop a
    refine stays_hash (stays_over fun _ _ sub => ⟨(h.more fun _ m => sub (.tail _ (a m))).put, nofun,
      fun _ => .inl ⟨e ▸ trivial, fun i z => ?_⟩, fun _ _ => ⟨e ▸ trivial, e ▸ id, put_run.symm ▸ trivial⟩,
      fun _ _ => put_run.symm ▸ trivial, nofun⟩)
    rw [e]
    simp only [put_run, Holds] at z ⊢
    cases k : kept i
    · simp [k] at z
    · rfl
  case h_7 t rid view live v' e =>
    split_ifs with _ u
    rotate_left
    · exact drop same
    · exact .refuse h
    exact stays_then fun _ _ a => stays_over fun _ _ b => ⟨(h.more fun _ m => b (a m)).put, nofun,
      fun z => (put_run ▸ z : Late .idle).elim, nofun, fun _ _ => put_run.symm ▸ trivial,
      fun _ _ => ⟨e ▸ trivial, v', rfl, fun i z => e ▸ (u i).1 z⟩⟩
  case h_8 => exact .refuse h
end Graupel.Control.More
