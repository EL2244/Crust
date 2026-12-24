import Glaze.Game.Quantum.Proof.Tosses.Plan
import Common.Hops.Proof.Eval
/-! # The reader's total is the total of the last opening, on fixed oracles -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Settling
open Common Common.Hop Classical Function Finset
open MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Tosses
variable {P : Plan} {Z : Type} {V : Z → Type} {σ : Source P V} {g : (z : Z) → V z}

/-- The source draws nothing. -/
structure Quiet (σ : Source P V) : Prop where
  com : ∀ a r, NoDraw (σ.com a r)
  pad : ∀ a f, NoDraw (σ.pad a f)
  toss : ∀ s m, NoDraw (σ.toss s m)
  crs : ∀ m, NoDraw (σ.crs m)
section
variable (q : Quiet σ) (z : State P)
include q
theorem quiet_answer (x : Hash P) : NoDraw (answer σ z x) := by
  cases x <;> simp only [answer]
  · cases z.com _; exacts [q.com .., trivial]
  · cases z.toss _; exacts [q.toss .., trivial]
  · cases z.crs _; exacts [q.crs .., trivial]
theorem quiet_total (s k r) : ∀ l m, NoDraw (total σ z s k r l m)
  | [], _ => trivial
  | j :: l, m => noDraw_bind (quiet_answer q z (.commit s j (r j))) fun y => by
    dsimp only; split_ifs; exacts [quiet_total s k r l _, trivial]
theorem quiet_expand (s m) : NoDraw (expand σ z s m) := noDraw_bind (quiet_answer q z (.toss s m)) fun v => by
  split_ifs; exacts [noDraw_map _ (quiet_answer q z (.crs m)), trivial]
theorem quiet_piece (s k j) : NoDraw (piece σ z s k j) := noDraw_map _ (by
  cases ((z.vowed (s, j)).bind (·.2)).bind fun r => z.com (s, j, r); exacts [q.pad .., trivial])
theorem quiet_pieces (s k) : ∀ l, NoDraw (pieces σ z s k l)
  | [] => trivial
  | j :: l => noDraw_bind (quiet_piece q z s k j) fun _ => noDraw_map _ (quiet_pieces s k l)
theorem quiet_twice (s r) : ∀ l, NoDraw (twice σ z s r l)
  | [] => trivial
  | j :: l => by
    unfold twice
    rcases z.vowed (s, j) with _ | ⟨c, _ | r'⟩
    iterate 2 exact quiet_twice s r l
    dsimp only; split_ifs
    exacts [noDraw_bind (q.com ..) fun _ => noDraw_map _ (quiet_twice s r l), quiet_twice s r l]
end

variable {z : State P} {s : P.S} {k : P.κ} {r : P.Id → P.Rnd}
/-- The commitment that the reader gets for the opening of `j`. -/
def got (σ : Source P V) (g : (z : Z) → V z) (z : State P) (s : P.S) (j : P.Id) (r : P.Rnd) : P.Fp × P.W := eval g (answer σ z (.commit s j r))
theorem total_some : ∀ {l m m'}, eval g (total σ z s k r l m) = some m' → (∀ j ∈ l, (got σ g z s j (r j)).1 = (P.list s k j).1) ∧
    m' = m + (l.map fun j => P.enc.symm ((P.list s k j).2 - (got σ g z s j (r j)).2)).sum
  | [], m, m', h => ⟨nofun, by simpa using (Option.some.inj h).symm⟩
  | j :: l, m, m', h => by
    have e : eval g (total σ z s k r (j :: l) m) = eval g (if (got σ g z s j (r j)).1 = (P.list s k j).1 then
      total σ z s k r l (m + P.enc.symm ((P.list s k j).2 - (got σ g z s j (r j)).2)) else pure none) := eval_bind g _ _
    rw [e] at h
    split_ifs at h with c
    · obtain ⟨h1, h2⟩ := total_some h
      exact ⟨List.forall_mem_cons.2 ⟨c, h1⟩, by rw [h2, List.map_cons, List.sum_cons, add_assoc]⟩
    · cases h
theorem twice_not : ∀ {l}, ¬ eval g (twice σ z s r l) → ∀ j ∈ l, ∀ c r', z.vowed (s, j) = some (c, some r') → j ∈ P.late s → r j ≠ r' →
    (eval g (σ.com (s, j) (r j))).1 ≠ c.1
  | [], _ => nofun
  | i :: l, h => by
    unfold twice at h
    rcases e : z.vowed (s, i) with _ | ⟨c, _ | r'⟩ <;> simp only [e] at h
    iterate 2 exact List.forall_mem_cons.2 ⟨fun c r' e' => by simp [e] at e', twice_not h⟩
    split_ifs at h with u
    · rw [eval_bind, eval_map, not_or] at h
      exact List.forall_mem_cons.2 ⟨fun c' r'' e' _ _ => by cases e.symm.trans e'; exact h.1, twice_not h.2⟩
    · exact List.forall_mem_cons.2 ⟨fun c' r'' e' a b => by cases e.symm.trans e'; exact absurd ⟨a, b⟩ u, twice_not h⟩
theorem eval_pieces : ∀ l, eval g (pieces σ z s k l) = (l.map fun j => eval g (piece σ z s k j)).sum
  | [] => rfl
  | j :: l => by rw [pieces, eval_bind, eval_map, eval_pieces l, List.map_cons, List.sum_cons]
theorem sum_sorted (S : Finset P.Id) (f : P.Id → P.M) : ((S.sort (· ≤ ·)).map f).sum = ∑ j ∈ S, f j := by
  rw [((sort_perm_toList ..).map f).sum_eq, Finset.sum_map_toList]

/-- What the settled game keeps. -/
structure Inv (σ : Source P V) (g : (z : Z) → V z) (z : State P) : Prop where
  com : ∀ s j r y, z.com (s, j, r) = some y → j ∈ P.late s ∧ ∃ c, z.vowed (s, j) = some (c, some r)
  pending : ∀ s j c, z.vowed (s, j) = some (c, none) → j ∈ P.late s
  opened : ∀ s j k, z.opened (s, j) = some k → ∃ c r, z.vowed (s, j) = some (c, some r)
  done : ∀ s k v, z.done s = some (k, v) → (∀ i ∈ P.late s, ∃ r, z.vowed (s, i) = some (P.list s k i, some r)) ∧
    v = eval g (expand σ z s (∑ i ∈ P.who s, eval g (piece σ z s k i)))
theorem inv_init : Inv σ g (.init P) := ⟨nofun, nofun, nofun, nofun⟩
/-- With no second opening, a reader on the settled view finds the settled value. -/
theorem read_done (fac : ∀ a r, (eval g (σ.com a r)).2 = eval g (σ.pad a (eval g (σ.com a r)).1)) (I : Inv σ g z) {v m}
    (hd : z.done s = some (k, v)) (ht : eval g (total σ z s k r ((P.who s).sort (· ≤ ·)) 0) = some m)
    (hb : ¬ eval g (twice σ z s r ((P.who s).sort (· ≤ ·)))) : eval g (expand σ z s m) = v := by
  obtain ⟨h1, rfl⟩ := total_some ht
  obtain ⟨d1, rfl⟩ := I.done s k v hd
  rw [zero_add, sum_sorted]
  refine congrArg (fun m => eval g (expand σ z s m)) (sum_congr rfl fun j hj => ?_)
  have m := (mem_sort (· ≤ ·)).2 hj
  have p := h1 j m
  rw [piece, eval_map]
  refine congrArg (fun w => P.enc.symm ((P.list s k j).2 - w)) ?_
  unfold got at p ⊢
  simp only [answer] at p ⊢
  rcases e : z.com (s, j, r j) with _ | y
  · rw [e] at p
    have plain : (eval g (σ.com (s, j) (r j))).2 = eval g (σ.pad (s, j) (P.list s k j).1) := (fac ..).trans (congrArg (fun f => eval g (σ.pad (s, j) f)) p)
    rcases e' : ((z.vowed (s, j)).bind (·.2)).bind fun r => z.com (s, j, r) with _ | y
    · exact plain
    · obtain ⟨r', -, w⟩ := Option.bind_eq_some_iff.1 e'
      obtain ⟨l, c, u⟩ := I.com s j r' y w
      obtain ⟨r'', u'⟩ := d1 j l
      cases u.symm.trans u'
      exact absurd p (twice_not hb j m _ _ u l fun c => by rw [c, w] at e; cases e)
  · obtain ⟨-, c, u⟩ := I.com s j _ y e
    simp only [u, Option.bind_some, e]; rfl
/-- A piece reads the state at its own site alone. -/
theorem piece_congr {z' : State P} {j} (h : (((z'.vowed (s, j)).bind (·.2)).bind fun r => z'.com (s, j, r)) =
    ((z.vowed (s, j)).bind (·.2)).bind fun r => z.com (s, j, r)) : piece σ z' s k j = piece σ z s k j := by
  rw [piece, piece, h]
theorem piece_shown {s' j k' c r pad i} (h : (s, i) ≠ (s', j)) : piece σ (shown z s' j k' c r pad) s k i = piece σ z s k i := piece_congr (by
  simp only [shown, update_of_ne h]
  refine congrArg _ (funext fun r' => update_of_ne (fun e => h ?_) ..)
  cases e; rfl)
/-- A commitment keeps the invariant. -/
theorem Inv.vow (I : Inv σ g z) {j c o} (h : z.vowed (s, j) = none) (ho : o = none ↔ j ∈ P.late s) :
    Inv σ g { z with vowed := update z.vowed (s, j) (some (c, o)) } := by
  have keep {p v} (e : z.vowed p = some v) : update z.vowed (s, j) (some (c, o)) p = some v := by
    rw [update_of_ne fun u => by simp [u, h] at e, e]
  refine ⟨fun s' j' r y e => ?_, fun s' j' c' e => ?_, fun s' j' k e => ?_, fun s' k v e => ?_⟩
  · obtain ⟨l, c', u⟩ := I.com s' j' r y e; exact ⟨l, c', keep u⟩
  · by_cases u : (s', j') = (s, j)
    · cases u; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at e; exact ho.1 e.2
    · exact I.pending s' j' c' (by simpa only [update_of_ne u] using e)
  · obtain ⟨c', r, u⟩ := I.opened s' j' k e; exact ⟨c', r, keep u⟩
  · obtain ⟨d1, d2⟩ := I.done s' k v e
    refine ⟨fun i l => (d1 i l).imp fun _ => keep, d2.trans (congrArg (fun m => eval g (expand σ z s' m)) (sum_congr rfl fun i _ => ?_))⟩
    refine congrArg _ (piece_congr ?_).symm
    by_cases u : (s', i) = (s, j)
    · cases u
      simp only [update_self, h, Option.bind_some, Option.bind_none]
      rcases o with _ | r
      · rfl
      · exact Option.eq_none_iff_forall_ne_some.2 fun y e' => by obtain ⟨-, _, w⟩ := I.com _ _ _ _ e'; simp [h] at w
    · simp only [update_of_ne u]
/-- An opening keeps the invariant, and no toss of its step is settled before it. -/
theorem Inv.unsettled (I : Inv σ g z) {j c} (h : z.vowed (s, j) = some (c, none)) : z.done s = none :=
  Option.eq_none_iff_forall_ne_some.2 fun ⟨k, v⟩ e => by
    obtain ⟨r, u⟩ := (I.done s k v e).1 j (I.pending s j c h); simp [h] at u
theorem Inv.show (I : Inv σ g z) {j c} (h : z.vowed (s, j) = some (c, none)) (r pad) : Inv σ g (shown z s j k c r pad) := by
  have keep {p c' r'} (e : z.vowed p = some (c', some r')) : (shown z s j k c r pad).vowed p = some (c', some r') := by
    simp only [shown]; rw [update_of_ne fun u => by simp [u, h] at e, e]
  refine ⟨fun s' j' r' y e => ?_, fun s' j' c' e => ?_, fun s' j' k' e => ?_, fun s' k' v e => ?_⟩
  · by_cases u : (s', j', r') = (s, j, r)
    · cases u; exact ⟨I.pending _ _ c h, c, by simp [shown]⟩
    · obtain ⟨l, c', w⟩ := I.com s' j' r' y (by simpa only [shown, update_of_ne u] using e); exact ⟨l, c', keep w⟩
  · by_cases u : (s', j') = (s, j)
    · cases u; exact I.pending _ _ c h
    · exact I.pending s' j' c' (by simpa only [shown, update_of_ne u] using e)
  · by_cases u : (s', j') = (s, j)
    · cases u; exact ⟨c, r, by simp [shown]⟩
    · obtain ⟨c', r', w⟩ := I.opened s' j' k' (by simpa only [shown, update_of_ne u] using e); exact ⟨c', r', keep w⟩
  · obtain ⟨d1, d2⟩ := I.done s' k' v e
    have ne : s' ≠ s := fun u => by subst u; rw [show (shown z s' j k c r pad).done s' = z.done s' from rfl, I.unsettled h] at e; cases e
    refine ⟨fun i l => (d1 i l).imp fun _ => keep, d2.trans (congrArg (fun m => eval g (expand σ z s' m)) (sum_congr rfl fun i _ => ?_))⟩
    rw [piece_shown fun u => ne (Prod.mk.inj u).1]
/-- The last opening settles the value at the sum of all pieces. -/
theorem Inv.settle (I : Inv σ g z) {j c r} (h : z.vowed (s, j) = some (c, none)) (last : Settles (shown z s j k c r 0) s k) (m : P.M) :
    let z' := shown z s j k c r (named c (eval g (pieces σ z s k (((P.who s).erase j).sort (· ≤ ·)))) m)
    Inv σ g { z' with done := update z'.done s (some (k, eval g (expand σ z' s m))) } := by
  intro z'
  have I' : Inv σ g z' := I.show h r _
  have l := I.pending s j c h
  refine ⟨I'.com, I'.pending, I'.opened, fun s' k' v e => ?_⟩
  by_cases u : s' = s
  swap; · exact I'.done s' k' v (by simpa only [update_of_ne u] using e)
  subst u
  simp only [update_self, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨fun i hi => ?_, congrArg (fun m => eval g (expand σ z' s' m)) ?_⟩
  · obtain ⟨c', r', w⟩ := I'.opened s' i k (last i hi).1
    have : (z'.vowed (s', i)).map (·.1) = some (P.list s' k i) := (last i hi).2
    rw [w] at this; cases this; exact ⟨r', w⟩
  · have hc : c = P.list s' k j := by simpa [shown] using (last j l).2
    show m = ∑ i ∈ P.who s', eval g (piece σ z' s' k i)
    rw [← add_sum_erase _ _ (P.among _ l), sum_congr rfl fun i hi => congrArg (Hop.eval g)
      (piece_shown (z := z) fun u => (mem_erase.1 hi).1 (Prod.mk.inj u).2), ← sum_sorted, ← eval_pieces, piece, eval_map]
    simp [z', shown, named, ← hc]
end Glaze.Game.Quantum.Tossing.Settling
