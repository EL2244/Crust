import Refine.FrazilLarge.Proof.Coordinator.Owed
import Refine.FrazilLarge.Proof.KeyCalls
import Refine.FrazilLarge.Proof.View.Pick
import Refine.Mldsa.Proof.Verify
/-! # A new coordinator, and the calls on fields -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
variable {c : Coordinator}

theorem vec_inj {T α : Type} {f : T → α} (h : Function.Injective f) {a b : alloc.vec.Vec T} (e : a.val.map f = b.val.map f) : a = b :=
  alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 h e)
theorem array_inj {T α : Type} {N : Usize} {f : T → α} (h : Function.Injective f) {a b : Std.Array T N} (e : a.val.map f = b.val.map f) : a = b :=
  Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 h e)
theorem val_inj {ty} : Function.Injective fun x : UScalar ty => x.val := fun _ _ => UScalar.eq_of_val_eq
theorem digest_inj {N : Usize} : Function.Injective fun x : Array U8 N => bytes x.val := fun _ _ => bytes_eq.1
theorem held_inj : Function.Injective held := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  simp only [held, Held.mk.injEq] at h
  rw [vec_inj val_inj h.1, vec_inj val_inj h.2.1, digest_inj h.2.2.1, val_inj h.2.2.2]
theorem taken_inj : Function.Injective taken := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [taken, Taken.mk.injEq] at h
  have int : Function.Injective fun x : I64 => x.val := fun _ _ => IScalar.eq_of_val_eq
  rw [vec_inj val_inj h.1, val_inj h.2.1, vec_inj val_inj h.2.2.1, digest_inj h.2.2.2.1, array_inj int h.2.2.2.2.1, array_inj int h.2.2.2.2.2]
theorem live_inj : Function.Injective live := by
  rintro ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h
  simp only [live, Live.mk.injEq] at h
  have three : Function.Injective fun x : view.Name × coordinator.Kept × view.Name => (ident x.1, held x.2.1, ident x.2.2) := fun _ _ e =>
    Prod.ext (View.ident_inj (congrArg (·.1) e)) (Prod.ext (held_inj (congrArg (·.2.1) e)) (View.ident_inj (congrArg (·.2.2) e)))
  rw [View.ident_inj h.1, vec_inj three h.2.1, digest_inj h.2.2.1, vec_inj taken_inj h.2.2.2.1, vec_inj digest_inj h.2.2.2.2.1,
    val_inj h.2.2.2.2.2.1, val_inj h.2.2.2.2.2.2]
theorem board_inj (c c' : Coordinator) (h : board c = board c') :
    c' = { c with group := c'.group, table := c'.table, verifier := c'.verifier, without := c'.without } := by
  obtain ⟨_, _, _, ⟨_, _, _, _, _⟩, ⟨_, _⟩, _, _, _, _, _, _, _, _, _, _, _, _⟩ := c
  obtain ⟨_, _, _, ⟨_, _, _, _, _⟩, ⟨_, _⟩, _, _, _, _, _, _, _, _, _, _, _, _⟩ := c'
  simp only [board, Board.mk.injEq, Tally.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7⟩, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  have named : Function.Injective ident := fun _ _ => View.ident_inj
  have pair {α : Type} : Function.Injective fun x : Digest × α => (bytes x.1.val, x.2) := fun _ _ e =>
    Prod.ext (digest_inj (congrArg (·.1) e)) (congrArg (·.2) e)
  have kept : Function.Injective fun x : view.Name × coordinator.Kept => (ident x.1, held x.2) := fun _ _ e =>
    Prod.ext (named (congrArg (·.1) e)) (held_inj (congrArg (·.2) e))
  have task : Function.Injective fun x : alloc.vec.Vec Usize × Digest => (nats x.1.val, bytes x.2.val) := fun _ _ e =>
    Prod.ext (vec_inj val_inj (congrArg (·.1) e)) (digest_inj (congrArg (·.2) e))
  have strings : Function.Injective fun x : alloc.vec.Vec U8 => bytes x.val := fun _ _ e => alloc.vec.Vec.ext _ _ (bytes_injective e)
  rw [val_inj h1, val_inj h2, array_inj val_inj h3, val_inj h4, val_inj h5, val_inj h6, val_inj h7, vec_inj kept h8, vec_inj named h9, vec_inj named h10,
    vec_inj strings h11, vec_inj digest_inj h12, h13, vec_inj pair h14, vec_inj pair h15, h16, Option.map_injective task h17,
    Option.map_injective live_inj h18]
theorem empties (n : Usize) : alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) n ⦃ r =>
    owned r.val = List.replicate n.val [] ⦄ := spec_mono (copies _ n) fun r h => by simp [owned, h]
theorem none_owed {n : ℕ} {l : List Bytes} (e : l = List.replicate n []) : ∀ o ∈ l, Entered o := fun _ h => List.eq_of_mem_replicate (e ▸ h) ▸ .nil
theorem reschedule_spec (h : FitDesk c) (l w : Usize) : Coordinator.reschedule c l w ⦃ Gave id c
    (if 1 ≤ l.val ∧ 1 ≤ w.val ∧ l.val ≤ (if c.group.profile.chain then 16 else 1) then (.ok (), { board c with schedule := (l.val, w.val) })
      else (.error .Order, board c)) ⦄ := by
  unfold Coordinator.reschedule
  split <;> rename_i u
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, .refl h⟩
  split <;> rename_i v
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, .refl h⟩
  refine spec_bind (Pₘ := fun x => x.1 = c.group.profile.chain ∧ x.2.val = if c.group.profile.chain then 16 else 1)
    (by cases c.group.profile.chain <;> simp) ?_
  rintro ⟨_, i⟩ ⟨rfl, hi⟩
  simp only [uncurry_apply_pair, ← show i.val = _ from hi]
  have : i.val ≤ 16 := by dsimp only at hi; split at hi <;> omega
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, .refl h⟩
  · rw [if_pos (by scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, ⟨h.fixed, { h.fit with schedule := show 1 ≤ l.val ∧ l.val ≤ 16 ∧ 1 ≤ w.val by scalar_tac }⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem discard_spec (h : FitDesk c) : Coordinator.discard c ⦃ c' => Moved c c' { fresh c.group.profile with
    counts := (board c).counts, schedule := (board c).schedule, taken := (board c).taken, next := (board c).next } ⦄ := by
  unfold Coordinator.discard
  refine spec_bind (empties _) fun v hv => (spec_ok _).2 ⟨⟨h.fixed, h.fit.schedule, nofun, ⟨by simp [board, hv], none_owed hv⟩,
    ⟨h.fit.parts.1, nofun, nofun, nofun⟩, nofun, nofun⟩, by simp only [board, hv]; rfl, rfl, rfl, rfl, rfl⟩
variable [W : Fact Words64]
theorem seat_spec (h : FitDesk c) (m : Slice Usize) (slots : Usize) : Coordinator.seat c m slots ⦃ Gave id c
    (((among c.group.profile (nats m.val) slots.val).filter fun _ => c.group.profile.absent).elim (.error .Order, board c)
      fun p => (.ok (), { board c with next := p })) ⦄ := by
  unfold Coordinator.seat
  refine spec_bind (Calls.Profile.among_spec _ m slots h.listed) ?_
  rintro _ rfl
  rcases e : among c.group.profile (nats m.val) slots.val with _ | p
  · exact (spec_ok _).2 ⟨rfl, .refl h⟩
  dsimp only
  split <;> rename_i k
  · rw [Option.filter_some, if_pos k]
    exact (spec_ok _).2 ⟨rfl, ⟨h.fixed, { h.fit with parts := ⟨⟨_, _, e⟩, h.fit.parts.2⟩ }⟩, rfl, rfl, rfl, rfl, rfl⟩
  · rw [Option.filter_some, if_neg k]
    exact (spec_ok _).2 ⟨rfl, .refl h⟩
omit W in
theorem zero_digest : bytes (Array.repeat 64#usize 0#u8).val = zeros 64 := by simp [zeros, bytes]; rfl
theorem load_spec (h : FitDesk c) : Coordinator.load c ⦃ r => r.map (bytes ·.val) = (board c).load c.group ⦄ := by
  have part : Part c.group.profile c.next := h.fit.parts.1
  unfold Coordinator.load Coordinator.load_loop Board.load
  refine spec_bind (Calls.Profile.members_spec _ (part.seated h.listed)) fun m hm => ?_
  generalize hP : (fun x : Bytes × Profile => decide (x.2.terms.slots = (board c).next.terms.slots ∧ ∀ j ∈ membersOf (board c).next, j ∈ membersOf x.2)) = P
  refine spec_bind (index_loop _ (fun k (o : Option Digest) => o.map (bytes ·.val) = (((board c).loads.take k).find? P).map (·.1))
    (fun o => o.map (bytes ·.val) = ((board c).loads.find? P).map (·.1)) _ _ _ (by simp) (by simp) ?_ ?_) fun o ho => ?_
  · intro i it it' o hi e ho
    have hi : i.val < c.loads.val.length := by simpa using hi
    have li : i.val < (board c).loads.length := by simpa [board] using hi
    have ei : (board c).loads[i.val] = (bytes c.loads.val[i.val].1.val, c.loads.val[i.val].2) := by simp [board]
    have fit := h.fit.parts.2.2.1 _ (List.getElem_mem li)
    rw [ei] at fit
    simp only [Coordinator.load_loop.body, e, bind_tc_ok, unpair, index_eq _ _ hi]
    rw [take_succ _ li, List.find?_append, Option.map_or, ← ho, ei, List.find?_singleton, ← hP]
    cases o with
    | some x => exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    | none =>
      rw [if_pos (by rfl)]
      split <;> rename_i u
      · refine spec_bind (Calls.Profile.holds_spec _ _ (fit.seated h.listed)) fun y hy => ?_
        rw [deref_val, hm] at hy
        split <;> rename_i v
        · exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (decide_eq_true ⟨u, hy.1 v⟩)]; rfl⟩
        · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun z => v (hy.2 (of_decide_eq_true z).2)]; rfl⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun z => u (of_decide_eq_true z).1]; rfl⟩
  · intro it it' o e ho
    simp only [Coordinator.load_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [board])] at ho⟩
  · rw [← ho]
    cases o <;> cases c.group.profile.absent <;> simp [← zero_digest]
omit W in
theorem new_spec [X : frazil.Ext] (hX : Real X) (g : Group) (hg : FitGroup g) : Coordinator.new g ⦃ r => match r with
    | .Ok c => FitDesk c ∧ board c = fresh g.profile ∧ c.group = g ∧ c.without.val = 0
    | .Err e => e = .Order ∧ g.profile.few ⦄ := by
  have : Fact Words64 := ⟨hX.words⟩
  unfold Coordinator.new
  split <;> rename_i few
  · exact (spec_ok _).2 ⟨rfl, few⟩
  refine spec_bind (Mldsa.public_expand_spec _ _) fun o ⟨ho1, ho2⟩ => ?_
  have hs : o.isSome := by
    rw [ho1]
    refine ⟨by simp [hg.pk.1]; rfl, ?_⟩
    have := hg.matrix.1
    simp only [rho] at this
    simp [Fips204.pkDecode, Fips204.part, Mldsa.par, this]
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨vs, vp⟩ := ho2 v rfl
  rw [deref_val] at vp
  simp only [Calls.Group.clone_eq, bind_tc_ok]
  refine spec_bind (View.offsets_spec hX g hg) fun t ht => ?_
  refine spec_bind (Pₘ := fun n : coordinator.Counts => n.lists.val = 0 ∧ n.bodies.val = 0 ∧ nats n.spent.val = [0, 0] ∧ n.tested.val = 0 ∧ n.passed.val = 0)
    (by simp [coordinator.Counts.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, nats, core.default.DefaultU64.default]; rfl) fun n hn => ?_
  refine spec_bind (Pₘ := fun x => x.1 = g.profile.chain ∧ (x.2.1.val, x.2.2.val) = if g.profile.chain then (3, 3) else (1, 1))
    (by cases g.profile.chain <;> simp) ?_
  rintro ⟨_, i, j⟩ ⟨rfl, e⟩
  refine spec_bind (empties _) fun w hw => (spec_ok _).2 ⟨⟨⟨hg, Bool.eq_false_iff.2 few, ht, vs, vp⟩, ?_, nofun, ⟨by simp [board, hw], none_owed hw⟩,
    ⟨hg.row.part, nofun, nofun, nofun⟩, nofun, nofun⟩, by simp only [board, hw, hn, e]; rfl, rfl, rfl⟩
  show 1 ≤ i.val ∧ i.val ≤ 16 ∧ 1 ≤ j.val
  split at e <;> simp only [Prod.mk.injEq] at e <;> omega

end Refine.FrazilLarge.Desk
