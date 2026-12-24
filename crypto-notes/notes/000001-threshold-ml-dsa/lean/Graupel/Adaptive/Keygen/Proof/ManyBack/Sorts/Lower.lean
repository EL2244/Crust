import Graupel.Adaptive.Keygen.Proof.ManyBack.Sorts.Runs
import Graupel.Adaptive.Keygen.Proof.NetBack.Ties
/-! # The numbers of the sessions: what the run on dummy secrets keeps -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack.Number
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins)
open Graupel.Keygen.Whole (Names Padded Halves Public Stream)
open Net (Seat Base World)
open NetBack (later)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {n : ℕ} {P : Public} {d : Keygen.Whole.Drawn}
  {b : Halves} {o : Padded} {s : Crs (Base N)} {π : Trapdoor (Base N)} {who : Seat N → Prop} {τ : Type}
abbrev Host (T N : ℕ) {E : Evaluator} (F : Primitives E) (τ : Type) :=
  (x : (After.Call After.ideal F T N ⊕ Stream) ⊕ Pads.Edge ⊕ Echo × Net.Digest N) → τ →
    PMF (Two (Two (After.Reply After.ideal F T N) Stream.Ans) (Two (fun _ => Padded) fun _ => Coins (Base N)) x × τ)
variable {g : Host T N F τ}

/-- The fallen parties stay, and only i may join them. -/
def Grown (i : Option Party) (C C' : Finset Party) : Prop := C ⊆ C' ∧ ∀ j ∈ C', j ∈ C ∨ i = some j
theorem Grown.of_eq {i} {C C' : Finset Party} (e : C' = C) : Grown i C C' := e ▸ ⟨Subset.rfl, fun _ => .inl⟩
/-- The party whose fall a call asks for. -/
def asked : Call T N F ⊕ Names → Option Party | .inl (.fall i) => some i | _ => none
def named : Net.Move T N F ⊕ Pads.Edge → Option Party | .inl (.base (.fall i)) => some i | _ => none
theorem acting_fallen {Q σ : Type} {R : Q → Type} {H : (x : Q) → σ → PMF (R x × σ)} (e) (x) (k : Bool × Desk D) (t) :
    ∀ r ∈ (lawWith H ((Back.acting T N loads D F P d b x k).via e) t).support,
      Grown (asked x) k.2.fallen r.1.2.2.fallen := fun r m => by
  obtain ⟨q, k⟩ := k
  rcases x with (x | z | ⟨i, x, O, u⟩ | i) | σ <;> simp only [Back.acting] at m
  · rw [via_map] at m; obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact .of_eq rfl
  · rw [via_map] at m; obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact .of_eq rfl
  · split_ifs at m
    · erw [via_bind] at m
      obtain ⟨y, -, m⟩ := mem_lawWith_seq.1 m
      split_ifs at m
      · erw [via_bind] at m
        obtain ⟨_, -, m⟩ := mem_lawWith_seq.1 m
        rw [show r = _ from mem_lawWith_pure.1 m]; exact .of_eq rfl
      · rw [show r = _ from mem_lawWith_pure.1 m]; exact .of_eq rfl
    · rw [show r = _ from mem_lawWith_pure.1 m]; exact .of_eq rfl
  · by_cases l : N ≤ i.val
    · rw [if_pos l] at m; rw [show r = _ from mem_lawWith_pure.1 m]; exact .of_eq rfl
    · rw [if_neg l, via_map] at m
      obtain ⟨⟨_ | y, _⟩, -, rfl⟩ := mem_lawWith_map.1 m
      · exact .of_eq rfl
      · exact ⟨subset_insert .., fun j u => (mem_insert.1 u).symm.imp id fun u => congrArg _ u.symm⟩
  · split_ifs at m
    · rw [show r = _ from mem_lawWith_pure.1 m]; exact .of_eq rfl
    · rw [via_map] at m; obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 m; exact .of_eq rfl
theorem pads_use (fell) (x : Pads.Call T N F) (k) (ne : ∀ i, x ≠ .inl (.inl (.fall i))) :
    Uses (fun y => ∀ i, y ≠ .inl (.inl (.fall i))) (Pads.answer T N D F fell x k) := by
  have pad (z) : Uses (fun y => ∀ i, y ≠ .inl (.inl (.fall i))) (Pads.pad T N D F k z) := (Uses.call nofun).map
  rcases x with ((x | z | ⟨i, r, O, u⟩ | i) | σ) | z <;> simp only [Pads.answer]
  · exact (Uses.call nofun).map
  · exact (Uses.call nofun).map
  · rcases (k.view i).take (k.round i) r with _ | p
    · trivial
    refine ((Uses.all p).via fun z _ => by cases z <;> exact .call nofun).bind fun v => Uses.bind (Uses.map (.each fun j => ?_)) fun u =>
      (Uses.call nofun).map
    split_ifs
    exacts [(pad _).map, (pad _).map, trivial]
  · exact (ne i rfl).elim
  · exact (Uses.call nofun).map
  · split_ifs
    exacts [(pad _).map, trivial]
theorem later_fallen (x : Pads.Call T N F) (u : NetBack.Stage N D) (t) : ∀ r ∈ (lawWith g (later T N loads D F P d b o x u) t).support,
    r.1.2.world = u.world ∧ Grown (x.getLeft?.bind asked) u.desk.fallen r.1.2.desk.fallen := fun r m => by
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 m
  refine ⟨rfl, ?_⟩
  rw [lawWith_serve] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  by_cases q : ∃ i, x = .inl (.inl (.fall i))
  · obtain ⟨i, rfl⟩ := q
    simp only [Pads.answer, Pads.game] at hz
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hz
    rw [lawWith_call] at hv
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    exact acting_fallen _ (.inl (.fall i)) _ _ w hw
  have same := (pads_use _ x _ fun i e => q ⟨i, e⟩).keeps (I := fun v : (Bool × Desk D) × τ => v.1.2.fallen = u.desk.fallen)
    (fun y v ok i r m => ?_) rfl z hz
  · exact .of_eq same
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rcases y with y | y
  · have := acting_fallen _ y _ _ w hw
    refine Eq.trans (Subset.antisymm (fun j m => (this.2 j m).resolve_right ?_) this.1) i
    rcases y with (_ | _ | _ | j) | _ <;> first | exact (ok j rfl).elim | (intro q; cases q)
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hw; exact i
/-- What a step from u to u' keeps, where i may fall. -/
def Kept (n : ℕ) (i : Option Party) (u u' : NetBack.Stage N D) : Prop :=
  (Ended n u.world → u.world.tags ⊆ u'.world.tags ∧ Ended n u'.world) ∧ Grown i u.desk.fallen u'.desk.fallen
theorem answer_kept (x) (u : NetBack.Stage N D) (t) : ∀ r ∈ (lawWith g (NetBack.answer T N loads D F n P d b o s π who x u) t).support,
    Kept n (named x) u r.1.2 := fun r m => by
  have same {i} {v : NetBack.Stage N D} (q : v.world = u.world ∧ Grown i u.desk.fallen v.desk.fallen) : Kept n i u v :=
    ⟨fun e => by rw [q.1]; exact ⟨List.Subset.refl _, e⟩, q.2⟩
  rcases x with ((x | z | ⟨i, x, O, p⟩ | i) | j | ⟨j, i, x, c⟩ | ⟨a, y⟩ | y | j) | z
  · exact same (later_fallen (.inl (.inl (.move x))) u t r m)
  · exact same (later_fallen (.inl (.inl (.stream z))) u t r m)
  · exact same (later_fallen (.inl (.inl (.reply i x O p))) u t r m)
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 m
    have := later_fallen _ _ _ y hy
    have moved : (u.handed N D i).world = u.world ∧ (u.handed N D i).desk.fallen = u.desk.fallen := by
      unfold NetBack.Stage.handed; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
    dsimp only
    split_ifs
    exacts [same ⟨this.1.trans moved.1, moved.2 ▸ this.2⟩, same ⟨rfl, .of_eq rfl⟩]
  · simp only [NetBack.answer] at m
    split_ifs at m with l
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 m
      exact ⟨fun e => e.begin s l.2 _ (mem_lawWith_sample.1 hy).1, .of_eq rfl⟩
    · rw [mem_lawWith_pure.1 m]; exact same ⟨rfl, .of_eq rfl⟩
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 m
    exact ⟨fun e => e.reply g y hy, .of_eq rfl⟩
  · simp only [NetBack.answer] at m
    split_ifs at m
    · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 m; exact same ⟨rfl, .of_eq rfl⟩
    · rw [mem_lawWith_pure.1 m]; exact same ⟨rfl, .of_eq rfl⟩
  · rw [mem_lawWith_pure.1 m]
    dsimp only
    split_ifs
    exacts [⟨fun e => ⟨List.Subset.refl _, e.few, e.nonce, e.shape, e.final⟩, .of_eq rfl⟩, same ⟨rfl, .of_eq rfl⟩]
  · rw [mem_lawWith_pure.1 m]; exact same ⟨rfl, .of_eq rfl⟩
  · exact same (later_fallen (.inr z) u t r m)
end Graupel.Adaptive.Keygen.ManyBack.Number
