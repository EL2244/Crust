import Refine.Freshet.Witness.SoundRun.Base
/-! # The oracles of every call in the run -/
noncomputable section
namespace Refine.Freshet.Whole.Trio
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas (label first drawnVec used padBytes)
open Refine.Nilas.Code (value value_ok)
open Refine.RangeKeys (Wide)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen numbers Expands)
open Refine.RangeKeys.Witness (zeros_len cut_zeros take_zeros drop_zeros zeros_add cut_past keyOfParty Nil nil_nil nil_zeros nil_ofFn nil_flatten
  Reach reach_pure reach_sample slice_of)
open Refine.Freshet.Prepare.Witness (one)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)

/-- The marks answer as the plain oracles do. -/
def Calm (k : Mark) : Prop := ∀ s x, ∀ e ∈ k s x, (∀ i : ℕ, e.1[i]! = (said (label s) x)[i]!) ∧ Nil e.2
theorem marked_calm {k : Mark} (h : Calm k) : Whole.marked loud k = loud := by
  have find : ∀ l x, ∀ e ∈ (if h : ∃ s, label s = l ∧ (k s x).isSome then k h.choose x else none),
      (∀ i : ℕ, e.1[i]! = (said l x)[i]!) ∧ Nil e.2 := fun l x e he => by
    split at he
    · rename_i c
      have := h _ x e he
      rwa [c.choose_spec.1] at this
    · cases he
  have e1 : (Whole.marked loud k).g = loud.g := funext fun l => funext fun x => by
    have := find l x
    simp only [Whole.marked]
    generalize (if h : ∃ s, label s = l ∧ (k s x).isSome then k h.choose x else none) = o at this ⊢
    cases o with
    | none => rfl
    | some e => exact funext (this e rfl).1
  have e2 : (Whole.marked loud k).gq = loud.gq := funext fun l => funext fun x => by
    have := find l x
    simp only [Whole.marked]
    generalize (if h : ∃ s, label s = l ∧ (k s x).isSome then k h.choose x else none) = o at this ⊢
    cases o with
    | none => rfl
    | some e =>
      refine Prod.ext (funext fun i => ?_) (funext fun i => (this e rfl).2.get rfl _)
      have := (this e rfl).1 i.val
      rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD] at this
      exact (List.getD_eq_getElem?_getD ..).trans (this.trans (List.getD_eq_getElem?_getD ..).symm)
  have e3 : (Whole.marked loud k).values = loud.values := funext fun l => funext fun x => funext fun n => by
    have := find l x
    simp only [Whole.marked]
    generalize (if h : ∃ s, label s = l ∧ (k s x).isSome then k h.choose x else none) = o at this ⊢
    cases o with
    | none => rfl
    | some e => exact funext fun i => (this e rfl).2.get rfl i
  have : Whole.marked loud k = { loud with
    g := (Whole.marked loud k).g, gq := (Whole.marked loud k).gq, values := (Whole.marked loud k).values } := rfl
  rw [this, e1, e2, e3]
theorem calm_none : Calm fun _ _ => none := fun _ _ _ h => nomatch h
theorem Calm.or {k k' : Mark} (h : Calm k) (h' : Calm k') : Calm (k.or k') := fun s x e he => by
  rw [Mark.or] at he
  cases c : k s x with
  | none => rw [c] at he; exact h' s x e he
  | some y => rw [c] at he; cases he; exact h s x _ c
theorem calm_any {l : List Mark} (h : ∀ k ∈ l, Calm k) : Calm (.any l) := fun s x e he =>
  let ⟨k, hk, e'⟩ := List.exists_of_findSome?_eq_some he; h k hk s x e e'
theorem quiet_at {s : String} (hs : Mute s) {x y : Bytes} (h : Nil y) (i : ℕ) : y[i]! = (said (label s) x)[i]! := by
  rw [said_mute hs]; exact h.get rfl i
theorem calm_on {s : String} {p : Bytes → Prop} {y : Bytes} {v : Vals} (hy : Nil y) (hv : Nil v) (hs : Mute s := by decide) :
    Calm (.on s p (y, v)) := fun s' x e he => by
  rw [Mark.on] at he
  split at he <;> cases he
  rename_i c
  exact ⟨c.1 ▸ quiet_at hs hy, hv⟩
theorem nil_flat {n k : ℕ} {v : Fin n → Fin k → Fq} (h : ∀ a j, v a j = 0) : Nil (flat v) := nil_flatten fun a => nil_ofFn (h a)
theorem nil_take {α : Type} [Zero α] {l : List α} (h : Nil l) (n : ℕ) : Nil (l.take n) := fun x hx => h x (List.mem_of_mem_take hx)
theorem nil_padBytes (b : ℕ) : Nil (padBytes (0 : Pad b)) := nil_ofFn fun j => by simp

variable [Lock]
theorem based0 : based trio a0 = loud := by
  have : Calm fun s _ => if s = "freshet/rho" then some (.ofFn a0.1, []) else none := fun s x e he => by
    dsimp only at he
    split at he <;> cases he
    rename_i c
    exact ⟨fun i => by rw [c, said, if_pos rfl]; rfl, nil_nil⟩
  rw [based, show trio.O = loud from rfl, marked_calm this,
    show (fun ρ => if ρ = a0.1 then a0.2 else loud.mat ρ) = loud.mat from funext fun _ => ite_self _]
theorem tabled0 (sid own : Bytes) (pd : Dig) {k : Mark} (h : Calm k) : tabled a0 T0 κ0 sid own pd k = loud := by
  rw [tabled, based0, marked_calm (h.or fun s x e he => ?_)]
  · rfl
  split at he <;> cases he
  rename_i c
  have := c.choose_spec
  generalize c.choose = z at this
  rcases z with _ | (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [form] at this <;>
    (try split at this) <;> cases this
  rotate_right
  · exact ⟨fun i => by rw [said, if_neg (by decide), if_pos rfl]; simp only [shown, T0, full], nil_ofFn fun _ => rfl⟩
  all_goals
    simp only [shown]
    refine ⟨quiet_at (by decide) ?_, ?_⟩ <;> first
      | with_reducible exact nil_nil
      | (with_reducible refine nil_flat fun k j => ?_); exact congrFun (map_zero trio.coords) j
      | exact nil_ofFn fun _ => rfl

theorem vec_full {n a : ℕ} (w : Fin 6 → ℤ) (h : a + 4096 * used w * n ≤ 270336) : drawnVec n w full a = 0 := funext fun i => by
  rw [full, List.ofFn_const, drawnVec]
  refine Refine.RangeKeys.Witness.drawn_full _ ?_ (Nat.mod_lt _ (by norm_num))
  have : i.val / 256 + 1 ≤ n := by have := i.isLt; omega
  have := Nat.mul_le_mul_left (4096 * used w) this
  rw [Nat.mul_succ] at this; omega
theorem drawn_zero (b : ℕ) : (trio.drawn b fun _ => 255).1 = 0 := by
  have u : ∀ w, used w ≤ 6 := fun w => (List.takeWhile_sublist _).length_le.trans (by simp)
  have v : ∀ w, drawnVec 5 w full 0 = 0 := fun w => vec_full _ (by have := u w; omega)
  unfold Setting.drawn
  split <;> exact v _
theorem nil_rowVals {r : Fin trio.G.V → Fin 4 → F} (h : ∀ v k, r v k = 0) : Nil (rowVals r) :=
  nil_flatten fun v => nil_flat fun k j => by rw [h]; exact congrFun (map_zero trio.coords) j
theorem points_nil (i l : Fin 4) : Nil (pointsOf T0 κ0 i l) := by
  refine (((((nil_flat fun a j => ?_).append (nil_take (nil_flat fun a j => ?_) _)).append (nil_ofFn fun j => ?_)).append
    (nil_rowVals fun v k => ?_)).append (nil_ofFn fun j => ?_)).append ((nil_flat fun a j => ?_).append (nil_ofFn fun j => ?_))
  · simp [heldOf, coinsOf, T0, Dealing.poly]
  · simp [heldOf, coinsOf, drawOf, T0, Dealing.poly]
  · simp [heldOf, coinsOf, T0, Dealing.poly]
  · simp [heldOf, coinsOf, T0, Locks.evalRow]
  · simp [coinsOf, T0, Dealing.poly, Dealing.Coins.maskAt]
  · simp [heldOf, coinsOf, drawOf, T0, Dealing.Packed.share, drawn_zero, Views.slotVal, modq]
  · simp [coinsOf, T0, Dealing.packedAt, Dealing.Coins.maskAt]
theorem streams_nil (g : Group) (l m : Fin 4) : Nil (streamsOf g T0 κ0 l R0 m) := by
  unfold streamsOf; split
  · exact points_nil _ _
  · exact nil_ofFn fun _ => rfl
theorem calm_weights (i : Fin 4) (d : Dig) : Calm (weightMark (T0 (.weights κ0 i d))) :=
  calm_on nil_nil ((nil_flatten fun _ => (nil_ofFn fun _ => rfl).append (nil_ofFn fun _ => rfl)).append
    (nil_flatten fun _ => (nil_ofFn fun _ => rfl).append (nil_ofFn fun _ => rfl)))
theorem calm_leaves {e : Link trio} (h : e.grain = 0 ∧ e.leaf = 0) (i m : Fin 4) : Calm (e.leaves i m) := calm_any fun k hk => by
  obtain ⟨a, -, hk⟩ := List.mem_flatMap.1 hk
  rcases List.mem_pair.1 hk with rfl | rfl
  · exact calm_on (nil_ofFn fun j => by rw [h.1]; rfl) nil_nil
  · exact calm_on (nil_ofFn fun j => by rw [h.2]; rfl) nil_nil
theorem calm_pads (k : List Bytes) {pads : Fin 4 → Option Vals} (h : ∀ j, ∀ v ∈ pads j, Nil v) : Calm (padMark (Y := trio) k pads) :=
  calm_any fun _ hk => by
    obtain ⟨j, -, hk⟩ := List.mem_filterMap.1 hk
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact calm_on nil_nil (h j v hv)
theorem calm_dealer (g : Group) (l : Fin 4) (x : Joined) (req : Bytes) : Calm (dealerMark g T0 a0 κ0 l R0 x req) := calm_any fun k hk => by
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | ⟨b, -, rfl | rfl⟩ | ⟨m, -, rfl | hk⟩
  · exact calm_on (nil_ofFn fun _ => rfl) (((((nil_flat fun _ _ => rfl).append (nil_ofFn fun _ => rfl)).append
      (nil_rowVals fun _ _ => rfl)).append (nil_ofFn fun _ => rfl)).append (nil_flat fun _ _ => rfl))
  · exact calm_weights _ _
  · exact calm_on ((nil_zeros _).append (nil_padBytes _)) nil_nil
  · exact calm_on (nil_ofFn fun _ => rfl) nil_nil
  · exact calm_on nil_nil (streams_nil _ _ _)
  · split at hk
    · cases hk
    · rw [List.mem_singleton.1 hk]; exact calm_leaves ⟨rfl, rfl⟩ _ _
/-- The links of the notes have zero salts and leaves. -/
def Still (t : Notes trio) : Prop := ∀ m, ∀ e ∈ t.links m, e.grain = 0 ∧ e.leaf = 0
theorem for_loud {s : State trio} (h : ∀ j, Still (s.notes κ0 j)) (hs : ∀ i j, Nil (s.streams κ0 i j)) (hp : ∀ i j, Nil (s.pads κ0 i j))
    (g : Group) (l : Fin 4) (x : Local) (c : Ask) : oraclesFor g T0 a0 s κ0 l R0 x c = loud := by
  unfold oraclesFor
  dsimp only
  split
  · exact tabled0 _ _ _ (calm_dealer _ _ _ _)
  · refine tabled0 _ _ _ ?_
    split
    · split
      · exact (calm_on (nil_ofFn fun _ => rfl) nil_nil).or (calm_weights _ _)
      · rename_i j _ _
        cases e : (s.notes κ0 j).links l with
        | none => exact calm_none
        | some y =>
          refine calm_any fun k hk => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl
          exacts [calm_on nil_nil (hs _ _), calm_leaves (h j l y e) _ _, calm_weights _ _]
    · exact calm_none
  · exact tabled0 _ _ _ (calm_pads _ fun j v hv => by split at hv <;> cases hv; exact nil_ofFn fun _ => rfl)
  · refine tabled0 _ _ _ (calm_any fun k hk => ?_)
    obtain ⟨j, -, hk⟩ := List.mem_filterMap.1 hk
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact calm_leaves (h j l y hy) _ _
  · exact tabled0 _ _ _ (calm_pads _ fun j v hv => by split at hv <;> cases hv; exact hp _ _)
  · exact tabled0 _ _ _ calm_none
  · exact based0

end Refine.Freshet.Whole.Trio
