import Seed.Proof.LazyReads
import Seed.Statement.Phase
/-! # A round of a member of the keys phase reads few cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz.Ph
open Classical Common Function Finset Seed.Phase
variable {D F β : Type} [Field F] [Fintype F] {τ : Types} {cells : Cells D}

abbrev Kems (τ : Types) := Kem τ.Sd τ.Cn τ.EK τ.DK τ.Ct τ.Key
abbrev withK (q : Plan F τ) (κ : Kems τ) : Plan F τ := { q with kem := κ }
/-- A KEM and tables whose values cost two reads. -/
structure Fed (cells : Cells D) (κ : D → Kems τ) (H : D → Tables F τ) : Prop where
  pair : ∀ n i s, Knows cells 2 fun d => (κ d).keygen ((H d).kemSeed n i s)
  encaps : ∀ ek r i s j, Knows cells 2 fun d => (κ d).encaps ek ((H d).coins r i s j)
  decaps : ∀ dk c, Knows cells 2 fun d => (κ d).decaps dk c
  values : ∀ r i s, Knows cells 2 fun d => (H d).values r i s
  blind : ∀ r i s, Knows cells 2 fun d => (H d).blind r i s
  stream : ∀ r κ i j c, Knows cells 2 fun d => (H d).stream r κ i j c
  weigh : ∀ r κ i y, Knows cells 2 fun d => (H d).weigh r κ i y
variable (F) in
def wide : ℕ := Fintype.card F + 1
theorem one_le : 1 ≤ wide F := by unfold wide; omega
theorem allF {E : F → Type} {g : D → (i : F) → E i} {c : ℕ} (h : ∀ i, Knows cells c (g · i)) :
    Knows cells (c * wide F) g := (knows_all h).mono (by unfold wide; rw [mul_comm]; gcongr; omega)
theorem allFF {E : F → Type} {g : D → (i : F) → E i} {c : ℕ} (h : ∀ i, Knows cells (c * wide F) (g · i)) :
    Knows cells (c * (wide F * wide F)) g := (allF h).mono (by rw [mul_assoc])
theorem allB {E : Bool → Type} {g : D → (i : Bool) → E i} {c : ℕ} (h : ∀ i, Knows cells c (g · i)) :
    Knows cells (2 * c) g := knows_all h

variable {k : D → Kems τ} {H : D → Tables F τ} (hH : Fed cells k H) (q : Plan F τ)
include hH
section Dealing
variable (fr : Frame F τ) (i : F) (s : τ.Bs)
theorem k_capsule (j) : Knows cells 2 fun d => capsule (withK q (k d)) (H d) fr i s j := by
  unfold capsule
  cases fr.joins j with
  | none => exact knows_const none
  | some ek => exact (hH.encaps ek (fr.run q) i s j).map some
theorem k_streamTo (κ j) : Knows cells 4 fun d => streamTo (withK q (k d)) (H d) fr i s κ j :=
  (k_capsule hH q fr i s j).bind (b := 2) (f := fun c d => (c.map fun c => (H d).stream (fr.run q) κ i j c.2).getD 0)
    fun c => by
      cases c with
      | none => exact knows_const 0
      | some c => exact hH.stream _ κ i j c.2
theorem k_sharing : Knows cells (16 * wide F) fun d => sharing (withK q (k d)) (H d) fr i s :=
  (allB (c := 8 * wide F) fun κ => (((hH.values (fr.run q) i s).pair ((hH.blind (fr.run q) i s).pair
    (allF (k_streamTo hH q fr i s κ)))).map fun y x => through (nodes q fr κ i)
      (fun j => if j = 0 then (if κ then 0 else (y.1, y.2.1)) else y.2.2 j) x).mono
        (by have := one_le (F := F); omega)).mono (by omega)
theorem k_parts : Knows cells (26 * wide F) fun d => parts (withK q (k d)) (H d) fr i s :=
  (((k_sharing hH q fr i s).pair ((allB fun κ => allF (k_streamTo hH q fr i s κ)).pair
    (allF (k_capsule hH q fr i s)))).map fun y j => if j ∈ fr.active.erase i then (y.2.2 j).map fun c =>
      (c.1, fun κ => if j ∈ nodes q fr κ i then none else some (y.1 κ j - y.2.1 κ j)) else none).mono (by omega)
theorem k_dealing : Knows cells (46 * wide F) fun d => dealing (withK q (k d)) (H d) fr i s :=
  ((((k_parts hH q fr i s).bind (f := fun y d => (y, fun κ => (H d).weigh (fr.run q) κ i fun j => q.part (y j)))
    fun y => (allB fun κ => hH.weigh (fr.run q) κ i fun j => q.part (y j)).map (y, ·)).pair
      (k_sharing hH q fr i s)).map fun y => ((fun j => q.part (y.1.1 j), fun κ x => if x ∈ nodes q fr κ i then
        (y.2 κ x).2 + q.check fr.active κ (y.1.2 κ) (y.2 κ x).1 else 0) : Dealing F τ)).mono
    (by have := one_le (F := F); omega)
theorem k_checked (a j sj y) : Knows cells 12 fun d => checked (withK q (k d)) (H d) fr i a j sj y :=
  ((((hH.pair fr.name j sj).bind (f := fun p d => (k d).decaps p.2 y.1) fun p => hH.decaps p.2 y.1).bind
    (f := fun c d κ => (H d).stream (fr.run q) κ i j c) fun c => allB fun κ => hH.stream (fr.run q) κ i j c).pair
      (allB fun κ => hH.weigh (fr.run q) κ i a.1)).map fun u =>
    if ∀ κ, (y.2 κ = none ↔ j ∈ nodes q fr κ i) ∧ through (nodes q fr κ i) (fun x => if κ ∧ x = 0 then 0 else a.2 κ x) j =
      (u.1 κ + (y.2 κ).getD 0).2 + q.check fr.active κ (u.2 κ) (u.1 κ + (y.2 κ).getD 0).1
    then some fun κ => (u.1 κ + (y.2 κ).getD 0).1 else none
end Dealing

variable (e : Env F τ) (m : Member F τ)
theorem k_replay (sd : F → Option τ.Bs) (two : Finset F) :
    Knows cells (102 * (wide F * wide F)) fun d => replay (withK q (k d)) (H d) m sd two := by
  let fr := frameOf q m
  have : wide F ≤ wide F * wide F := Nat.le_mul_self _
  have h := allFF (c := 88) (cells := cells) (g := fun d i => (sd i).map fun s => (sharing (withK q (k d)) (H d) fr i s,
      parts (withK q (k d)) (H d) fr i s, dealing (withK q (k d)) (H d) fr i s)) fun i => by
    cases sd i with
    | none => exact knows_const none
    | some s =>
      exact (((k_sharing hH q fr i s).pair ((k_parts hH q fr i s).pair (k_dealing hH q fr i s))).map some).mono
        (by omega)
  have h0 := allF (c := 2) (cells := cells) (g := fun d j => (sd j).map fun s =>
      (Body.join (keyPair (withK q (k d)) (H d) (nameOf q m) j s).1 : Body F τ)) fun j => by
    cases sd j with
    | none => exact knows_const none
    | some s => exact (hH.pair (nameOf q m) j s).map fun p => some (Body.join p.1)
  refine ((h0.pair (h.bind (f := fun y d => (y, fun j i => (y i).bind fun a => (sd j).bind fun sj =>
      if i = j then some fun κ => (a.1 κ i).1 else (a.2.1 j).bind (checked (withK q (k d)) (H d) fr i a.2.2 j sj)))
    fun y => (allFF (c := 12) fun j => allF fun i => ?_).map (y, ·))).of_fixes fun d d' h => ?_).mono (by omega)
  · rcases y i with _ | a
    · exact knows_const none
    rcases sd j with _ | sj
    · exact knows_const none
    refine knows_ite _ (knows_const _) ?_
    rcases a.2.1 j with _ | u
    exacts [knows_const none, k_checked hH q fr i a.2.2 j sj u]
  · simp only [Prod.mk.injEq] at h
    have e0 : (fun j => (sd j).map fun s => (Body.join (keyPair (withK q (k d)) (H d) (nameOf (withK q (k d)) m) j s).1 :
        Body F τ)) = fun j => (sd j).map fun s =>
          Body.join (keyPair (withK q (k d')) (H d') (nameOf (withK q (k d')) m) j s).1 := h.1
    have e1 : trueDeal (withK q (k d)) (H d) m sd = trueDeal (withK q (k d')) (H d') m sd := funext fun i => by
      have := congrArg (Option.map (·.2.2)) (congrFun h.2.1 i)
      rwa [Option.map_map, Option.map_map] at this
    have e2 : trueShare (withK q (k d)) (H d) m sd = trueShare (withK q (k d')) (H d') m sd :=
      funext fun j => funext fun i => by
        have := congrFun (congrFun h.2.2 j) i
        unfold trueShare
        cases hs : sd i with
        | none => rfl
        | some s =>
          rw [hs] at this
          exact this
    unfold replay statements results trueRead trueSlices trueId
    rw [e0, e1, e2]
    rfl

variable (x : Step → F → Option (Got F τ))
theorem k_deal : Knows cells (74 * wide F) fun d => deal (withK q (k d)) (H d) e m x :=
  let m' := { m with joins := some (joinsIn q m x) }
  (((hH.pair (nameOf q m) e.me (seedOf q e m)).pair ((k_dealing hH q (frameOf q m') e.me (seedOf q e m')).pair
    (k_parts hH q (frameOf q m') e.me (seedOf q e m')))).map fun y =>
      if ∃ j ∈ active q m, joinsIn q m x j = none then void q m else if joinsIn q m x e.me ≠ some y.1.1 then pause m
      else post q m' .deal (.deal y.2.1) y.2.2).mono (by have := one_le (F := F); omega)
theorem k_state : Knows cells (16 * (wide F * wide F)) fun d => state (withK q (k d)) (H d) e m x := by
  refine (allFF (c := 16) (g := fun d => receive (withK q (k d)) (H d) e m x) fun i => ?_).of_fixes fun d d' h => by
    unfold state
    rw [h]
    rfl
  have := one_le (F := F)
  unfold receive
  refine knows_ite (i ∉ active q m) (knows_const _) ?_
  split
  · rename_i a y _ _
    refine knows_ite _ ((k_sharing hH q (frameOf q m) i (seedOf q e m)).map fun s => some (a, some fun κ => (s κ i).1, true))
      (knows_ite (q.part y = a.1 e.me) ?_ (knows_const _))
    cases y with
    | none => exact knows_const (some (a, none, true))
    | some u =>
      exact ((k_checked hH q (frameOf q m) i a e.me (seedOf q e m) u).map fun s => some (a, s, true)).mono (by omega)
  · exact knows_const _
theorem k_blame (x : Inbox F τ) : Knows cells (102 * (wide F * wide F)) fun d => blame (withK q (k d)) (H d) m x :=
  (k_replay hH q (catchUp q m x) (seedsIn q m (view q m x).1) {j ∈ active q m | ∃ a ∈ (view q m x).1 .reveal j,
    ∃ b ∈ (view q m x).2 .reveal j, a.1 ≠ b}).map fun y => if ¬ q.timely ∧ ¬ y.2.2 ⊆ y.1 then pause (catchUp q m x) else
      some ({ batch := m.batch + 1, out := m.out ∪ y.1 ∪ if q.timely then y.2.1 else ∅, found := some (y.1, y.2.1) }, none)
theorem k_round (x : Inbox F τ) :
    Knows cells (102 * (wide F * wide F)) fun d => Phase.round (withK q (k d)) (H d) e m x := by
  have := one_le (F := F)
  have : wide F ≤ wide F * wide F := Nat.le_mul_self _
  unfold Phase.round
  split
  · exact ((hH.pair (nameOf q m) e.me (seedOf q e m)).map fun p =>
      if m.batch.val ≤ τ.f ∧ #m.out ≤ τ.f ∧ e.me ∈ active q m then post q m .join (.join p.1) else none).mono (by omega)
  rename_i s _
  let y := (view q m x).1
  let m' := if s.noted then note q m x (context q m s) s else m
  refine knows_ite (¬ q.timely ∧ s.early ∧ Lacking q e m' y s) (knows_const (follow q e m' y)) ?_
  cases s with
  | join => exact (k_deal hH q e m' y).mono (by omega)
  | deal => exact (k_state hH q e m' y).mono (by omega)
  | reveal => exact k_blame hH q m' x
  | state => exact knows_const (spread q m' y)
  | spread => exact knows_const (gather q e m' y)
  | gather => exact knows_const (decide q e m' y)
  | decide => exact knows_const (follow q e m' y)
  | digits => exact knows_const (spreadKeys q e m' y)
  | spreadKeys => exact knows_const (gatherKeys q e m' y)
  | gatherKeys => exact knows_const («show» q m' y)
  | «show» => exact knows_const _
omit hH
/-- A round reads the member's seed for its batch alone. -/
theorem round_seed (H : Tables F τ) (x : Inbox F τ) :
    Phase.round q H e m x = Phase.round q H { e with seed := fun _ => e.seed (nameOf q m) } m x := by
  unfold Phase.round
  split
  · rfl
  · rename_i s _
    cases s <;> rfl

variable {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {w : Core F A K G Col I V Dg Tl Root k f}
/-- Each entry of the phase's four oracles costs one read. -/
structure Entries (cells : Cells D) (z : D → w.Draws) : Prop where
  values : ∀ r i s, Knows cells 1 fun d => (z d).values r i s
  blind : ∀ r i s, Knows cells 1 fun d => (z d).blind r i s
  stream : ∀ r κ i j c, Knows cells 1 fun d => (z d).stream r κ i j c
  weigh : ∀ r κ i y, Knows cells 1 fun d => (z d).weigh r κ i y
theorem Entries.fed {z : D → w.Draws} (hz : Entries cells z) (δ : w.Shift) :
    Fed cells (fun _ => w.plan.kem) fun d => Core.tables (z d) δ where
  pair n i s := knows_const (w.plan.kem.keygen (w.kemSeed n i s))
  encaps ek r i s j := knows_const (w.plan.kem.encaps ek (w.coins r i s j))
  decaps _ _ := knows_const _
  values r i s := ((hz.values r i s).map (· + _)).mono one_le_two
  blind r i s := ((hz.blind r i s).pair (hz.weigh (runOf w.plan δ.m) false i
    (((δ.m.held i).map (·.1)).getD fun _ => none))).of_fixes fun d d' e => by
      rw [Prod.mk.injEq] at e
      simp only [Core.tables, e.1, e.2]
  stream r κ i j c := ((hz.stream r κ i j c).pair (hz.weigh (runOf w.plan δ.m) κ i
    (((δ.m.held i).map (·.1)).getD fun _ => none))).of_fixes fun d d' e => by
      rw [Prod.mk.injEq] at e
      simp only [Core.tables, e.1, e.2]
  weigh r κ i y := (hz.weigh r κ i y).mono one_le_two
theorem k_out {w : Game F A K G Col I V Dg Tl Root k f} {z : D → w.Draws} (hz : Entries cells z) (σ : w.State) (j x) :
    Knows cells (102 * (wide F * wide F)) fun d => Game.out (z d) σ j x :=
  knows_ite _ (k_round (hz.fed σ.shift) w.plan _ _ _) (knows_const _)
end Seed.Lz.Ph
