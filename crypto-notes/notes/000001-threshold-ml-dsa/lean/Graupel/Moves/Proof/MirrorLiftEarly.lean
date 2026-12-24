import Graupel.Moves.Proof.MirrorLiftLate
/-! # Across resharing: both games at fixed tables, before the change -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Memory Both)
open Graupel.Reshare.AfterKeygen (machines title)
open Graupel.Adaptive.After (rest lawWith_widen put)
open Graupel.Falls.Mirror (go_bind go_map go_pure go_call lawWith_go)
open Graupel.Proof.Up (Fix beside)
open Graupel.Tamper (above any)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (S : Source) (G : World E L kem)
attribute [local irreducible] Short

/-! ## The state below front -/
def early (b : Bool) (s : Memory E L × Base L) : (floor S G.F G.rel G.D).σ := (.inl (b, (spread G s).1), (spread G s).2)
/-- The answers before the change. -/
def soon : (y : Both E L ⊕ Side L kem.CT) → Memory E L × Base L → Two Both.Reply Side.Ans y × Memory E L × Base L
  | .inl x, s => if x.isEarly then G.reply (.inl x) s else (any (R := Both.Reply) x, s)
  | .inr z, s => (G.D.side z, s)
theorem floor_early (b x s) : (floor S G.F G.rel G.D).host (.inl (.inl x)) (early S G b s) =
    (PMF.pure (soon G (.inl x) s)).map fun r => (r.1, early S G b r.2) := by
  refine (congrArg (PMF.map _) (lawWith_map ..)).trans ?_
  simp only [soon]
  split_ifs
  · refine (congrArg (PMF.map _) ((congrArg _ (answers G x s)).trans (PMF.pure_map ..))).trans ?_
    rw [PMF.pure_map, PMF.pure_map]; rfl
  · refine (congrArg (PMF.map _) (PMF.pure_map ..)).trans ?_
    rw [PMF.pure_map, PMF.pure_map]; rfl
theorem law_early {α : Type} (b) (p : Lower E L kem α) (s) : lawWith (beside G.D.side (floor S G.F G.rel G.D).host) (p.via After.widen) (early S G b s) =
    (lawWith (fun y s => .pure (soon G y s)) p s).map fun r => (r.1, early S G b r.2) := by
  have e : beside G.D.side (fun x s => PMF.pure (soon G (.inl x) s)) = fun y s => .pure (soon G y s) := by funext y t; cases y <;> rfl
  rw [lawWith_widen _ (floor_early S G b), e]
/-- The memory and the state beside it, with the corrupted parties C and the shares f. -/
def fresh (C : L.Place → Finset Party) (f : Seat L → RQ) : Memory E L × Base L :=
  ({ Memory.start with book := fun c => { Book.start with marked := C c } },
    ⟨{ Deal.Record.start with fallen := C }, ⟨f, 0, 0, fun _ => none, fun _ => none, fun _ => []⟩, fun _ => none, .start, fun _ => none⟩)
theorem soon_relay (z s) : lawWith (fun y s => .pure (soon G y s)) (relay z) s = .pure (G.D.oracles z, s) := by
  rcases z with z | z
  · cases z <;> exact lawWith_call ..
  · exact lawWith_call ..
theorem soon_falling {C : L.Place → Finset Party} {i : Seat L} (h : i.2 ∉ C i.1 ∧ #(C i.1) + 1 < L.t i.1) (f ek v) :
    lawWith (fun y s => .pure (soon G y s)) ((falling ⟨fun _ _ => none, [], []⟩ i []).serve (doing G.F i ek false) v) (fresh C f) =
      .pure ((f i, v), fresh (update C i.1 (insert i.2 (C i.1))) f) := by
  let m : Memory E L := { (fresh (E := E) (update C i.1 (insert i.2 (C i.1))) f).1 with falling := some i }
  let b := (fresh (E := E) (update C i.1 (insert i.2 (C i.1))) f).2
  have mark : soon G (.inl (.inl (.mark i))) (fresh C f) = (some (f i), m, b) := by
    simp only [soon, Both.isEarly, if_true, World.reply, World.ask, Wide.Code.serve]
    rw [if_pos ⟨⟨rfl, h.1⟩, h.2⟩]
    refine congrArg (fun k => (some (f i), { m with book := k }, b)) (funext fun c => ?_)
    exact (apply_update (fun _ (k : Finset Party) => ({ Book.start with marked := k } : Book (Wide.Input E L))) C i.1 _ c).symm
  have finish : soon G (.inl (.inl .finish)) (m, b) = ((), fresh (update C i.1 (insert i.2 (C i.1))) f) := by
    simp only [soon, Both.isEarly, if_true, World.reply, World.ask, Wide.Code.serve]
    rw [if_pos fun _ _ => ⟨⟨nofun, nofun⟩, nofun⟩]; rfl
  refine (PMF.pure_bind ..).trans ?_
  rw [mark]
  refine (PMF.pure_bind ..).trans ?_
  erw [finish]; rfl

/-! ## The stores -/
/-- The stores and the ledger while no step has run. -/
structure Unused (w : Log (scheme G.F)) (v : Vault L kem) (l : List (Mark L kem.CT)) : Prop where
  log : ∀ e ∈ w.events, ∃ i, e = .corrupt i
  fallen : ∀ i, i ∈ v.fallen ↔ w.Corrupt i
  ring : v.ring = v.start ∧ ∀ i r k, (v.ring i).sent r k = none
  pairs : ∀ a b, (v.ring (0, a)).held b = (v.ring (0, b)).held a
  names : (v.dest = fun _ _ _ => none) ∧ (v.link = fun _ _ _ => none) ∧ (v.origin = fun _ => none) ∧ v.inner = fun _ => none
  asked : ∀ e ∈ v.log, ∃ k x, e = .asked k x
  ledger : ∀ e ∈ l, (∃ y ∈ v.log, e = .event y) ∨ ∃ i ∈ v.fallen, e = .fell i
  events : (∀ y ∈ v.log, .event y ∈ l) ∧ ∀ i ∈ v.fallen, .fell i ∈ l
variable {G} {w : Log (scheme G.F)} {v : Vault L kem} {l : List (Mark L kem.CT)}
theorem Unused.shown (u : Unused G w v l) (k x) : v.shown k x = none :=
  List.findSome?_eq_none_iff.2 fun e m => by obtain ⟨_, _, rfl⟩ := u.asked e m; rfl
theorem Unused.ask (u : Unused G w v l) (k x) : Unused G w (v.note (.asked k x)) (.event (.asked k x) :: l) :=
  { u with
    asked := List.forall_mem_cons.2 ⟨⟨_, _, rfl⟩, u.asked⟩
    ledger := List.forall_mem_cons.2 ⟨.inl ⟨_, List.mem_cons_self, rfl⟩, fun e m => (u.ledger e m).imp_left
      fun ⟨y, a, b⟩ => ⟨y, List.mem_cons_of_mem _ a, b⟩⟩
    events := ⟨List.forall_mem_cons.2 ⟨List.mem_cons_self, fun y m => List.mem_cons_of_mem _ (u.events.1 y m)⟩,
      fun i m => List.mem_cons_of_mem _ (u.events.2 i m)⟩ }
theorem Unused.fall (u : Unused G w v l) (i) : Unused G (w.add (.corrupt i)) { v with fallen := insert i v.fallen } (.fell i :: l) :=
  { u with
    log := List.forall_mem_cons.2 ⟨⟨_, rfl⟩, u.log⟩
    fallen := fun j => by simp [u.fallen, Log.Corrupt, Log.add]
    ledger := List.forall_mem_cons.2 ⟨.inr ⟨_, mem_insert_self .., rfl⟩, fun e m => (u.ledger e m).imp_right
      fun ⟨y, a, b⟩ => ⟨y, mem_insert_of_mem a, b⟩⟩
    events := ⟨fun y m => List.mem_cons_of_mem _ (u.events.1 y m), fun j m => (mem_insert.1 m).elim (fun e => e ▸ List.mem_cons_self)
      fun m => List.mem_cons_of_mem _ (u.events.2 j m)⟩ }
theorem Unused.pick (u : Unused G w v l) (keys) : let g s := picked (· ∈ v.fallen) keys s (v.start s)
    Unused G w { v with ring := g, start := g } l :=
  { u with
    ring := ⟨rfl, fun i r k => u.ring.1 ▸ u.ring.2 i r k⟩
    pairs := fun a b => by
      have := u.pairs a b
      simp only [picked, true_and, ← u.ring.1, min_comm b a, max_comm b a, this, Iff.comm (a := (0, b) ∈ v.fallen)] }
theorem under_fall {C} (u : G.Under w C) {i : Seat L} (n : ¬ w.Corrupt i) :
    (#{j | w.Corrupt (i.1, j)} + 1 < L.t i.1 → (i.2 ∉ C i.1 ∧ #(C i.1) + 1 < L.t i.1) ∧
      G.Under (w.add (.corrupt i)) (update C i.1 (insert i.2 (C i.1)))) ∧
    (¬ #{j | w.Corrupt (i.1, j)} + 1 < L.t i.1 → L.t i.1 ≤ #{j | (w.add (.corrupt i)).Corrupt (i.1, j)} ∧ G.Under (w.add (.corrupt i)) C) := by
  have new (c j) : (w.add (.corrupt i)).Corrupt (c, j) ↔ (c, j) = i ∨ w.Corrupt (c, j) := by simp [Log.Corrupt, Log.add]
  have own : univ.filter (fun j => (w.add (.corrupt i)).Corrupt (i.1, j)) = insert i.2 (univ.filter fun j => w.Corrupt (i.1, j)) :=
    Finset.ext fun j => by simp [new, Prod.ext_iff]
  have size : #{j | (w.add (.corrupt i)).Corrupt (i.1, j)} = #{j | w.Corrupt (i.1, j)} + 1 := by
    rw [own, card_insert_of_notMem (by simpa using n)]
  have other {c} (e : c ≠ i.1) (j) : (w.add (.corrupt i)).Corrupt (c, j) ↔ w.Corrupt (c, j) := by simp [new, Prod.ext_iff, e]
  have out : i.2 ∉ C i.1 := fun m => n ((u i.1).2.1 _ m)
  refine ⟨fun h => ?_, fun h => ⟨by omega, fun c => ⟨(u c).1, fun j m => (new ..).2 (.inr ((u c).2.1 j m)), fun few => ?_⟩⟩⟩
  · have le : #(C i.1) ≤ #{j | w.Corrupt (i.1, j)} := card_le_card fun j m => mem_filter.2 ⟨mem_univ _, (u i.1).2.1 j m⟩
    refine ⟨⟨out, by omega⟩, fun c => ?_⟩
    by_cases e : c = i.1
    · subst e; rw [update_self, card_insert_of_notMem out]
      refine ⟨by omega, fun j m => (new ..).2 ((mem_insert.1 m).imp (fun e => Prod.ext rfl e) ((u _).2.1 j)), fun _ j m => mem_insert.2 ?_⟩
      exact ((new ..).1 m).imp (congrArg Prod.snd) ((u _).2.2 (by omega) j)
    · simpa only [update_of_ne e, other e] using u c
  · by_cases e : c = i.1
    · subst e; omega
    · simpa only [other e] using (u c).2.2 (by simpa only [other e] using few)
end Graupel.Reshare.Moves.Mirror
