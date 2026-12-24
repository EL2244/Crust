import Graupel.Turns.Whole.Proof.MirFrame
import Graupel.Turns.Whole.Proof.MirLeft
import Graupel.Turns.Whole.Proof.MirLogic
import Graupel.Turns.Whole.Proof.MirTopRel
open Common.Hop Graupel.Proof
/-! Graupel with tokens: each move of the adversary keeps the relation. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call beside avg_under host_on)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
theorem blocks_input (v : Log (scheme F Z)) (i r o n) {x p y} (e : input Z p x = some y) :
    blocks F Z v + y.size ≤ blocks F Z (v.add (.step i r x o n)) := by
  cases y
  case start => exact blocks_start v i r o n e
  all_goals exact blocks_le ..
namespace Ground
variable {G : Ground F Z C} {c : Config (scheme F Z)} {l l' : Seen E} {H : Holding F Z} {w w' : Under E Z C}
theorem Rel.after (h : G.Rel c l H w) {i : Party} {r : ℕ} {x : Command types ⊕ Input} {x' : Input}
    (ok : (model F Z).allows c.log i r x)
    (size : blocks F Z c.log + x'.size ≤ blocks F Z (c.log.add (.step i r x Output.refused [])))
    (sign : ∀ S rid I msg, x' = .opening S rid I msg → ∃ cmd, x = .inl cmd ∧ asked cmd = some (S, msg, rid, I) ∧
      (i ∈ S → cmd = .sign ⟨holding Z.toSizes G.table.pk, S, msg, .opening rid I⟩))
    (sub : l ⊆ l') {y : Output × State E} {y' : Output × State E × Numbers} (out : y'.1 = y.1)
    (bare : y'.2.1 = y.2.bare G.offset) (all : G.Global l' w') (me : G.Member l' w' i y.2 y'.2.2 ∨ Outside Z.N i y.2)
    (frame : Frame w w' i) (next : w'.mem.next ≤ w.mem.next + x'.size) (logs : G.Logs w w' i x' y.1 l') :
    G.Rel ⟨c.log.add (.step i r x y.1 []), update c.state i y.2, ()⟩ l'
      ⟨H.log.add (.step i r x y'.1 []), update H.state i y'.2.1, update H.numbers i y'.2.2⟩ w' := by
  refine ⟨by rw [h.log, out], h.pub, fun j => Iff.trans ?_ (h.corrupt j), fun j a b o n m => ?_,
    (congrArg _ (attempts_add ..)).trans_le ok.2, ?_, all, fun j hj => ?_, fun e m => ?_⟩
  · exact ⟨fun m => (List.mem_cons.1 m).resolve_left nofun, List.mem_cons_of_mem _⟩
  · rcases List.mem_cons.1 m with e | m
    · cases e; rfl
    · exact h.quiet _ _ _ _ _ m
  · exact next.trans (((Nat.add_le_add_right h.next _).trans size).trans_eq (blocks_add ..))
  · by_cases e : j = i
    · subst e
      have a : update c.state j y.2 j = y.2 := update_self ..
      exact ⟨(update_self ..).trans (bare.trans (congrArg (State.bare · G.offset) a.symm)),
        me.imp (congrArg₂ (G.Member l' w' j) a (update_self j y'.2.2 H.numbers)).mpr (congrArg (Outside Z.N j) a).mpr⟩
    · have a : update c.state i y.2 j = c.state j := update_of_ne e ..
      exact ⟨(update_of_ne e ..).trans ((h.members j hj).1.trans (congrArg (State.bare · G.offset) a.symm)),
        (h.members j hj).2.imp (fun m => (congrArg₂ (G.Member l' w' j) a (update_of_ne e y'.2.2 H.numbers)).mpr
          (m.frame sub fun n u => frame n j u e)) (congrArg (Outside Z.N j) a).mpr⟩
  · rcases logs e m with m | ⟨a, t, msg, o, k, b, d, f, u, -, -, v⟩
    · obtain ⟨t, cmd, msg, run, o, k, a, b, d, f, v⟩ := h.logged e m
      exact ⟨t, cmd, msg, run, o, k, List.mem_cons_of_mem _ a, b, d, f.mono sub, v⟩
    · obtain ⟨cmd, rfl, q, q'⟩ := sign _ _ _ _ b
      refine ⟨t, cmd, msg, r, o, k, List.mem_cons.2 (.inl ?_), q, f, u, a ▸ q', v⟩
      rw [a, d]; rfl
/-- A step that refuses changes the log alone. -/
theorem Rel.refused (h : G.Rel c l H w) {i : Party} {r : ℕ} {x : Command types ⊕ Input} (hi : i ∉ C)
    (ok : (model F Z).allows c.log i r x) :
    G.Rel ⟨c.log.add (.step i r x Output.refused []), update c.state i (c.state i), ()⟩ l
      ⟨H.log.add (.step i r x Output.refused []), update H.state i (State.bare (c.state i) G.offset),
        update H.numbers i (H.numbers i)⟩ w :=
  h.after (x' := .coinOpeners fun _ => none) (y := (.refused, c.state i))
    (y' := (.refused, State.bare (c.state i) G.offset, H.numbers i)) ok (blocks_le ..) nofun (List.Subset.refl _) rfl rfl
    h.global (h.members i hi).2 (fun _ _ _ _ => .refl ..) (Nat.le_add_right ..) (.same rfl)

/-- A move keeps the relation, unless two listed inputs collide. -/
theorem move_le (keeps : ∀ s r x, G.Keeps s r x) (d : G.Sound) (h : G.Rel c l H w) (x : Move (scheme F Z)) (Φ Φ')
    (dead : ∀ r c' l', ¬ Apart F l' → Φ (r, c', l') = 0)
    (next : ∀ r c' l' H' w', G.Rel c' l' H' w' → Φ (r, c', l') ≤ Φ' (r, H', G.low.up w')) :
    avg (G.leftGame.host x (c, l)) Φ ≤ avg (G.rightGame.host x (H, G.low.up w)) Φ' := by
  refine (congrArg (avg · Φ) (host_on ..)).trans_le (le_of_le_of_eq ?_ (avg_under ..).symm)
  cases x with
  | oracle z =>
    refine ((avg_pure ..).trans_le (next _ _ _ _ _ h)).trans_eq (Eq.symm ?_)
    exact (val_map _ _ (relay Z C z) (·, H) _).trans (val_relay ..)
  | corrupt i =>
    refine ((avg_pure ..).trans_le (next _ _ _ _ _ h)).trans_eq (Eq.symm ?_)
    exact val_pure _ _ (none, H) _
  | ideal _ x => exact x.elim
  | step i r x =>
    show avg (fixed _ (if _ then _ else _)) _ ≤ Hop.val _ _ (if _ then _ else _) _
    by_cases ok : ¬ c.log.Corrupt i ∧ (model F Z).allows c.log i r x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i r t)
    swap
    · refine (congrArg (fun q => avg (fixed G.cells q) Φ) (if_neg ok)).trans_le (le_of_le_of_eq ?_
        (congrArg (Hop.val _ _ · _) (if_neg (h.log ▸ ok))).symm)
      refine ((avg_pure ..).trans_le (next _ _ _ _ _ h)).trans_eq (Eq.symm ?_)
      exact val_pure _ _ (none, H) _
    refine (congrArg (fun q => avg (fixed G.cells q) Φ) (if_pos ok)).trans_le (le_of_le_of_eq ?_
      (congrArg (Hop.val _ _ · _) (if_pos (h.log ▸ ok))).symm)
    have hi : i ∉ C := fun m => ok.1 ((h.corrupt i).2 m)
    obtain ⟨bare, m⟩ := h.members i hi
    refine (congrArg (avg · Φ) (fixed_map ..)).trans_le ((Hyb.avg_map ..).trans_le (le_of_le_of_eq ?_ (val_map ..).symm))
    rw [bare, show input Z (State.bare (c.state i) G.offset).secrets x = input Z (State.secrets (c.state i)) x from rfl]
    cases e : input Z (State.secrets (c.state i)) x with
    | none =>
      refine ((avg_pure ..).trans_le ?_).trans_eq (val_pure ..).symm
      exact next _ _ _ _ _ (h.refused hi ok.2.1)
    | some y =>
      rcases m with m | m
      swap
      · have k := m.refuses (F := F) (C := C) G.offset (H.numbers i) r y
        simp only [Option.elim]
        rw [k.1, k.2]
        refine ((avg_pure ..).trans_le ?_).trans_eq (val_pure ..).symm
        exact next _ _ _ _ _ (h.refused hi ok.2.1)
      have size := blocks_input c.log i r .refused [] e
      have k := (keeps (c.state i) r y i _ l w d hi h.global m (((Nat.add_le_add_right h.next _).trans size).trans ok.2.1.1)).grown
      refine (congrArg (avg · _) (Up.fixed_serve ..)).trans_le (le_of_le_of_eq ?_ (val_thin (p := G.secrets i) ?_ ..).symm)
      · rw [left_listing, m.secrets]
        refine k (fun (a : Output × State E) l' => Φ (some (a.1, []), ⟨c.log.add (.step i r x a.1 []), update c.state i a.2, ()⟩, l'))
          _ (fun _ _ u => dead _ _ _ u) fun a l' b w' u => ?_
        have := next (some (a.1, [])) _ _ _ _ (h.after ok.2.1 size (fun _ _ _ _ z => by
          subst z; rw [m.secrets] at e; exact input_opening e) u.2.1 u.1.out u.1.bare u.1.global (.inl u.1.member)
          u.1.frame u.1.next u.1.logs)
        rwa [← u.1.out] at this ⊢
      · rintro (z | z) Y s
        · refine Eq.trans ?_ (avg_pure (G.ans (G.secrets i) z, s) fun u => Y u.1 u.2).symm
          rw [← m.secrets]
          exact val_routed ..
        · exact val_call (Up.beside G.side G.low.beneath.host) (Sum.inl z) ..
/-- A state in which two listed inputs collide stays lost. -/
theorem move_dead (u : ¬ Apart F l) (x : Move (scheme F Z)) (Φ) (dead : ∀ r c' l', ¬ Apart F l' → Φ (r, c', l') = 0) :
    avg (G.leftGame.host x (c, l)) Φ = 0 := by
  refine (congrArg (avg · Φ) (host_on ..)).trans ?_
  cases x with
  | oracle z => exact (avg_pure ..).trans (dead _ _ _ u)
  | corrupt i => exact (avg_pure ..).trans (dead _ _ _ u)
  | ideal _ x => exact x.elim
  | step i r x =>
    show avg (fixed _ (if _ then _ else _)) _ = _
    by_cases ok : ¬ c.log.Corrupt i ∧ (model F Z).allows c.log i r x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i r t)
    swap
    · exact (congrArg (fun q => avg (fixed G.cells q) Φ) (if_neg ok)).trans ((avg_pure ..).trans (dead _ _ _ u))
    refine (congrArg (fun q => avg (fixed G.cells q) Φ) (if_pos ok)).trans ?_
    refine (congrArg (avg · Φ) (fixed_map ..)).trans ((Hyb.avg_map ..).trans ?_)
    cases input Z (State.secrets (c.state i)) x with
    | none => exact (avg_pure ..).trans (dead _ _ _ u)
    | some y =>
      refine (congrArg (avg · _) (Up.fixed_serve ..)).trans ?_
      rw [left_listing]
      exact val_dead (X := fun (a : Output × State E) l' => Φ (some (a.1, []),
        ⟨c.log.add (.step i r x a.1 []), update c.state i a.2, ()⟩, l')) (fun _ _ v => dead _ _ _ v) _ u
end Ground
end Graupel.Turns.Whole.Mirror
