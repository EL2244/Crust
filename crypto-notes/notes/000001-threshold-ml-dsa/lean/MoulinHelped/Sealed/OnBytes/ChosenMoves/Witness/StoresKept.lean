import MoulinHelped.Sealed.OnBytes.ChosenMoves.Game
import Common.Threshold.Proof.Simulate
import Common.Hops.Proof.Eval
/-! # A machine keeps the bytes of its committee beside each share -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval)
open MoulinHelped.Sessions (types)
variable {G : Setup} {W : Wire G} {i : Party G} {R : Bytes}

theorem kept_eval {Z α : Type} {V : Z → Type} {P : α → Prop} (t : (z : Z) → V z) {p : Prog Z V α} (h : Leaves P p) : P (eval t p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask z k ih => exact ih _ (h _)
theorem kept_then {Z α β : Type} {V : Z → Type} {P : β → Prop} (p : Prog Z V α) {k : α → Prog Z V β} (h : ∀ a, Leaves P (k a)) : Leaves P (p >>= k) :=
  Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) p) fun a _ => h a
def Keyed' (t : Task G) : Prop := ∀ S key K, t ≠ .batch S key K
/-- A step keeps the bytes, and a key run keeps its task. -/
def Abides (a : Seat G) (r : Result G) : Prop := ∀ x ∈ r, x.2.1.about = a.about ∧ (Keyed' a.proc.t → x.2.1.proc.t = a.proc.t)
theorem take_abides (a : Seat G) (armed x) : Leaves (Abides a) (a.take i W armed x) := by
  have drop : Leaves (Abides a) a.drop := by rintro _ ⟨⟩; exact ⟨rfl, fun _ => rfl⟩
  have none' : Leaves (Abides a) (pure none : Acts G (Result G)) := nofun
  cases x with
  | layer x =>
    unfold Seat.take; dsimp only
    have ite' {b : Prop} {_ : Decidable b} {p q : Acts G (Result G)} (u : b → Leaves (Abides a) p) (v : Leaves (Abides a) q) : Leaves (Abides a) (if b then p else q) := by
      split_ifs with c; exacts [u c, v]
    have ite {b : Prop} {_ : Decidable b} {p q : Acts G (Result G)} (u : Leaves (Abides a) p) (v : Leaves (Abides a) q) : Leaves (Abides a) (if b then p else q) := ite' (fun _ => u) v
    refine ite' (fun c => Leaves.map _ (Leaves.of_forall (fun y z m => ?_) _)) ?_
    · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 m
      refine ⟨rfl, fun n => ?_⟩
      generalize a.proc.t = t at c n
      cases t <;> first | exact (n _ _ _ rfl).elim | cases c
    cases x with
    | reply =>
      refine ite ?_ none'
      unfold Seat.reply
      have fin (r handed tags th w) : Leaves (Abides a) (do
          let y ← (replied i a.proc.t a.proc.memory a.share a.proc.rid w r handed tags).via (a.needs i W a.proc.th)
          let p := { a.proc with th := th, past := r :: a.proc.past, memory := y.2.1 }
          let .sent b := y.1.1 | a.ends y.2.1
          let last := Departs i p.t ∧ p.depth = 5
          let z ← old a.ring (want (.close .view th (tagging p.t p.depth) last (p.bytes i (formOf W) b 0 (← a.tags i W (faceOf p.memory 0) th b))))
          pure (some (.sealed z, { a with proc := { p with live := ¬ last } },
            y.2.2.map fun x => (x.1, x.2, ⟨fun j => if j ∈ G.members x.1.committee then a.ring j else none, ∅⟩))) : Acts G (Result G)) := kept_then _ fun y => by
        dsimp only
        split
        · exact kept_then _ fun _ => kept_then _ fun _ => by rintro _ ⟨⟩; exact ⟨rfl, fun _ => rfl⟩
        · rintro _ ⟨⟩; exact ⟨rfl, fun _ => rfl⟩
      refine kept_then _ fun _ => ite drop (ite (kept_then _ fun _ => ?_) (kept_then _ fun _ => ?_))
      all_goals exact ite drop (kept_then _ fun _ => ite (kept_then _ fun _ => fin ..) (kept_then _ fun _ => fin ..))
    | drop => exact ite drop none'
    | _ => exact none'
  | greet nonces cts list own =>
    unfold Seat.take; dsimp only
    split_ifs with c
    swap; · exact none'
    unfold Seat.greet
    repeat' first
      | exact drop
      | (rintro _ ⟨⟩; exact ⟨rfl, fun _ => rfl⟩)
      | (refine kept_then _ fun _ => ?_)
      | split
/-- Each process lists the machine in the bytes R. -/
def Homed (i : Party G) (R : Bytes) (d : Desk G) : Prop := ∀ p, ∀ a ∈ d.procs p, a.about = (R, R) ∨ Keyed' a.proc.t ∧ listing a.proc.t a.about i = R
def keptOf (R : Bytes) (d : Desk G) : Kept := d.named.map fun y => (y.1, y.2.1, R)
theorem homed_put {d : Desk G} (h : Homed i R d) {p} {b : Seat G} (u : b.about = (R, R) ∨ Keyed' b.proc.t ∧ listing b.proc.t b.about i = R) {n} {k : DecidableEq ℕ} :
    Homed i R { d with named := n, procs := @update _ _ k d.procs p (some b) } := fun q a m => by
  by_cases e : q = p
  · subst e; cases (@update_self _ _ k q (some b) d.procs).symm.trans m; exact u
  · exact h q a ((@update_of_ne _ _ k _ _ e (some b) d.procs).symm.trans m)
theorem give_kept {d : Desk G} (h : Homed i R d) (p x) : Leaves (fun y => Homed i R y.2 ∧ (keptOf R d).after y.1 = keptOf R y.2) (d.give i W p x) := by
  unfold Desk.give
  cases e : d.procs p with
  | none => exact ⟨h, List.append_nil _⟩
  | some a =>
    refine Leaves.bind (take_abides a d.armed x) fun r s => ?_
    rcases r with _ | ⟨w, b, y⟩
    · exact ⟨h, List.append_nil _⟩
    obtain ⟨s₁, s₂⟩ := s _ rfl
    have u : b.about = (R, R) ∨ Keyed' b.proc.t ∧ listing b.proc.t b.about i = R :=
      (h p a e).imp (s₁.trans ·) fun v => by dsimp only at s₁ s₂; rw [s₂ v.1, s₁]; exact v
    have l : listing b.proc.t b.about i = R := u.elim (fun v => by rw [v, listing, ite_self]) (·.2)
    refine ⟨homed_put (b := { b with proc.age := if b.proc.depth = 0 then 0 else a.proc.age + 1 }) h u, ?_⟩
    rcases y with _ | y
    · exact (List.append_nil _).trans (congrArg (List.map _) (List.append_nil _)).symm
    · simp only [Kept.after, keptOf, List.map_append, Option.map_some, Option.toList_some, Option.elim_some, List.map_cons, List.map_nil, l]
theorem step_kept {d : Desk G} (h : Homed i R d) (o : Command (types G Unit) ⊕ Order G)
    (u : ∀ p t s parts about, o = .inr (.start p t s parts about) → about = (R, R) ∨ Keyed' t ∧ listing t about i = R) :
    Leaves (fun y => Homed i R y.2 ∧ (keptOf R d).after y.1 = keptOf R y.2) (d.step i W o) := by
  have same : Homed i R d ∧ (keptOf R d).after ({} : Said G) = keptOf R d := ⟨h, List.append_nil _⟩
  rcases o with c | ⟨p, t, s, parts, about⟩ | ⟨p, p'⟩ | ⟨p, x⟩ | ⟨p, y⟩
  · cases c <;> exact same
  · simp only [Desk.step]
    split
    swap; · exact same
    split
    swap; · exact same
    refine kept_then _ fun _ => ?_
    split
    · exact same
    · exact kept_then _ fun _ => kept_then _ fun _ => ⟨homed_put h (u _ _ _ _ _ rfl), List.append_nil _⟩
  · show _ ∧ _ = _
    split_ifs
    · refine ⟨fun q a m => ?_, List.append_nil _⟩
      by_cases e : q = p'
      · subst e; dsimp only at m; rw [update_self] at m; exact h _ a m
      · dsimp only at m; rw [update_of_ne e] at m; exact h q a m
    · exact same
  · exact give_kept h p x
  · exact kept_then _ fun x => Leaves.bind (give_kept h p x) fun z v => by
      show Homed i R (ite _ _ _) ∧ _ = keptOf R (ite _ _ _)
      split_ifs
      · refine ⟨fun q a m => ?_, v.2⟩
        by_cases e : q = p
        · subst e; simp only [Desk.erase, update_self, Option.mem_def, Option.map_eq_some_iff] at m
          obtain ⟨b, m, rfl⟩ := m; exact v.1 _ b m
        · simp only [Desk.erase, update_of_ne e] at m; exact v.1 q a m
      · exact v
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
