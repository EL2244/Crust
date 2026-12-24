import Graupel.Moves.Quantum.Witness.Programs
import Graupel.Moves.Quantum.Witness.ShownStores
import Graupel.Moves.Witness.Base
/-! # The term on capsules has content, proved -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Finset Function Common Common.Threshold Adaptive.Tables
open Graupel.Reshare.Moves.Control Graupel.Reshare.Moves.Control.Paths
open Graupel.Reshare.AfterKeygen (title machines)
open Graupel.Reshare.Control (capsulesIn)
variable {E : Evaluator} {α : Type} {S : Source} {F : Prims E singles showing.CT} {k : Key}

theorem walk_one {Q σ : Type} {R : Q → Type} {u : Rule R σ} {n : ℕ} {f : Fin n → Prog Q R (Option α)} {j : Fin n} {s P}
    (rest : ∀ i ≠ j, f i = pure none) (h : Walk u (f j) s P) : Walk u (each n f) s fun y => P (y.1 j, y.2) := by
  have none' {n : ℕ} {f : Fin n → Prog Q R (Option α)} (rest : ∀ i, f i = pure none) (s) : Walk u (each n f) s fun y => y.2 = s :=
    (walk_each (I := fun _ s' => s' = s) (G := fun _ _ => True) (m := 0) (fun i _ _ e => rest i ▸ walk_pure ⟨e, trivial⟩) rfl).mono fun _ a => a.1
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.cases with
    | zero => exact h.bind fun y a => (none' (fun i => rest _ i.succ_ne_zero) _).bind fun z e => walk_pure (e ▸ a)
    | succ j =>
      refine walk_bind.2 ?_
      rw [rest 0 j.succ_ne_zero.symm]
      exact (ih (fun i ne => rest _ fun e => ne (Fin.succ_injective _ e)) h).bind fun _ a => a
abbrev ask : Request singles := ⟨0, 0, {0}, 1⟩
theorem alive (hash : F.hash = kinds) {l : Trace E singles} (t names ek s) (strings : l.strings = [s])
    (hashed : ∀ x ∈ l.hashed, x = .inr (ask.task names) ∨ x = .inr (roster (kem := showing) ek 0) ∨ x = .inr (roster (kem := showing) ek 1) ∨ x = title none t) :
    l.Alive (kem := showing) F none := by
  refine ⟨fun x a y b e => ?_, by simp [strings], nofun⟩
  rw [hash] at e
  replace e := congrFun e 0
  rcases hashed x a with rfl | rfl | rfl | rfl <;> rcases hashed y b with rfl | rfl | rfl | rfl <;> 
    first | rfl | (simp only [kinds, roster, title, Request.task, Option.elim] at e; exact absurd e (by decide))
/-- The calls of a greeting. The state says whether the nonce was drawn and whether the capsule was made. -/
def greeting (k : Key) (names : singles.Place → Digest) : Rule (Ask.Ans (E := E) (L := singles) (CT := Key)) (Bool × Bool) := ⟨fun
    | .hash x => fun _ => x = .inr (ask.task names)
    | .key (.draw _ _ .nonce _) => fun a => a = (false, false)
    | .key (.send _ _ _ _ _ dest) => fun a => dest = (0, 0) ∧ a = (true, false)
    | _ => fun _ => False, fun
    | .key (.draw ..) => fun _ _ a' => a' = (true, false)
    | .key (.send ..) => fun _ r a' => r = k ∧ a' = (true, true)
    | _ => fun a _ a' => a' = a⟩
set_option maxRecDepth 8000 in
theorem walk_greet {c : Core E singles} (seat : c.seat = (1, 0)) (held : c.held = none) :
    Walk (greeting k c.names) (c.step 0 (order (kem := showing) c.table.pk ask)) (false, false) fun y => capsulesIn (some y.1.1) 0 = some k := by
  have role : c.role ask = some (newNo 0) := by simp [Core.role, seat, held]
  unfold Core.step
  rw [Paths.action_order, if_pos rfl]
  dsimp only
  rw [if_pos ⟨by simp, by simp, by decide⟩, role]
  refine Walk.map fun fresh => walk_ask rfl fun tid _ e => walk_ask e fun u _ e => ?_
  subst e
  refine (walk_one (j := 0) (P := fun y => y.1 = some k) (fun i ne => if_neg ?_) ?_).bind fun _ a => a
  · revert i; unfold Request.Keyed Request.New Request.Old; decide
  · rw [if_pos (by unfold Request.Keyed Request.New Request.Old; decide)]
    exact ⟨⟨rfl, rfl⟩, fun _ _ e => congrArg some e.1⟩
/-- The rule hatch, on the calls of the classical layer. -/
abbrev doors (k : Key) := Rule.beside (R := Door.Reply (L := singles) (kem := showing))
  ⟨fun x => (hatch k).pre (.inl (.inl x)), fun x => (hatch k).rel (.inl (.inl x))⟩ Oracles.Ans
theorem walk_up {up : (y : Door singles showing ⊕ Oracles) → Prog (Hatch singles showing ⊕ Oracles) (Two Hatch.Reply Oracles.Ans) (Two Door.Reply Oracles.Ans y)}
    {p : Over singles showing α} {a P} (h : Walk (doors k) p a P) (left : ∀ x, up (.inl x) = call (Sum.inl (Sum.inl x)) := by exact fun _ => rfl)
    (right : ∀ z, up (.inr z) = call (Sum.inr z) := by exact fun _ => rfl) : Walk (hatch k) (p.via up) a P := by
  refine (Walk.via (Sim := Eq) ?_ h rfl).mono (by rintro ⟨_, _⟩ ⟨_, h, rfl⟩; exact h)
  rintro (x | z) a _ rfl pre
  · rw [left]; exact ⟨pre, fun _ _ e => ⟨_, e, rfl⟩⟩
  · rw [right]; exact ⟨trivial, fun _ _ e => ⟨_, e, rfl⟩⟩
theorem walk_step (hash : F.hash = kinds) {test} {g : Players (kem := showing) F} {t} (log : g.log.events = []) (handle : g.handle = none)
    (seat : (g.core (1, 0)).seat = (1, 0)) (held : (g.core (1, 0)).held = none) (trace : g.trace = ⟨[title none t], []⟩) :
    Walk (doors k) (playing F test (.step (1, 0) 0 (order (g.core (1, 0)).table.pk ask)) g) (false, false) fun y =>
      capsulesIn (y.1.1.map (·.1)) 0 = some k ∧ y.2.2 = false := by
  unfold playing
  dsimp only
  rw [if_pos ⟨by simp [Log.Corrupt, log], allows_few (by simp [count, log]) .., fun _ _ => by simp [Log.Started, log]⟩, handle, trace, told_order]
  generalize (g.roll.after _ _).1 = ek
  let c := knowing (kem := showing) F ek (g.core (1, 0))
  let H (x : Hashed E singles) := x = .inr (ask.task c.names) ∨ x = .inr (roster (kem := showing) ek 0) ∨ x = .inr (roster (kem := showing) ek 1) ∨ x = title none t
  refine walk_sample fun string => Walk.bind (Walk.serve' (Sim := fun (a : Bool × Bool) (l : Trace E singles) (b : Bool × Bool) => (∀ x ∈ l.hashed, H x) ∧
    (if a.1 then ∃ s, l.strings = [s] else l.strings = []) ∧ b = (a.2, false)) ?_ ((walk_greet (k := k) (c := c) seat held).fed string) ⟨fun x m => ?_, rfl, rfl⟩) ?_
  · rintro (_ | x | x) a l _ ⟨seen, strings, rfl⟩ pre
    · exact False.elim pre
    · exact ⟨a, rfl, fun y m => (List.mem_cons.1 m).elim (fun e => .inl (e.trans pre)) (seen y), strings, rfl⟩
    rcases x with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _
    all_goals first | exact False.elim pre | skip
    · obtain rfl : a = _ := pre
      refine Walk.map (walk_ite (fun _ => ⟨trivial, fun _ _ e => ⟨_, rfl, seen, ⟨_, congrArg _ strings⟩, e⟩⟩) fun n => (n ?_).elim)
      exact alive hash t _ ek _ (congrArg _ strings) seen
    · obtain ⟨rfl, rfl⟩ := pre
      obtain ⟨s, strings⟩ := strings
      exact Walk.map (walk_ite (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ e => ⟨_, ⟨e.1, rfl⟩, seen, ⟨_, strings⟩, e.2⟩⟩) fun n => (n (alive hash t _ ek _ strings seen)).elim)
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨r, v, rfl⟩ := List.mem_map.1 m
      rw [mem_toList, mem_insert, mem_singleton] at v
      exact .inr (v.imp (fun e => by rw [e]) fun e => .inl (by rw [e]))
    · exact .inr (.inr (.inr (List.mem_singleton.1 m)))
  · rintro y ⟨a, u, -, -, e⟩
    exact walk_pure ⟨u, congrArg (·.2) e⟩
/-- The players of the reductions to IND-CCA. -/
abbrev callers (F : Prims E singles showing.CT) (S : Source) := players (kem := showing) F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) ()
theorem reader_eq (c : S.Choice) (d f y) : reader F c d f y = .ask (.inr c) fun (b : Option IdealKeygen.Bodies) => .ask (.inl (.inr d)) fun _ =>
    .ask (.inl (.inl (.step (1, 0) 0 (order (d.table (fill (b.getD 0) y.1)).pk ask)))) fun o => let k := (capsulesIn (o.map (·.1)) 0).getD 0
      .ask (.inl (.inl (.oracle (.inr (k, .pair 0 0 0 k k))))) fun _ => .ret f := by
  unfold reader around
  rw [toList_empty]; rfl
theorem walk_asked {Q Q' τ ρ : Type} {R : Q → Type} {R' : Q' → Type} {u : Rule R' ρ} {g : (x : Q) → τ → Prog Q' R' (R x × τ)} {x} {f : R x → Prog Q R α} {t v P}
    (h : Walk u (g x t) v fun y => Walk u ((f y.1.1).serve g y.1.2) y.2 P) : Walk u ((Prog.ask x f).serve g t) v P := walk_bind.2 h
theorem host_choice (c : S.Choice) (κ x w roll) : Walk (hatch k) ((callers F S).host (.inr c) (.inl (false, ⟨κ, x, w, roll⟩))) (false, false) fun y =>
    y.2 = (false, false) ∧ ∃ z, y.1 = (some z.1, .inl (true, ⟨withParts κ z, x, w, roll⟩)) :=
  walk_up (Walk.map (Walk.map (walk_drawn fun z => ⟨rfl, z, rfl⟩)))
theorem host_change {d : Change} (none' : d.handle = none) (κ x pub roll) : Walk (hatch k) ((callers F S).host (.inl (.inr d)) (.inl (true, ⟨κ, x, ⟨pub, []⟩, roll⟩)))
    (false, false) fun y => y.2 = (false, false) ∧ ∃ g : Players (kem := showing) F, y.1.2 = .inr (true, g) ∧ g.log.events = [] ∧ g.handle = none ∧
      (g.core (1, 0)).seat = (1, 0) ∧ (g.core (1, 0)).held = none ∧ (g.core (1, 0)).table = d.table κ.table ∧ g.trace = ⟨[title none (d.table κ.table)], []⟩ := by
  refine walk_up (Walk.map (Walk.map ⟨trivial, fun _ _ e => ⟨e, _, rfl, rfl, none', rfl, rfl, rfl, ?_⟩⟩))
  rw [← none']
theorem host_look (s a) : Walk (hatch k) ((callers F S).host (.inl (.inl (.oracle (.inr (k, .pair 0 0 0 k k))))) s) a fun y => y.2.2 = true :=
  ⟨rfl, fun _ _ e => congrArg Prod.snd e⟩
attribute [local irreducible] rings playing Walk in
theorem walk_reader {σ : Seeded showing} (hash : F.hash = kinds) {c} {d : Change} (none' : d.handle = none) (f) {back} {pub : (toyBox σ).Public} {low}
    (is : Low pub back F low) : Walk (looking pub _ _) ((closed (rings singles showing) >>= fun k => ((callers F S).first pub.1).serve low
      ⟨.first pub.1 k.2, [], fun _ => none, []⟩) >>= fun y => (reader F c d f y.1.1).serve (fun x (s : (callers F S).σ × _) =>
        (fun r => (r.1.1, r.1.2, r.2)) <$> ((callers F S).host x s.1).serve low s.2) (y.1.2, y.2) >>= fun r =>
      (fun _ => ()) <$> ((callers F S).last r.1 r.2.1).serve low r.2.2) false fun y => y.2 = true := by
  have rings' {β : Type} (p : Closed β) : Walk (looking pub (Beside singles showing) Beside.Ans) (closed p) false fun y => y.2 = false := by
    induction p with
    | ret => exact walk_pure rfl
    | draw q k ih => exact walk_sample ih
    | ask e => exact e.elim
  refine Walk.bind (P := fun y => Calm (false, false) y.1.2 y.2 ∧ ∃ κ x, y.1.1 = ((fill 0 κ.table, pub.1), .inl (false, ⟨κ, x, ⟨(κ.table, pub.1), []⟩, pub.1, ∅⟩)))
    ((rings' _).bind fun k e => (is.walk (a := (false, false)) (P := fun y => y.2 = (false, false) ∧ ∃ κ x, y.1 = ((fill 0 κ.table, pub.1),
      .inl (false, ⟨κ, x, ⟨(κ.table, pub.1), []⟩, pub.1, ∅⟩))) (walk_up (Walk.map (Walk.map ((walk_right (right_dealing _)).mono fun z e => ⟨e, _, _, rfl⟩))))
      ⟨rfl, rfl, fun _ => rfl, e⟩).mono (by rintro _ ⟨_, ⟨rfl, h⟩, calm⟩; exact ⟨calm, h⟩)) ?_
  rintro ⟨⟨_, t⟩, b⟩ ⟨calm, κ, x, rfl⟩
  rw [reader_eq]
  refine walk_bind.2 (walk_asked (Walk.map ((is.walk (host_choice c ..) calm).mono ?_)))
  rintro ⟨⟨_, t⟩, b⟩ ⟨_, ⟨rfl, z, rfl⟩, calm⟩
  refine walk_asked (Walk.map ((is.walk (host_change none' ..) calm).mono ?_))
  rintro ⟨⟨⟨_, _⟩, t⟩, b⟩ ⟨_, ⟨rfl, g, rfl, log, handle, seat, held, table, trace⟩, calm⟩
  have step := walk_step (k := pub.2 (slotOf 0)) (test := fun _ _ _ _ _ => True) hash log handle seat held trace
  rw [table] at step
  have step : Walk (hatch (pub.2 (slotOf 0))) ((callers F S).host (.inl (.inl (.step (1, 0) 0 (order (d.table (withParts κ z).table).pk ask)))) (.inr (true, g)))
    (false, false) fun y => capsulesIn (y.1.1.map (·.1)) 0 = some (pub.2 (slotOf 0)) := walk_up (Walk.map (step.mono fun _ h => h.1))
  refine walk_asked (Walk.map ((is.walk step calm).mono ?_))
  rintro ⟨⟨⟨o, s⟩, t⟩, b⟩ ⟨a, sent, calm⟩
  dsimp only at sent ⊢
  rw [sent]
  refine walk_asked (Walk.map ((is.walk (host_look ..) calm).mono ?_))
  rintro ⟨⟨⟨_, s⟩, t⟩, b⟩ ⟨a, asked, calm⟩
  refine walk_pure (Walk.map ?_)
  rcases s with _ | ⟨_ | _, _⟩ <;> exact walk_pure (calm.2.2.2.trans asked)
attribute [local irreducible] rings Walk reader shells Prog.serve in
theorem slots_shown {σ : Seeded showing} (hash : F.hash = kinds) {c} {d : Change} (none' : d.handle = none) (f back) :
    1 - 6 / 2 ^ 256 ≤ advSlots σ (fun _ => 1) back F S (classical (kem := showing) F (reader F c d f)) := by
  refine sum_ge _ fun pub => ⟨_, (congrArg _ (funext fun _ => (serve_after' ..).trans (Quantum.after_bind ..).symm)).trans (Quantum.after_bind ..).symm, ?_⟩
  exact walk_reader hash none' f ⟨fun _ _ => rfl, fun _ _ => rfl⟩
attribute [local irreducible] advSlots classical in
theorem noticed : Noticed := fun E F S σ c d f hash none' => by
  refine ⟨(covers ..).2 _ _ _ _ (fun y => ?_) (.inr (.inl (by decide))), slots_shown hash none' f, fun D table rel ε δ γ e a b => ?_⟩
  · rw [reader_eq]
    exact ⟨⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
      ⟨Nat.le_add_left .., fun _ => ⟨Nat.le_add_left .., fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
      fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Bool.toNat_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩⟩
  have found (back) : 1 / 2 ≤ finds F σ (fun _ => 1) back (classical (kem := showing) F (reader (S := S) F c d f)) 0 0 1 := by
    have := slots_shown (σ := σ) (S := S) (c := c) hash none' f back
    have s : 0 ≤ slots (L := singles) (fun _ => 1) * (slots (L := singles) (fun _ => 1) - 1) := by
      unfold slots
      rw [← Nat.cast_sum]
      generalize (∑ _s ∈ _, 1 : ℕ) = n
      cases n <;> push_cast <;> nlinarith
    unfold finds
    dsimp only
    rw [le_div_iff₀ (by norm_num)]
    norm_num at this ⊢
    linarith [div_nonneg s (show (0 : ℝ) ≤ 2 ^ 256 by positivity)]
  have low : 1 ≤ under F σ (fun _ => 1) 2 (classical (kem := showing) F (reader (S := S) F c d f)) δ γ 0 0 1 3 := by
    have s : 0 ≤ slots (L := singles) (fun _ => 1) := sum_nonneg fun _ _ => by positivity
    have m : 0 ≤ ∑ i, meets singles 2 i := by simp only [Fin.sum_univ_four, meets, Matrix.cons_val]; positivity
    unfold under
    dsimp only
    rw [Fintype.sum_bool]
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)) (by positivity)
    linarith [found true, found false]
  unfold limit bound
  dsimp only
  generalize under _ _ _ _ _ _ _ _ _ _ _ = u at low ⊢
  refine le_add_of_nonneg_of_le ENNReal.toReal_nonneg (one_le_pow₀ (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (Real.one_le_sqrt.2 ?_) (Real.sqrt_nonneg _)) (by unfold Adaptive.calls; positivity)) ?_))
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) low) (by positivity)
  · exact add_nonneg (sum_nonneg fun _ _ => by positivity) (sum_nonneg fun _ _ => by positivity)
end Graupel.Reshare.Moves.Steady.Control
