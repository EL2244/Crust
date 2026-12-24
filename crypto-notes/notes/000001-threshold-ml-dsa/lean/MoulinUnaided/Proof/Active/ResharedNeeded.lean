import MoulinUnaided.Witness.ActiveReshare
import MoulinUnaided.Proof.Active.ChainHops
import MoulinUnaided.Proof.Active.Board
import MoulinUnaided.Proof.Played.LaterRounds
import MoulinUnaided.Proof.Logged
/-! # Without its key toward an old party, the new party stores nothing -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Reshared
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools closed keyFor)
open OneKey.Played (com all_sorted)

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Prop} {c' : Q' → Prop} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α}
/-- Each path makes a call that meets `c`, or it ends in a value that meets `P`. -/
def Must (c : Q → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a | .draw _ k => ∀ b, Must c P (k b) | .ask x k => c x ∨ ∀ r, Must c P (k r)
theorem Must.of (l : Leaves P p) : Must c P p := by
  induction p with
  | ret => exact l
  | draw d k ih => exact fun b => ih b (l b)
  | ask x k ih => exact .inr fun r => ih r (l r)
theorem Must.bind {f : α → Prog Q R β} (h : Must c P p) (k : ∀ a, P a → Must c P' (f a)) : Must c P' (p >>= f) := by
  induction p with
  | ret a => exact k a h
  | draw d g ih => exact fun b => ih b (h b)
  | ask x g ih => exact h.imp_right fun h r => ih r (h r)
theorem Must.after {f : α → Prog Q R β} (k : ∀ a, Must c P' (f a)) : Must c P' (p >>= f) :=
  (Must.of (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) p)).bind fun a _ => k a
theorem Must.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hit : ∀ x s, c x → Must c' (fun _ => False) (h x s)) (m : Must c P p) (s) :
    Must c' (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret => exact m
  | draw d g ih => exact fun b => ih b (m b) s
  | ask x g ih => exact m.elim (fun q => (hit x s q).bind fun _ => False.elim) fun m => Must.after fun r => ih r.1 (m r.1) r.2
theorem Must.via {h : (x : Q) → Prog Q' R' (R x)} (hit : ∀ x, c x → Must c' (fun _ => False) (h x)) (m : Must c P p) : Must c' P (p.via h) := by
  induction p with
  | ret => exact m
  | draw d g ih => exact fun b => ih b (m b)
  | ask x g ih => exact m.elim (fun q => (hit x q).bind fun _ => False.elim) fun m => Must.after fun r => ih r (m r)
end
section
open Crossed
variable {O K₀ K Y Z : Type} {RO : O → Type} {π : KeyChain.Plan} {κ : Capsule K₀} {σ : Slots} {party : Fin σ.U → π.Id} [Inhabited Y] {s : Side π}
theorem gate_lost (y) (T : Holds π κ σ × Prop) (l : T.2) : Leaves (·.2.2) (Crossed.gate (RO := RO) (Z := Z) (K := K) (Y := Y) party y T) := by
  rcases y with (_ | _ | ⟨_, _, _, _⟩) | ⟨b, x⟩
  exacts [fun _ => l, fun _ => l, by simp only [Crossed.gate]; split_ifs; exacts [fun _ => l, l], by
    rcases gate_cases (RO := RO) (Z := Z) (K := K) (Y := Y) (party := party) T b x with e | ⟨_, _, -, -, e⟩ <;> rw [e]
    exacts [trivial, fun _ => l]]
/-- A program that must read under a side with no key, or lose, loses. -/
theorem gated_lost {D : Reader π κ σ O RO Z K Y} (m : Must (fun y => ∃ b x k, y = .inr (b, x) ∧ π.root x = some k ∧ (k.1, b) = s) (¬ ·) D)
    {o : Asks π κ σ Z → Bool} (ho : ∀ a u e, o (.inr (s, a, u, e))) (c : D.Calls (Sum.elim (Sum.elim (fun _ => false) o) fun _ => false) 0) (T) (h : T.1 s = none) :
    Leaves (fun r => ¬ (r.1 ∧ ¬ r.2.2)) (D.serve (Crossed.gate party) T) := by
  induction D generalizing T with
  | ret => exact fun q => m q.1
  | draw d k ih => exact fun b => ih b (m b) (c b) T h
  | ask y k ih =>
    rcases m with ⟨b, x, r, rfl, root, rfl⟩ | m
    · simp only [Prog.serve, Crossed.gate, root, Option.bind_some, h, Option.map_none]
      exact (Leaves.serve (B := fun T : Holds π κ σ × Prop => T.2) _ gate_lost (k default) (T.1, True) trivial).mono fun _ l q => q.2 l
    rcases y with (y | y | ⟨t, a, u, e⟩) | ⟨b, x⟩
    · exact fun r => ih r (m r) (c.2 r) T h
    · exact fun r => ih r (m r) ((c.2 r).mono (by simp)) T h
    · have ne : s ≠ t := fun q => by have := c.1; subst q; simp [ho] at this
      have c' := c.2 ()
      rw [Nat.zero_sub] at c'
      simp only [Prog.serve, Crossed.gate]; split_ifs
      exacts [fun _ => ih () (m ()) c' _ ((update_of_ne ne ..).trans h), ih () (m ()) c' T h]
    · simp only [Prog.serve]
      rcases gate_cases (RO := RO) (Z := Z) (K := K) (Y := Y) (party := party) T b x with e | ⟨_, _, -, -, e⟩ <;> rw [e]
      exacts [ih _ (m _) (c.2 _) _ h, fun r => ih r (m r) (c.2 r) T h]
theorem chance_zero {X : Type} [Fintype K] [Fintype Y] [AddCommGroup K] [Fintype K₀] [Inhabited K₀] (F₀) (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X)
    {D : Reader π κ σ O RO Z K Y} (m : Must (fun y => ∃ b x k, y = .inr (b, x) ∧ π.root x = some k ∧ (k.1, b) = s) (¬ ·) D)
    {o : Asks π κ σ Z → Bool} (ho : ∀ a u e, o (.inr (s, a, u, e))) (c : D.Calls (Sum.elim (Sum.elim (fun _ => false) o) fun _ => false) 0) (E) :
    Crossed.chance party F₀ F hashed D E = 0 := by
  rw [Crossed.chance, Crossed.real_eq]
  exact Threshold.Witness.Idle.pr_zero _ _ fun w => WireKeys.leaves_via (Leaves.map _ (gated_lost m ho c (fun _ => none, False) rfl)) _
end
variable {T : Tools G₅} {old sid : ℕ} {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
abbrev Cfg (T : Tools G₅) := Config (Unkeyed (τ := τ) (heard caps T limits 5) T.suite)
abbrev Told (T : Tools G₅) (κ : Capsule K₀) (σ : Slots) (X : Type) :=
  Reading (τ := τ) (Ora.Ans G₅) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) T.suite
def answer (x : Move (Real (closed caps T limits 5) T.suite)) (g : Cfg T) : Told T κ σ X (x.Reply × Cfg T) :=
  ((up x).via fun y => .ask (.inl y) .ret).serve (reading (board caps T limits 5)) g
def Fixed : Event (Unkeyed (τ := τ) (heard caps T limits 5) T.suite) → Prop | .corrupt j => j = 2 | _ => True
def Static (g : Cfg T) : Prop := ∀ e ∈ g.log.events, Fixed e
theorem stays (x g) (h : Static g) : Leaves (fun r => Static r.2) (answer (T := T) (κ := κ) (σ := σ) (X := X) x g) := by
  have one (y) := Witness.logged_answer (wired (τ := τ) (board caps T limits 5)) (Fixed (T := T))
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ h => h.elim) y
  refine Leaves.serve _ (fun y g h => ?_) _ _ h
  rcases y with y | y
  exacts [WireKeys.leaves_via (Leaves.serve _ one _ _ h) _, fun _ => h]
variable (old sid) in
abbrev mov : Task := .reshare old ⟨key, com⟩ {0, 1, 2} next
variable (T old sid) in
/-- Party 3 reads a stream of the later rounds under its key with party 1. -/
def Reads : (Ora G₅ ⊕ Crossed.Asks (plan T) κ σ X) ⊕ Point (τ := τ) T.suite → Prop := fun y =>
  ∃ x, y = .inr (some 3, ((sid, mov old), 1, 3), x) ∧ T.suite.handle x.2.1 x.2.2.1 x = ((sid, mov old), 1, 3)
theorem deaf (m : Machine) (L) {e : T.suite.Proof} {Q : Type} {R : Q → Type} {h : (y : _) → List (Act rounds Val F) → Prog Q R _}
    (no : ∀ y t, h (.inr y) t = pure (Suite.answer False e y t)) {g : (y : _) → _} (g₃ : ∀ y, g (.inr y) = .ask (.inr y) .ret) (t) :
    Leaves (fun r => r.1.1.2 = []) ((((m.step 3 0 (.inr (.view L))).via (JoinedWhole.pass caps T.engine)).via
      (R' := Two (Two (Ora.Ans G₅) (JoinedWhole.Want.Ans caps T.engine)) (Act.Ans rounds)) g).serve h t) := by
  have shut {a} {k : Machine.Result} : Leaves (fun r => r.1.1.2 = []) ((((m.given (act (.passes a)) k).via (JoinedWhole.pass caps T.engine)).via g).serve h t) := by
    simp only [Machine.given, act, Prog.bind_eq, Prog.bind, Prog.via, JoinedWhole.pass, g₃, Prog.serve, no, Suite.answer, false_and, if_false, Prog.pure_eq]
    rfl
  have up {p : Machine.Result} (l : Leaves (fun r => r.1.2 = []) p) : Leaves (fun r => r.1.1.2 = []) (((p.via (JoinedWhole.pass caps T.engine)).via g).serve h t) :=
    WireKeys.leaves_serve (WireKeys.leaves_via (WireKeys.leaves_via l _) _) _ _
  simp only [Machine.step]
  split
  · exact up rfl
  · unfold Machine.join; split; exacts [shut, shut, rfl]
  · exact up rfl
  · refine up ?_
    unfold Machine.online
    cases m.loaded _; exacts [rfl, fun _ => rfl]
  · contradiction
  · rfl
theorem last (L tags past view) (g : Cfg T) (h : Static g) : Must (Reads T old sid (κ := κ) (σ := σ) (X := X)) (fun r => ∀ y ∈ r.1, y.2 = [])
    (answer (.step 3 0 (.inr (.view L, .passed (Place.at ⟨sid, mov old, none, view⟩) tags past))) g) := by
  have good {j} (q : j ≠ 2) : ¬ g.log.Corrupt j := fun c => q (h _ c)
  refine Must.bind (P := fun r => ∀ y ∈ r.1, y.2 = []) (Must.via (c := fun y => ∃ x, y = .inr (((sid, mov old), 1, 3), x) ∧
    T.suite.handle x.2.1 x.2.2.1 x = ((sid, mov old), 1, 3)) (fun _ ⟨x, e, q⟩ => e ▸ .inl ⟨x, rfl, q⟩) ?_) fun _ => id
  erw [carry_step (τ := τ)]
  rw [Model.answer]
  split_ifs
  swap; · exact nofun
  intro c
  show Must _ _ (((Unkeyed (τ := τ) (heard caps T limits 5) T.suite).step 3 0 _ c (g.state 3)).serve
    ((Unkeyed (τ := τ) (heard caps T limits 5) T.suite).link g.log.Corrupt 3) g.shared >>= _)
  refine Must.bind (P := fun r => r.1.1.2 = []) ?_ fun _ q y e => by cases e; exact q
  refine Must.serve (c := fun y : _ ⊕ (Unkeyed (τ := τ) (heard caps T limits 5) T.suite).Ask => ∃ x, y = Sum.inr (Sum.inr (Suite.Prim.stream 1 x)) ∧
    T.suite.handle 3 1 x = ((sid, mov old), 1, 3) ∧ T.suite.handle x.2.1 x.2.2.1 x = ((sid, mov old), 1, 3))
    (P := fun r : (_ × List (Note τ)) × _ => r.1.2 = []) ?_ ?_ _
  · rintro _ z ⟨x, rfl, q, q'⟩
    simp only [Scheme.link, Suite.serve, if_neg (good (j := 3) (by decide)), if_neg (good (j := 1) (by decide)), q]
    exact .inl ⟨x, by rw [← q], q'⟩
  refine Must.bind (P := fun r => r.1 = False) (Must.via (c := fun y => ∃ x, y = .stream 1 x ∧ T.suite.handle 3 1 x = ((sid, mov old), 1, 3) ∧
    T.suite.handle x.2.1 x.2.2.1 x = ((sid, mov old), 1, 3)) (fun _ ⟨x, e, q⟩ => e ▸ .inl ⟨x, rfl, q⟩) ?_) fun r e => ?_
  · simp only [Sum.elim_inr, Suite.hear]
    split_ifs
    · rfl
    rw [Suite.tagged, show ((Place.at ⟨sid, mov old, none, view⟩, past) : T.suite.View).1.2.erase 3 = {0, 1, 2} from
      (by decide : ({0, 1, 2} : Finset ℕ).erase 3 = {0, 1, 2}), all_sorted (.inr rfl)]
    exact .inr fun _ => .inl ⟨_, rfl, rfl, rfl⟩
  · refine Must.of (Leaves.bind (P := fun r => r.1.1.2 = []) ?_ fun _ q => by
      exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => q)
    rw [e, heard_step]
    show Leaves _ (Prog.serve _ (Prog.via _ (ite _ _ _)) _)
    split_ifs
    · rfl
    show Leaves _ (Prog.serve _ (Prog.via _ (@ite _ True (propDecidable _) _ _)) _)
    rw [@if_pos _ (_) trivial, via_map, serve_map]
    exact Leaves.map _ (deaf _ L (fun _ _ => rfl) (fun _ => rfl) _)
attribute [local irreducible] answer
theorem ahead {p : Net T α} {k : α → Net T (List (Note τ))} {g} (h : Static g)
    (f : ∀ a g, Static g → Must (Reads T old sid) (fun r => r.1 ≠ some [.key key]) ((k a).run.serve (answer (κ := κ) (σ := σ) (X := X)) g)) :
    Must (Reads T old sid) (fun r => r.1 ≠ some [.key key]) ((p >>= k).run.serve (answer (κ := κ) (σ := σ) (X := X)) g) := by
  show Must _ _ (Prog.serve _ (p.run >>= _) _)
  rw [serve_seq]
  refine (Must.of (Leaves.serve _ stays _ _ h)).bind fun ⟨r, g⟩ h => ?_
  cases r; exacts [nofun, f _ g h]
theorem echo_reads (L view m) {g} (h : Static g) : Must (Reads T old sid) (fun r => r.1 ≠ some [.key key])
    ((echo L ⟨sid, mov old, none, view⟩ m).run.serve (answer (κ := κ) (σ := σ) (X := X)) g) := by
  rw [echo]
  refine ahead h fun t _ h => ahead h fun t' g h => ?_
  show Must _ _ (Prog.serve _ ((go ..).run >>= _) _)
  rw [go, OptionT.run_mk, serve_seq, serve_map, serve_call, bind_map_left]
  refine (last _ _ _ _ g h).bind fun ⟨r, g⟩ e => ?_
  rcases r with _ | r
  · exact nofun
  · exact fun c => by cases (e r rfl).symm.trans (Option.some.inj c)
attribute [local irreducible] dealing echo go need resource EngineWire.Played.session in
theorem relay_reads {g} (h : Static g) : Must (Reads T old sid) (fun r => ¬ r.1) ((relay T old sid).serve (answer (κ := κ) (σ := σ) (X := X)) g) := by
  rw [relay, serve_map]
  refine Must.bind (P := fun r => r.1 ≠ some [.key key]) ?_ fun _ => id
  exact ahead h fun _ _ h => ahead h fun _ _ h => ahead h fun _ _ h => ahead h fun _ _ h => ahead h fun _ _ h => ahead h fun _ _ h =>
    ahead h fun ⟨_, _⟩ _ h => ahead h fun _ _ h => ahead h fun _ _ h => echo_reads _ _ _ h
theorem side : second T (some 3) ((sid, mov old), 1, 3) = true := by
  rw [second, show keyFor T ((sid, mov old), 1, 3) = .inl (.inr (T.name sid), 1, 4) from rfl]
  exact decide_eq_true (show OneKey.seat (Z := quad) (C := {2}) (R := 256) (mov old) 3 = some 4 from rfl)
variable (q : Prog (Crossed.Asks (plan T) κ σ X) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) Unit)
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each EngineWire.constants relay
theorem named_reads : Must (Reads T old sid) (¬ ·) (named (fun r _ => pure r) (moving old sid q)) := by
  refine Must.after fun u => Must.bind (P := fun r => ¬ r.1) ?_ fun _ => id
  rw [upward, moving, via_bind, serve_seq, via_via, serve_via]
  refine (Must.of (Leaves.serve (B := Static (T := T)) _ (fun _ _ h => by exact fun _ => h) _ _ fun e m => ?_)).bind fun r h => ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
    exact Finset.mem_singleton.1 (Finset.mem_toList.1 hj)
  · rw [via_via, serve_via]
    refine (congrArg (fun H => Must (Reads T old sid) (fun r => ¬ r.1) ((relay T old sid).serve H r.2)) (funext₂ fun x g => ?_)).mpr (relay_reads h)
    rw [answer]; exact congrArg (Prog.serve _ · g) (via_call ..)
theorem named_hands {o : Crossed.Asks (plan T) κ σ X → Bool} (hq : q.Calls o 0) :
    (named (fun r _ => pure r) (moving old sid q)).Calls (Sum.elim (Sum.elim (fun _ => false) o) fun _ => false) 0 := by
  have left {β : Type} (p : Prog (Ora G₅) (Ora.Ans _) β) : (p.via fun y => .ask (.inl (.inl y)) .ret : Told T κ σ X β).Calls
      (Sum.elim (Sum.elim (fun _ => false) o) fun _ => false) 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
  refine (left _).bind (b := 0) fun u => Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.serve (o := Sum.elim (fun _ => false) o) (k := 1) (m := 0)
    (fun y g => ?_) (Prog.Calls.via (o := Sum.elim (fun _ => false) o) (k := 1) (m := 0) (fun y => ?_) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => ?_)) _)
    fun _ => left _
  · rcases y with y | y
    exacts [Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0),
      ⟨(one_mul _).ge, fun _ => trivial⟩]
  · rcases y with y | y
    exacts [Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0), ⟨(one_mul _).ge, fun _ => trivial⟩]
  · exact Prog.Calls.via (k := 1) (m := 0) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) hq
  · exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)
theorem needed : Needed := by
  intro T old sid K₀ X κ σ _ _ _ party F₀ Ψ q hq
  generalize eo : (Sum.elim _ _ : Crossed.Asks (plan T) κ σ X → Bool) = o at hq
  refine chance_zero (s := ((T.name sid, 1, 4), true)) (o := o) _ _ _ ?_ (fun _ _ _ => by subst eo; exact decide_eq_true rfl) ?_ _
  · refine Must.via ?_ (named_reads q)
    rintro _ ⟨x, rfl, h⟩
    refine .inl ⟨_, .inr x, ((T.name sid, 1, 4), false), rfl, ?_, congrArg (Prod.mk _) (side (T := T) (old := old) (sid := sid))⟩
    show (MadeKeys.plan T).root (keyFor T (T.suite.handle x.2.1 x.2.2.1 x)) = _
    rw [h]; rfl
  · refine Prog.Calls.via (k := 1) (m := 0) (fun y => ?_) (named_hands q hq)
    rcases y with ((_ | (_ | _) | _) | _) | _ <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
end MoulinUnaided.Active.Reshared
