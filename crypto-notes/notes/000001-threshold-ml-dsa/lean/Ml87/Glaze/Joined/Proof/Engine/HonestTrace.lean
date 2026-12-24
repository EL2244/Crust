import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterObey
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.Copy
import Ml87.Glaze.Joined.Proof.Engine.Stands
-- A copy of `Glaze.Joined.Proof.Engine.HonestTrace` at the constants of ML-DSA-87.
/-! # Paths of a party's code -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Moulin (Fp)
open Moulin.Engine (Setup Next PartyProg Steps Got Sent Quiet flows lawD run_lift_bind)
open MoulinUnaided.Engine.Witness (together Tape)
open MoulinUnaided.Engine.Witness.Enter (Stop hops_of_mem)
variable {G : Setup} {α β : Type}

abbrev Hop₁ (p : PartyProg G α) (y : Stop G α) : Prop := MoulinUnaided.Engine.Witness.Enter.Hops p y
/-- The code sends these messages, gets these replies, and stops at `y`. -/
inductive Trace : PartyProg G α → List (Sent G × Got G) → Stop G α → Prop
  | stop {p y} : Hop₁ p y → Trace p [] y
  | fly {p m k r l y} : Hop₁ p (.inr (m, k)) → Trace (k r) l y → Trace p ((m, r) :: l) y
section
variable {p : PartyProg G α} {l l' : List (Sent G × Got G)} {y : Stop G α}
theorem hops_next (h : Hop₁ p y) : Next p y := by
  induction h with
  | ret a => exact .ret a
  | coin i _ ih => exact .coin i ih
  | draw z _ _ ih => exact .draw z ih
  | fly m k => exact .fly m k
theorem hops_upTo (h : Hop₁ p y) : y ∈ (upTo false p).support := by
  induction h with
  | ret a => exact (PMF.mem_support_pure_iff ..).2 rfl
  | coin i _ ih => exact (PMF.mem_support_bind_iff ..).2 ⟨i, PMF.mem_support_uniformOfFintype i, ih⟩
  | draw z hz _ ih => exact (PMF.mem_support_bind_iff ..).2 ⟨z, hz, ih⟩
  | fly m k => exact (PMF.mem_support_pure_iff ..).2 rfl
theorem hops_bind {f : α → PartyProg G β} (h : Hop₁ p y) : y.elim (fun a => ∀ z, Hop₁ (f a) z → Hop₁ (p >>= f) z) fun q => Hop₁ (p >>= f) (.inr (q.1, fun r => q.2 r >>= f)) := by
  induction h with
  | ret a => exact fun _ h => h
  | @coin n k y i _ ih => cases y; exacts [fun z h => .coin i (ih z h), .coin i ih]
  | @draw d k y x hx _ ih => cases y; exacts [fun z h => .draw x hx (ih z h), .draw x hx ih]
  | fly m k => exact .fly ..
theorem Trace.first {q : PartyProg G α} (e : ∀ z, Hop₁ p z → Hop₁ q z) (h : Trace p l y) : Trace q l y := by
  cases h with
  | stop h => exact .stop (e _ h)
  | fly h t => exact .fly (e _ h) t
theorem Trace.ends {f : α → PartyProg G β} {a b} (h : Trace p l (.inl a)) (hf : Hop₁ (f a) (.inl b)) : Trace (p >>= f) l (.inl b) := by
  generalize e : (Sum.inl a : Stop G α) = y at h
  induction h with
  | stop h => subst e; exact .stop (hops_bind h _ hf)
  | fly h _ ih => exact .fly (hops_bind h) (ih e)
theorem Trace.split {m r} (h : Trace p (l ++ (m, r) :: l') y) : ∃ k, Trace p l (.inr (m, k)) ∧ Trace (k r) l' y := by
  induction l generalizing p with
  | nil => cases h with | fly h t => exact ⟨_, .stop h, t⟩
  | cons x l ih => cases h with | fly h t => obtain ⟨k, a, b⟩ := ih t; exact ⟨k, .fly h a, b⟩
theorem Trace.quiet {q : PartyProg G β} (hq : Quiet q) {f : β → PartyProg G α} (h : Trace (q >>= f) l y) : ∃ x, Hop₁ q (.inl x) ∧ Trace (f x) l y := by
  cases h with
  | stop h => obtain ⟨x, a, b⟩ := h.quiet_bind hq; exact ⟨x, a, .stop b⟩
  | fly h t => obtain ⟨x, a, b⟩ := h.quiet_bind hq; exact ⟨x, a, .fly b t⟩
theorem Trace.after {q : PartyProg G β} {f : β → PartyProg G α} {x} (hq : Hop₁ q (.inl x)) (h : Trace (f x) l y) : Trace (q >>= f) l y := h.first (hops_bind hq)
theorem hops_of_lawD {q : PartyProg G β} (hq : Quiet q) {x} : x ∈ (lawD false q).support ↔ Hop₁ q (.inl x) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Moulin.Engine.lawD_eq] at h
    induction q with
    | ret a => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .ret _
    | coin n k ih => obtain ⟨i, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .coin i (ih i (hq i) h)
    | ask y k ih => cases y with
      | draw d => obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact .draw z hz (ih z (hq.2 z) h)
      | send m => exact absurd hq.1 (by simp)
  · have := hops_upTo h
    rw [upTo_quiet hq] at this
    obtain ⟨_, h, e⟩ := (PMF.mem_support_map_iff ..).1 this
    cases e; exact h
theorem Trace.obeys {S : Sent G → Prop} {T hs} (h : Trace p l y) (o : Moulin.Engine.Redraw.Obeys (fun _ => S) T hs p) : ∀ x ∈ l, S x.1 := by
  induction h generalizing hs with
  | stop => nofun
  | fly h _ ih => exact List.forall_mem_cons.2 ⟨(o.next (hops_next h)).1, ih ((o.next (hops_next h)).2 _)⟩
end
theorem Trace.echoes {p : PartyProg G (Option α)} {l a old es Post} (h : Trace p l (.inl (some a))) (o : MoulinUnaided.Engine.Witness.Enter.Obeys old p es Post) : l.map (·.1.echo) = es := by
  generalize e : (Sum.inl (some a) : Stop G (Option α)) = y at h
  induction h generalizing es Post with
  | stop h => subst e; exact ((o.hops h) a rfl).1.symm
  | fly h _ ih => obtain ⟨es', rfl, -, o⟩ := o.hops h; exact congrArg _ (ih (o _) e)

/-! ## Programs with one law have the same paths -/
/-- The network that expects these messages and gives these replies. -/
def script : Moulin.Engine.Network G (Option (List (Sent G × Got G)))
  | m, some (x :: l) => .pure (x.2, if m = x.1 then some l else none)
  | _, _ => .pure (⟨{}, 0, 0, (0, 0, 1, 0), 0, none⟩, none)
theorem flows_lost {p : PartyProg G α} {r} (h : r ∈ (flows false script p none).support) : r.2 = none := by
  induction p with
  | ret a => rw [(PMF.mem_support_pure_iff ..).1 h]
  | coin n k ih => obtain ⟨i, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih i h
  | ask y k ih => cases y with
    | draw d => obtain ⟨z, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih z h
    | send m => simp only [flows, script, PMF.pure_bind] at h; exact ih _ h
theorem trace_iff {p : PartyProg G α} {l a} : Trace p l (.inl a) ↔ (a, some []) ∈ (flows false script p (some l)).support := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hop {p : PartyProg G α} {y u r} (h : Hop₁ p y) (k : r ∈ (flows false script (y.elim .ret fun q => .ask (.send q.1) q.2) u).support) : r ∈ (flows false script p u).support := by
      induction h with
      | ret | fly => exact k
      | coin i _ ih => exact (PMF.mem_support_bind_iff ..).2 ⟨i, PMF.mem_support_uniformOfFintype i, ih k⟩
      | draw z hz _ ih => exact (PMF.mem_support_bind_iff ..).2 ⟨z, hz, ih k⟩
    generalize e : (Sum.inl a : Stop G α) = y at h
    induction h with
    | stop h => subst e; exact hop h ((PMF.mem_support_pure_iff ..).2 rfl)
    | fly h _ ih => exact hop h (by simp only [Sum.elim_inr, flows, script, PMF.pure_bind, if_true]; exact ih e)
  · induction p generalizing l with
    | ret b => cases (PMF.mem_support_pure_iff ..).1 h; exact .stop (.ret _)
    | coin n k ih => obtain ⟨i, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact (ih i h).first fun _ => .coin i
    | ask y k ih => cases y with
      | draw d => obtain ⟨z, hz, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact (ih z h).first fun _ => .draw z hz
      | send m =>
        rcases l with _ | ⟨⟨m', r⟩, l⟩ <;> simp only [flows, script, PMF.pure_bind] at h
        · cases flows_lost h
        split at h
        · next e => subst e; exact .fly (.fly ..) (ih _ h)
        · cases flows_lost h
/-- The paths of a run side by side, by rounds. -/
theorem traces {P : Finset (Moulin.Engine.Party G)} (hP : P.Nonempty) {hub} {k : Moulin.Engine.Party G → Option α} (hs : ∀ j ∈ P, (k j).isSome) : ∀ (n : ℕ) (p : Moulin.Engine.Party G → PartyProg G (Option α)),
    k ∈ (lawD false (together P hub n p)).support → ∃ ms : List (Moulin.Engine.Party G → Sent G), ∀ j ∈ P, Trace (p j) (ms.map fun m => (m j, hub m j)) (.inl (k j))
  | 0, p, hk => by
    obtain ⟨j, hj⟩ := hP
    rw [together, Moulin.Engine.lawD_pure, PMF.mem_support_pure_iff] at hk
    simpa [hk] using hs j hj
  | n + 1, p, hk => by
    rw [together, Moulin.Engine.lawD_bind, PMF.mem_support_bind_iff] at hk
    obtain ⟨r, hr, hk⟩ := hk
    rw [Moulin.Engine.lawD_eq, Moulin.Engine.mem_support_family] at hr
    have hop (j) (hj : j ∈ P) : Hop₁ (p j) (r j) := hops_of_mem (by have := hr j; rw [if_pos hj] at this; rw [Moulin.Engine.lawD_eq]; exact this)
    split_ifs at hk with h
    · obtain ⟨ms, t⟩ := traces hP hs n _ hk
      refine ⟨(fun i => (r i).elim (fun _ => {}) (·.1)) :: ms, fun j hj => ?_⟩
      have a := hop j hj; have b := t j hj; have c := h j hj
      rcases e : r j with _ | ⟨m, f⟩ <;> rw [e] at a c
      · cases c
      simp only [e, Sum.elim_inr] at b
      simp only [List.map_cons, e, Sum.elim_inr]
      exact .fly a b
    · rw [Moulin.Engine.lawD_pure, PMF.mem_support_pure_iff] at hk
      refine ⟨[], fun j hj => .stop ?_⟩
      have a := hop j hj; have := hs j hj
      rw [hk] at this ⊢
      rcases e : r j with o | x <;> simp only [e] at a this ⊢
      · exact a
      · cases this

/-! ## Calm messages -/
/-- The message deals nothing, waits for no dealing, and has a toss with no weight. -/
def Calm (m : Sent G) : Prop := m.dealing = 0 ∧ (∀ c ∈ m.coin, c = (0, 0, 1, 0)) ∧ m.echo ≠ some .four
open Moulin.Engine.Redraw in
theorem ob_calm {D : Moulin.Engine.Scene G} {j σ given} (P : Moulin.Engine.Rounds G (Option β)) (hL : P.Lists false) (h seen hs) {f : _ → Steps G α}
    (hf : ∀ y hs, Ob (fun _ => Calm) (fun _ _ => True) hs (f y)) : Ob (fun _ => Calm) (fun _ _ => True) hs (D.shows j σ given P h seen >>= f) := by
  induction P generalizing h seen hs with
  | done b => exact hf _ _
  | step toss y v k ih =>
    obtain ⟨rfl, rfl, hL⟩ := hL
    rw [Moulin.Engine.Scene.shows]
    simp only [LawfulMonad.bind_assoc]
    exact .call ⟨rfl, nofun, nofun⟩ fun r => .guard fun _ => ih _ (hL _) _ _ _
open Moulin.Engine.Redraw in
attribute [local irreducible] Ob in
theorem calm_replay (τ : Tape G) (D : Moulin.Engine.Scene G) (hf : D.L.Fits D.t) (ht : D.t.to = none) (j) :
    Ob (fun _ => Calm) (fun _ _ => True) [] (τ.replay D j ∅ fun _ => (0, 0, 1, 0)) := by
  unfold Tape.replay
  refine .fly ⟨rfl, nofun, nofun⟩ fun r1 _ => .fly ⟨funext fun i => by simp [Moulin.Engine.Scene.dealing, Moulin.Engine.Scene.took, ht], fun _ e => (Option.some.inj e).symm, nofun⟩ fun r2 _ =>
    .guard fun _ => .guard fun _ => .fly ⟨rfl, nofun, by simp [Moulin.Engine.Scene.took, ht]⟩ fun r3 _ => .guard fun _ =>
    ob_calm _ (by have := hf.lists r3.body.cells r3.g; rw [ht] at this; exact this) _ _ _ fun y hs => ?_
  obtain ⟨_ | out, h, seen⟩ := y
  · unfold Ob; exact .ret nofun
  refine .opening ⟨rfl, fun _ e => (Option.some.inj e).symm, nofun⟩ fun _ => .guard fun _ => .fly ⟨rfl, nofun, nofun⟩ fun _ _ =>
    .opening ⟨rfl, fun _ e => (Option.some.inj e).symm, nofun⟩ fun _ => .guard fun _ => .guard fun _ => .fly ⟨rfl, nofun, nofun⟩ fun _ _ =>
    .guard fun _ => .guard fun _ => .guard fun _ => .guard fun _ => .guard fun _ => .pure trivial
/-- A path of the steps on a tape is a path of the party. -/
theorem Trace.party {τ : Tape G} {D : Moulin.Engine.Scene G} {j c l a} (hτ : τ ∈ (lawD false (MoulinUnaided.Engine.Witness.taped j)).support) (h : Trace (τ.replay D j ∅ c).run l (.inl a)) :
    ∃ x ∈ (lawD false (Moulin.Engine.drawn j)).support, Trace (D.party j x).run l (.inl a) := by
  have : Trace (MoulinUnaided.Engine.Witness.copy ∅ D j).run l (.inl a) := by
    unfold MoulinUnaided.Engine.Witness.copy
    erw [run_lift_bind]
    refine .after ((hops_of_lawD (MoulinUnaided.Engine.Witness.quiet_taped j)).1 hτ) ?_
    erw [run_lift_bind]
    refine .after ((hops_of_lawD (Quiet.unif _)).1 ?_) h
    rw [Moulin.Engine.lawD_eq, Moulin.Engine.lawOf_unif]; exact PMF.mem_support_uniformOfFintype c
  rw [trace_iff, MoulinUnaided.Engine.Witness.copied, ← trace_iff] at this
  erw [run_lift_bind] at this
  obtain ⟨x, a, b⟩ := this.quiet (Quiet.drawn j)
  exact ⟨x, (hops_of_lawD (Quiet.drawn j)).2 a, b⟩

end Glaze.Game.Joined.OnEngine
