import Rime.Proof.Adaptive.LiftTree
import Refine.Rime.Statement.Gated.Bound
import Refine.Rime.Proof.Gated.GameTop
import Refine.Rime.Proof.GameQuantum
/-! # Bound sessions: the bounds pass to the code -/
noncomputable section
namespace Rime.Tie.Gated.Play
variable [Form]
set_option linter.unusedSectionVars false
open Classical Common Shared.Games Rime.Model.Hosted Rime.Model.Small
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-- The front with the keys in its state. -/
def keeping (x : (face φ κ).O ⊕ Call φ κ) (s : Model.Keys ρ (φ.world κ) × Front φ κ) :
    Below φ κ (Replies φ κ x × (Model.Keys ρ (φ.world κ) × Front φ κ)) := (front s.1 x s.2).bind fun r => .ret (r.1, s.1, r.2)
variable (φ κ α) in
def layer : Layer (Model.Keys ρ (φ.world κ)) (Replies φ κ) α (Model.Keys ρ (φ.world κ)) (BoundSessions.Model.Replies (face φ κ)) α where
  σ := Model.Keys ρ (φ.world κ) × Front φ κ
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := .ret (vk, vk, Front.start)
  host x s := widened (keeping x s)
  last a _ := .ret a
theorem serve_keeping (vk) : ∀ (p : Prog _ (Replies φ κ) α) (f : Front φ κ),
    (p.serve keeping (vk, f)).bind (fun r => .ret r.1) = Prod.fst <$> p.serve (front vk) f
  | .ret _, _ => rfl
  | .draw p k, f => congrArg (Prog.draw p) (funext fun b => serve_keeping vk (k b) f)
  | .ask x k, f => by
    show Prog.bind (Prog.bind (Prog.bind (front vk x f) _) _) _ = Prog.bind (Prog.bind (front vk x f) _) _
    rw [assoc, assoc, assoc]
    exact congrArg (Prog.bind _) (funext fun r : _ × Front φ κ => serve_keeping vk (k r.1) r.2)
theorem run_layer (A : Player φ κ α) : (layer φ κ α).run A = toModel A := funext fun vk => by
  refine (aside_strip _ _).trans ((Model.Hosted.via_bind _ ((A vk).serve (layer φ κ α).host (vk, Front.start)) _).trans ?_)
  have e : ((A vk).serve (layer φ κ α).host (vk, Front.start)).via strip = (A vk).serve keeping (vk, Front.start) :=
    (Model.Hosted.via_serve (layer φ κ α).host strip (A vk) _).trans
      (congrArg (fun h => (A vk).serve h (vk, Front.start)) (funext fun x => funext fun s => strip_widened (keeping x s)))
  exact (congrArg (· >>= _) e).trans (serve_keeping vk (A vk) Front.start)

theorem lifts : Lifts := fun φ ρ κ => by
  refine ⟨fun α A v h => ?_, fun o => ?_, fun F q d n => ?_⟩
  · rw [← run_layer]
    refine bounds_run (layer φ κ α) (fun _ => none, Front.start) _ _ ?_ (fun _ => trivial) ?_ (fun _ _ => trivial) h
    · rintro (o | y) s hx
      · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
      · cases hx
    · rintro (o | y) s hx
      · exact absurd rfl hx
      · exact calls_widened _ _ _ (Hop.calls_le (front_moves s.1 y s.2).1 (fun _ => Hop.calls_pure _) (m := 0) le_rfl)
  · rcases o with p | y
    · exact ⟨.inl p, id, fun _ _ _ => PMF.pure_map _ _⟩
    · exact ⟨.inr (.o y), BoundSessions.Whole.shown _ false y, fun _ _ _ => PMF.pure_map _ _⟩
  · have one (vk) : ∀ (x : (face φ κ).O ⊕ Call φ κ) s, Sum.isLeft x → ∃ z, ∃ m : BoundSessions.Model.Replies (face φ κ) z → Replies φ κ x,
        Sum.isLeft z ∧ front vk x s = .ask z fun r => .ret (m r, s) := by
      rintro (z | y) s c
      exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
    have msg (vk) : ∀ (x : (face φ κ).O ⊕ Call φ κ) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (front vk x s) 0 := by
      rintro (z | y) s c
      exacts [(c rfl).elim, (front_moves vk y s).1]
    have last : ∀ (a : Model.Output ρ (φ.world κ)) (_ : Front φ κ), Law.Calls Sum.isLeft (.ret a : Below φ κ _) 0 := fun _ _ => trivial
    refine ⟨funext fun vk => tree_shadow .., fun c => ⟨c.1, fun vk =>
      tree_caps _ _ (one vk) (msg vk) last (fun f s k => plain_kept _ (one vk) f s 1 k) _ _ _ _ _ (c.2 _)⟩,
      fun enc enc' same c => ⟨c.1, fun vk => tree_caps _ _ (one vk) (msg vk) last (fun f s k => ?_) _ _ _ _ _ (c.2 _)⟩,
      fun N c s vk => ?_⟩
    · obtain ⟨z | y, hx, rfl⟩ := k
      · exact ⟨rfl, .inl z, rfl, congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret (same z r).symm)⟩
      · cases hx
    have := Model.Adaptive.Lifting.under_skel (front vk) id (o := Sum.isLeft) (c := (!Sum.isLeft ·)) (a := 0) (w := 2)
      (by rintro (z | y) s c; exacts [⟨le_rfl, fun _ => trivial⟩, by cases c])
      (by rintro (z | y) s c; exacts [(c rfl).elim, (front_moves vk y s).2])
      (fun f s k => (plain_kept _ (one vk) f s 1 k).1) (F.tree vk) Front.start q d n N (c.2 vk) (s vk)
    rw [Nat.zero_mul, Nat.zero_add] at this
    exact this
theorem bounded_of (h : Carries) : Bounded := fun φ ρ hρ κ code hc U i k pre weak cap δ d up A qH qM calls sends =>
  have c := fun least => h φ ρ hρ κ code hc k least weak A
  have b := boundSessions.1.1 ρ (served_rows hρ) _ U i _ k δ d pre cap up weak _ qH _ ((c True).2.2.2.1 qH calls) ((c True).2.2.2.2 qM sends)
  ⟨(c True).1.trans b.1, (c False).1.trans b.2⟩
theorem exact_of (h : Carries) : Exact := fun φ ρ hρ κ code hc U i k pre weak δ s up y ok qM =>
  ⟨fun A qH calls sends => have c := h φ ρ hρ κ code hc k True weak A
    c.1.trans (boundSessions.1.2.2.1 ρ (served_rows hρ) _ U i _ k δ s pre up y ok weak _ qH _ (c.2.2.2.1 qH calls) (c.2.2.2.2 qM sends)),
  fun F q d n caps sends => by
    have c := h φ ρ hρ κ code hc k True weak F.shadow
    obtain ⟨e, caps', -⟩ := (lifts φ κ).2.2 F q d n
    have := boundSessions.1.2.2.2.1 ρ (served_rows hρ) _ U i _ k δ s pre up y ok weak F.lifted q d n _ (caps' caps) (e ▸ c.2.2.2.2 qM sends)
    exact c.1.trans (by rw [← e]; exact this)⟩
theorem boundedNamedRnd_of (h : Carries) : BoundedNamedRnd := fun φ ρ hρ κ code hc U i k pre weak cap A qH qM calls sends =>
  have c := fun least => h φ ρ hρ κ code hc k least weak A
  have b := boundSessions.1.2.1 ρ (served_rows hρ) _ U i _ k pre cap weak _ qH _ ((c True).2.2.2.1 qH calls) ((c True).2.2.2.2 qM sends)
  ⟨(c True).1.trans b.1, (c False).1.trans b.2⟩
theorem exactNamedRnd_of (h : Carries) : ExactNamedRnd := fun φ ρ hρ κ code hc U i k pre weak y ok qM A v sends gains => by
  have c := h φ ρ hρ κ code hc k True weak A
  have l := lifts φ κ
  have n := c.2.2.2.2 qM sends
  refine c.1.trans ?_
  obtain ⟨-, b, m, q, -⟩ := boundSessions.2.1
  obtain a | ⟨qH, e, a⟩ | ⟨F, q', d, h', e, rfl, a⟩ := gains
  · exact (((b ρ (served_rows hρ) _ U i y pre.fit ok tests k weak v _ (.inl rfl) pre.counts).2 _ pre.wired).2 _ ⟨a.1, l.1 _ A v a.2⟩ n).2
  · exact (((m ρ (served_rows hρ) _ U i y pre.fit ok tests k weak v _ (.inl rfl) pre.counts).2 _ pre.wired).2 _ ⟨qH, e, c.2.2.2.1 qH a⟩ n).2
  · exact (((q ρ (served_rows hρ) _ U i y pre.fit ok tests k weak v _ (.inl rfl) pre.counts).2 _ pre.wired).2 _
      ⟨F.lifted, q', d, h', e, (l.2.2 F q' d h').1.symm, (l.2.2 F q' d h').2.1 a⟩ n).2
end Rime.Tie.Gated.Play
