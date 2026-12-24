import Refine.RimeOpen.Statement.Bound
import Refine.RimeOpen.Proof.GameTop
import Refine.Rime.Proof.GameQuantum
/-! # The front keeps the gains and lifts quantum adversaries, so the bound reaches the code -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
attribute [local instance] plainForm
open Classical Common Shared.Games Rime.Model.Hosted Rime.Model.Small
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α : Type}

/-- The front with the keys in its state. -/
def keeping (x : (face φ κ).O ⊕ Call φ κ) (s : Outer.Keys ℓ (φ.world κ) × Front φ κ) :
    Below φ κ (Replies φ κ x × (Outer.Keys ℓ (φ.world κ) × Front φ κ)) := (front s.1 x s.2).bind fun r => .ret (r.1, s.1, r.2)
variable (φ κ α) in
def layer : Layer (Outer.Keys ℓ (φ.world κ)) (Replies φ κ) α (Outer.Keys ℓ (φ.world κ)) (Outer.Replies (face φ κ)) α where
  σ := Outer.Keys ℓ (φ.world κ) × Front φ κ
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

theorem lifts : Lifts := fun φ ℓ κ => by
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
    · exact ⟨.inr (.o y), Whole.shown _ false y, fun _ _ _ => PMF.pure_map _ _⟩
  · have one (vk) : ∀ (x : (face φ κ).O ⊕ Call φ κ) s, Sum.isLeft x → ∃ z, ∃ m : Outer.Replies (face φ κ) z → Replies φ κ x,
        Sum.isLeft z ∧ front vk x s = .ask z fun r => .ret (m r, s) := by
      rintro (z | y) s c
      exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
    have msg (vk) : ∀ (x : (face φ κ).O ⊕ Call φ κ) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (front vk x s) 0 := by
      rintro (z | y) s c
      exacts [(c rfl).elim, (front_moves vk y s).1]
    have last : ∀ (a : Forgery (G φ κ)) (_ : Front φ κ), Law.Calls Sum.isLeft (.ret a : Below φ κ _) 0 := fun _ _ => trivial
    refine ⟨funext fun vk => tree_shadow .., fun c => ⟨c.1, fun vk =>
      tree_caps _ _ (one vk) (msg vk) last (fun f s k => plain_kept _ (one vk) f s 1 k) _ _ _ _ _ (c.2 _)⟩,
      fun enc enc' same c => ⟨c.1, fun vk => tree_caps _ _ (one vk) (msg vk) last (fun f s k => ?_) _ _ _ _ _ (c.2 _)⟩⟩
    obtain ⟨z | y, hx, rfl⟩ := k
    · exact ⟨rfl, .inl z, rfl, congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret (same z r).symm)⟩
    · cases hx
set_option maxRecDepth 20000 in
theorem wired : Whole.Wired (wire φ κ) "rime/open-65/" :=
  have i {n : ℕ} : Function.Injective (B.bytes (n := n)) := fun _ _ => inj_B.1
  ⟨⟨i (n := 2592), i (n := 1568), i (n := 1568), length_B (n := 2592), length_B (n := 1568)⟩, length_B (n := 1568), rfl⟩
theorem bounded_of (h : Carries) (o : Outer.Claims) : Bounded := fun φ ℓ hℓ κ code hc U i y fit ok k cov win N A v sends gains => by
  have l := lifts φ κ
  have c (least) := h φ ℓ hℓ κ code hc k least win A
  have n := (c True).2.2.2 N sends
  have : Outer.chance (face φ κ) k False win (toModel A) ≤ Outer.atParty (w := wire φ κ) U i y win (toModel A) v (2 * N) ∧
      Outer.chance (face φ κ) k True win (toModel A) ≤ Outer.atFewest (w := wire φ κ) U i y win (toModel A) v (2 * N) := by
    obtain a | ⟨q, e, a⟩ | ⟨F, q, d, h', e, rfl, a⟩ := gains
    · exact o.1 ℓ hℓ _ U i y fit ok k win v _ cov _ wired _ ⟨a.1, l.1 _ A v a.2⟩ n
    · exact o.2.1 ℓ hℓ _ U i y fit ok k win v _ cov _ wired _ ⟨q, e, (c True).2.2.1 q a⟩ n
    · exact o.2.2.1 ℓ hℓ _ U i y fit ok k win v _ cov _ wired _ ⟨F.lifted, q, d, h', e, (l.2.2 F q d h').1.symm, (l.2.2 F q d h').2.1 a⟩ n
  exact ⟨(c False).1.trans this.1, (c True).1.trans this.2⟩
end Rime.Tie.OpenTie.Code
