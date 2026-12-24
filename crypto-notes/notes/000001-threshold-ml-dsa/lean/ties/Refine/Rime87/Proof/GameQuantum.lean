import Rime.Mldsa87.Proof.Identity.Game.All
import Rime.Mldsa87.Proof.Game.All
import Refine.Rime87.Proof.Bound
import Refine.Rime87.Proof.GameTop
import Rime.Proof.Game.LiftTree
import Rime.Proof.Game.Relay
/-! # The front keeps the gains and lifts quantum adversaries -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form] [Shown]
set_option linter.unusedSectionVars false
open Classical Common Shared.Games Rime.Model.Hosted Rime.Model.Small
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-- A program of the front, as code of a layer with no oracle of its own. -/
def widened {Q β : Type} {R : Q → Type} (p : Prog Q R β) : Prog (Q ⊕ Empty) (Two R Nothing) β := p.via fun y => .ask (.inl y) .ret
theorem strip_widened {Q β : Type} {R : Q → Type} : ∀ p : Prog Q R β, (widened p).via strip = p
  | .ret _ => rfl
  | .draw p k => congrArg (Prog.draw p) (funext fun b => strip_widened (k b))
  | .ask x k => congrArg (Prog.ask x) (funext fun r => strip_widened (k r))
theorem calls_widened {Q β : Type} {R : Q → Type} (c : Q → Bool) : ∀ (p : Prog Q R β) n, Law.Calls c p n → Law.Calls (onBelow c) (widened p) n
  | .ret _, _, _ => trivial
  | .draw _ k, n, h => fun b hb => calls_widened c (k b) n (h b hb)
  | .ask _ k, _, h => ⟨h.1, fun r => calls_widened c (k r) _ (h.2 r)⟩
/-- The front with the keys in its state. -/
def keeping (x : (face φ κ).O ⊕ Call φ κ) (s : Model.Keys ρ (φ.world87 κ) × Front φ κ) :
    Below φ κ (Replies φ κ x × (Model.Keys ρ (φ.world87 κ) × Front φ κ)) := (front s.1 x s.2).bind fun r => .ret (r.1, s.1, r.2)
variable (φ κ α) in
def layer : Layer (Model.Keys ρ (φ.world87 κ)) (Replies φ κ) α (Model.Keys ρ (φ.world87 κ)) (Model.Replies (face φ κ)) α where
  σ := Model.Keys ρ (φ.world87 κ) × Front φ κ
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
  refine ⟨fun α A v h => ?_, fun o => ?_, (fun vk => by
    rintro (o | y) s h
    exacts [⟨call (Sum.inl o), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, by cases h]), fun F q d n => ?_⟩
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
    · exact ⟨.inr (.o y), Whole.shown _ Shown.whole y, fun _ _ _ => PMF.pure_map _ _⟩
  · have one (vk) : ∀ (x : (face φ κ).O ⊕ Call φ κ) s, Sum.isLeft x → ∃ z, ∃ m : Model.Replies (face φ κ) z → Replies φ κ x,
        Sum.isLeft z ∧ front vk x s = .ask z fun r => .ret (m r, s) := by
      rintro (z | y) s c
      exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
    have msg (vk) : ∀ (x : (face φ κ).O ⊕ Call φ κ) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (front vk x s) 0 := by
      rintro (z | y) s c
      exacts [(c rfl).elim, (front_moves vk y s).1]
    have last : ∀ (a : Model.Output ρ (φ.world87 κ)) (_ : Front φ κ), Law.Calls Sum.isLeft (.ret a : Below φ κ _) 0 := fun _ _ => trivial
    refine ⟨funext fun vk => tree_shadow .., fun c => ⟨c.1, fun vk =>
      tree_caps _ _ (one vk) (msg vk) last (fun f s k => plain_kept _ (one vk) f s 1 k) _ _ _ _ _ (c.2 _)⟩,
      fun enc enc' same c => ⟨c.1, fun vk => tree_caps _ _ (one vk) (msg vk) last (fun f s k => ?_) _ _ _ _ _ (c.2 _)⟩⟩
    obtain ⟨z | y, hx, rfl⟩ := k
    · exact ⟨rfl, .inl z, rfl, congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret (same z r).symm)⟩
    · cases hx
theorem exact_of (h : Carries) : Exact := fun φ ρ hρ κ code hc U i k ⟨fit, under⟩ weak w δ s up y ok qM =>
  ⟨fun A qH calls sends => have c := h φ ρ hρ κ code hc k True weak w A
    c.1.trans (((Model.Identity.claims.2.2.2.2.1 ρ (served_rows hρ) _ U i y fit ok δ s tests k weak _ _ up (.inl rfl) under).2 _ (wired φ κ) _ _
      ⟨qH, rfl, c.2.2.2.1 qH calls⟩ (c.2.2.2.2 qM sends)).2),
  fun F q d n caps sends => by
    have c := h φ ρ hρ κ code hc k True weak w F.shadow
    obtain ⟨e, caps', -⟩ := (lifts φ κ).2.2.2 F q d n
    have := ((Model.Identity.claims.2.2.2.2.2.1 ρ (served_rows hρ) _ U i y fit ok δ s tests k weak _ _ up (.inl rfl) under).2 _ (wired φ κ) _ _
      ⟨F.lifted, q, d, n, rfl, rfl, caps' caps⟩ (e ▸ c.2.2.2.2 qM sends)).2
    exact c.1.trans (by rw [← e]; exact this)⟩
theorem exactNamedRnd_of (h : Carries) : ExactNamedRnd := fun φ ρ hρ κ code hc U i k ⟨fit, under⟩ weak w y ok qM A v sends gains => by
  have c := h φ ρ hρ κ code hc k True weak w A
  have l := lifts φ κ
  have n := c.2.2.2.2 qM sends
  refine c.1.trans ?_
  obtain ⟨-, b, m, q, -⟩ := Model.claims
  obtain a | ⟨qH, e, a⟩ | ⟨F, q', d, h', e, rfl, a⟩ := gains
  · exact ((b ρ (served_rows hρ) _ U i y fit ok tests k weak v _ (.inl rfl) under).2 _ (wired φ κ) _ _ ⟨a.1, l.1 _ A v a.2⟩ n).2
  · exact ((m ρ (served_rows hρ) _ U i y fit ok tests k weak v _ (.inl rfl) under).2 _ (wired φ κ) _ _ ⟨qH, e, c.2.2.2.1 qH a⟩ n).2
  · exact ((q ρ (served_rows hρ) _ U i y fit ok tests k weak v _ (.inl rfl) under).2 _ (wired φ κ) _ _
      ⟨F.lifted, q', d, h', e, (l.2.2.2 F q' d h').1.symm, (l.2.2.2 F q' d h').2.1 a⟩ n).2
end Rime.Mldsa87.MaskedForm.Tie
