import Refine.MoulinMajorityFull.Proof.LevelSplitRun
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
open scoped ENNReal
variable {G : Setup} {α β γ σ : Type}
variable {k : Kit G} {X : Tables} {h : (x : Call G) → σ → PMF (Approvals.Reply x × σ)}
  {last : α × Option β × Bool → σ → PMF Bool} {root : Prog (OnBytes.Play G) Play.Reply α} {ρ : γ → β × List ℕ}

section
variable {Q : Type} {R : Q → Type} {δ ε : Type} (φ : δ → ε)
theorem map_draw' {η : Type} (p : PMF η) (f : η → Prog Q R δ) : (φ <$> Prog.draw p f) = .draw p fun b => φ <$> f b := rfl
theorem map_ask' (x : Q) (f : R x → Prog Q R δ) : (φ <$> Prog.ask x f) = .ask x fun r => φ <$> f r := rfl
end

theorem Same.moved {lm le : OnBytes.Log G} (s : Same lm le) (x : ByteMove G) (y : ByteMove.Reply x) (b : Bool) :
    Same
      { parties := (lm.after k (.inr x) y).parties, dead := (lm.after k (.inr x) y).dead,
        cut := lm.cut ∪ univ.filter (fun j => ∃ c ∈ lm.dead, Holds [c] x ∧ lm.parties[c]? = some j), odd := b }
      (Level.moved k le x y) := by
  obtain ⟨a, b', _⟩ := Same.after k s (.inr x) y
  refine ⟨a, b', ?_⟩
  show lm.cut ∪ _ = le.cut ∪ _
  rw [s.1, s.2.1, s.2.2]
theorem Same.ora {lm le : OnBytes.Log G} (s : Same lm le) (x : ByteMove G) (hx : ∀ c, ¬ Holds [c] x)
    (hl : ∀ y, lm.after k (.inr x) y = lm) (y : ByteMove.Reply x) (b : Bool) :
    Same
      { parties := (lm.after k (.inr x) y).parties, dead := (lm.after k (.inr x) y).dead,
        cut := lm.cut ∪ univ.filter (fun j => ∃ c ∈ lm.dead, Holds [c] x ∧ lm.parties[c]? = some j), odd := b } le := by
  have e : univ.filter (fun j => ∃ c ∈ lm.dead, Holds [c] x ∧ lm.parties[c]? = some j) = ∅ := by
    ext j; simp [hx]
  refine ⟨by show (lm.after k (.inr x) y).parties = _; rw [hl]; exact s.1, by show (lm.after k (.inr x) y).dead = _; rw [hl]; exact s.2.1, ?_⟩
  show lm.cut ∪ _ = le.cut
  rw [e, Finset.union_empty]; exact s.2.2

theorem answersG_on (q : Question G) (a : ByteBlame.CorruptReply G) (g : Option (Question G) → Prog (OnBytes.Play G) Play.Reply α)
    (hp : Sub (.ask (.inr a) g) root) (l : OnBytes.Log G) (t : σ) :
    answersG k X h root (.inr (some q)) (.on (equivShrink _ ⟨.ask (.inr a) g, hp⟩), l, t) =
      heardG k h root q (g (some q)) ((Sub.ask (some q) .self).trans hp) l t := by
  show heardAt k h root q (resumeAt root (some q) (placeOf _)) l t = _
  rw [placeOf_place]; rfl

variable (hodd : ∀ a y b t, last (a, y, b) t = last (a, y, false) t)
  (hora : ∀ z t, h (.inr (.ora z)) t = PMF.pure (X.ora z, t)) (hfn : ∀ f t, h (.inr (.fn f)) t = PMF.pure (X.call f, t))
include hodd hora hfn

theorem upTo_env : ∀ (H : CoordinatorP G γ) (a : ByteBlame.CorruptReply G) (g : Option (Question G) → Prog (OnBytes.Play G) Play.Reply α)
    (hp : Sub (.ask (.inr a) g) root) (lm le : OnBytes.Log G) (t : σ), Same lm le →
    meetOf h last (OnBytes.upTo k (cont k g) (ρ <$> H) lm) t =
      envOf k X h last root ρ H (.on (equivShrink _ ⟨.ask (.inr a) g, hp⟩), le, t) := by
  intro H
  induction H with
  | ret y =>
    intro a g hp lm le t s
    show meetOf h last (meet k (g none) (.ret (ρ y)) lm) t = _
    rw [envOf, show distOn (answersG k X h root) (Prog.ret y) _ = PMF.pure _ from rfl, PMF.pure_bind]
    show _ = (distOn h (meet k (resumeAt root none (placeOf _)).1 (.ret (ρ y)) le) t).bind _
    rw [placeOf_place]
    exact meet_ret_same hodd (ρ y) (g none) lm le t s
  | draw p f ih =>
    intro a g hp lm le t s
    rw [map_draw']
    simp only [meetOf, envOf, OnBytes.upTo, distOn, PMF.bind_bind] at ih ⊢
    exact congrArg _ (funext fun b => ih b a g hp lm le t s)
  | ask x f ih =>
    intro a g hp lm le t s
    rw [map_ask']
    rcases x with x | (_ | q)
    · rcases x with z | f' | _ | _ | _ | _ | _ | _ | _ | _
      · simp only [meetOf, envOf, OnBytes.upTo, distOn, answersG, hora, PMF.pure_bind] at ih ⊢
        exact ih _ a g hp _ le t (s.ora _ (fun _ h => by simp [Holds] at h) (fun _ => rfl) _ _)
      · simp only [meetOf, envOf, OnBytes.upTo, distOn, answersG, hfn, PMF.pure_bind] at ih ⊢
        exact ih _ a g hp _ le t (s.ora _ (fun _ h => by simp [Holds] at h) (fun _ => rfl) _ _)
      all_goals
        simp only [meetOf, envOf, OnBytes.upTo, distOn, PMF.bind_bind, answersG, PMF.bind_map, Function.comp_def] at ih ⊢
        exact congrArg _ (funext fun r => ih r.1 a g hp _ _ r.2 (by apply Same.moved s))
    · simp only [meetOf, envOf, OnBytes.upTo, distOn, answersG, PMF.pure_bind] at ih ⊢
      rw [s.1]
      exact ih _ a g hp lm le t s
    · show meetOf h last (meet k (g (some q)) (.ask (.inr (some q)) fun r => ρ <$> f r) lm) t = _
      rw [seg_env hodd q f (fun r => ih r) (g (some q)) ((Sub.ask (some q) .self).trans hp) lm le t s]
      rw [envOf, show distOn (answersG k X h root) (Prog.ask (.inr (some q)) f) _ =
        (answersG k X h root (.inr (some q)) _).bind fun r => distOn (answersG k X h root) (f r.1) r.2 from rfl,
        answersG_on, heardG, PMF.bind_map, PMF.bind_bind]
      refine congrArg _ (funext fun r => ?_)
      rcases r with ⟨⟨hl, l'⟩, t'⟩
      cases hl <;> rfl

theorem meet_env (q0 : Question G) (f0 : Asks G (some q0) → CoordinatorP G γ) (t : σ) :
    meetOf h last (meet k root (ρ <$> (.ask (.inr (some q0)) f0 : CoordinatorP G γ)) {}) t =
      envOf k X h last root ρ (.ask (.inr (some q0)) f0) (.fresh, {}, t) := by
  rw [map_ask', seg_env hodd q0 f0 (fun r => upTo_env hodd hora hfn (f0 r)) root .self {} {} t (Same.refl _)]
  rw [envOf, show distOn (answersG k X h root) (Prog.ask (.inr (some q0)) f0) _ =
    (answersG k X h root (.inr (some q0)) _).bind fun r => distOn (answersG k X h root) (f0 r.1) r.2 from rfl]
  rw [show answersG k X h root (.inr (some q0)) (.fresh, {}, t) = heardG k h root q0 root .self {} t from rfl,
    heardG, PMF.bind_map, PMF.bind_bind]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨hl, l'⟩, t'⟩
  cases hl <;> rfl
end Refine.MoulinMajorityFull.Level
