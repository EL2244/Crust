import MoulinMajority.Adaptive.Proof.WrapPair
import MoulinMajority.Adaptive.Static.Proof.EndHom
/-! # A map of monads carries the steps after the commit point and the two hosts -/
noncomputable section
namespace MoulinMajority.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
universe u v
variable {G : Setup} {τ : Type}

section
variable {m : Type → Type u} {m' : Type → Type v} [Monad m] [Monad m'] (φ : Hom m m') (η : Hooks G m) (η' : Hooks G m')
/-- The map carries oracle code and the moves before a step. -/
structure Carried : Prop where
  lift : ∀ {β : Type} (p : X β), η'.lift p = φ.f (η.lift p)
  before : ∀ a x s, η'.before a x s = φ.f (η.before a x s)
theorem elim_hom {α β : Type} (o : Option α) {a : m β} {a' : m' β} {f : α → m β} {f' : α → m' β} (e : a' = φ.f a) (e' : ∀ x, f' x = φ.f (f x)) :
    o.elim a' f' = φ.f (o.elim a f) := by cases o; exacts [e, e' _]
variable {φ η η'} (h : Carried φ η η')
include h
theorem Carried.settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s, State.settle η' c p s = φ.f (State.settle η c p s) := by
  induction p with
  | done b => intro s; exact (φ.pure' _).symm
  | fail => intro s; exact (φ.pure' _).symm
  | send f k _ =>
    intro s
    simp only [State.settle]
    rcases s.runs[c]? with _ | a
    · exact (φ.pure' _).symm
    · simp only [Option.elim, φ.bind', φ.pure', h.before]
  | ask x k ih =>
    intro s
    simp only [State.settle]
    rcases s.runs[c]? with _ | a
    · exact (φ.pure' _).symm
    · simp only [Option.elim, φ.bind', h.lift, ih]
theorem Carried.opens (c : ℕ) (ts msg) (s : State G) : State.open η' c ts msg s = φ.f (State.open η c ts msg s) := by
  simp only [State.open]
  split
  · split
    · split_ifs
      · rw [φ.map', h.settle]
      · exact (φ.pure' _).symm
    · exact (φ.pure' _).symm
  · exact (φ.pure' _).symm
variable [Bad]
theorem Carried.enter (hw : ∀ b, η'.wideMask b = φ.f (η.wideMask b)) (e : Entry G) (s : State G) :
    State.enter η' e s = φ.f (State.enter η e s) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t <;> simp only [State.enter, φ.bind', φ.pure', φ.map', hw, h.settle]
theorem Carried.answer (x : OnlineMove G) (s : State G) : State.answer η' x s = φ.f (State.answer η x s) := by
  cases x with
  | ora z => simp only [State.answer, φ.map', h.lift]
  | look => exact (φ.pure' _).symm
  | next c r p =>
    simp only [State.answer]
    split
    · split
      · rename_i y _
        cases y with
        | inl x => exact (φ.pure' _).symm
        | inr q => exact h.settle ..
      · exact (φ.pure' _).symm
    · exact (φ.pure' _).symm
  | sign c ts msg =>
    simp only [State.answer]
    split
    · split
      · split_ifs
        all_goals first | exact h.settle .. | exact (φ.pure' _).symm
      · exact (φ.pure' _).symm
    · exact (φ.pure' _).symm
theorem Carried.reply [LawfulMonad m] [LawfulMonad m'] {add : Entry G → m (Entry G)} {add' : Entry G → m' (Entry G)}
    (he : ∀ e s, (add' e >>= fun e => State.enter η' e s) = φ.f (add e >>= fun e => State.enter η e s)) (x : OnlineMove G) (y : Held G) :
    reply η' add' x y = φ.f (reply η add x y) := by
  have h₀ : Carried φ { η with wideMask := fun _ => pure 0 } { η' with wideMask := fun _ => pure 0 } := ⟨h.lift, h.before⟩
  cases x with
  | ora z => simp only [Wrap.reply, φ.map', h.answer]
  | look => simp only [Wrap.reply, φ.map', h.answer]
  | next c r p =>
    simp only [Wrap.reply]
    split_ifs
    · simp only [φ.map', h.answer]
    · exact (φ.pure' _).symm
    · rcases y.buf[c / 4]? with _ | e
      · exact (φ.pure' _).symm
      · simp only [Option.elim]
        rw [← LawfulMonad.bind_assoc, ← LawfulMonad.bind_assoc, φ.bind', he]
        simp only [φ.pure']
    · rcases y.buf[(c / 4).unpair.1]? with _ | e
      · exact (φ.pure' _).symm
      · dsimp only [Option.elim_some]
        refine elim_hom φ _ (φ.pure' _).symm fun j => ?_
        simp only [shadow, φ.map', h₀.enter fun _ => (φ.pure' _).symm]
    · rcases y.ghosts[c / 4]? with _ | e
      · exact (φ.pure' _).symm
      · simp only [Option.elim, shadow, φ.map', h.answer]
  | sign c ts msg =>
    simp only [Wrap.reply]
    split_ifs
    · simp only [φ.map', h.answer]
    · rcases y.ghosts[c / 2]? with _ | e
      · exact (φ.pure' _).symm
      · simp only [Option.elim, shadow, φ.map', h.answer]
end

section
variable {m : Type → Type 1} [Monad m] [LawfulMonad m] (φ : Hom m (On τ)) {σ : Type}
/-- The map under one more state. -/
def beneath (σ : Type) : Hom (StateT σ m) (StateT (σ × τ) PMF) where
  f p z := (φ.f (p z.1) z.2).map fun r => (r.1.1, r.1.2, r.2)
  pure' a := by
    funext z
    rw [show (pure a : StateT σ m _) z.1 = pure (a, z.1) from rfl, φ.pure']
    exact PMF.pure_map _ _
  bind' p k := by
    funext z
    rw [show (p >>= k) z.1 = p z.1 >>= fun x => k x.1 x.2 from rfl, φ.bind']
    refine Eq.trans (PMF.map_bind ..) (Eq.trans ?_ (PMF.bind_map _ _ _).symm)
    rfl
  map' k p := by
    funext z
    rw [show (k <$> p) z.1 = p z.1 >>= fun x => pure (k x.1, x.2) from rfl, φ.bind']
    refine Eq.trans (PMF.map_bind ..) (Eq.trans ?_ (PMF.bind_map _ _ _).symm)
    refine congrArg _ (funext fun x => ?_)
    show PMF.map _ (φ.f (pure (k x.1.1, x.1.2)) x.2) = _
    rw [φ.pure']
    exact PMF.pure_map _ _
theorem beneath_f {α : Type} (p : StateT σ m α) (z : σ × τ) : (beneath φ σ).f p z = (φ.f (p z.1) z.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem on_map₂ {α β : Type} (f : α → β) (p : On τ α) (t : τ) : (f <$> p) t = (p t).map fun r => (f r.1, r.2) := rfl
variable {φ} {K : Kit G τ} {g : Oracles} {C : Finset (Party G)} {η : Hooks G m} {μ : Mode G (StateT (State G) m)}
/-- A move of the game with falls is the move of the host over the kit. -/
theorem move_eq (h : Carried φ η (K.hooks g C)) (z : Stand G)
    (hμ : Hom.Carries (m' := Laws (K.live g C z.fallen)) (beneath φ (State G)) μ (K.liveMode g C z.fallen)) (x : Move G) (t : τ) :
    (φ.f (z.move η μ x) t).map (fun r => (r.1.1, r.1.2, r.2)) = K.host g C (.move x) (z, t) := by
  letI := Bad.of z.fallen
  have thr (x : Move G) : (φ.f ((fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host μ x (z.w, z.s)) t).map
      (fun r : (x.Reply × Stand G) × τ => (r.1.1, r.1.2, r.2)) = K.through g C x (z, t) := by
    have e := congrFun (hμ.answer Task.plan x z.w) (z.s, t)
    simp only [Kit.through, step, host, φ.map', on_map₂, PMF.map_comp, StateT.run]
    refine Eq.trans ?_ (congrArg (PMF.map _) e.symm)
    rw [beneath_f]
    refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
    rfl
  cases x with
  | start j k =>
    have e : (beneath φ (State G)).f (begin μ j k z.w) = begin (m := Laws (K.live g C z.fallen)) (K.liveMode g C z.fallen) j k z.w := by
      rw [begin_eq, begin_eq, Hom.bind', hμ.takes]
      exact congrArg _ (funext fun b => Hom.pure' ..)
    have e' := congrArg (PMF.map fun r : (Response G × World G) × State G × τ => (r.1.1, { z with w := r.1.2, s := r.2.1 }, r.2.2)) (congrFun e (z.s, t))
    simp only [Stand.move, φ.map', on_map₂, PMF.map_comp, Kit.host]
    refine Eq.trans ?_ (e'.trans ?_)
    · rw [beneath_f, PMF.map_comp]; rfl
    · rw [begin_eq]
      refine (congrArg _ (PMF.pure_bind _ _)).trans ((PMF.pure_map ..).trans (congrArg _ ?_))
      simp only [corrupt_of, Begins]
      split_ifs with h1 h2 h2
      exacts [(if_pos h2).symm, absurd h1 h2, absurd h2 h1, (if_neg h2).symm]
  | reply c r p => exact thr _
  | abort c => exact thr _
  | look => exact thr _
  | online x =>
    cases x with
    | sign c ts msg =>
      simp only [Stand.move, φ.map', on_map₂, PMF.map_comp, Kit.host, h.opens]
      rfl
    | _ => exact thr _
end
theorem bump_nil (C : Finset (Party G)) (s : State G) (a : OnlineRun G) : bump C s a 0 = s := by
  unfold bump
  split
  · have : (fun b : OnlineRun G => if b.own.1 = a.own.1 then { b with own := (b.own.1, b.own.2 + zeroOn C (‹KeyInfo›).committee b.party • (0 : OutputShares)) } else b) = id := by
      funext b
      simp
    rw [this, List.map_id]
  · rfl
end MoulinMajority.Adaptive.Wrap
