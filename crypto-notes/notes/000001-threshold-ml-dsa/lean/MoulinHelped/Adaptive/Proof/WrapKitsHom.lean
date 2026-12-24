import MoulinHelped.Adaptive.Proof.WrapPair
import MoulinHelped.Adaptive.Static.Proof.EndHom
/-! # A map of monads carries the steps after the commit point and the two hosts -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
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
/-- The move may send a round of four. -/
def Padded : OnlineMove G → Prop | .fastSign .. | .fastNext .. => True | _ => False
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
theorem Carried.peek (a : OnlineRun G) (s : State G) (p : PostCommit G Unit) : State.peek η' a s p = φ.f (State.peek η a s p) := by
  induction p with
  | ask x k ih => simp only [State.peek, φ.bind', h.lift, ih]
  | _ => exact (φ.pure' _).symm
theorem Carried.three (hp : ∀ a f x s, η'.pad a f x s = φ.f (η.pad a f x s)) (c : ℕ) (x : Vals) (p : PostCommit G Unit) :
    ∀ s, State.fastSettle η' c x p s = φ.f (State.fastSettle η c x p s) := by
  induction p with
  | done b => intro s; exact (φ.pure' _).symm
  | fail => intro s; exact (φ.pure' _).symm
  | send f k _ =>
    intro s
    simp only [State.fastSettle]
    rcases s.runs[c]? with _ | a
    · exact (φ.pure' _).symm
    · simp only [Option.elim, φ.map', hp]
  | ask x k ih =>
    intro s
    simp only [State.fastSettle]
    rcases s.runs[c]? with _ | a
    · exact (φ.pure' _).symm
    · simp only [Option.elim, φ.bind', h.lift, ih]
variable [Bad]
theorem Carried.enter (hw : ∀ b, η'.wideMask b = φ.f (η.wideMask b)) (e : Entry G) (s : State G) :
    State.enter η' e s = φ.f (State.enter η e s) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t <;> simp only [State.enter, φ.bind', φ.pure', φ.map', hw, h.settle]
theorem Carried.answer (x : OnlineMove G) (hp : Padded x → ∀ a f x s, η'.pad a f x s = φ.f (η.pad a f x s)) (s : State G) :
    State.answer η' x s = φ.f (State.answer η x s) := by
  cases x with
  | peek c r =>
    rw [answer_peek, answer_peek]
    split
    · rw [φ.map', h.peek]
    · exact (φ.pure' _).symm
  | fastSign c ts msg x =>
    rw [answer_brief, answer_brief]
    split
    · exact (φ.pure' _).symm
    · split
      · split_ifs
        exacts [h.three (hp trivial) .., (φ.pure' _).symm]
      · exact (φ.pure' _).symm
  | fastNext c r x =>
    rw [answer_onward, answer_onward]
    split
    · exact h.three (hp trivial) ..
    · exact (φ.pure' _).symm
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
    (he : ∀ e s, (add' e >>= fun e => State.enter η' e s) = φ.f (add e >>= fun e => State.enter η e s))
    (hp : ∀ a f x s, η'.pad a f x s = φ.f (η.pad a f x s)) (x : OnlineMove G) (y : Held G) :
    reply η' add' x y = φ.f (reply η add x y) := by
  have h₀ : Carried φ { η with wideMask := fun _ => pure 0 } { η' with wideMask := fun _ => pure 0 } := ⟨h.lift, h.before⟩
  have ans (x : OnlineMove G) (s : State G) := h.answer x (fun _ => hp) s
  cases x with
  | ora z => simp only [Wrap.reply, φ.map', ans]
  | look => simp only [Wrap.reply, φ.map', ans]
  | peek c r => simp only [Wrap.reply, φ.map', ans]
  | fastSign c ts msg x => simp only [Wrap.reply, φ.map', ans]
  | fastNext c r x => simp only [Wrap.reply, φ.map', ans]
  | next c r p =>
    simp only [Wrap.reply]
    split_ifs
    · simp only [φ.map', ans]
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
      · simp only [Option.elim, shadow, φ.map', ans]
  | sign c ts msg =>
    simp only [Wrap.reply]
    split_ifs
    · simp only [φ.map', ans]
    · rcases y.ghosts[c / 2]? with _ | e
      · exact (φ.pure' _).symm
      · simp only [Option.elim, shadow, φ.map', ans]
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
theorem answer_offline [Bad] {m : Type → Type} [Monad m] (μ : Mode G m) (o) (x : Move G) (hx : ∀ y, x = .online y → o y = μ.online y) (w : World G) :
    answer Task.plan { μ with online := o } x w = answer Task.plan μ x w := by
  have e (w : World G) (c a p) : w.settle { μ with online := o } c a p = w.settle μ c a p := by cases p <;> rfl
  cases x with
  | online y => simp only [answer, hx y rfl]
  | start j t => simp only [answer, e]
  | reply c r p => simp only [answer, e]
  | _ => rfl
variable {ρ : Rounds G m} {F : Finset (Party G)}
theorem turn_eq (h : Carried φ η (K.hooks g C)) (fresh : ∀ a, φ.f (ρ.fresh a) = fun t => (unif (Table G)).map (·, t))
    (pad : ∀ π a f x s, φ.f (ρ.pad π a f x s) = K.padAt C F π a f x s) {c : ℕ} {a : OnlineRun G} (x : Vals) (p : PostCommit G Unit) :
    ∀ s l t, s.runs[c]? = some a → (φ.f (State.fastSettle (ρ.hooks η) c x p s l) t).map (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) =
      K.turn g C false F c a x p s l t := by
  induction p with
  | done b => intro s l t _; exact (congrArg (fun q => PMF.map _ (q t)) (φ.pure' _)).trans (PMF.pure_map ..)
  | fail => intro s l t _; exact (congrArg (fun q => PMF.map _ (q t)) (φ.pure' _)).trans (PMF.pure_map ..)
  | ask z k ih =>
    intro s l t hc
    simp only [State.fastSettle, hc, Option.elim]
    show PMF.map _ (φ.f (((·, l) <$> η.lift (s.serve a z)) >>= fun r => State.fastSettle (ρ.hooks η) c x (k r.1.1) r.1.2 r.2) t) = _
    rw [φ.bind', φ.map', ← h.lift, bind_map_left]
    show PMF.map _ (((fixed g (s.serve a z)).map (·, t)).bind _) = _
    rw [@fixed_serve ⟨fun _ => False⟩, PMF.pure_map, PMF.pure_bind]
    exact ih _ _ l t ((@did_runs ⟨fun _ => False⟩ G g s a z).symm ▸ hc)
  | send f k _ =>
    intro s l t hc
    have e : φ.f ((l.lookup a.transcript).elim ((fun π => (π, l ++ [(a.transcript, π)])) <$> ρ.fresh a) fun π => pure (π, l)) t =
        (linkLaw l a.transcript).map (·, t) := by
      unfold linkLaw
      rcases l.lookup a.transcript with _ | π
      · simp only [Option.elim, φ.map', fresh, on_map₂, PMF.map_comp]; rfl
      · simp only [Option.elim, φ.pure', PMF.pure_map]; rfl
    simp only [State.fastSettle, hc, Option.elim]
    show PMF.map _ (φ.f (((ρ.hooks η).pad a f x s l) >>= fun r => pure ((r.1.2.flew c a f k r.1.1), r.2)) t) =
      ((linkLaw l a.transcript).bind (again C (false ∧ _) a.transcript)).bind fun y =>
        (if f.holds (s.last a) then K.padAt C F y.1 a f x s t else PMF.pure ((0, s), t)).map _
    rw [show again C (false = true ∧ a.party ∉ C ∧ f.holds ((s.called g a (.send f k)).last a) ∧ ¬ Used C (s.called g a (.send f k)) a.transcript)
      a.transcript = PMF.pure from funext fun y => if_neg fun e => nomatch e.1]
    refine Eq.trans ?_ (congrArg (PMF.bind · _) (PMF.bind_pure _).symm)
    simp only [Rounds.hooks, LawfulMonad.bind_assoc, φ.bind']
    show PMF.map _ (PMF.bind _ _) = _
    rw [e, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    dsimp only [comp]
    split_ifs
    · simp only [φ.map', φ.pure', pad, bind_map_left]
      exact PMF.map_comp ..
    · simp only [φ.pure', pure_bind, PMF.pure_map]
      exact PMF.pure_map ..
/-- A move of the game with falls is the move of the host over the kit. -/
theorem move_eq (h : Carried φ η (K.hooks g C)) (z : Stand G)
    (hμ : Hom.Carries (m' := Laws (K.live g C z.fallen)) (beneath φ (State G)) μ
      { K.liveMode g C z.fallen with online := fun x => (beneath φ (State G)).f (μ.online x) })
    (ho : μ.online = @State.answer (Bad.of z.fallen) G _ _ η) (fresh : ∀ a, φ.f (ρ.fresh a) = fun t => (unif (Table G)).map (·, t))
    (pad : ∀ π a f x s, φ.f (ρ.pad π a f x s) = K.padAt C z.fallen π a f x s) (x : Move G) (t : τ) :
    (φ.f (z.move η μ ρ x) t).map (fun r => (r.1.1, r.1.2, r.2)) = K.eager g C (.move x) (z, t) := by
  letI := Bad.of z.fallen
  have thr (x : Move G) (hx : ∀ y, x = .online y → ¬ Padded y) :
      (φ.f ((fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host μ x (z.w, z.s)) t).map
      (fun r : (x.Reply × Stand G) × τ => (r.1.1, r.1.2, r.2)) = K.through g C x (z, t) := by
    have e := congrFun ((answer_offline (m := Laws (K.live g C z.fallen)) _ _ x (fun y hy => funext fun u => by
      rw [ho]
      exact (congrArg (PMF.map _) (congrFun (h.answer y (fun e => (hx y hy e).elim) u.1) u.2)).symm) z.w).symm.trans
        (hμ.answer Task.plan x z.w)) (z.s, t)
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
    simp only [Stand.move, φ.map', on_map₂, PMF.map_comp, Kit.host, Kit.eager]
    refine Eq.trans ?_ (e'.trans ?_)
    · rw [beneath_f, PMF.map_comp]; rfl
    · rw [begin_eq]
      refine (congrArg _ (PMF.pure_bind _ _)).trans ((PMF.pure_map ..).trans (congrArg _ ?_))
      simp only [corrupt_of, Begins]
      split_ifs with h1 h2 h2
      exacts [(if_pos h2).symm, absurd h1 h2, absurd h2 h1, (if_neg h2).symm]
  | reply c r p => exact thr _ nofun
  | abort c => exact thr _ nofun
  | look => exact thr _ nofun
  | online x =>
    cases x with
    | sign c ts msg =>
      simp only [Stand.move, φ.map', on_map₂, PMF.map_comp, Kit.host, Kit.eager, h.opens]
      rfl
    | fastSign c ts msg x =>
      simp only [Stand.move, φ.map', on_map₂, PMF.map_comp, Kit.eager, Kit.brief, State.openFour]
      have quiet : PMF.map ((fun r : (Response G × Stand G) × τ => (r.1.1, r.1.2, r.2)) ∘ fun r : (((Response G × List (Party G × Task G × ℕ)) × State G) × Pads G) × τ =>
          ((r.1.1.1.1, { z with s := r.1.1.2, opened := z.opened ++ r.1.1.1.2, links := r.1.2 }), r.2)) (φ.f (pure (((.quiet, []), z.s), z.links)) t) =
          PMF.pure (.quiet, z, t) := by
        rw [φ.pure']
        exact (PMF.pure_map ..).trans (by simp only [comp, List.append_nil])
      rcases hc : z.s.runs[c]? with _ | a
      · exact quiet
      dsimp only [Option.elim_some]
      rcases a.result with _ | _ | pool
      · exact quiet
      · exact quiet
      dsimp only [Option.join, Option.bind, id, Option.elim_some]
      by_cases ok : Briefs a pool ts
      · rw [if_pos ok, if_pos (show _ ∧ _ from ok), ← turn_eq h fresh pad x _ _ _ t (a := a.short ts msg) (by
          have : (z.s.put c (a.left pool ts)).runs.length = z.s.runs.length := List.length_set
          exact this ▸ List.getElem?_concat_length ..), PMF.map_comp]
        show PMF.map _ (φ.f (_ >>= fun _ => pure _) t) = _
        rw [bind_pure_comp, φ.map', on_map₂, PMF.map_comp]
        rfl
      · rw [if_neg ok, if_neg (show ¬ (_ ∧ _) from ok)]; exact quiet
    | fastNext c r x =>
      simp only [Stand.move, φ.map', on_map₂, PMF.map_comp, Kit.eager, Kit.onward, answer_onward]
      have quiet : PMF.map ((fun r : (Response G × Stand G) × τ => (r.1.1, r.1.2, r.2)) ∘ fun r : ((Response G × State G) × Pads G) × τ =>
          ((r.1.1.1, { z with s := r.1.1.2, links := r.1.2 }), r.2)) (φ.f (pure ((.quiet, z.s), z.links)) t) = PMF.pure (.quiet, z, t) := by
        rw [φ.pure']
        exact PMF.pure_map ..
      rcases hc : z.s.runs[c]? with _ | a
      · exact quiet
      rcases z.s.fast.waits.lookup c with _ | k
      · exact quiet
      simp only [Option.elim_some]
      rw [← turn_eq h fresh pad x _ _ _ t (onward_get hc r), PMF.map_comp]
      rfl
    | _ => exact thr _ fun _ e => by cases e; exact id
end
theorem bump_nil (C : Finset (Party G)) (s : State G) (a : OnlineRun G) : bump C s a 0 = s := by
  unfold bump
  split
  · have : (fun b : OnlineRun G => if b.own.1 = a.own.1 then { b with own := (b.own.1, b.own.2 + zeroOn C (‹KeyInfo›).committee b.party • (0 : OutputShares)) } else b) = id := by
      funext b
      simp
    rw [this, List.map_id]
  · rfl
end MoulinHelped.Adaptive.Wrap
