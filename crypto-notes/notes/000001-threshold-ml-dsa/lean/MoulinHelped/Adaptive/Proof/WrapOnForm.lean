import MoulinHelped.Adaptive.Proof.WrapPair
/-! # A step after the commit point in closed form -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}

section lists
variable {β : Type} {q : β → Bool} {a b : β}
theorem filter_at : ∀ {l : List β} {c : ℕ}, l[c]? = some a → q a → (l.filter q)[(l.take c).countP q]? = some a
  | x :: l, 0, h, ha => by cases h; simp [ha]
  | x :: l, c + 1, h, ha => by
    have := filter_at (l := l) (c := c) h ha
    by_cases hx : q x <;> simp [hx, this]
theorem filter_set_yes : ∀ {l : List β} {c : ℕ}, l[c]? = some a → q a → q b → (l.set c b).filter q = (l.filter q).set ((l.take c).countP q) b
  | x :: l, 0, h, ha, hb => by cases h; simp [ha, hb]
  | x :: l, c + 1, h, ha, hb => by
    have := filter_set_yes (l := l) (c := c) h ha hb
    by_cases hx : q x <;> simp [hx, this]
theorem filter_set_no : ∀ {l : List β} {c : ℕ}, l[c]? = some a → ¬ q a → ¬ q b → (l.set c b).filter q = l.filter q
  | x :: l, 0, h, ha, hb => by cases h; simp [ha, hb]
  | x :: l, c + 1, h, ha, hb => by
    have := filter_set_no (l := l) (c := c) h ha hb
    by_cases hx : q x <;> simp [hx, this]
theorem set_self {l : List β} {c : ℕ} (h : l[c]? = some a) : l.set c a = l := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self hc
theorem modify_set {l : List β} {c : ℕ} (h : l[c]? = some a) (f : β → β) : l.modify c f = l.set c (f a) := by
  rw [List.modify_eq_set_getElem?, h]; rfl
theorem forall₂_at {γ : Type} {R : β → γ → Prop} {l : List β} {l' : List γ} (h : List.Forall₂ R l l') {c : ℕ} (hc : l[c]? = some a) :
    ∃ x, l'[c]? = some x ∧ R a x := by
  induction h generalizing c with
  | nil => cases hc
  | cons r _ ih => cases c with
    | zero => cases hc; exact ⟨_, rfl, r⟩
    | succ c => exact ih hc
theorem forall₂_set {γ : Type} {R : β → γ → Prop} {l : List β} {l' : List γ} (h : List.Forall₂ R l l') (c : ℕ) {x : γ} (r : R a x) :
    List.Forall₂ R (l.set c a) (l'.set c x) := by
  induction h generalizing c with
  | nil => exact .nil
  | cons r' t ih => cases c with
    | zero => exact .cons r t
    | succ c => exact .cons r' (ih c)
theorem forall₂_left {γ : Type} {R : β → γ → Prop} {l : List β} {l' : List γ} (h : List.Forall₂ R l l') (c : ℕ) (r : ∀ x, R a x) :
    List.Forall₂ R (l.set c a) l' := by
  induction h generalizing c with
  | nil => exact .nil
  | cons r' t ih => cases c with
    | zero => exact .cons (r _) t
    | succ c => exact .cons r' (ih c)
end lists

variable (K g C) (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch))
/-- The move before the step. -/
def lawOf (d : Transcript G) (no : ℕ) (t : τ) : PMF (OutputShares × τ) :=
  match p.head g with | .send f _ => K.ahead d no f.step t | _ => PMF.pure (0, t)
def bumpRun (v : OutputShares) (b : OnlineRun G) : OnlineRun G := match a.transcript.task with
  | .batch _ key _ => if b.own.1 = a.own.1 then { b with own := (b.own.1, b.own.2 + zeroOn C key.committee b.party • v) } else b
  | _ => b
def lift (v : OutputShares) : OnlineRun G → OnlineRun G := match p.head g with | .send .. => bumpRun C a v | _ => id
def fin (ρ : Response G) : OnlineRun G := match p.head g with
  | .send f k => { a with wait := some k, log := (f, body ρ) :: a.log } | .done b => a.ready b | _ => a
def say : Response G := match p.head g with | .send f _ => .sent (f.body a.own.2) | .done b => a.deposit b | _ => .quiet
def tagsOf (ρ : Response G) : List (Tag G) := match p.head g with
  | .send f _ => if a.party ∈ f.echo then [(a.party, a.transcript, (body ρ).entry)] else [] | _ => []
/-- The reply and the state after the step, where the move is v. -/
def afterO (s : State G) (c : ℕ) (v : OutputShares) : Response G × State G := let b := lift g C a p v a; let ρ := say g b p
  (ρ, { s.called g a p with runs := (s.runs.map (lift g C a p v)).set c (fin g b p ρ), tags := tagsOf g a p ρ ++ s.tags })
def none' : State G := ⟨[], [], [], [], [], 0, {}⟩
variable {K g C a p} {s : State G} {c : ℕ} {v : OutputShares} {b : OnlineRun G} {ρ : Response G}

theorem foldl_did (l : List Ask) (s : State G) : l.foldl (State.did g a) s = { s with
    stored := (l.foldl (State.did g a) none').stored ++ s.stored, reports := (l.foldl (State.did g a) none').reports ++ s.reports,
    sessions := (l.foldl (State.did g a) none').sessions ++ s.sessions } := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => rw [List.foldl_concat, List.foldl_concat, ih]; cases x <;> rfl
theorem called_form {β : Type} {p : PostCommit G β} (s : State G) : s.called g a p = { s with
    stored := (none'.called g a p).stored ++ s.stored, reports := (none'.called g a p).reports ++ s.reports,
    sessions := (none'.called g a p).sessions ++ s.sessions } := foldl_did _ s
theorem called_party {β : Type} {p : PostCommit G β} : ∀ y ∈ (none'.called g a p).stored, y.1 = a.party := by
  unfold State.called
  induction p.asks g using List.reverseRecOn with
  | nil => intro y hy; cases hy
  | append_singleton l x ih =>
    rw [List.foldl_concat]
    cases x with
    | store key share => intro y hy; rcases List.mem_cons.1 hy with rfl | hy; exacts [rfl, ih y hy]
    | _ => exact ih
theorem called_own {β : Type} {p : PostCommit G β} (o : OutputShares) : let a' : OnlineRun G := { a with own := (a.own.1, o) }
    (none'.called g a' p).reports = (none'.called g a p).reports ∧ (none'.called g a' p).sessions = (none'.called g a p).sessions ∧
      (none'.called g a' p).stored.map (fun y => (y.1, y.2.1)) = (none'.called g a p).stored.map fun y => (y.1, y.2.1) := by
  unfold State.called
  induction p.asks g using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | append_singleton l x ih =>
    simp only [List.foldl_concat]
    cases x with
    | store key share => exact ⟨ih.1, ih.2.1, congrArg₂ List.cons rfl ih.2.2⟩
    | report key => exact ⟨congrArg₂ List.cons rfl ih.1, ih.2.1, ih.2.2⟩
    | spend key A m => exact ⟨ih.1, congrArg₂ List.cons rfl ih.2.1, ih.2.2⟩
    | _ => exact ih
theorem bump_eq (s : State G) : bump C s a v = { s with runs := s.runs.map (bumpRun C a v) } := by
  unfold bump bumpRun
  rcases a.transcript.task with _ | _ | _ <;> simp only [List.map_id']
theorem bumpRun_form : ∃ o, bumpRun C a v b = { b with own := (b.own.1, o) } := by
  unfold bumpRun
  split
  · split_ifs; exacts [⟨_, rfl⟩, ⟨b.own.2, rfl⟩]
  · exact ⟨b.own.2, rfl⟩
theorem lift_form : ∃ o, lift g C a p v b = { b with own := (b.own.1, o) } := by
  unfold lift
  rcases p.head g with _ | _ | _ | _
  exacts [⟨b.own.2, rfl⟩, ⟨b.own.2, rfl⟩, bumpRun_form, ⟨b.own.2, rfl⟩]
theorem given_eq (h : s.runs[c]? = some a) : given g s c a p ρ =
    { s.called g a p with runs := s.runs.set c (fin g a p ρ), tags := tagsOf g a p ρ ++ s.tags } := by
  have e := @called_runs ⟨fun _ => False⟩ G _ g s a p
  have e' : (s.called g a p).tags = s.tags := by rw [called_form]
  unfold given fin tagsOf
  rcases p.head g with b | _ | ⟨f, k⟩ | ⟨x, k⟩
  · simp only [e, modify_set h, List.nil_append, ← e']
  · simp only [set_self h, List.nil_append]; rw [← e', ← e]
  · simp only [Run.send, e, e']
    split_ifs <;> rfl
  · simp only [set_self h, List.nil_append]; rw [← e', ← e]
theorem ends_say : (s.ends g c a p).1 = say g a p := by
  unfold State.ends say
  rcases p.head g with b | _ | ⟨f, k⟩ | ⟨x, k⟩ <;> rfl
theorem settle_kit (t : τ) : ∀ s : State G, s.runs[c]? = some a → State.settle (K.hooks g C) c p s t =
    (lawOf K g p a.transcript a.own.1 t).map fun r => (afterO g C a p s c r.1, r.2) := by
  induction p with
  | done b =>
    intro s h
    simp only [lawOf, afterO, lift, fin, say, tagsOf, PartySteps.head, PMF.pure_map, List.map_id, id, ← modify_set h (·.ready b),
      State.settle, h, Option.elim]
    rfl
  | fail =>
    intro s h
    simp only [lawOf, afterO, lift, fin, say, tagsOf, PartySteps.head, PMF.pure_map, List.map_id, id, set_self h]
    rfl
  | send f k _ =>
    intro s h
    simp only [State.settle, h, Option.elim]
    show ((K.ahead a.transcript a.own.1 f.step t).map _).bind _ = _
    rw [PMF.bind_map]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨o, ho⟩ := bumpRun_form (C := C) (a := a) (v := r.1) (b := a)
    simp only [Function.comp, bump_eq, List.getElem?_map, h, Option.map_some, Option.getD_some, afterO, lift, fin, say, tagsOf, PartySteps.head, Run.send,
      body, ho]
    split_ifs <;> rfl
  | ask x k ih =>
    intro s h
    simp only [State.settle, h, Option.elim]
    show ((fixed g (s.serve a x)).map _).bind _ = _
    rw [@fixed_serve ⟨fun _ => False⟩, PMF.pure_map, PMF.pure_bind]
    have e := @did_runs ⟨fun _ => False⟩ G g s a x
    refine (ih _ _ (e ▸ h)).trans ?_
    have e' : (s.did g a x).tags = s.tags := by cases x <;> rfl
    simp only [afterO, e, e']
    rfl
end MoulinHelped.Adaptive.Wrap
