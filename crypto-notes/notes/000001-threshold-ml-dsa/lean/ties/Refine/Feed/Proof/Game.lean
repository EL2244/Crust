import Refine.Feed.Proof.Law
import Common.Threshold.Abort
/-! # A scheme with other machines has the same game, if the steps are near -/
noncomputable section
namespace Refine.Feed
open Common Common.Threshold Common.Channels Classical Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {c : Code S}

/-! ## Logs and models -/
def backEvent : Event c.scheme → Event S
  | .step i n x o l => .step i n x o l
  | .corrupt i => .corrupt i
def backLog (w : Log c.scheme) : Log S := ⟨w.pub, w.events.map backEvent⟩
/-- The model M, read on the logs of the scheme with other machines. -/
def modelWith (c : Code S) (M : Model S) : Model c.scheme where
  tolerates := M.tolerates
  corruptible w := M.corruptible (backLog w)
  mobile := M.mobile
  allows w := M.allows (backLog w)
theorem modelWith_static (f) : modelWith c (.static f) = .static f := rfl
theorem modelWith_adaptive (f) : modelWith c (.adaptive f) = .adaptive f := rfl

theorem backEvent_inj : Injective (backEvent (S := S) (c := c)) := by
  rintro (_ | _) (_ | _) e <;> simp only [backEvent, Event.step.injEq, Event.corrupt.injEq, reduceCtorEq] at e
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e; rfl
  · rw [e]
theorem mem_back (w : Log c.scheme) (e) : backEvent e ∈ (backLog w).events ↔ e ∈ w.events :=
  List.mem_map_of_injective backEvent_inj
variable (w : Log c.scheme) (M : Model S)
theorem corrupt_back : (backLog w).Corrupt = w.Corrupt := funext fun i => propext (mem_back w (.corrupt i))
theorem started_back : (backLog w).Started = w.Started := by
  funext i n t; exact propext (exists₂_congr fun o l => mem_back w (.step i n (.inl t) o l))
theorem noted_back : (backLog w).Noted = w.Noted := by
  funext i n y; exact propext (exists₃_congr fun x o l => and_congr_left' (mem_back w (.step i n x o l)))
theorem party_back : (backLog w).Party = w.Party := rfl
theorem honest_back : M.Honest (backLog w) = (modelWith c M).Honest w := by
  funext a d; simp only [Model.Honest, party_back, corrupt_back, noted_back]; rfl
theorem enough_back : M.Enough (backLog w) = (modelWith c M).Enough w := by
  funext a P; simp only [Model.Enough, honest_back]
theorem agreed_back : M.Agreed (backLog w) = (modelWith c M).Agreed w := by
  funext s a d; simp only [Model.Agreed, enough_back, party_back, started_back]
theorem released_back : (backLog w).Released = w.Released := by
  funext y d r; simp only [Log.Released, party_back, started_back, noted_back]
theorem answered_back : (backLog w).Answered = w.Answered := by funext d r; simp only [Log.Answered, released_back]
theorem approved_back : (backLog w).Approved = w.Approved := by
  funext d r; simp only [Log.Approved, party_back, started_back]
theorem echoed_back : (backLog w).Echoed = w.Echoed := by funext d r; simp only [Log.Echoed, party_back, noted_back]
theorem reach_back (s a b) : M.Reach (backLog w) s a b ↔ (modelWith c M).Reach w s a b := by
  constructor <;> intro r <;> induction r with
  | first => exact .first
  | next _ h ih => exact .next ih (by first | rwa [← agreed_back] | rwa [agreed_back])
theorem line_back (s a b) : M.Line (backLog w) s a b ↔ (modelWith c M).Line w s a b := by
  constructor <;> intro r
  · induction r with
    | first => exact .first
    | next _ h m p ih => exact .next ih (by rwa [← agreed_back]) m (by simpa only [party_back, started_back, noted_back] using p)
  · induction r with
    | first => exact .first
    | next _ h m p ih => exact .next ih (by rwa [agreed_back]) m (by simpa only [party_back, started_back, noted_back] using p)
theorem protects_back : M.Protects (backLog w) = (modelWith c M).Protects w := by
  funext s a
  simp only [Model.Protects, Log.Born, Model.Fit, party_back, started_back, noted_back, reach_back, honest_back]; rfl
theorem new_back : M.New (backLog w) = (modelWith c M).New w := by
  funext d x l f
  simp only [Model.New, Model.Trivial, line_back, enough_back, honest_back, answered_back, echoed_back]

/-! ## Programs on the oracles, up to a relation on the results -/
section Both
variable {β α' β' : Type} {E : Env O RO}
def Both (E : Env O RO) (Rel : α → α' → Prop) (p : Prog O RO α) (p' : Prog O RO α') : Prop :=
  ∀ t, Lifted (fun r r' => Rel r.1 r'.1 ∧ r.2 = r'.2) (lawWith E.answer p t) (lawWith E.answer p' t)
variable {Rel : α → α' → Prop} {Rel' : β → β' → Prop} {p : Prog O RO α} {p' : Prog O RO α'}
theorem Both.pure {a a'} (e : Rel a a') : Both E Rel (pure a) (pure a') := fun _ => .pure ⟨e, rfl⟩
theorem Both.refl (p : Prog O RO α) : Both E Eq p p := fun _ => (Lifted.refl _).mono fun _ _ r => r ▸ ⟨rfl, rfl⟩
theorem Both.bind {f : α → Prog O RO β} {f' : α' → Prog O RO β'} (e : Both E Rel p p')
    (e' : ∀ a a', Rel a a' → Both E Rel' (f a) (f' a')) : Both E Rel' (p >>= f) (p' >>= f') := fun t => by
  rw [lawWith_seq, lawWith_seq]
  refine (e t).bind ?_
  rintro ⟨a, t⟩ ⟨a', _⟩ ⟨r, rfl⟩
  exact e' a a' r t
theorem Both.right (p : Prog O RO α) {f : α → Prog O RO β} {f' : α → Prog O RO β'} (e' : ∀ a, Both E Rel' (f a) (f' a)) :
    Both E Rel' (p >>= f) (p >>= f') := (refl p).bind fun a _ r => r ▸ e' a
theorem Both.law {q q' : Prog O RO α} (e : Both E Eq q q') : E.law q = E.law q' :=
  congrArg E.start.bind (funext fun t => e t α _ _ fun _ _ r => congrArg PMF.pure r.1)
end Both

/-! ## The game -/
/-- How a step reaches the oracles. -/
def oracle (S : Scheme τ O RO) (z : O) : Prog (O ⊕ S.Ask) (Two RO S.Ans) (RO z) := .ask (.inl z) .ret
theorem link_eq (bad : τ.Id → Prop) (i : τ.Id) : c.scheme.link bad i = S.link bad i := by
  funext x z; cases x <;> rfl
/-- The relation Rel on the states of each machine holds at first, and each step keeps it and gives the same output and notes. -/
structure Follows (E : Env O RO) (c : Code S) (Rel : τ.Id → S.State → c.State → Prop) : Prop where
  first : ∀ i s, Rel i s (c.first i s)
  step : ∀ i n x r s s', Rel i s s' →
    Near E (oracle S) (fun y y' => y.1 = y'.1 ∧ Rel i y.2 y'.2) (S.step i n x r s) (c.step i n x r s')
/-- The premise can be met: each scheme follows itself. -/
theorem Follows.self (E : Env O RO) (S : Scheme τ O RO) : Follows E (⟨S.State, fun _ s => s, S.step⟩ : Code S) fun _ => Eq :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ _ e => e ▸ (Near.refl _).mono fun _ _ r => r ▸ ⟨rfl, rfl⟩⟩
/-- The states of the two games. -/
structure Linked (Rel : τ.Id → S.State → c.State → Prop) (g : Config S) (g' : Config c.scheme) : Prop where
  log : g.log = backLog g'.log
  state : ∀ i, Rel i (g.state i) (g'.state i)
  shared : g.shared = g'.shared
variable {M} {E : Env O RO} {Rel : τ.Id → S.State → c.State → Prop} (h : Follows E c Rel) (still : ∀ w i, ¬ M.corruptible w i)
include h still
theorem answer_both (x : Move c.scheme) {g : Config S} {g' : Config c.scheme} (e : Linked Rel g g') :
    Both E (fun r r' => r.1 = r'.1 ∧ Linked Rel r.2 r'.2) ((c.pass x).serve M.answer g) ((modelWith c M).answer x g') := by
  obtain ⟨w, st, z⟩ := g
  obtain ⟨w', st', z'⟩ := g'
  obtain ⟨rfl, hs, rfl⟩ : w = backLog w' ∧ (∀ i, Rel i (st i) (st' i)) ∧ z = z' := ⟨e.log, e.state, e.shared⟩
  cases x with
  | oracle x =>
    rw [Code.pass, serve_call]
    exact Both.right (call x) fun _ => .pure ⟨rfl, e⟩
  | corrupt i =>
    rw [Code.pass, serve_map, serve_call, Model.answer, Model.answer, if_neg fun k => still _ _ k.1, if_neg fun k => still _ _ k.1]
    exact .pure ⟨rfl, e⟩
  | ideal d x =>
    rw [Code.pass, serve_call]
    simp only [Model.answer, corrupt_back]
    split_ifs
    · exact Both.right (S.ideal w'.Corrupt d x z) fun _ => .pure ⟨rfl, rfl, hs, rfl⟩
    · exact .pure ⟨rfl, e⟩
  | step i n x =>
    rw [Code.pass, serve_call]
    simp only [Model.answer, corrupt_back, started_back]
    by_cases k : ¬ w'.Corrupt i ∧ M.allows (backLog w') i n x ∧ (x.isLeft → ∀ t, ¬ w'.Started i n t)
    · rw [if_pos k, if_pos (by exact k), link_eq]
      refine Both.right (sample S.coins) fun r => Both.bind
        (Rel := fun y y' => (y.1.1 = y'.1.1 ∧ Rel i y.1.2 y'.1.2) ∧ y.2 = y'.2)
        (fun t => (h.step i n x r _ _ (hs i) _ (S.link w'.Corrupt i) (fun _ _ => rfl) z t).mono
          fun _ _ a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩) ?_
      rintro ⟨⟨y, s⟩, u⟩ ⟨⟨_, s'⟩, _⟩ ⟨⟨rfl, a⟩, rfl⟩
      refine .pure ⟨rfl, rfl, fun j => ?_, rfl⟩
      by_cases ij : j = i
      · subst ij; simpa only [update_self] using a
      · simpa only [update_of_ne ij] using hs j
    · rw [if_neg k, if_neg (by exact k)]; exact .pure ⟨rfl, e⟩
theorem serve_both (p : Prog (Move c.scheme) Move.Reply α) {g : Config S} {g' : Config c.scheme} (e : Linked Rel g g') :
    Both E (fun r r' => r.1 = r'.1 ∧ Linked Rel r.2 r'.2) ((p.via c.pass).serve M.answer g) (p.serve (modelWith c M).answer g') := by
  induction p using Prog.induction_do generalizing g g' with
  | hp a => exact .pure ⟨rfl, e⟩
  | hs β l k ih => exact Both.right (sample l) fun b => ih b e
  | hc x k ih =>
    rw [via_bind, via_call, serve_seq, serve_seq, serve_call]
    refine (answer_both h still x e).bind ?_
    rintro ⟨a, g⟩ ⟨_, g'⟩ ⟨rfl, e⟩
    exact ih a e
/-- **The game on other machines.** Goals that agree on linked states are reached with one chance. -/
theorem adv_eq (C : Finset τ.Id) {win : Goal S α} {win' : Goal c.scheme α}
    (hw : ∀ a g g', Linked Rel g g' → win a g = win' a g') (A : Adversary c.scheme α) :
    (modelWith c M).adv E C win' A = M.adv E C win (c.relay A) := by
  refine congrArg (fun μ : PMF Prop => (μ True).toReal) (Both.law ?_).symm
  refine Both.bind (Rel := fun r r' => r.1 = r'.1 ∧ Linked Rel r.2 r'.2) ?_ ?_
  · rw [Model.play, Model.play]
    show Both E _ _ ((_ <$> S.setup) >>= _)
    rw [bind_map_left]
    refine Both.right S.setup ?_
    rintro ⟨pub, st, z⟩
    have : (fun i => (if i ∈ C then some (st i) else none).map (c.first i)) =
        fun i => if i ∈ C then some (c.first i (st i)) else none := by funext i; split_ifs <;> rfl
    simp only [Code.relay, this]
    exact serve_both h still _ ⟨congrArg (Log.mk pub) (List.map_map (g := backEvent) (f := .corrupt)).symm, fun i => h.first i _, rfl⟩
  · rintro ⟨a, g⟩ ⟨_, g'⟩ ⟨rfl, e⟩
    show Both E _ (win a g) (win' a g')
    rw [hw a g g' e]; exact .refl _
theorem forged_eq (C : Finset τ.Id) (l) {P : Log S → Forgery τ → Prop} {P'} (hP : ∀ w, P (backLog w) = P' w) (A) :
    (modelWith c M).adv E C ((modelWith c M).forged l P') A = M.adv E C (M.forged l P) (c.relay A) :=
  adv_eq h still C (fun f g g' e => by simp only [Model.forged, Model.valid, e.log, protects_back, hP]; rfl) A
theorem unapproved_eq (C : Finset τ.Id) (l) (A) :
    (modelWith c M).adv E C ((modelWith c M).unapproved l) A = M.adv E C (M.unapproved l) (c.relay A) :=
  forged_eq h still C l (fun w => by rw [new_back, approved_back]) A
theorem unanswered_eq (C : Finset τ.Id) (l) (A) :
    (modelWith c M).adv E C ((modelWith c M).unanswered l) A = M.adv E C (M.unanswered l) (c.relay A) :=
  forged_eq h still C l (fun w => by rw [new_back, answered_back]) A
theorem unreleased_eq (C : Finset τ.Id) (l) (A) :
    (modelWith c M).adv E C ((modelWith c M).unreleased l) A = M.adv E C (M.unreleased l) (c.relay A) :=
  forged_eq h still C l (fun w => by simp only [new_back, released_back]) A
theorem delivered_eq (C : Finset τ.Id) (A) :
    (modelWith c M).adv E C (modelWith c M).delivered A = M.adv E C M.delivered (c.relay A) :=
  adv_eq h still C (fun ⟨p, r⟩ g g' e => by
    have notes : (backLog g'.log).notes = g'.log.notes := by
      funext i n; simp only [Log.notes, backLog, List.flatMap_map]; congr 1; funext x; cases x <;> rfl
    have clean : (backLog g'.log).Clean = g'.log.Clean := by funext x; simp only [Log.Clean, party_back, corrupt_back]
    have serves : (backLog g'.log).Serves r = g'.log.Serves r := by
      funext x; simp only [Log.Serves, Log.Holds, started_back, noted_back, party_back, approved_back, echoed_back]; rfl
    have ready : (backLog g'.log).Ready true r = g'.log.Ready true r := by unfold Log.Ready; rw [clean, serves]
    have fits : M.Fitting (backLog g'.log) = (modelWith c M).Fitting g'.log := by funext x; unfold Model.Fitting; rw [clean]; rfl
    have live : M.Live (backLog g'.log) true p r = (modelWith c M).Live g'.log true p r := by
      simp only [Model.Live, corrupt_back, started_back, ready, fits, protects_back, line_back]
    have signed : (backLog g'.log).signed p r = g'.log.signed p r := by
      simp only [Log.signed, notes]; congr 2
    simp only [Model.delivered, e.log, live, signed]) A
omit h still in
/-- Each adversary against S is a relay, if the first state of the code shows that of S. -/
theorem relay_onto (back : c.State → S.State) (hb : ∀ i s, back (c.first i s) = s) (B : Adversary S α) : ∃ A, c.relay A = B := by
  let undo : (x : Move S) → Prog (Move c.scheme) Move.Reply x.Reply
    | .oracle x => call (Q := Move c.scheme) (R := Move.Reply) (.oracle x)
    | .step i run x => call (Q := Move c.scheme) (R := Move.Reply) (.step i run x)
    | .corrupt i => Option.map back <$> call (Q := Move c.scheme) (R := Move.Reply) (.corrupt i)
    | .ideal i x => call (Q := Move c.scheme) (R := Move.Reply) (.ideal i x)
  have both (i) (s : Option S.State) : (s.map (c.first i)).map back = s := by cases s <;> simp [hb]
  refine ⟨fun v => (B (v.1, fun i => (v.2 i).map back)).via undo, funext fun v => ?_⟩
  simp only [Code.relay, both]
  induction B v with
  | ret => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    cases x with
    | corrupt i => exact congrArg (Prog.ask _) (funext fun r => (ih _).trans (congrArg k (both i r)))
    | _ => exact congrArg (Prog.ask _) (funext ih)
omit h still in
/-- The relay makes no more calls of a kind than the adversary. -/
theorem calls_relay {o : Move c.scheme → Bool} {o' : Move S → Bool} (e₁ : ∀ x, o' (.oracle x) = o (.oracle x))
    (e₂ : ∀ i n x, o' (.step i n x) = o (.step i n x)) (e₃ : ∀ i, o' (.corrupt i) = o (.corrupt i))
    (e₄ : ∀ i x, o' (.ideal i x) = o (.ideal i x)) (p : Prog (Move c.scheme) Move.Reply α) :
    (∀ n, p.Calls o n → (p.via c.pass).Calls o' n) ∧ ∀ n, Law.Calls o p n → Law.Calls o' (p.via c.pass) n := by
  induction p with
  | ret => exact ⟨fun _ h => h, fun _ h => h⟩
  | draw d k ih => exact ⟨fun n h b => (ih b).1 n (h b), fun n h b hb => (ih b).2 n (h b hb)⟩
  | ask x k ih =>
    cases x
    exacts [⟨fun n h => ⟨e₁ _ ▸ h.1, fun r => e₁ _ ▸ (ih _).1 _ (h.2 _)⟩, fun n h => ⟨e₁ _ ▸ h.1, fun r => e₁ _ ▸ (ih _).2 _ (h.2 _)⟩⟩,
      ⟨fun n h => ⟨e₂ .. ▸ h.1, fun r => e₂ .. ▸ (ih _).1 _ (h.2 _)⟩, fun n h => ⟨e₂ .. ▸ h.1, fun r => e₂ .. ▸ (ih _).2 _ (h.2 _)⟩⟩,
      ⟨fun n h => ⟨e₃ _ ▸ h.1, fun r => e₃ _ ▸ (ih _).1 _ (h.2 _)⟩, fun n h => ⟨e₃ _ ▸ h.1, fun r => e₃ _ ▸ (ih _).2 _ (h.2 _)⟩⟩,
      ⟨fun n h => ⟨e₄ .. ▸ h.1, fun r => e₄ .. ▸ (ih _).1 _ (h.2 _)⟩, fun n h => ⟨e₄ .. ▸ h.1, fun r => e₄ .. ▸ (ih _).2 _ (h.2 _)⟩⟩]
omit still in
/-- The static model on both sides. -/
theorem static_eq (f : Committee τ → ℕ) (C : Finset τ.Id) (l) (A : Adversary c.scheme (Forgery τ)) :
    (Model.static f : Model c.scheme).adv E C ((Model.static f).unapproved l) A =
      (Model.static f : Model S).adv E C ((Model.static f).unapproved l) (c.relay A) :=
  unapproved_eq (M := .static f) h (fun _ _ k => k) C l A
omit h still in
/-- For a protocol over the board it is enough that the protocol's steps are near. -/
theorem Follows.onBoard [LinearOrder τ.Id] {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {State : Type} {first step}
    {Rel : τ.Id → P.State → State → Prop} (h₀ : ∀ i s, Rel i s (first i s))
    (h₁ : ∀ i n x r s s', Rel i s s' → Near E (fun z => .ask (.inl (.inl z)) .ret)
      (fun y y' => y.1 = y'.1 ∧ Rel i y.2 y'.2) (P.step i n x r s) (step i n x r s')) :
    Follows E (Code.onBoard P State first step) Rel :=
  ⟨h₀, fun i n x r s s' e => (h₁ i n x r s s' e).via P.route fun _ => rfl⟩
omit h still in
/-- The same under the compiler to real messages. -/
theorem Follows.onWire [LinearOrder τ.Id] {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ} {State : Type} {first step}
    {Rel : τ.Id → P.State → State → Prop} (h₀ : ∀ i s, Rel i s (first i s))
    (h₁ : ∀ i n x r s s', Rel i s s' → Near E (fun z => .ask (.inl (.inl z)) .ret)
      (fun y y' => y.1 = y'.1 ∧ Rel i y.2 y'.2) (P.step i n x r s) (step i n x r s')) :
    Follows E (Code.onWire P Γ State first step) fun i s s' => Rel i s.1 s'.1 ∧ s.2 = s'.2 := by
  refine ⟨fun i s => ⟨h₀ i s.1, rfl⟩, ?_⟩
  rintro i n x r ⟨s, l⟩ ⟨s', _⟩ ⟨e, rfl⟩
  have same (ok e) : Protocol.inStep
      { P with State := State, setup := (fun r => (r.1, fun i => first i (r.2.1 i), r.2.2)) <$> P.setup, step := step } Γ
      (fun x => call x) ok e = P.inStep Γ (fun x => call x) ok e := by
    funext y t; rcases y with (y | y) | y <;> rfl
  refine Near.right _ fun ⟨ok, l⟩ => ?_
  dsimp only
  rw [same]
  refine ((h₁ i n _ r s s' e).serve (P.inStep Γ (fun x => call x) ok _) (ora' := oracle (Real P Γ))
    (fun _ _ => rfl) []).bind ?_
  rintro ⟨⟨y, s⟩, acts⟩ ⟨⟨_, s'⟩, _⟩ ⟨⟨rfl, e⟩, rfl⟩
  exact Near.right _ fun _ => .pure ⟨rfl, e, rfl⟩
end Refine.Feed
