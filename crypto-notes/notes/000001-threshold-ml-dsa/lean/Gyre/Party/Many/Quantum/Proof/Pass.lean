import Gyre.Party.Many.Quantum.Statement.Translator
import Gyre.Party.Many.Proof.Count
import Gyre.Party.Quantum.Proof.Pass
/-! # The rules pass through the translator on a fixed private table -/
noncomputable section
namespace Gyre.Party.Many.Lifted
open Common Classical Finset Prog
open Gyre.Engine (Setup)
open Gyre.Keyed (Nil)
open Gyre.Records (Public)
open Gyre.Party.Bridge (Costs digestOf parsed overlay)
open Gyre.Party.Lifted (costs_spends costs_via calls_of_own law_aside run_map fits_map)
variable {p : Setup} {κ : Fixed} {K : ℕ} {wide : Bool} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {α β σ : Type}

theorem SendsBy.calls {w} {P : Prog (Move p) Move.Reply α} {a F} (h : SendsBy w P a F) :
    Law.Calls (fun y => !(y matches .hash _)) P a := by
  induction P generalizing a F with
  | ret => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    cases x
    case hash => exact ⟨Nat.zero_le _, fun r => ih r (h r)⟩
    case deliver => exact ⟨h.1, fun r => ih r (h.2.2 r)⟩
    all_goals exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Sends.calls {P : Prog (Move p) Move.Reply α} {a F G} (h : Sends P a F G) :
    Law.Calls (fun y => !(y matches .hash _)) P a := h.1.calls
theorem own_sendsBy {Q' : Type} {R' : Q' → Type} {c : Q' → Bool} {h : (x : Move p) → σ → Prog Q' R' (x.Reply × σ)} {I : σ → Prop} {w} {cH cD cO : ℕ}
    (hh : ∀ x s, isHash x = false → I s → Costs (fun y => (c y).toNat) (h x s) (weighBy w cH cD cO x) fun r => I r.2)
    (P : Prog (Move p) Move.Reply α) : ∀ (a F n : ℕ) (s : σ), I s → SendsBy w P a F → cD * F + cO * a ≤ n → Law.Own isHash c h P s n := by
  induction P with
  | ret => exact fun _ _ _ _ _ _ _ => trivial
  | draw q k ih => exact fun a F n s hs u l b hb => ih b a F n s hs (u b hb) l
  | ask x k ih =>
    intro a F n s hs u l
    cases x
    case hash y => exact fun r => ih r a F n s hs (u r) l
    case deliver m b =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le u.2.1
      refine costs_spends (hh _ s rfl hs) (by simp only [weighBy]; nlinarith) fun r t hr e => ih r.1 _ _ t r.2 hr (u.2.2 _) ?_
      have := Nat.mul_le_mul_left cO (Nat.sub_le a 1)
      simp only [weighBy, Nat.add_sub_cancel_left, Nat.mul_add] at *; omega
    all_goals
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le u.1
      refine costs_spends (hh _ s rfl hs) (by simp only [weighBy]; nlinarith) fun r t hr e => ih r.1 _ _ t r.2 hr (u.2 _) ?_
      simp only [weighBy, Nat.add_sub_cancel_left, Nat.mul_add] at *; omega
theorem own_sends {Q' : Type} {R' : Q' → Type} {c : Q' → Bool} {h : (x : Move p) → σ → Prog Q' R' (x.Reply × σ)} {I : σ → Prop} {cH cD cO : ℕ}
    (hh : ∀ x s, isHash x = false → I s → Costs (fun y => (c y).toNat) (h x s) (weigh cH cD cO x) fun r => I r.2)
    (P : Prog (Move p) Move.Reply α) (a F n : ℕ) {G : ℕ} (s : σ) (hs : I s) (u : Sends P a F G) (l : cD * F + cO * a ≤ n) : Law.Own isHash c h P s n :=
  own_sendsBy (cH := cH) (fun x s hx hs => (hh x s hx hs).mono (by cases x <;> exact le_rfl) fun _ h => h) P a F n s hs u.1 l
/-- A move costs the translator at most this many moves of its own, by frames. -/
theorem sc_frames (keys : Public p.N (primitives p κ K)) (x : Move p) (s : Desk p) (hs : DeskOK s) : Costs (wMoves p κ K).w (answerM κ K wide H E Ends keys x s)
    (weighBy (fun b => parsed b.length b) 0 (frameCost (wMoves p κ K) + 128 * 1) (moveCost (wMoves p κ K)) x) fun r => DeskOK r.2 :=
  sc_answerBy (W := wMoves p κ K) κ K wide H E Ends (fun n last b => sc_framesT κ K wide H E Ends
    (cost := fun fuel b => (frameCost (wMoves p κ K) + 128 * (wMoves p κ K).cB) * parsed fuel b) (pays_frames κ K rfl) _ n last b) keys x s hs
theorem le_moves {a G : ℕ} : (frameCost (wMoves p κ K) + 128 * 1) * G + moveCost (wMoves p κ K) * a ≤ movesOf a G := by
  simp only [frameCost, moveCost, wMoves, movesOf]; omega
theorem good_empty : DeskOK (Desk.empty : Desk p) := fun _ h => by cases h
theorem answerQ_move {keys : Public p.N (primitives p κ K)} {x} (hx : isHash x = false) (s) :
    answerQ κ K wide H E Ends keys x s = answerM κ K wide H E Ends keys x s := by cases x <;> first | rfl | cases hx
/-- A call of the hash reads one private value and at most one typed value. -/
theorem hash_shape (y : Label × Input) (s : Desk p) : ∃ f : y.1.Out → Prog (Calls p κ K) (Replies p κ K) y.1.Out,
    (∀ r, (∃ v, f r = pure v) ∨ ∃ (x : Records.Typed.In p (primitives p κ K)) (m : x.Out → y.1.Out), f r = m <$> call (R := Replies p κ K) (.inl x)) ∧
    hashB κ K wide (y.1, y.2.1) s = (·, s) <$> (call (R := Inner p κ K) (.inr y) >>= fun r => (f r).via fun x => call (R := Inner p κ K) (.inl x)) := by
  unfold hashB fresh
  rw [dif_pos y.2.2]
  rcases e : disclosed s y.1 y.2.1 with _ | k
  · rcases e' : decode (p := p) κ K wide (y.1, y.2.1) with _ | x
    · exact ⟨pure, fun r => .inl ⟨r, rfl⟩, congrArg (Prog.ask _) (funext fun r => by
        show (_ : Tr p κ K _) s = _; simp only [e, e']; rfl)⟩
    · exact ⟨fun r => (lift κ K x y.1 · r) <$> call (R := Replies p κ K) (.inl x), fun r => .inr ⟨x, _, rfl⟩, congrArg (Prog.ask _) (funext fun r => by
        show (_ : Tr p κ K _) s = _; simp only [e, e']; rfl)⟩
  · exact ⟨fun r => pure (overlay y.1 k r), fun r => .inl ⟨_, rfl⟩, congrArg (Prog.ask _) (funext fun r => by
      show (_ : Tr p κ K _) s = _; simp only [e]; rfl)⟩
variable (κ K wide H E Ends) in
/-- The translator on the table `g` as a relay. -/
abbrev relayT (g : Table) (keys : Public p.N (primitives p κ K)) : Relay (Move.Reply (p := p)) (Replies p κ K) :=
  ⟨Desk p, Empty, Nil, fun e => e.elim, .empty, fun x s => (answerQ κ K wide H E Ends keys x s).via fun
    | .inl y => call (R := Two (Replies p κ K) Nil) (.inl y) | .inr y => pure (g y)⟩
theorem relayT_run (g) (keys : Public p.N (primitives p κ K)) (𝒜 : Adversary p) : translatorOn κ K wide H E Ends g 𝒜 keys =
    (fun y => (digestOf y.1, y.2)) <$> (relayT κ K wide H E Ends g keys).run (𝒜 (keysOf κ K keys)) := by
  rw [Relay.run, aside]
  erw [Gyre.Keyed.Typed.Lifted.aside_empty]
  rw [translatorOn, via_map, ← via_serve, via_via, Functor.map_map]
  congr 2; funext x; rcases x with x | x <;> rfl
theorem relayT_point (g) (keys : Public p.N (primitives p κ K)) :
    Law.Pointwise isHash (Sum.elim Sum.isLeft fun _ => true) 1 (relayT κ K wide H E Ends g keys).answer := by
  intro x s hx
  cases x
  case hash y =>
    obtain ⟨f, a, e⟩ := hash_shape (κ := κ) (K := K) (wide := wide) y s
    refine ⟨(f (g y)).via fun x => call (R := Two (Replies p κ K) Nil) (.inl x), ?_, ?_⟩
    · rcases a (g y) with ⟨v, a⟩ | ⟨x, m, a⟩ <;> rw [a]
      exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
    · show (hashB κ K wide (y.1, y.2.1) s).via _ = _
      rw [e, via_map, via_bind, via_call, pure_bind, via_via]; rfl
  all_goals cases hx
theorem le_own {u m a F : ℕ} (hu : u ≤ 2 ^ 23 + 32 * p.N) (hm : m ≤ 2 ^ 23 + 32 * p.N) : u * F + m * a ≤ own p a F := by
  unfold own callsOf
  nlinarith [Nat.mul_le_mul_right F hu, Nat.mul_le_mul_right a hm]
theorem own_wOwn {a F : ℕ} : unitCost (wOwn p κ K) * F + moveCost (wOwn p κ K) * a ≤ own p a F :=
  le_own (by simp only [unitCost, frameCost, wOwn]; omega) (by simp only [moveCost, wOwn]; omega)
theorem relayT_own (g) (keys : Public p.N (primitives p κ K)) {P : Prog (Move p) Move.Reply α} {a F G} (h : Sends P a F G) :
    Law.Own isHash (Sum.elim Sum.isLeft fun _ => false) (relayT κ K wide H E Ends g keys).answer P .empty (own p a F) := by
  refine own_sends (I := DeskOK) (cH := (wOwn p κ K).cI) (fun x s hx hs => ?_) P a F _ _ good_empty h (own_wOwn (κ := κ) (K := K))
  show Costs _ ((answerQ κ K wide H E Ends keys x s).via _) _ _
  rw [answerQ_move hx]
  refine costs_via (fun y => ?_) (sc_answerM (W := wOwn p κ K) κ K wide H E Ends keys x s hs)
  rcases y with y | y
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem relayT_moves (g) (keys : Public p.N (primitives p κ K)) {P : Prog (Move p) Move.Reply α} {a F G} (h : Sends P a F G) :
    Law.Own isHash (Sum.elim Sum.isRight fun _ => false) (relayT κ K wide H E Ends g keys).answer P .empty (movesOf a G) := by
  refine own_sendsBy (I := DeskOK) (cH := 0) (fun x s hx hs => ?_) P a G _ _ good_empty h.2 (le_moves (p := p) (κ := κ) (K := K))
  show Costs _ ((answerQ κ K wide H E Ends keys x s).via _) _ _
  rw [answerQ_move hx]
  refine costs_via (fun y => ?_) (sc_frames keys x s hs)
  rcases y with y | y
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem reads : Reads := by
  refine fun wide p κ K H E Ends pub => ⟨fun x s hx => ?_, fun α P a F G h => own_sends (I := DeskOK) (cH := (wPrivate p κ K).cI) (fun x s hx hs => ?_) P a F _ _
    good_empty h (le_own (u := unitCost (wPrivate p κ K)) (m := moveCost (wPrivate p κ K)) ?_ ?_)⟩
  · cases x
    case hash y =>
      obtain ⟨f, a, e⟩ := hash_shape (κ := κ) (K := K) (wide := wide) y s
      refine ⟨call (R := Inner p κ K) (.inr y) >>= fun r => (f r).via fun x => call (R := Inner p κ K) (.inl x), ⟨rfl, two_pos, fun r => ?_⟩,
        ⟨Nat.zero_le _, fun r => ?_⟩, ⟨le_rfl, fun r => ?_⟩, e⟩
      · show Law.Plain _ ((f r).via _) 1
        rcases a r with ⟨v, a⟩ | ⟨x, m, a⟩ <;> rw [a]
        exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
      all_goals
        show Law.Calls _ ((f r).via _) _
        rcases a r with ⟨v, a⟩ | ⟨x, m, a⟩ <;> rw [a]
        exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    all_goals cases hx
  · rw [answerQ_move hx]; exact sc_answerM (W := wPrivate p κ K) κ K wide H E Ends pub x s hs
  all_goals simp only [unitCost, frameCost, moveCost, wPrivate]; omega
theorem passes : Passes := by
  intro wide p κ K H E Ends 𝒜 a F G e₁ x e₂ e₃ g m keys
  obtain ⟨s, c, h, t⟩ := m (keysOf κ K keys)
  let W₀ := relayT κ K wide H E Ends g keys
  have f₀ : W₀.Fits isHash Sum.isLeft Sum.isLeft (𝒜 (keysOf κ K keys)) 1 (own p a F) := fits_of_own _ (relayT_point g keys) (relayT_own g keys s)
  rw [relayT_run]
  refine ⟨Law.calls_map.2 ?_, fun W X T Y ω μ f V sp fit => ?_, fun Q' X R' Y V fit Z U C out ok hid => ?_, fun W X Y T _ _ Γ V ok fit => ?_⟩
  · refine law_aside _ (Law.calls_map.2 (calls_of_own (relayT_point g keys) ?_ _ _ _ (relayT_moves g keys s)))
    rintro ((y | y) | y) h <;> first | rfl | cases h
  · simp only [run_map, Functor.map_map, ← run_comp]
    exact c W X T Y ω μ f (fun w => W₀.comp (V w)) sp fun w => fits_comp _ _ two_pos f₀ (fits_map _ _ _ (fit w))
  · have := h Q' X R' Y (W₀.comp V) (by simpa using fits_comp _ _ one_pos f₀ (fits_map _ _ _ fit)) Z U C
      (fun y => out (digestOf y.1, y.2)) ok hid
    simpa only [run_map, Hide.chance, serve_map, bind_map_left, run_comp] using this
  · simp only [run_map, Functor.map_map, ← run_comp]
    exact t W X Y T Γ (fun w => W₀.comp (V w)) ok fun w => ⟨by simpa using fits_comp _ _ one_pos f₀ (fits_map _ _ _ (fit w).1),
      by simpa using fits_comp _ _ one_pos f₀ (fits_map _ _ _ (fit w).2.1), fun _ _ _ h => (h rfl).elim⟩
end Gyre.Party.Many.Lifted
