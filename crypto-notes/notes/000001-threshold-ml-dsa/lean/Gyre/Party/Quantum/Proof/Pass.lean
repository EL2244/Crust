import Gyre.Party.Quantum.Statement.Translator
import Gyre.Party.Bridge.Proof.Count
import Common.OracleGames.Proof.RelayTop
import Common.OracleGames.Proof.RelayComp
import Gyre.Keyed.Quantum.Proof.SplitReal
import Gyre.Late.Proof.ChainThrough
/-! # The rules pass through the translator on a fixed private table -/
noncomputable section
namespace Gyre.Party.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Gyre.Party.Bridge Prog
open Gyre.Keyed (Public)
variable {p : Setup} {κ : Fixed} {wide : Bool} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {α β σ : Type}

theorem costs_spends {Q : Type} {R : Q → Type} {c : Q → Bool} {P : Prog Q R α} {n m : ℕ} {φ : α → Prop} {ψ : α → ℕ → Prop}
    (h : Costs (fun x => (c x).toNat) P n φ) (l : n ≤ m) (i : ∀ a k, φ a → m - n ≤ k → ψ a k) : Law.Spends c P m ψ := by
  induction P generalizing n m with
  | ret a => exact i a m h (Nat.sub_le ..)
  | draw q k ih => exact fun b _ => ih b (h b) l i
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _) fun a j u v => i a j u (by have := h.1; dsimp only at *; omega)⟩
theorem own_sendsBy {Q' : Type} {R' : Q' → Type} {c : Q' → Bool} {h : (x : Move) → σ → Prog Q' R' (x.Reply × σ)} {I : σ → Prop} {w} {cH cD cO : ℕ}
    (hh : ∀ x s, isHash x = false → I s → Costs (fun y => (c y).toNat) (h x s) (weighBy w cH cD cO x) fun r => I r.2)
    (P : Prog Move Move.Reply α) : ∀ (a F n : ℕ) (s : σ), I s → SendsBy w P a F → cD * F + cO * a ≤ n → Law.Own isHash c h P s n := by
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
theorem own_sends {Q' : Type} {R' : Q' → Type} {c : Q' → Bool} {h : (x : Move) → σ → Prog Q' R' (x.Reply × σ)} {I : σ → Prop} {cH cD cO : ℕ}
    (hh : ∀ x s, isHash x = false → I s → Costs (fun y => (c y).toNat) (h x s) (weigh cH cD cO x) fun r => I r.2)
    (P : Prog Move Move.Reply α) (a F n : ℕ) {G : ℕ} (s : σ) (hs : I s) (u : Sends P a F G) (l : cD * F + cO * a ≤ n) : Law.Own isHash c h P s n :=
  own_sendsBy (cH := cH) (fun x s hx hs => (hh x s hx hs).mono (by cases x <;> exact le_rfl) fun _ h => h) P a F n s hs u.1 l
/-- A move costs the translator at most this many moves of its own, by frames. -/
theorem sc_frames (keys : Public p.N (prims κ)) (x : Move) (s : Desk p) (hs : Good s) : Costs (wMoves p κ).w (answerM κ wide H E Ends keys x s)
    (weighBy (fun b => parsed b.length b) 0 (frameCost (wMoves p κ) + p.N * 1) (moveCost (wMoves p κ)) x) fun r => Good r.2 :=
  sc_answerBy (W := wMoves p κ) κ wide H E Ends (fun n last b => sc_framesT κ wide H E Ends
    (cost := fun fuel b => (frameCost (wMoves p κ) + p.N * (wMoves p κ).cB) * parsed fuel b) (pays_frames κ rfl) _ n last b) keys x s hs
theorem le_moves {a G : ℕ} : (frameCost (wMoves p κ) + p.N * 1) * G + moveCost (wMoves p κ) * a ≤ movesOf p a G := by
  simp only [frameCost, moveCost, wMoves, movesOf]; nlinarith
theorem costs_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ} {w' : Q' → ℕ} {f : (x : Q) → Prog Q' R' (R x)}
    (hf : ∀ x, Costs w' (f x) (w x) fun _ => True) {P : Prog Q R α} {n φ} (h : Costs w P n φ) : Costs w' (P.via f) n φ := by
  induction P generalizing n with
  | ret => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ((hf x).bind fun r _ => ih r (h.2 r)).mono (by have := h.1; omega) fun _ h => h
theorem good_empty : Good (Desk.empty : Desk p) := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
theorem answerQ_move {keys : Public p.N (prims κ)} {x} (hx : isHash x = false) (s) :
    answerQ κ wide H E Ends keys x s = answerM κ wide H E Ends keys x s := by cases x <;> first | rfl | cases hx
/-- A call of the hash reads one private value and at most one typed value. -/
theorem hash_shape (y : Label × Input) (s : Desk p) : ∃ f : y.1.Out → Prog (Calls p κ) (Replies p κ) y.1.Out,
    (∀ r, (∃ v, f r = pure v) ∨ ∃ (x : Gyre.Keyed.Typed.In p (prims κ)) (m : x.Out → y.1.Out), f r = m <$> call (R := Replies p κ) (.inl x)) ∧
    hashB κ wide (y.1, y.2.1) s = (·, s) <$> (call (R := Inner p κ) (.inr y) >>= fun r => (f r).via fun x => call (R := Inner p κ) (.inl x)) := by
  unfold hashB fresh
  rw [dif_pos y.2.2]
  rcases e : disclosed s y.1 y.2.1 with _ | k
  · rcases e' : decode (p := p) κ wide (y.1, y.2.1) with _ | x
    · exact ⟨pure, fun r => .inl ⟨r, rfl⟩, congrArg (Prog.ask _) (funext fun r => by
        show (_ : Tr p κ _) s = _; simp only [e, e']; rfl)⟩
    · exact ⟨fun r => (lift κ x y.1 · r) <$> call (R := Replies p κ) (.inl x), fun r => .inr ⟨x, _, rfl⟩, congrArg (Prog.ask _) (funext fun r => by
        show (_ : Tr p κ _) s = _; simp only [e, e']; rfl)⟩
  · exact ⟨fun r => pure (overlay y.1 k r), fun r => .inl ⟨_, rfl⟩, congrArg (Prog.ask _) (funext fun r => by
      show (_ : Tr p κ _) s = _; simp only [e]; rfl)⟩
variable (κ wide H E Ends) in
/-- The translator on the table `g` as a relay. -/
abbrev relayT (g : Table) (keys : Public p.N (prims κ)) : Relay Move.Reply (Replies p κ) :=
  ⟨Desk p, Empty, Gyre.Keyed.Nil, fun e => e.elim, .empty, fun x s => (answerQ κ wide H E Ends keys x s).via fun
    | .inl y => call (R := Two (Replies p κ) Gyre.Keyed.Nil) (.inl y) | .inr y => pure (g y)⟩
theorem relayT_run (g) (keys : Public p.N (prims κ)) (𝒜 : Adversary) : translatorOn κ wide H E Ends g 𝒜 keys =
    (fun y => (digestOf y.1, y.2)) <$> (relayT κ wide H E Ends g keys).run (𝒜 (keysOf κ keys)) := by
  rw [Relay.run, aside]
  erw [Gyre.Keyed.Typed.Lifted.aside_empty]
  rw [translatorOn, via_map, ← via_serve, via_via, Functor.map_map]
  congr 2; funext x; rcases x with x | x <;> rfl
theorem relayT_point (g) (keys : Public p.N (prims κ)) : Law.Pointwise isHash (Sum.elim Sum.isLeft fun _ => true) 1 (relayT κ wide H E Ends g keys).answer := by
  intro x s hx
  cases x
  case hash y =>
    obtain ⟨f, a, e⟩ := hash_shape (κ := κ) (wide := wide) y s
    refine ⟨(f (g y)).via fun x => call (R := Two (Replies p κ) Gyre.Keyed.Nil) (.inl x), ?_, ?_⟩
    · rcases a (g y) with ⟨v, a⟩ | ⟨x, m, a⟩ <;> rw [a]
      exacts [trivial, ⟨rfl, one_pos, fun _ => trivial⟩]
    · show (hashB κ wide (y.1, y.2.1) s).via _ = _
      rw [e, via_map, via_bind, via_call, pure_bind, via_via]; rfl
  all_goals cases hx
theorem relayT_own (W : Wt p κ) (c : Calls p κ → Bool) (hw : ∀ x, (c x).toNat ≤ W.w (.inl x)) (g) (keys : Public p.N (prims κ))
    {P : Prog Move Move.Reply α} {a F G n} (h : Sends P a F G) (l : unitCost W * F + moveCost W * a ≤ n) :
    Law.Own isHash (Sum.elim c fun _ => false) (relayT κ wide H E Ends g keys).answer P .empty n := by
  refine own_sends (I := Good) (cH := W.cI) (fun x s hx hs => ?_) P a F n _ good_empty h l
  show Costs _ ((answerQ κ wide H E Ends keys x s).via _) _ _
  rw [answerQ_move hx]
  refine costs_via (fun y => ?_) (sc_answerM (W := W) κ wide H E Ends keys x s hs)
  rcases y with y | y
  exacts [⟨hw y, fun _ => trivial⟩, trivial]
theorem relayT_moves (g) (keys : Public p.N (prims κ)) {P : Prog Move Move.Reply α} {a F G} (h : Sends P a F G) :
    Law.Own isHash (Sum.elim Sum.isRight fun _ => false) (relayT κ wide H E Ends g keys).answer P .empty (movesOf p a G) := by
  refine own_sendsBy (I := Good) (cH := 0) (fun x s hx hs => ?_) P a G _ _ good_empty h.2 (le_moves (κ := κ))
  show Costs _ ((answerQ κ wide H E Ends keys x s).via _) _ _
  rw [answerQ_move hx]
  refine costs_via (fun y => ?_) (sc_frames keys x s hs)
  rcases y with y | y
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem le_own {u m a F : ℕ} (hu : u ≤ 256 * (p.N + 2) ^ 2) (hm : m ≤ 256 * (p.N + 2) ^ 2) : u * F + m * a ≤ own p a F := by
  unfold own callsOf
  nlinarith [Nat.mul_le_mul_right F hu, Nat.mul_le_mul_right a hm]
theorem calls_of_own {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {a c : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k}
    (pt : Law.Pointwise o a k h) (ac : ∀ y, a y → c y = false) (P : Prog Q R α) (s n) (u : Law.Own o c h P s n) : Law.Calls c (P.serve h s) n := by
  induction P generalizing s n with
  | ret => trivial
  | draw q f ih => exact fun b hb => ih b s n (u b hb)
  | ask x f ih =>
    refine Law.calls_bind.2 ?_
    by_cases hx : o x
    · obtain ⟨g, pl, e⟩ := pt x s hx
      rw [e]
      refine Law.spends_map.2 ?_
      have v : ∀ r, Law.Own o c h (f r) s n := by simpa only [Law.Own, if_pos hx] using u
      clear e pt
      induction g generalizing k with
      | ret r => exact ih r s n (v r)
      | draw => exact pl.elim
      | ask y g jh => exact ⟨by simp [ac y pl.1], fun r => by simpa [ac y pl.1] using jh r (pl.2.2 r)⟩
    · have v : Law.Spends c (h x s) n fun r m => Law.Own o c h (f r.1) r.2 m := by simpa only [Law.Own, if_neg hx] using u
      exact v.imp fun r m w => ih r.1 r.2 m w
theorem law_aside {G Z : Type} {RG : G → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {c : G → Bool} {P : Prog (G ⊕ Z) (Two RG V) α} {n}
    (h : Law.Calls (Sum.elim c fun _ => false) P n) : Law.Calls c (aside ν P) n := by
  refine Law.calls_map.2 ?_
  generalize (fun _ => none : (z : Z) → Option (V z)) = T
  induction P generalizing n T with
  | ret => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb) T
  | ask x f ih =>
    rcases x with x | x
    · exact ⟨h.1, fun r => ih r (h.2 r) T⟩
    · simp only [Prog.serve, keeps]
      split
      · exact ih _ (h.2 _) T
      · exact fun r _ => ih r (h.2 r) _
section Map
variable {Q G : Type} {R : Q → Type} {RG : G → Type} (W : Relay R RG) (f : α → β) (P : Prog Q R α)
theorem run_map : W.run (f <$> P) = f <$> W.run P := by simp only [Relay.run, aside, serve_map, Functor.map_map]
theorem fits_map {o a c k n} (h : W.Fits o a c (f <$> P) k n) : W.Fits o a c P k n := ⟨h.1, Law.calls_map.1 (run_map _ f P ▸ h.2)⟩
end Map
theorem passes : Passes := by
  intro wide p κ H E Ends 𝒜 a F G e₁ x e₂ e₃ g ok m keys
  have N : 1 ≤ p.N := by have := ok.2.1; have := ok.2.2.1; omega
  obtain ⟨s, c, h, t⟩ := m (keysOf κ keys)
  let W₀ := relayT κ wide H E Ends g keys
  have f₀ : W₀.Fits isHash Sum.isLeft Sum.isLeft (𝒜 (keysOf κ keys)) 1 (own p a F) := fits_of_own _ (relayT_point g keys)
    (relayT_own (wOwn p κ) _ (fun _ => le_rfl) g keys s (le_own (by simp only [unitCost, frameCost, wOwn]; nlinarith) (by simp only [moveCost, wOwn]; nlinarith)))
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
end Gyre.Party.Lifted
