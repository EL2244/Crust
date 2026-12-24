import Common.Threshold.Statement.Rounds.Retry
import Common.Threshold.Proof.Rounds.Obey
/-! # Means over sessions and lives, and a guard inside a guard -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable (g : (x : O) → RO x) (K : Coordinator S) (M : Model S) (B : Cheaters S) (t : Task τ) (l : List (Record S))

/-- The mean of a payoff over a program of the coordinator beside `B`. -/
def expect (p : Prog (Act S) Act.Reply α) (b : B.σ) (z : Place S) (φ : α → B.σ → Place S → ℝ≥0∞) : ℝ≥0∞ :=
  mean (fixed g ((p.serve (K.host B z.2.2.log.pub t l) (b, z.1, z.2.1)).serve M.answer z.2.2))
    fun y => φ y.1.1 y.1.2.1 (y.1.2.2.1, y.1.2.2.2, y.2)
/-- The mean of a payoff over the rest of a life. -/
def rest (φ : List (Record S) → Config S → ℝ≥0∞) (n : ℕ) (m : K.Mem) (b : B.σ) (u : Mail S) (l : List (Record S)) (c : Config S) :
    ℝ≥0∞ := mean (fixed g ((K.life B c.log.pub n m b u l).serve M.answer c)) fun y => φ y.1 y.2
variable {g K M B t l}
theorem runs_true (p : Prog (Act S) Act.Reply α) (b) (z : Place S) : Runs g K M t l B p b z fun _ _ _ => True :=
  (runs_inv (I := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) p b z trivial)
theorem expect_ret (a : α) (b) (z : Place S) (φ) : expect g K M B t l (.ret a) b z φ = φ a b z := mean_pure _ _
theorem expect_draw {γ : Type} (q : PMF γ) (k : γ → Prog (Act S) Act.Reply α) (b) (z : Place S) (φ) :
    expect g K M B t l (.draw q k) b z φ = mean q fun a => expect g K M B t l (k a) b z φ := mean_bind _ _ _
theorem expect_bind (p : Prog (Act S) Act.Reply α) (f : α → Prog (Act S) Act.Reply β) (b) (z : Place S) (φ) :
    expect g K M B t l (p >>= f) b z φ = expect g K M B t l p b z fun a b z => expect g K M B t l (f a) b z φ := by
  unfold expect
  rw [Pg.serve_bind, Pg.serve_bind, fixed_bind, mean_bind]
  refine mean_congr _ fun y hy => ?_
  dsimp only
  rw [((runs_true p b z).support y hy).2]
theorem expect_mono {p : Prog (Act S) Act.Reply α} {b} {z : Place S} {Q} (h : Runs g K M t l B p b z Q) {φ φ'}
    (i : ∀ a b z', Q a b z' → z'.2.2.log.pub = z.2.2.log.pub → φ a b z' ≤ φ' a b z') :
    expect g K M B t l p b z φ ≤ expect g K M B t l p b z φ' :=
  mean_mono _ fun y hy => i _ _ _ (h.support y hy).1 (h.support y hy).2
theorem le_expect {p : Prog (Act S) Act.Reply α} {b} {z : Place S} {φ} {e : ℝ≥0∞}
    (h : Runs g K M t l B p b z fun a b z => e ≤ φ a b z) : e ≤ expect g K M B t l p b z φ :=
  le_mean _ fun y hy => (h.support y hy).1
theorem expect_oracle (x : O) (b) (z : Place S) (φ : RO x → _) :
    expect g K M B t l (call (Act.oracle x)) b z φ = φ (g x) b z := by
  unfold expect
  simp only [Pg.serve_call, Coordinator.host]
  rw [Pg.serve_map, Pg.serve_call, fixed_map, mean_map]
  simp only [Model.answer, Pg.map_eq, call_bind, fixed_ask, fixed_ret, mean_pure]
theorem expect_net (x : S.Ask) (b) (z : Place S) (φ : Option (S.Ans x) → _) :
    expect g K M B t l (call (Act.net x)) b z φ = if Blind x then mean (fixed g (S.ideal z.2.2.log.Corrupt none x z.2.2.shared))
      (fun r => φ (some r.1) b (z.1, [] :: z.2.1, { z.2.2 with shared := r.2 })) else φ none b z := by
  unfold expect
  simp only [Pg.serve_call, Coordinator.host]
  split_ifs
  · rw [Pg.serve_map, Pg.serve_call, fixed_map, mean_map]
    simp only [Model.answer, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, if_true, fixed_map, mean_map]
  · rw [Pg.serve_pure, fixed_ret, mean_pure]
theorem host_round_eq (pub ask b u rs) : K.host B pub t l (.round ask) (b, u, rs) =
    (fun y => (heard K B.name t l ask rs y.2 y.1.1, y.1.2, closed K B.name t l ask rs y.2 y.1.1,
      framesOf K B.name t l ask rs y.2 y.1.1 :: rs)) <$>
      (B.answer (sent K B.name t l ask rs) b).serve (K.guard B.name pub (rs.flatten ++ l.flatMap (·.frames))) (opened K B.name t l ask rs u) := rfl
theorem expect_round (ask) (b) (z : Place S) (φ : (τ.Card → Option S.Out) → _) :
    expect g K M B t l (call (Act.round ask)) b z φ = mean (guarded g K B.name M (z.2.1.flatten ++ l.flatMap (·.frames))
      (B.answer (sent K B.name t l ask z.2.1) b)
      (opened K B.name t l ask z.2.1 z.1) z.2.2) fun y =>
        φ (heard K B.name t l ask z.2.1 y.1.2 y.1.1.1) y.1.1.2 (after K B.name t l ask z.2.1 y.1.2 y.1.1.1 y.2) := by
  unfold expect
  rw [Pg.serve_call, host_round_eq, Pg.serve_map, fixed_map, mean_map]; rfl
theorem expect_code (p : Prog O RO α) (b) (z : Place S) (φ) :
    expect g K M B t l (p.via fun x => call (Act.oracle x)) b z φ = mean (fixed g p) fun a => φ a b z := by
  induction p with
  | ret a => rw [Pg.via_ret, expect_ret, fixed_ret, mean_pure]
  | draw q k ih => rw [fixed_draw, mean_bind, ← funext ih]; exact expect_draw ..
  | ask x k ih => rw [fixed_ask, ← ih]; exact (expect_bind (call (Act.oracle x)) _ b z φ).trans (expect_oracle ..)
variable {s : ℕ} {past past' : List (Frame S)}
theorem mean_guarded_bind (p : Prog (Move S) Move.Reply α) (f : α → Prog (Move S) Move.Reply β) (u : Mail S) (c : Config S) (φ) :
    mean (guarded g K s M past (p >>= f) u c) φ = mean (guarded g K s M past p u c) fun a => mean (guarded g K s M past (f a.1.1) a.1.2 a.2) φ := by
  unfold guarded
  rw [Pg.serve_bind, Pg.serve_bind, fixed_bind, mean_bind]
  refine mean_congr _ fun a ha => ?_
  rw [show a.2.log.pub = c.log.pub from (plays_of_guarded (g := g) (K := K) (s := s) (M := M) p u c a ha).pub]
theorem mean_guarded_pure (a : α) (u : Mail S) (c : Config S) (φ) : mean (guarded g K s M past (pure a) u c) φ = φ ((a, u), c) :=
  mean_pure _ _
theorem mean_guarded_map (f : α → β) (p : Prog (Move S) Move.Reply α) (u : Mail S) (c : Config S) (φ) :
    mean (guarded g K s M past (f <$> p) u c) φ = mean (guarded g K s M past p u c) fun a => φ ((f a.1.1, a.1.2), a.2) := by
  rw [Pg.map_eq, mean_guarded_bind]; exact mean_congr _ fun _ _ => mean_guarded_pure ..
theorem mean_guarded_code (p : Prog O RO α) (u : Mail S) (c : Config S) (φ) :
    mean (guarded g K s M past (p.via fun x => call (Move.oracle x)) u c) φ = mean (fixed g p) fun a => φ ((a, u), c) := by
  induction p with
  | ret a => rw [fixed_ret, mean_pure]; exact mean_guarded_pure ..
  | draw q k ih => rw [fixed_draw, mean_bind, ← funext ih]; exact mean_bind _ _ _
  | ask x k ih =>
    rw [fixed_ask, ← ih]
    refine (mean_guarded_bind (call (Move.oracle x)) _ u c φ).trans ?_
    simp only [guarded, Pg.serve_call, Coordinator.guard]
    rw [Pg.serve_map, Pg.serve_call, fixed_map, mean_map]
    simp only [Model.answer, Pg.map_eq, call_bind, fixed_ask, fixed_ret, mean_pure]
theorem rest_zero (φ m b u l c) : rest g K M B φ 0 m b u l c = φ l c := mean_pure _ _
theorem rest_succ (φ n m b u l c) : rest g K M B φ (n + 1) m b u l c = mean (guarded g K B.name M (l.flatMap (·.frames)) (B.pick l b) u c) fun y =>
    expect g K M B y.1.1.1 l (K.lead y.2.log.pub B.name y.1.1.1 m) y.1.1.2 (y.1.2, [], y.2) fun x b z =>
      rest g K M B φ n x.2 b z.1 (closing y.1.1.1 l x.1 z) z.2.2 := by
  simp only [rest, Coordinator.life, guarded]
  rw [Pg.serve_bind, fixed_bind, mean_bind]
  refine mean_congr _ fun y hy => ?_
  have e : y.2.log.pub = c.log.pub := (plays_of_guarded (g := g) (K := K) (s := B.name) (M := M) _ _ c y hy).pub
  obtain ⟨⟨⟨t, b'⟩, u'⟩, c'⟩ := y
  dsimp only at e ⊢
  rw [Pg.serve_bind, fixed_bind, mean_bind, ← e, expect]
  refine mean_congr _ fun y hy => ?_
  rw [((runs_true (K.lead c'.log.pub B.name t m) b' (u', [], c')).support y hy).2]
theorem adv_rest (C : Finset τ.Id) (n : ℕ) (win : ℕ → Goal S (List (Record S))) : K.adv B M (.fixed g) C n win =
    (mean (fixed g S.setup) fun r => rest g K M B (fun l c => fixed g (win B.name l c) True) n K.fresh
      (B.first (r.1, fun i => if i ∈ C then some (r.2.1 i) else none)) (fun _ => none) [] (start C r)).toReal := adv_fixed ..

/-- Each request that is still open in `u` is open in `u'`, and on the cards of `A` the two agree. -/
def Below (A : τ.Card → Prop) (u u' : Mail S) : Prop := (∀ c x, u c = some (x, none) → u' c = some (x, none)) ∧ ∀ c, A c → u' c = u c
/-- A program under a guard of its own, inside a second guard whose mail lies above, runs as under the first alone. -/
theorem mean_nested {A : τ.Card → Prop} (sub : ∀ f ∈ past, ∃ f' ∈ past', f'.card = f.card ∧ f'.input = f.input)
    (p : Prog (Move S) Move.Reply α) (u u' : Mail S) (c : Config S) (h : Below A u u')
    {φ φ'} (i : ∀ a v v' c', Plays g K s M (u, c) (v, c') → Below A v v' → φ ((a, v), c') ≤ φ' (((a, v), v'), c')) :
    mean (guarded g K s M past p u c) φ ≤ mean (guarded g K s M past' (p.serve (K.guard s c.log.pub past) u) u' c) φ' := by
  induction p generalizing u u' c with
  | ret a => exact (mean_guarded_pure a u c φ).le.trans ((i a u u' c .refl h).trans (mean_guarded_pure (a, u) u' c φ').ge)
  | draw q k ih => exact (mean_bind _ _ _).le.trans ((mean_mono _ fun a _ => ih a u u' c h i).trans (mean_bind _ _ _).ge)
  | ask x k ih =>
    have next : ∀ y ∈ (fixed g ((K.guard s c.log.pub past x u).serve M.answer c)).support, ∀ v', Below A y.1.2 v' →
        mean (guarded g K s M past (k y.1.1) y.1.2 y.2) φ ≤
          mean (guarded g K s M past' ((k y.1.1).serve (K.guard s c.log.pub past) y.1.2) v' y.2) φ' := by
      intro y hy v' hv
      have m : Plays g K s M (u, c) (y.1.2, y.2) := (guard_moves x u c y hy).elim (fun e => e ▸ .refl) .single
      rw [← show y.2.log.pub = c.log.pub from m.pub]
      exact ih _ _ _ _ hv fun a v v' c' pl => i a v v' c' (m.trans pl)
    rw [guarded_ask, mean_bind]
    refine le_trans ?_ (mean_guarded_bind (K.guard s c.log.pub past x u)
      (fun r => (k r.1).serve (K.guard s c.log.pub past) r.2) u' c φ').ge
    have pass : ∀ (f f' : x.Reply → Mail S), K.guard s c.log.pub past x u = (fun r => (r, f r)) <$> call x →
        K.guard s c.log.pub past' x u' = (fun r => (r, f' r)) <$> call x → (∀ r, Below A (f r) (f' r)) →
        mean (fixed g ((K.guard s c.log.pub past x u).serve M.answer c))
          (fun y => mean (guarded g K s M past (k y.1.1) y.1.2 y.2) φ) ≤
        mean (guarded g K s M past' (K.guard s c.log.pub past x u) u' c)
          fun a => mean (guarded g K s M past' ((k a.1.1.1).serve (K.guard s c.log.pub past) a.1.1.2) a.1.2 a.2) φ' := by
      intro f f' e e' b
      rw [e] at next
      rw [e, mean_guarded_map, guarded, Pg.serve_call, e', Pg.serve_map, Pg.serve_map, fixed_map, fixed_map, mean_map, mean_map]
      refine mean_mono _ fun y hy => next ((y.1, f y.1), y.2) ?_ _ (b _)
      rw [Pg.serve_map, fixed_map, PMF.mem_support_map_iff]; exact ⟨y, hy, rfl⟩
    cases x with
    | step j run x =>
      by_cases h₁ : K.link run = s ∧ u (S.card c.log.pub j) = some ((run, x), none)
      · refine pass _ _ (if_pos h₁) (if_pos ⟨h₁.1, h.1 _ _ h₁.2⟩) fun r => ⟨fun d y e => ?_, fun d a => ?_⟩
        · by_cases q : d = S.card c.log.pub j
          · subst q; simpa only [update_self] using e
          · simp only [update_of_ne q] at e ⊢; exact h.1 _ _ e
        · by_cases q : d = S.card c.log.pub j
          · subst q; simp only [update_self]
          · simp only [update_of_ne q]; exact h.2 d a
      by_cases h₂ : K.link run ≠ s ∨ ¬ K.authentic ∧ x.isRight ∧ ∃ f ∈ past, f.card = S.card c.log.pub j ∧ f.input = (run, x)
      · by_cases h₃ : K.link run = s ∧ u' (S.card c.log.pub j) = some ((run, x), none)
        · refine pass (fun _ => u) _ ((if_neg h₁).trans (if_pos h₂)) (if_pos h₃) fun r => ⟨fun d y e => ?_, fun d a => ?_⟩
          · rw [update_of_ne fun q => h₁ ⟨h₃.1, by subst q; rw [e, ← h.1 _ _ e, h₃.2]⟩]; exact h.1 _ _ e
          · rw [update_of_ne fun q => h₁ ⟨h₃.1, by subst q; rw [← h.2 _ a, h₃.2]⟩]; exact h.2 d a
        · refine pass (fun _ => u) (fun _ => u') ((if_neg h₁).trans (if_pos h₂)) ((if_neg h₃).trans (if_pos ?_)) fun _ => h
          exact h₂.imp_right fun ⟨a, b, f, hf, e, e'⟩ => ⟨a, b, (sub f hf).imp fun _ q => ⟨q.1, q.2.1.trans e, q.2.2.trans e'⟩⟩
      · have e : K.guard s c.log.pub past (.step j run x) u = pure (none, u) := (if_neg h₁).trans (if_neg h₂)
        rw [e] at next ⊢
        rw [mean_guarded_pure, Pg.serve_pure, fixed_ret, mean_pure]
        exact next ((none, u), c) (by simp [Prog.serve]) u' h
    | _ => exact pass (fun _ => u) (fun _ => u') rfl rfl fun _ => h
end Common.Threshold.Rounds
