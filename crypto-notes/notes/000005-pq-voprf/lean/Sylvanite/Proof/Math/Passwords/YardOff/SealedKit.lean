import Sylvanite.Proof.Math.Passwords.YardOff.Echo
import Sylvanite.Proof.Math.Passwords.YardOff.Hall
import Sylvanite.Proof.Math.Passwords.Sealed.Flat
/-! The world between, with all its states in view. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Privacy
open Sylvanite.Comp hiding pure
variable {Leak O G G' α β γ ι : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H} {W : World Bytes H O}
  (hard : Stretch → Bytes → Bytes → Bytes) (S : Scheme Bytes H Leak) (X : Simulator M W Leak) (ver : Bool)

noncomputable def Cast.midStep (C : Cast G RG G' RG') (soft : G' → Bool) (fee : G' → ℕ) (g : Game G RG β) :
    ∀ q : (M.E ⊕ Bytes) ⊕ (G' ⊕ Unit), C.ω ℕ Tagged ℕ × g.σ ℕ Tagged ℕ × Mid X →
      W.M.Prog (Adv.R M Leak RG' q × C.ω ℕ Tagged ℕ × g.σ ℕ Tagged ℕ × Mid X)
  | .inl q, s => (fun o => (o.1, s.1, g.tick (Sum.elim M.cost (fun _ => 1) q) s.2.1, (s.2.2.1.1, o.2), s.2.2.2)) <$>
      Uc.sim X (.inl q) s.2.2.1.2
  | .inr (.inl q), s => (fun o => (o.1.1, o.1.2, o.2)) <$> (C.paid soft fee q s.1).sim (midAct hard S X ver g) s.2
  | .inr (.inr _), s => pure (s.2.2.1.1, s)

noncomputable def Cast.midRun (C : Cast G RG G' RG') (soft : G' → Bool) (fee : G' → ℕ) (g : Game G RG β) (t : g.σ ℕ Tagged ℕ) (A : Adv M Leak G' RG' α) :=
  A.sim (C.midStep hard S X ver soft fee g) (C.init, t, ([], X.init, {}), [])

/-- The probability that the output, the layer and the game end in `E`. -/
noncomputable def Cast.midPr (C : Cast G RG G' RG') (soft : G' → Bool) (fee : G' → ℕ) (g : Game G RG β) (t : g.σ ℕ Tagged ℕ) (A : Adv M Leak G' RG' α)
    (E : α → C.ω ℕ Tagged ℕ → g.σ ℕ Tagged ℕ → Prop) : ℝ≥0∞ :=
  Pr (W.M.run (C.midRun hard S X ver soft fee g t A)) fun o => E o.1 o.2.1 o.2.2.1

theorem Cast.mid_pr (C : Cast G RG G' RG') (soft fee) {g : Game G RG β} {t} (hi : g.init = pure t) (f : α → β) (A : Adv M Leak G' RG' α) :
    C.mid hard S X ver soft fee g f A true = C.midPr hard S X ver soft fee g t A fun a _ s => g.judge (f a) s := by
  rw [Cast.mid, hi, Cast.midPr, ← pr_true_eq]
  erw [sim_pure, pure_bind', run_map', Privacy.Pr_map]
  congr 2
  unfold Cast.midRun; congr 1; funext q s; rcases q with _ | _ | _ <;> rfl

/-- The charged game and the layer run side by side. -/
theorem echo_both {ok} {C : Cast G RG G' RG'} {soft fee mild r} {m : Game G' RG' α} {g : Game G RG α}
    {τ : ∀ {K St SK}, ℕ → m.σ K St SK → m.σ K St SK} (P : C.Echoes m g ℕ Tagged ℕ) (p : W.M.Pointwise ok)
    (hτ : ∀ n s w t, P.R s w t → P.R (τ n s) w (g.tick n t)) (l : (m.charged τ fee).Linear) (L : g.Lag mild r)
    (F : C.Fair soft fee mild) {t} (hi : g.init = pure t) (A : Adv M Leak G' RG' α) (E) :
    ((∀ a s w u t, P.R s w u → L.E 0 u t → m.judge a s → E a w t) →
      hybrid hard S X ver (m.charged τ fee) A true ≤ C.midPr hard S X ver soft fee g t A E) ∧
    ((∀ a s w u t, P.R s w u → L.E 0 u t → E a w t → m.judge a s) →
      C.midPr hard S X ver soft fee g t A E ≤ hybrid hard S X ver (m.charged τ fee) A true) := by
  obtain ⟨R, li, ls, lt, lj⟩ := l ℕ Tagged ℕ
  let I (x : m.σ ℕ ℕ ℕ × HS X) (y : C.ω ℕ Tagged ℕ × g.σ ℕ Tagged ℕ × Mid X) : Prop :=
    ∃ s T u, R s x.1 T ∧ P.R s y.1 u ∧ L.E 0 u y.2.1 ∧ F.I y.1 ∧ Diag X T x.2 y.2.2
  have key : Surplus (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) (hybProg hard S X ver (m.charged τ fee) A)
      (C.midRun hard S X ver soft fee g t A) := by
    obtain ⟨s, t', a, b, r⟩ := P.init
    obtain rfl : t = t' := by rw [hi] at b; cases b; rfl
    have z := L.init
    rw [hi] at z
    have li : Lin R {} m.init m.init := li
    have a' : Lin R {} (pure s) (m.init (K := ℕ) (St := ℕ) (SK := ℕ)) := a ▸ li
    unfold hybProg Cast.midRun
    change Surplus _ (m.init.sim _ _ >>= _) _
    generalize m.init (K := ℕ) (St := ℕ) (SK := ℕ) = c at a'
    cases a' with | pure y =>
    refine Surplus.sim I ?_ A ⟨s, {}, t, y, r, z, F.init, ⟨rfl, rfl, rfl, rfl, nofun, nofun, nofun⟩⟩
    rintro (q | q | q) ⟨s₀, h⟩ ⟨w, t, h', mine⟩ ⟨s, T, u, a, b, c, i, d⟩ <;> obtain rfl : h' = h := d.eq
    · refine (Surplus.self (sim_same X (.inl q) h'.2)).map ?_
      rintro o _ ⟨rfl, e⟩
      exact ⟨rfl, _, T, _, lt _ _ _ _ a, hτ _ _ _ _ b, L.pay _ (L.charge _ c), i,
        d.same ⟨congrArg _ e.1, congrArg _ e.2.1, congrArg _ e.2.2⟩⟩
    · dsimp only [hybStep, Cast.midStep]
      rw [mid_lab, Functor.map_map]
      refine (echoed hard S ver (P.step q _ w _ (hτ (fee q) _ _ _ b)) (paying L F q w i c) (ls q _ _ T a) d).map ?_
      rintro x y ⟨z, z', T', ⟨e₁, a⟩, ⟨e₂, b⟩, ⟨e₃, i, c⟩, d⟩
      exact ⟨e₁.symm.trans (e₂.trans (congrArg Prod.fst e₃)), _, T', _, a, e₃ ▸ b, c, e₃ ▸ i, d⟩
    · exact .pure ⟨rfl, s, T, u, a, b, c, i, d⟩
  have lift F υ e (t₀ : υ) : Lift (fun o o' => o.1 = o'.1 ∧ I o.2 o'.2) 0 ((W.M.at F e t₀).run (hybProg hard S X ver (m.charged τ fee) A))
      ((W.M.at F e t₀).run (C.midRun hard S X ver soft fee g t A)) :=
    run_lift_of (M := W.M.at F e t₀) (key.lift (F := F) fun _ _ => rfl)
  rw [hybrid, run_map', ← pr_true_eq, Privacy.Pr_map, Cast.midPr]
  constructor <;> intro j <;> refine (p.pr_le (ε := 0) fun F _ τ e t₀ => ?_).trans_eq (add_zero _)
  · refine (lift F τ e t₀).pr_le ?_
    rintro x y ⟨e, s, T, u, a, b, c, -⟩ z
    exact e ▸ j _ _ _ _ _ b c ((lj _ _ _ _ a).trans z)
  · refine (lift_ge (lift F τ e t₀) ?_).trans_eq (add_zero _).symm
    rintro x y ⟨e, s, T, u, a, b, c, -⟩ z
    exact (lj _ _ _ _ a).symm.trans (j _ _ _ _ _ b c (e ▸ z))

/-! ### Acts with the count of Finalize -/

noncomputable def midCnt (g : Game G RG β) (a : Act G ℕ Tagged ℕ) (s : ℕ × g.σ ℕ Tagged ℕ × Mid X) :
    W.M.Prog (a.Ans RG × ℕ × g.σ ℕ Tagged ℕ × Mid X) :=
  (fun o => (o.1, s.1 + a.fins, o.2)) <$> midAct hard S X ver g (.inl a) s.2

theorem mid_counted (g : Game G RG β) (p : Acts G RG ℕ Tagged ℕ γ) (k s) :
    (p.sim counting k).sim (midAct hard S X ver g) s = (fun o => ((o.1, o.2.1), o.2.2)) <$> p.sim (midCnt hard S X ver g) (k, s) := by
  induction p generalizing k s with
  | pure a => rfl
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun b => ih b ..)
  | query a f ih => simp only [sim_query, sim_bind, counting, sim_ask, bind_map_left, midCnt, map_bind, ih]

theorem midStep_call (C : Cast G RG G' RG') (soft fee) (g : Game G RG β) (q s) :
    C.midStep hard S X ver soft fee g (.inr (.inl q)) s =
      (fun o => (o.1.1, o.1.2, if soft q then g.tick (fee q - o.2.1) o.2.2.1 else o.2.2.1, o.2.2.2)) <$>
        (C.step q s.1).sim (midCnt hard S X ver g) (0, if soft q then s.2.1 else g.tick (fee q) s.2.1, s.2.2) := by
  simp only [Cast.midStep, Cast.paid]
  split
  · erw [sim_bind, mid_counted]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    rfl
  · rw [uncounted _ 0, sim_bind, sim_ask]
    erw [pure_bind', sim_map, mid_counted]
    simp only [Functor.map_map]

section
variable {N : Model G RG} {σ τ Q : Type} {R : Q → Type}

def Lasting (P : α → Prop) (c : N.Prog α) : Prop := ∀ u, ∀ o ∈ (c.run N.step u).support, P o.1
def Upto (B : α → Prop) (B' : β → Prop) (Φ : α → β → Prop) (c : N.Prog α) (c' : N.Prog β) : Prop :=
  ∀ u, Lift (fun o o' => B o.1 ∨ B' o'.1 ∨ Φ o.1 o'.1 ∧ o.2 = o'.2) 0 (c.run N.step u) (c'.run N.step u)

theorem Lasting.of_bis {P : α → Prop} {c : N.Prog α} {c' : N.Prog β} (h : Bis (fun a _ => P a) c c') : Lasting P c :=
  fun u => bis_support h _ u
theorem Lasting.map {P : β → Prop} {f : α → β} {c : N.Prog α} (h : Lasting (fun a => P (f a)) c) : Lasting P (f <$> c) := by
  intro u o ho
  rw [run_map, PMF.mem_support_map_iff] at ho
  obtain ⟨x, hx, rfl⟩ := ho; exact h u x hx
theorem Lasting.sim {h : ∀ q, σ → N.Prog (R q × σ)} {P : σ → Prop} (k : ∀ q s, P s → Lasting (P ·.2) (h q s)) (c : Comp Q R α) {s}
    (e : P s) : Lasting (P ·.2) (c.sim h s) := by
  induction c generalizing s with
  | pure a => intro u o ho; cases (PMF.mem_support_pure_iff ..).1 ho; exact e
  | sample p f ih => intro u o ho; obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 ho; exact ih x e u o hx
  | query q f ih =>
    intro u o ho
    rw [sim_query, run_bind, PMF.mem_support_bind_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    exact ih _ (k q s e u x hx) _ o ho
theorem Upto.of_bis {B B'} {Φ : α → β → Prop} {c : N.Prog α} {c'} (h : Bis (fun a b => B a ∨ B' b ∨ Φ a b) c c') :
    Upto B B' Φ c c' := fun u => (bis_lift h N.step u).mono (fun _ _ x => x.1.imp_right (.imp_right (⟨·, x.2⟩))) le_rfl
theorem Upto.map {δ B B' Φ} {f : α → γ} {f' : β → δ} {c : N.Prog α} {c'}
    (h : Upto (fun a => B (f a)) (fun a => B' (f' a)) (fun a b => Φ (f a) (f' b)) c c') : Upto B B' Φ (f <$> c) (f' <$> c') :=
  fun u => by rw [run_map, run_map]; exact Lift.map_iff (h u)
theorem Upto.mono {B B' Φ C C'} {Ψ : α → β → Prop} {c : N.Prog α} {c'} (h : Upto B B' Φ c c')
    (b : ∀ a, B a → C a) (b' : ∀ a, B' a → C' a) (e : ∀ a b, Φ a b → C a ∨ C' b ∨ Ψ a b) : Upto C C' Ψ c c' :=
  fun u => (h u).mono (by
    rintro _ _ (x | x | x)
    exacts [.inl (b _ x), .inr (.inl (b' _ x)), (e _ _ x.1).imp_right (.imp_right (⟨·, x.2⟩))]) le_rfl

theorem Upto.sim {h : ∀ q, σ → N.Prog (R q × σ)} {h' : ∀ q, τ → N.Prog (R q × τ)} (Φ : σ → τ → Prop) (B : σ → Prop) (B' : τ → Prop)
    (k : ∀ q s, B s → Lasting (B ·.2) (h q s)) (k' : ∀ q s, B' s → Lasting (B' ·.2) (h' q s))
    (step : ∀ q s t, Φ s t → ¬ B s → ¬ B' t → Upto (B ·.2) (B' ·.2) (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) (h q s) (h' q t))
    (c : Comp Q R α) {s t} (r : Φ s t) :
    Upto (B ·.2) (B' ·.2) (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) (c.sim h s) (c.sim h' t) := fun u => by
  have keeps {σ : Type} {h : ∀ q, σ → N.Prog (R q × σ)} (P : σ → Prop) (k : ∀ q s, P s → Lasting (P ·.2) (h q s)) (q)
      (s : σ × N.σ) (e : P s.1) : ∀ o ∈ (compose h N.step q s).support, P o.2.1 := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact k q _ e _ x hx
  rw [run_sim, run_sim]
  refine Lift.map_iff ((run_until_bad (fun x y => Φ x.1 y.1 ∧ x.2 = y.2) (B ·.1) (B' ·.1) (keeps B k) (keeps B' k') ?_ c
    ⟨r, rfl⟩).mono (fun _ _ x => x.imp_right (.imp_right fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩)) le_rfl)
  rintro q ⟨s, u⟩ ⟨t, _⟩ ⟨r, rfl⟩ n n'
  exact Lift.map_iff ((step q s t r n n' u).mono
    (fun _ _ x => x.imp_right (.imp_right fun y => ⟨y.1.1, y.1.2, y.2⟩)) le_rfl)

theorem Upto.run {B B'} {Φ : α → β → Prop} {c : N.Prog α} {c'} (h : Upto B B' Φ c c') :
    Lift (fun a b => B a ∨ B' b ∨ Φ a b) 0 (N.run c) (N.run c') :=
  run_lift_of fun u => (h u).mono (fun _ _ x => x.imp_right (.imp_right And.left)) le_rfl
end

/-- Two layers over two games that agree until something bad happens. The relations ignore the counts. -/
theorem mid_until {C C' : Cast G RG G' RG'} {soft fee} {g : Game G RG β} {g' : Game G RG ι}
    (Φ : C.ω ℕ Tagged ℕ → g.σ ℕ Tagged ℕ → C'.ω ℕ Tagged ℕ → g'.σ ℕ Tagged ℕ → Prop)
    (B : C.ω ℕ Tagged ℕ → g.σ ℕ Tagged ℕ → Prop) (B' : C'.ω ℕ Tagged ℕ → g'.σ ℕ Tagged ℕ → Prop)
    (tk : ∀ n w s w' s', Φ w s w' s' → Φ w (g.tick n s) w' (g'.tick n s')) (tb : ∀ n w s, B w s → B w (g.tick n s))
    (tb' : ∀ n w s, B' w s → B' w (g'.tick n s))
    (k : ∀ q w s, B w s.2.1 → Lasting (fun o => B o.1.2 o.2.2.1) ((C.step q w).sim (midCnt hard S X ver g) s))
    (k' : ∀ q w s, B' w s.2.1 → Lasting (fun o => B' o.1.2 o.2.2.1) ((C'.step q w).sim (midCnt hard S X ver g') s))
    (step : ∀ q w s w' s' x, Φ w s w' s' → Upto (fun o => B o.1.2 o.2.2.1) (fun o => B' o.1.2 o.2.2.1)
      (fun o o' => o.1.1 = o'.1.1 ∧ o.2.1 = o'.2.1 ∧ o.2.2.2 = o'.2.2.2 ∧ Φ o.1.2 o.2.2.1 o'.1.2 o'.2.2.1)
      ((C.step q w).sim (midCnt hard S X ver g) (0, s, x)) ((C'.step q w').sim (midCnt hard S X ver g') (0, s', x)))
    {t t'} (init : Φ C.init t C'.init t') (A : Adv M Leak G' RG' α) (E E') :
    ((∀ a w s a' w' s', B w s ∨ B' w' s' ∨ a = a' ∧ Φ w s w' s' → E a w s → E' a' w' s') →
      C.midPr hard S X ver soft fee g t A E ≤ C'.midPr hard S X ver soft fee g' t' A E') ∧
    ((∀ a w s a' w' s', B w s ∨ B' w' s' ∨ a = a' ∧ Φ w s w' s' → E' a' w' s' → E a w s) →
      C'.midPr hard S X ver soft fee g' t' A E' ≤ C.midPr hard S X ver soft fee g t A E) := by
  have keep {ι} {C : Cast G RG G' RG'} {g : Game G RG ι} {B : C.ω ℕ Tagged ℕ → g.σ ℕ Tagged ℕ → Prop}
      (tb : ∀ n w s, B w s → B w (g.tick n s))
      (k : ∀ q w s, B w s.2.1 → Lasting (fun o => B o.1.2 o.2.2.1) ((C.step q w).sim (midCnt hard S X ver g) s)) (q s)
      (h : B s.1 s.2.1) : Lasting (fun o => B o.2.1 o.2.2.1) (C.midStep hard S X ver soft fee g q s) := by
    rcases q with q | q | q
    · exact .map fun _ _ _ => tb _ _ _ h
    · rw [midStep_call]
      refine .map fun u o ho => ?_
      have := k q s.1 (0, _, s.2.2) (show B _ (if soft q then s.2.1 else g.tick (fee q) s.2.1) by split; exacts [h, tb _ _ _ h]) u o ho
      dsimp only; split; exacts [tb _ _ _ this, this]
    · exact .of_bis (c' := pure ()) (.pure h)
  have L := (Upto.sim (h := C.midStep hard S X ver soft fee g) (h' := C'.midStep hard S X ver soft fee g')
    (fun s s' => s.2.2 = s'.2.2 ∧ Φ s.1 s.2.1 s'.1 s'.2.1) (fun s => B s.1 s.2.1) (fun s => B' s.1 s.2.1) (keep tb k) (keep tb' k')
    (by
      rintro (q | q | q) ⟨w, s, x⟩ ⟨w', s', _⟩ ⟨rfl, h⟩ - -
      · exact .of_bis (Bis.both _ fun _ => .inr (.inr ⟨rfl, rfl, tk _ _ _ _ _ h⟩))
      · rw [midStep_call, midStep_call]
        refine .map ((step q w _ w' _ x (by dsimp only; split; exacts [h, tk _ _ _ _ _ h])).mono (fun o y => ?_) (fun o y => ?_)
          fun o o' y => .inr (.inr ⟨y.1, y.2.2.1, ?_⟩)) <;> dsimp only <;> split
        exacts [tb _ _ _ y, y, tb' _ _ _ y, y, y.2.1 ▸ tk _ _ _ _ _ y.2.2.2, y.2.2.2]
      · exact .of_bis (.pure (.inr (.inr ⟨rfl, rfl, h⟩)))) A (s := (C.init, t, ([], X.init, {}), []))
      (t := (C'.init, t', ([], X.init, {}), [])) ⟨rfl, init⟩).run
  exact ⟨fun j => (L.pr_le fun a b x => j _ _ _ _ _ _ (x.imp_right (.imp_right fun y => ⟨y.1, y.2.2⟩))).trans_eq (add_zero _),
    fun j => lift_ge L fun a b x => j _ _ _ _ _ _ (x.imp_right (.imp_right fun y => ⟨y.1, y.2.2⟩))⟩

end Sylvanite.Pw
