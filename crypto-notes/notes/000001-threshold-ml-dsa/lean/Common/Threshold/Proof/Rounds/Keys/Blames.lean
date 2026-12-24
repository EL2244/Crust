import Common.Threshold.Proof.Rounds.Keys.Session
import Common.Threshold.Proof.Rounds.Form
/-! # The toy of keys meets the goals of blame -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {mobile : Prop}
  {rule : Log (scheme Φ .none) → Fin N → ℕ → Command (types F G N) ⊕ In G N → Prop} {B : Cheaters (scheme Φ .none)}

/-- A goal that no end of a session wins has chance 0. -/
theorem never (free : ∀ w i run x, run.unpair.1 = B.name → rule w i run x) (C n) (win : ℕ → Goal (scheme Φ .none) (List (Rec Φ)))
    (empty : ∀ g c, fixed g (win B.name [] c) True = 0)
    (last : ∀ g t l x z, Ends g B.name l t mobile rule x z → fixed g (win B.name (closing t l x.1 z) z.2.2) True = 0) :
    FixedAndRandom fun E => (Lead Φ).adv B (model Φ .none mobile rule) E C n win = 0 := by
  refine (fixedAndRandom_le ((model Φ .none mobile rule).game C (win B.name) ((Lead Φ).beside B n)) (ε := 0) fun g => ?_).imp
    fun E h => le_antisymm h (Env.pr_nonneg _ _)
  show (Lead Φ).adv B _ (.fixed g) C n win ≤ 0
  rw [adv_fixed]
  refine (ENNReal.toReal_mono ENNReal.zero_ne_top (mean_le _ fun r hr => ?_)).trans_eq ENNReal.toReal_zero
  let V : ℕ → Book F G N → Post Φ → List (Rec Φ) → State Φ → ℝ≥0∞
    | 0, _, _, l, c => fixed g (win B.name l c) True
    | _ + 1, m, u, l, c => if Inv B.name m u l c then 0 else ⊤
  refine (mean_life_le B V (fun l c => fixed g (win B.name l c) True) (fun _ _ _ _ => le_rfl) (fun n m u l c p => ?_) n _ _ _ _ (start C r)).trans ?_
  · simp only [V]
    split_ifs with h
    · refine mean_le _ fun y hy => ?_
      have h' : Inv B.name m y.1.2 l y.2 :=
        Plays.keeps (I := fun a => Inv B.name m a.1 l a.2) (fun _ _ i m => i.moves m) (plays_of_guarded p u c y hy) h
      refine ((ends (g := g) (mobile := mobile) free h' y.1.1).mono fun x z e => ?_).value_le
      cases n with
      | zero => exact (last g _ _ _ _ e).le
      | succ n => exact (if_pos e.1).le
    · exact le_top
  · cases n with
    | zero => exact (empty g _).le
    | succ n => exact (if_pos (Inv.start C r hr)).le
theorem signing_zero {g} {win : ℕ → Goal (scheme Φ .none) (List (Rec Φ))} {s l c}
    (h : (∃ r ∈ l.head?, ∃ h P m, r.task = .sign h P m) → fixed g (win s l c) True = 0) : fixed g (signing win s l c) True = 0 := by
  refine fixed_false_of_support g fun a ha => ?_
  obtain ⟨b, hb, ha⟩ := (mem_support_fixed_bind g).1 ha
  obtain rfl : a = _ := by simpa using ha
  rintro ⟨p, q⟩
  exact (PMF.mem_support_iff _ _).1 (eq_true q ▸ hb) (h p)
theorem mem_pure {g : Hash G → F} {P b : Prop} (h : b ∈ (fixed g (pure P : Prog (Hash G) (fun _ => F) Prop)).support) : b = P := by
  simpa using h
theorem blames : Blames := by
  intro F G _ _ _ N Φ mobile rule B C n free
  have nil : ∀ (g : Hash G → F) P (c : State Φ), fixed g ((Lead Φ).goal B.name (model Φ .none mobile rule) P [] c) True = 0 := fun g P c => by
    simp [Coordinator.goal]
  have framed : ∀ k g t l x z, Ends g B.name l t mobile rule x z → (k = 2 ∨ k = 1 ∧ ∃ h P m, t = .sign h P m) →
      fixed g ((Lead Φ).framed (model Φ .none mobile rule) k B.name (closing t l x.1 z) z.2.2) True = 0 := fun k g t l x z e hk =>
    goal_zero fun sf au d _ b hb => mem_pure hb ▸ fun ⟨f, hf, no⟩ => no <| by
      have := (e.2 sf (allFair_of (au trivial))).1 f hf
      rcases hk with rfl | ⟨rfl, s⟩
      exacts [this.1, this.2 s]
  have unexplained : ∀ k g t l x z, Ends g B.name l t mobile rule x z → (k = 2 ∨ k = 1 ∧ ∃ h P m, t = .sign h P m) →
      fixed g ((Lead Φ).unexplained (model Φ .none mobile rule) {} k B.name (closing t l x.1 z) z.2.2) True = 0 :=
    fun k g t l x z e hk => goal_zero fun sf au d hd b hb => mem_pure hb ▸ fun ⟨due, has, nd, no⟩ => by
      obtain ⟨p, q⟩ := e.2 sf (allFair_of (au trivial))
      cases hf : x.1.found with
      | nil => exact nd (q due has hf d hd)
      | cons f fs =>
        have m : f ∈ x.1.found := hf ▸ List.mem_cons_self
        rcases hk with rfl | ⟨rfl, s⟩
        exacts [no f m (p f m).1, no f m ((p f m).2 s)]
  have sg : ∀ {t l v} {z : Spot Φ}, (∃ r ∈ (closing t l v z).head?, ∃ h P m, r.task = .sign h P m) → ∃ h P m, t = .sign h P m := by
    rintro t l v z ⟨_, ⟨⟩, h⟩; exact h
  refine (never free C n _ (fun g => nil g _) fun g t l x z e => framed 2 g t l x z e (.inl rfl)).and <|
    (never free C n _ (fun g => nil g _) fun g t l x z e => unexplained 2 g t l x z e (.inl rfl)).and <|
    (never free C n _ (fun g c => signing_zero fun _ => nil g _ c) fun g t l x z e =>
      signing_zero fun s => framed 1 g t l x z e (.inr ⟨rfl, sg s⟩)).and <|
    (never free C n _ (fun g c => signing_zero fun _ => nil g _ c) fun g t l x z e =>
      signing_zero fun s => unexplained 1 g t l x z e (.inr ⟨rfl, sg s⟩)).and ?_
  refine never free C n ((Lead Φ).misled (model Φ .none mobile rule) fun _ => 1) (fun g => nil g _) fun g t l x z e =>
    goal_zero fun sf au d hd b hb => ?_
  rw [mem_pure hb]
  rintro ⟨⟨X, D⟩, hk, no⟩
  apply no
  obtain ⟨h, -, md, kind, big, inc, all⟩ := (e.1.fine _ List.mem_cons_self).made (fun j n => auth_of (au trivial) n) hk
  have fit : (model Φ .none mobile rule).Fitting z.2.2.log h.com := by
    rcases kind with q | ⟨y, q⟩
    · exact sf.2.1 _ q
    · dsimp only at q; subst q; exact (sf.2.2 _ rfl).1
  obtain ⟨j, hj, cl⟩ : ∃ j ∈ D, z.2.2.log.Clean j := by
    by_contra no
    push Not at no
    exact absurd (big.trans (card_le_card fun j hj => mem_filter.2 ⟨inc hj, no j hj⟩)) (not_le.2 fit.1)
  exact ⟨h, whole_of md kind all, card_pos.2 ⟨j, (@mem_filter _ _ (_) _ _).2 ⟨hj, cl, .inl (all j hj cl), False.elim⟩⟩⟩
theorem blamesInForm : BlamesInForm := by
  intro F G _ _ _ N Φ mobile K M
  have all := fun B C n => blames F G N Φ mobile (fun _ _ _ _ => True) B C n fun _ _ _ _ _ => trivial
  refine Form.claims_of ⟨nofun, fun c _ pos big => ⟨⟨pos, Nat.zero_le _⟩, by
      rintro a (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact ⟨big, le_rfl⟩⟩⟩ (fun _ _ _ => le_rfl)
    (fun B C n => Form.refused_zero B C n fun _ _ _ _ _ => trivial) (fun B C n => (all B C n).imp fun _ h => h.2.2.2.2)
    fun B C n => (all B C n).imp fun _ h win hw => ?_
  rcases List.mem_cons.1 hw with rfl | hw
  · exact h.1.le
  · rw [List.mem_singleton.1 hw]; exact h.2.1.le
end Common.Threshold.Rounds.Keys
