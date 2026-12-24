import Pingo.Game.Inner.Attempts.Easy

/-! # Pingo: from single calls to whole runs -/
noncomputable section
namespace Pingo.Game.Attempts
open Classical Finset Function
open Common Coin Relation Ledger
open JointTest (Test)
open scoped ENNReal
variable {Γ : Family} (G : Setting Γ)

/-- The simulator under the rules, over the game on attempts. -/
def Setting.guarded := Pingo.guarded G.C (fun y => call (R := Two (fun _ => Out) G.T.Reply) (.inl y)) (fun s : Sim Γ => (s.tapes, s.pick))
  (fake (C := G.C) (h := G.h) (some' := G.pos) (G.h.seen G.d) G.k.pub)
def weight' : Bytes ⊕ Inner Γ → ℕ | .inr (.pool _ L) => L.blocks * L.size | _ => 0
def isAnswer' : Bytes ⊕ Inner Γ → Bool | .inr (.respond ..) => true | _ => false
theorem weight'_inr (x : Inner Γ) : weight' (.inr x) = weight x := by cases x <;> rfl
theorem isAnswer'_inr (x : Inner Γ) : isAnswer' (.inr x) = isAnswer x := by cases x <;> rfl
variable {G}
theorem Link.mono {l s u c a r a' r'} (K : Link G l s u c a r) (ha : a' ≤ a) (hr : r' ≤ r) : Link G l s u c a' r' :=
  { K with pools := (Nat.add_le_add_left ha _).trans K.pools, replies := (Nat.add_le_add_left hr _).trans K.replies }
theorem run_le (all : ∀ x, Joined G x) (D : Outer Γ (Bytes × Sig)) {a r : ℕ} (ha : Weighs weight' D a) (hr : Law.Calls isAnswer' D r)
    {l f s u c} (K : Link G l s u c a r) (t : Fips) :
    mean (lawWith (hostAt 14 G.C G.k.pub G.d.2) D ((l, f, s), t)) (verdict 14 G.k.pub) ≤
      mean (lawWith (under G.below G.guarded) D ((l, f, u), c, t)) fun r => Test.won G.k r.1 r.2.2.1.2.2 r.2.2.2 := by
  induction D generalizing a r l f s u c t with
  | ret v =>
    simp only [lawWith, mean_pure]
    exact mean_mono _ fun w _ => ind_mono fun h => (h.1.resolve_right K.good).imp_right fun n m => n (K.msgs _ m)
  | draw p k ih =>
    simp only [lawWith, mean_bind]
    exact mean_mono _ fun b hb => ih b (ha b hb) (hr b hb) K t
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases x with y | x
    · rw [mean_hostAt_hash, Setting.guarded, guarded_hash, lawWith_call, mean_map]
      rw [show G.below (.inl y) (c, t) = _ from Test.cleanAt_hash y c t, mean_map]
      exact mean_mono _ fun v _ => ih v.1 (ha.2 _) (hr.2 _) K v.2
    by_cases ok : l.Allows G.C s.tapes s.pick x
    · have ok' : l.Allows G.C u.tapes u.pick x := by rwa [K.tapes, K.pick]
      rw [mean_hostAt_allowed ok, Setting.guarded, guarded_allowed (look := fun s : Sim Γ => (s.tapes, s.pick)) ok', mean_map]
      have h1 := ha.1; have h2 := hr.1
      have := all x l s u c (a - weight' (.inr x)) (r - (isAnswer' (.inr x)).toNat) t
        (K.mono (by rw [← weight'_inr]; omega) (by rw [← isAnswer'_inr]; omega)) ok
      refine (this _ _ (fun _ => mean_le_one _ (verdict_le _ _)) fun p q e => ?_).trans_eq (by rw [one_mul, add_zero])
      obtain ⟨⟨y, s'⟩, t'⟩ := p; obtain ⟨⟨y', u'⟩, c', t''⟩ := q
      obtain ⟨rfl, rfl, K'⟩ := e
      exact ih y (ha.2 _) (hr.2 _) K' t'
    · have ok' : ¬ l.Allows G.C u.tapes u.pick x := by rwa [K.tapes, K.pick]
      rw [mean_hostAt_refused ok, Setting.guarded, guarded_refused (look := fun s : Sim Γ => (s.tapes, s.pick)) ok', mean_pure]
      exact ih _ (ha.2 _) (hr.2 _) (K.mono (Nat.sub_le ..) (Nat.sub_le ..)) t
theorem Link.first (T E H) : Link G [] { tapes := T, fair := E, hid := H } { tapes := T, hid := H } (fun _ => none, 0, []) G.N.a G.N.s :=
  ⟨.nil, rfl, rfl, rfl, rfl, rfl, id, nofun, nofun, nofun, fun _ _ => rfl, nofun, fun _ h => (h rfl).elim, Nat.zero_le _,
    fun _ _ _ _ _ _ m => (has_nil m).elim, (Nat.zero_add _).le, (Nat.zero_add _).le⟩
theorem runAt_le_clean (all : ∀ x, Joined G x) (D : G.h.Open → KeyOnly.Public → Outer Γ (Bytes × Sig))
    (ha : Weighs weight' (D (G.h.seen G.d) G.k.pub) G.N.a) (hr : Law.Calls isAnswer' (D (G.h.seen G.d) G.k.pub) G.N.s) :
    runAt 14 G.C G.k.pub G.d.2 (D (G.h.seen G.d) G.k.pub) ≤
      G.T.cleanWin G.N G.k G.drawer (simulated G.C G.h G.pos D (G.h.seen G.d)) := by
  have key (c t) : G.T.cleanAt G.N G.k G.drawer (.inr (.inl ())) (c, t) = .pure (G.k.pub, c, t) := by
    simp only [Test.cleanAt, under, Test.cleanHost, lawWith_pure, PMF.pure_map]
  rw [Test.cleanWin, simulated, mean_lawWith_call_seq, key, mean_pure]
  simp only [mean_lawWith_sample_seq, mean_lawWith_map, mean_lawWith_serve]
  refine mean_mono _ fun T _ => mean_le _ fun E _ => mean_mono _ fun H _ => ?_
  exact run_le all _ ha hr (Link.first T E H) _
theorem runAt_eq_zero {C key} {part : Parts Γ} (h : ¬ Smooths key.1.2) (D) : runAt 14 C key part D = 0 := by
  have e : verdict (Γ := Γ) 14 key = fun _ => 0 := funext fun r => (mean_ind_eq_zero ..).2 fun _ _ e => h (e.2.1 (by norm_num))
  simp only [runAt, e, mean_const]
/-- The hop, from the single calls and the two facts on draws. -/
theorem of_joined (all : ∀ (Γ : Family) (G : Setting Γ) x, Joined G x)
    (plain : ∀ (Γ : Family) (G : Setting Γ) A, Smooths G.k.1.2 → G.T.cleanWin G.N G.k G.drawer A ≤ G.T.realWin G.N G.k G.d A) :
    Game.Attempts := fun Γ C h pos deal D N g L p cs => by
  rw [winsAt_eq, Test.forgery_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_le_one _ fun _ =>
    mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)) (mean_mono _ fun a _ => ?_)
  rw [p.deal, mean_map]
  refine mean_mono _ fun d hd => ?_
  have hd' : d.swap ∈ Γ.deal.support := p.deal ▸ (PMF.mem_support_map_iff ..).2 ⟨d, hd, rfl⟩
  by_cases even : Smooths a.2
  · let G : Setting Γ := ⟨C, h, pos, ⟨N.a, N.r, L⟩, (a, d.2), d.1, facts p hd', p.fits _ hd'⟩
    exact (runAt_le_clean (G := G) (all Γ G) D (cs _ _).2.2.2.2 (cs _ _).2.2.2.1).trans (plain Γ G _ even)
  · exact (runAt_eq_zero (key := (a, image a.2 d.2)) even _).trans_le bot_le
end Pingo.Game.Attempts
