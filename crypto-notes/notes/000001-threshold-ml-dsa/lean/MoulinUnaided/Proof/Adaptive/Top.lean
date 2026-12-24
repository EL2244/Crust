import MoulinUnaided.Proof.Adaptive.Run
/-! # The end of the run, and the theorem -/
noncomputable section
namespace MoulinUnaided.Adaptive
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
variable {Q : Caps} {g : Table} {w : Log (scheme Q)} {b : Board} {h₀ : Holding τ'}

theorem honest_iff (w : Log (scheme Q)) (h : Holding τ') (c : ℕ) : (model Q).Honest w h c ↔ ¬ w.Corrupt c := by
  simp [Model.Honest, Log.Party, model, Model.adaptive, Model.static, scheme]
theorem fit_few {c : Committee τ} {k : Key} (small : #c.parties ≤ 128) (f : (model Q).Fit w (unhold ⟨k, c⟩)) : Few c (order w) :=
  ⟨small, by simpa only [honest_iff, not_not, ← mem_order, unhold, unplain] using f.1⟩
/-- The protected key is that of the one key generation. -/
theorem Known.root (K : Known w b) (P : (model Q).Protects w true h₀) :
    ∃ s x y, b.keyed s = some x ∧ x.old = none ∧ b.kept s = some y ∧ h₀ = unhold ⟨y.1, x.c⟩ := by
  obtain ⟨(f | ⟨c, -, i, -, run, aux, st, nt⟩), -⟩ := P
  · exact f.elim
  obtain ⟨t, x, y, st', ex, fits, ky, e⟩ := K.key i run _ nt
  have := K.once i run _ _ st st'
  rcases eo : t.old with _ | o <;> simp only [Told.cmd, eo, Option.elim] at this
  · refine ⟨_, x, y, ex, by simp [fits.1, eo], ky, ?_⟩
    obtain ⟨k, cm⟩ := h₀
    cases this
    simp only at e
    rw [e, fits.2.2.1]; rfl
  · cases this
/-- The parties of `S` that are honest at the end agreed to a resharing, so it counts as agreed. -/
theorem Known.agreed' (K : Known w b) {t : Told} {o : ℕ × Holding τ} (eo : t.old = some o) (act : Board.Acts o.2 t.S)
    (all : ∀ j ∈ t.S, ¬ w.Corrupt j → (j, t) ∈ b.agreed) : (model Q).Agreed w true (unhold o.2) (unplain t.c) := by
  refine ⟨.reshare t.sid o.1 t.S false, act.2.trans (card_le_card fun j hj => mem_filter.2 ⟨act.1 hj, ?_⟩)⟩
  by_cases c : w.Corrupt j
  · exact .inr fun z => (honest_iff ..).1 z c
  · obtain ⟨⟨run, st⟩, -⟩ := K.agreed j t (all j hj c)
    exact .inl ⟨j, rfl, run, by simpa only [Told.cmd, eo, Option.elim] using st⟩
theorem Known.reach (K : Known w b) (P : (model Q).Protects w true h₀) {t : ℕ} (c : Chain b t) :
    ∀ x, b.keyed t = some x → (model Q).Reach w true h₀ (unhold ⟨h₀.key, x.c⟩) ∧ ∀ y, b.kept t = some y → y.1 = h₀.key := by
  obtain ⟨s, z, y₀, a1, a2, a3, rfl⟩ := K.root P
  induction c with
  | gen e eo =>
    intro x ex
    cases e.symm.trans ex
    cases K.alone _ _ _ _ e a1 eo a2
    cases e.symm.trans a1
    exact ⟨.first, fun y hy => by cases a3.symm.trans hy; rfl⟩
  | @next t x o e eo _ ih =>
    intro x' ex
    cases e.symm.trans ex
    obtain ⟨-, -, -, tt, rfl, fits, all, act⟩ := K.keyed t x e
    rcases et : tt.old with _ | oh
    · simp [fits.1, et] at eo
    obtain rfl : oh.1 = o := by simpa [fits.1, et] using eo
    obtain ⟨zo, yo, b1, b2, b3⟩ := hold_some (fits.2.2.2 oh et)
    obtain ⟨r, k⟩ := ih zo b1
    have ag := K.agreed' et (act oh et) all
    rw [b3, k yo b2] at ag
    refine ⟨fits.2.2.1 ▸ r.next ag, fun y hy => ?_⟩
    obtain ⟨x', e', a⟩ := K.kept _ y hy
    cases e.symm.trans e'
    obtain ⟨y', c1, c2⟩ := a _ eo
    cases b2.symm.trans c1
    exact c2 ▸ k yo b2
theorem Known.few (K : Known w b) (P : (model Q).Protects w true h₀) {t : ℕ} {x : Keyed} (e : b.keyed t = some x) : Few x.c (order w) :=
  fit_few (K.keyed t x e).1 (P.2 _ (K.reach P (K.keyed t x e).2.1 x e).1)
theorem Known.line (K : Known w b) (P : (model Q).Protects w true h₀) {t : ℕ} (c : Chain b t) :
    ∀ x j, b.keyed t = some x → (j, t) ∈ b.stored → (model Q).Line w true h₀ (unhold ⟨h₀.key, x.c⟩) := by
  induction c with
  | gen e eo =>
    intro x j ex _
    obtain ⟨s, z, y₀, a1, a2, a3, rfl⟩ := K.root P
    cases e.symm.trans ex
    cases K.alone _ _ _ _ e a1 eo a2
    cases e.symm.trans a1
    exact .first
  | @next t x o e eo co ih =>
    intro x' j ex hj
    cases e.symm.trans ex
    obtain ⟨-, -, -, tt, rfl, fits, all, act⟩ := K.keyed t x e
    rcases et : tt.old with _ | oh
    · simp [fits.1, et] at eo
    obtain rfl : oh.1 = o := by simpa [fits.1, et] using eo
    obtain ⟨zo, yo, b1, b2, b3⟩ := hold_some (fits.2.2.2 oh et)
    have k := (K.reach P co zo b1).2 yo b2
    have ag := K.agreed' et (act oh et) all
    have ac := act oh et
    rw [b3] at ac
    obtain ⟨i, hi, ci⟩ := exists_honest (c := zo.c) (bad := w.Corrupt)
      ((card_le_card (monotone_filter_right _ fun j _ c => (mem_order w j).2 c)).trans_lt (K.few P b1).2) ac.1 ac.2
    have ln := ih zo i b1 ((K.agreed i tt (all i hi ci)).2 oh et)
    obtain ⟨run, t', x', y, e', st, nt, m, ex', fits', ky⟩ := K.stored j _ hj
    cases e.symm.trans ex'
    rcases et' : t'.old with _ | oh'
    · simp [fits'.1, et'] at eo
    have same : oh'.2 = oh.2 := by
      have : oh'.1 = oh.1 := by simpa [fits'.1, et'] using eo
      exact Option.some.inj ((fits'.2.2.2 oh' et').symm.trans (this ▸ fits.2.2.2 oh et))
    have ky' := (K.reach P (K.keyed _ x e).2.1 x e).2 y ky
    rw [b3, k, ← fits.2.2.1] at ag
    refine Model.Line.next (h := unhold ⟨h₀.key, zo.c⟩) (new := unplain x.c) (c' := j) ln ag (fits'.2.2.1 ▸ m) ⟨j, rfl, run, .reshare t'.sid oh'.1 t'.S true, ?_, ky' ▸ nt⟩
    simpa only [Told.cmd, et', Option.elim, same, b3, k, ← fits'.2.2.1] using st

def verdict (g : Table) (key : Key) (msg : Bytes) (sig : Sig) : PMF Prop :=
  fixed g (do accepts (call <| Oracle.hash ·) 55 ⟨key.1, ← call (Oracle.expandA key.1), key.2⟩ msg sig)
theorem real_end (a : Forgery τ') (s : RS Q) : mean (fixed g (win Q a s)) ind =
    mean (verdict g a.origin.key a.msg a.sig) fun ok => ind ((ok ∧ (model Q).Protects s.log true a.origin) ∧
      (model Q).New s.log (Sent s.log) false 4 a) := by
  simp only [win, Model.forged, Model.valid, Hop.fixed_bind, Hop.fixed_pure, mean_bind, mean_pure]; rfl
theorem core_end {p : Core.Public} {key : Key} (hk : p.key = some key) (msg : Bytes) (sig : Sig) :
    fixed g (Core.wins (msg, sig) p) true = mean (verdict g key msg sig) fun ok => ind (ok ∧ msg ∉ p.signed) := by
  rw [← mean_ind_eq]
  simp only [Core.wins, hk, Option.elim, verdict, Hop.fixed_bind, Hop.fixed_pure, mean_bind, mean_pure, decide_eq_true_eq]

theorem at_table (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ')) (g : Table) (s₀ : Pair) :
    let x : Unit × (ℕ → Option Unit) := ((), fun i => if i ∈ C then some () else none)
    let w : Log (scheme Q) := ⟨(), C.toList.map .corrupt⟩
    mean (lawWith (realHost Q g) (A x) ⟨w, fun _ => (), .empty, s₀⟩) (fun r => mean (fixed g (win Q r.1 r.2)) ind) ≤
      mean (lawWith (under (core Q g) (host Q)) (A x) ((w, .empty, ⟨0, 0, 0, fun _ => none⟩), .init, ⟨s₀, default, default, 0⟩))
        fun r => fixed g (Core.wins (r.1.msg, r.1.sig) r.2.2.1) true := by
  intro x w
  have K₀ : Known (Q := Q) w .empty :=
    ⟨fun _ _ _ _ ⟨_, _, h⟩ => by simp [w] at h, fun _ _ _ h => (by cases h), fun _ _ h => h.elim, fun _ _ h => h.elim,
      fun _ _ _ ⟨_, _, _, h, _⟩ => by simp [w] at h, fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ h => h.elim, fun _ _ h => h.elim⟩
  let F (r : Forgery τ' × RS Q) : ℝ≥0∞ := ind (Known r.2.log r.2.shared.1) * mean (fixed g (win Q r.1 r.2)) ind
  refine le_trans (b := mean (lawWith (realHost Q g) (A x) ⟨w, fun _ => (), .empty, s₀⟩) F) (mean_mono _ fun r hr => ?_) ?_
  · simp [F, ind_pos (lawWith_inv (Inv := fun s : RS Q => Known s.log s.shared.1) (fun x s K r hr => (real_move x s r hr).2.2 K) _ K₀ r hr)]
  have won {r : Forgery τ' × RS Q} (h : F r ≠ 0) : Known r.2.log r.2.shared.1 ∧ (model Q).Protects r.2.log true r.1.origin ∧
      (model Q).New r.2.log (Sent r.2.log) false 4 r.1 := by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    refine ⟨by by_contra c; exact h1 (ind_neg c), ?_⟩
    by_contra c
    exact h2 (by rw [real_end, mean_ind_eq_zero]; exact fun _ _ z => c ⟨z.1.2, z.2⟩)
  have := _root_.Adaptive.Cells.claim _ _ _ _ _ _ (realHost Q g) (under (core Q g) (host Q)) (.pure ⟨w, fun _ => (), .empty, s₀⟩)
    (.pure ((w, .empty, ⟨0, 0, 0, fun _ => none⟩), .init, ⟨s₀, default, default, 0⟩)) (fun s => (order s.log, s.shared.1.listed))
    (fun t => (order t.1.1, t.1.2.1.listed)) Open (Inv g) F
    (fun r => fixed g (Core.wins (r.1.msg, r.1.sig) r.2.2.1) true) (fun r h => ?_) shut (fun l => ?_)
    (fun l x s t _ I => one_move l x s t I) (fun r => ?_) (fun a s t I h => ?_) (A x)
  · simpa only [PMF.pure_bind] using this
  · obtain ⟨K, P, -⟩ := won h
    exact ⟨List.prefix_rfl, fun t x e => ⟨K.few P e, fun c y hy => by simp [c] at hy⟩, fun _ _ => id⟩
  · refine Coupled.pure (or_iff_not_imp_left.2 fun o => ?_)
    obtain ⟨rem, e⟩ := (not_not.1 o).1
    refine ⟨rfl, rem, e.symm, ⟨fun _ _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ _ h => h.elim,
      fun _ _ _ h => (by cases h), fun _ _ h => h.elim, fun _ _ h => h.elim, Nat.zero_le _, fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩,
      fun j => by rw [← e, List.mem_append, mem_order], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl,
      fun _ _ h => (by cases h), fun _ => ⟨rfl, rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩,
      fun _ h => (by cases h), ∅, subset_rfl, rfl, by simp⟩
  · simpa using mul_le_mul' (ind_le_one (Known r.2.log r.2.shared.1)) (mean_le_one _ fun a => ind_le_one a)
  · obtain ⟨K, P, N⟩ := won h
    obtain ⟨el, rem, -, T, W⟩ := I
    refine ⟨by rw [el, W.listed], ?_⟩
    have key : t.2.1.key = some a.origin.key := by
      obtain ⟨s₀, z, y, -, -, k, e⟩ := K.root P
      rw [(W.key _ y k).1, show a.origin = _ from e]; rfl
    have new : a.msg ∉ t.2.1.signed := fun m => by
      obtain ⟨r, er, Fl⟩ := W.signed _ m
      obtain ⟨y, ey⟩ := batch_of Fl.1
      replace ey : s.shared.1.batch r.sid = some y := ey
      obtain ⟨hd, hh, act, -⟩ := T.batch _ y ey
      have app (j : ℕ) (hj : j ∈ y.S) (c : ¬ s.log.Corrupt j) : Sent s.log j (reqOf hd y.S r) := by
        obtain ⟨y', h', run, a1, a2, a3, a4⟩ := K.sign j r (Fl.2 j (by simp [Board.honest, Board.set, Place.name, Place.ctx, ey, hj, c]))
        cases ey.symm.trans a1; cases hh.symm.trans a2
        exact ⟨run, a3, a4⟩
      obtain ⟨z, ky, ez, ek, rfl⟩ := hold_some hh
      obtain ⟨y', ey', st⟩ := T.before _ _ (T.before _ _ (K.passed (T.before _ _ (Fl.2 _ (surv_mem W T Fl.1)))))
      cases ey.symm.trans ey'
      have ch := (K.keyed _ z ez).2.1
      have ln := K.line P ch z _ ez st
      rw [← (K.reach P ch z ez).2 ky ek] at ln
      refine N _ ln ⟨reqOf ⟨ky.1, z.c⟩ y.S r, ⟨rfl, er⟩, ?_, fun j hj c => app j hj ((honest_iff ..).1 c), fun z => by cases z⟩
      refine act.2.trans (card_le_card fun j hj => mem_filter.2 ⟨act.1 hj, ?_⟩)
      by_cases c : s.log.Corrupt j
      · exact .inr fun z => (honest_iff ..).1 z c
      · exact .inl (app j hj c)
    simp only [F, ind_pos K, one_mul]
    rw [real_end, core_end key]
    exact mean_ind_mono _ fun ok _ z => ⟨z.1.1, new⟩

theorem fixed_serve {Q₁ α σ : Type} {R₁ : Q₁ → Type} (h : (x : Q₁) → σ → Prog Oracle Oracle.Answer (R₁ x × σ)) (p : Prog Q₁ R₁ α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih => exact (Hop.fixed_bind g _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
instance (z : Oracle) : Countable z.Answer := by cases z <;> infer_instance

attribute [local irreducible] Core.wins win Core.answer Model.answer host in
theorem toCore_holds : ToCore := by
  intro Q C A
  unfold forgery Model.adv Env.Pr Core.game
  rw [Hop.chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  set G := (model Q).game C (win Q) A
  have e : (Env.random Oracle.law).law G True = lazy Oracle.law ((fun P : Prop => decide P) <$> G) (fun _ => none) true := by
    rw [lazy_eq_lawWith, Env.law_true, ← mean_ind_eq, mean_map]
    erw [mean_lawWith_map, mean_pure]
    simp only [decide_eq_true_eq]
  rw [e]
  have := Hop.lazy_le Oracle.law ((fun P : Prop => decide P) <$> G) (Hop.play ((fun s => ((), Core.Public.init,
    (⟨s, default, default, 0⟩ : Core.Secrets))) <$> sample Stock.key) (Core.answer Q) (fun o σ => Core.wins o σ.1) (toCore Q C A))
    (pure false) 1 0 fun g => ?_
  · simpa [lazy, pure] using this
  rw [one_mul, add_zero, Hop.fixed_pure, ← mean_ind_eq, ← mean_ind_eq (fixed g _), Hop.fixed_map, mean_map]
  refine le_add_right ?_
  simp only [G, Model.game, Model.play, Hop.play, toCore, Hop.fixed_bind, Hop.fixed_map, fixed_sample, mean_bind, mean_map,
    decide_eq_true_eq, fixed_serve, lawWith_map, mean_ind_eq]
  have app {β : Type} (p : PMF β) (f : β → PMF Bool) : (p.bind f) true = mean p fun a => f a true := PMF.bind_apply ..
  have su : fixed g (scheme Q).setup = Stock.key.map fun s => ((), fun _ => (), Board.empty, s) := by
    rfl
  rw [su, app]
  erw [mean_map, mean_map]
  refine mean_mono _ fun s₀ _ => ?_
  rw [app, mean_map]
  have key := at_table C A g s₀
  dsimp only at key
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · congr!
    exact congrArg A (Prod.ext rfl (funext fun i => by by_cases c : i ∈ C <;> simp [c] <;> rfl))
  exact (mean_lawWith_serve (core Q g) (host Q) (A ((), fun i => if i ∈ C then some () else none))
    (⟨(), C.toList.map .corrupt⟩, .empty, ⟨0, 0, 0, fun _ => none⟩) (.init, ⟨s₀, default, default, 0⟩)
    fun r => fixed g (Core.wins (r.1.1.msg, r.1.1.sig) r.2.1) true).symm
theorem signing_of (h : Core.Simulated) : Signing := fun Q C A => (toCore_holds Q C A).trans (h Q _)
end MoulinUnaided.Adaptive
