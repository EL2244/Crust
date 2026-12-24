import MoulinUnaided.Adaptive.Refused.Statement
import MoulinUnaided.Proof.Adaptive.Top
import MoulinUnaided.Proof.Adaptive.Composed
import MoulinUnaided.Proof.Core.All
import Common.Threshold.Refused.Proof.Bearing
/-! # The step to the core reads only the committees of the key sessions that started -/
noncomputable section
namespace MoulinUnaided.Adaptive.Refused.Proof
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
variable {Q : Caps} {g : Table} {w : Log (scheme Q)} {b : Board} {h₀ : Holding τ'}

/-- The key was born, and the receivers of each key session stay below their threshold. -/
def Kept (w : Log (scheme Q)) (b : Board) (h₀ : Holding τ') : Prop :=
  w.Born h₀ ∧ ∀ sid x, b.keyed sid = some x → #(x.c.parties.filter w.Corrupt) < x.c.T
theorem root (K : Known w b) (P : Kept w b h₀) :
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
theorem reach (K : Known w b) (P : Kept w b h₀) {t : ℕ} (c : Chain b t) :
    ∀ x, b.keyed t = some x → (model Q).Reach w true h₀ (unhold ⟨h₀.key, x.c⟩) ∧ ∀ y, b.kept t = some y → y.1 = h₀.key := by
  obtain ⟨s, z, y₀, a1, a2, a3, rfl⟩ := root K P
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
theorem few (K : Known w b) (P : Kept w b h₀) {t : ℕ} {x : Keyed} (e : b.keyed t = some x) : Few x.c (order w) :=
  ⟨(K.keyed t x e).1, by simpa only [mem_order] using P.2 t x e⟩
theorem line (K : Known w b) (P : Kept w b h₀) {t : ℕ} (c : Chain b t) :
    ∀ x j, b.keyed t = some x → (j, t) ∈ b.stored → (model Q).Line w true h₀ (unhold ⟨h₀.key, x.c⟩) := by
  induction c with
  | gen e eo =>
    intro x j ex _
    obtain ⟨s, z, y₀, a1, a2, a3, rfl⟩ := root K P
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
    have k := (reach K P co zo b1).2 yo b2
    have ag := K.agreed' et (act oh et) all
    have ac := act oh et
    rw [b3] at ac
    obtain ⟨i, hi, ci⟩ := exists_honest (c := zo.c) (bad := w.Corrupt)
      ((card_le_card (monotone_filter_right _ fun j _ c => (mem_order w j).2 c)).trans_lt (few K P b1).2) ac.1 ac.2
    have ln := ih zo i b1 ((K.agreed i tt (all i hi ci)).2 oh et)
    obtain ⟨run, t', x', y, e', st, nt, m, ex', fits', ky⟩ := K.stored j _ hj
    cases e.symm.trans ex'
    rcases et' : t'.old with _ | oh'
    · simp [fits'.1, et'] at eo
    have same : oh'.2 = oh.2 := by
      have : oh'.1 = oh.1 := by simpa [fits'.1, et'] using eo
      exact Option.some.inj ((fits'.2.2.2 oh' et').symm.trans (this ▸ fits.2.2.2 oh et))
    have ky' := (reach K P (K.keyed _ x e).2.1 x e).2 y ky
    rw [b3, k, ← fits.2.2.1] at ag
    refine Model.Line.next (h := unhold ⟨h₀.key, zo.c⟩) (new := unplain x.c) (c' := j) ln ag (fits'.2.2.1 ▸ m) ⟨j, rfl, run, .reshare t'.sid oh'.1 t'.S true, ?_, ky' ▸ nt⟩
    simpa only [Told.cmd, et', Option.elim, same, b3, k, ← fits'.2.2.1] using st
theorem real_end (a : Forgery τ') (s : RS Q) : mean (fixed g (win Q a s)) ind =
    mean (verdict g a.origin.key a.msg a.sig) fun ok => ind ((ok ∧ (model Q).bearing.Protects s.log true a.origin) ∧
      Held s ∧ (model Q).New s.log (Sent s.log) false 4 a) := by
  simp only [win, Model.forged, Model.valid, Hop.fixed_bind, Hop.fixed_pure, mean_bind, mean_pure]; rfl
theorem known_start (C : Finset ℕ) : Known (Q := Q) ⟨(), C.toList.map .corrupt⟩ .empty :=
  ⟨fun _ _ _ _ ⟨_, _, h⟩ => by simp at h, fun _ _ _ h => (by cases h), fun _ _ h => h.elim, fun _ _ h => h.elim,
    fun _ _ _ ⟨_, _, _, h, _⟩ => by simp at h, fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun _ h => h.elim, fun _ _ h => h.elim⟩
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
  have won {r : Forgery τ' × RS Q} (h : F r ≠ 0) : Known r.2.log r.2.shared.1 ∧ Kept r.2.log r.2.shared.1 r.1.origin ∧
      (model Q).New r.2.log (Sent r.2.log) false 4 r.1 := by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    refine ⟨by by_contra c; exact h1 (ind_neg c), ?_⟩
    by_contra c
    exact h2 (by rw [real_end, mean_ind_eq_zero]; exact fun _ _ z => c ⟨⟨z.1.2.1, z.2.1⟩, z.2.2⟩)
  have := _root_.Adaptive.Cells.claim _ _ _ _ _ _ (realHost Q g) (under (core Q g) (host Q)) (.pure ⟨w, fun _ => (), .empty, s₀⟩)
    (.pure ((w, .empty, ⟨0, 0, 0, fun _ => none⟩), .init, ⟨s₀, default, default, 0⟩)) (fun s => (order s.log, s.shared.1.listed))
    (fun t => (order t.1.1, t.1.2.1.listed)) Open (Inv g) F
    (fun r => fixed g (Core.wins (r.1.msg, r.1.sig) r.2.2.1) true) (fun r h => ?_) shut (fun l => ?_)
    (fun l x s t _ I => one_move l x s t I) (fun r => ?_) (fun a s t I h => ?_) (A x)
  · simpa only [PMF.pure_bind] using this
  · obtain ⟨K, P, -⟩ := won h
    exact ⟨List.prefix_rfl, fun t x e => ⟨few K P e, fun c y hy => by simp [c] at hy⟩, fun _ _ => id⟩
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
      obtain ⟨s₀, z, y, -, -, k, e⟩ := root K P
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
      have ln := line K P ch z _ ez st
      rw [← (reach K P ch z ez).2 ky ek] at ln
      refine N _ ln ⟨reqOf ⟨ky.1, z.c⟩ y.S r, ⟨rfl, er⟩, ?_, fun j hj c => app j hj ((honest_iff ..).1 c), fun z => by cases z⟩
      refine act.2.trans (card_le_card fun j hj => mem_filter.2 ⟨act.1 hj, ?_⟩)
      by_cases c : s.log.Corrupt j
      · exact .inr fun z => (honest_iff ..).1 z c
      · exact .inl (app j hj c)
    simp only [F, ind_pos K, one_mul]
    rw [real_end, core_end key]
    exact mean_ind_mono _ fun ok _ z => ⟨z.1.1, new⟩
attribute [local irreducible] Core.wins win Core.answer Model.answer host in
theorem toCore_le (Q C A) : forgery Q C A ≤ (Core.game Q).chance (toCore Q C A) := by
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
attribute [local irreducible] win Adaptive.win Model.answer in
theorem stricter (Q C A) : Adaptive.forgery Q C A ≤ forgery Q C A := by
  unfold Adaptive.forgery forgery Model.adv Env.Pr
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have e (G : Prog Oracle Oracle.Answer Prop) :
      (Env.random Oracle.law).law G True = lazy Oracle.law ((fun P : Prop => decide P) <$> G) (fun _ => none) true := by
    rw [lazy_eq_lawWith, Env.law_true, ← mean_ind_eq, mean_map]
    erw [mean_lawWith_map, mean_pure]
    simp only [decide_eq_true_eq]
  rw [e, e]
  have := Hop.lazy_le Oracle.law ((fun P : Prop => decide P) <$> (model Q).game C (Adaptive.win Q) A)
    ((fun P : Prop => decide P) <$> (model Q).game C (win Q) A) (pure false) 1 0 fun g => ?_
  · simpa [lazy, pure] using this
  rw [one_mul, add_zero, Hop.fixed_pure, ← mean_ind_eq, ← mean_ind_eq (fixed g _), Hop.fixed_map, Hop.fixed_map, mean_map, mean_map]
  refine le_add_right ?_
  have su : fixed g (scheme Q).setup = Stock.key.map fun s => ((), fun _ => (), Board.empty, s) := by
    rfl
  simp only [Model.game, Hop.fixed_bind, mean_bind, decide_eq_true_eq]
  refine mean_mono _ fun r hr => ?_
  simp only [Model.play, Hop.fixed_bind, fixed_serve, su] at hr
  obtain ⟨d, hd, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨s₀, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  have K : Known r.2.log r.2.shared.1 := lawWith_inv (h := realHost Q g) (Inv := fun s : RS Q => Known s.log s.shared.1)
    (fun x s K r hr => (real_move x s r hr).2.2 K) _ (known_start C) r hr
  refine (Adaptive.real_end r.1 r.2).trans_le (le_trans (mean_ind_mono _ fun ok _ z => ?_) (real_end r.1 r.2).ge)
  exact ⟨⟨z.1.1, z.1.2.1, fun _ _ => trivial⟩, fun t x e => by simpa only [mem_order] using (K.few z.1.2 e).2, z.2⟩
theorem signing : Signing := fun Q C A => ⟨stricter Q C A, toCore_le Q C A, (toCore_le Q C A).trans (Core.simulated Q _)⟩
theorem secure : IdealSigner.Classical → Secure := by
  intro ideal Q C A α n M range calls sends cap
  obtain ⟨f', e'⟩ := simulator_eq Q
  let first : (Unit × (ℕ → Option Unit)) × Log (scheme Q) × Board × Memo :=
    (((), fun i => if i ∈ C then some () else .none), ⟨(), C.toList.map .corrupt⟩, .empty, ⟨0, 0, 0, fun _ => .none⟩)
  have L := lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ first (fun r : Forgery τ' × _ => (r.1.msg, r.1.sig)) (cheap_holds Q)
  have e : toCore Q C A = (layerOf first (host Q) fun r : Forgery τ' × _ => (r.1.msg, r.1.sig)).run A :=
    funext fun _ => (L.1 A).symm
  obtain ⟨h₁, h₂⟩ := L.2.1 A n M calls sends
  obtain ⟨h₃, h₄⟩ := (lightHosts _ _ _ _ _ _ _ _ _ _ _ _ _ f' _ (Core.cheap Q)).2.1 _ _ _ h₁ h₂
  rw [← e, ← e'] at h₃ h₄
  obtain ⟨f, l, m⟩ := ideal Q.signer α _ (n + 462 * M) (96 * M) range (fun i => law_mono (h₃ i) (by omega))
    (fun i => law_mono (h₄ i) (by omega)) (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (96 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := (signing Q C A).2.2
  unfold Caps.extra reduction
  simp only [Caps.signer] at f l m o ⊢
  exact ⟨by linarith, by linarith⟩
theorem gains : Gains := by
  rintro Q g ⟨w, st, b, s₀⟩ i run h l sid old S B ok new hB sub card r hr
  change r ∈ (realHost Q g _ ⟨w, st, b, s₀⟩).support at hr
  rw [real_step ⟨ok, fun _ => new⟩] at hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  refine ⟨fun P => ?_, fun H t x e => ?_, fun u => ?_⟩
  · have := P.2 ⟨h.key, ⟨0, ∅, l⟩⟩ (.next .first ⟨.reshare sid old S true, ?_⟩)
    · exact absurd this.1 (Nat.not_lt_zero _)
    · refine card.trans (card_le_card fun j hj => mem_filter.2 ⟨sub hj, ?_⟩)
      rcases mem_insert.1 hj with rfl | m
      · exact .inl ⟨j, rfl, run, _, _, List.mem_cons_self ..⟩
      · exact .inr fun z => z.2 ⟨j, rfl, List.mem_cons_of_mem _ (hB j m), fun y => y.1⟩
  · have e' : b.keyed t = some x := by
      have : (b.agree w.Corrupt i run ⟨sid, some (old, ⟨h.key, plain h.com⟩), S, plain ⟨0, ∅, l⟩⟩ true).keyed = b.keyed := by
        unfold Board.agree; split_ifs <;> rfl
      exact this ▸ e
    refine lt_of_le_of_lt (card_le_card (monotone_filter_right _ fun j _ c => ?_)) (H t x e')
    simpa [Log.Corrupt, Log.add] using c
  · show (b.agree w.Corrupt i run _ true).KeyStarts w.Corrupt Q u ↔ b.KeyStarts w.Corrupt Q u
    unfold Board.agree
    rw [if_neg ok, if_pos rfl]; rfl
end MoulinUnaided.Adaptive.Refused.Proof
