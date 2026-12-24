import MoulinUnaided.Adaptive.Refused.Roles.Statement
import MoulinUnaided.Adaptive.Refused.Proof
import Common.Threshold.Refused.Proof.Roles
/-! # A key session starts only on commands in the old role -/
noncomputable section
namespace MoulinUnaided.Adaptive.Refused.Roles.Proof
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
variable {Q : Caps} {g : Table} {w : Log (scheme Q)} {b : Board} {h₀ : Holding τ'}

theorem root (K : Known w b) (P : w.Born h₀) :
    ∃ s x y, b.keyed s = some x ∧ x.old = none ∧ b.kept s = some y ∧ h₀ = unhold ⟨y.1, x.c⟩ := by
  obtain f | ⟨c, -, i, -, run, aux, st, nt⟩ := P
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
theorem told (K : Known w b) {t : Told} {o : ℕ × Holding τ} (eo : t.old = some o) (act : Board.Acts o.2 t.S)
    (all : ∀ j ∈ t.S, ¬ w.Corrupt j → (j, t) ∈ b.agreed) : (model Q).Enough w (unhold o.2)
      (w.Party · fun i => ∃ run, w.Started i run (.reshare (unhold o.2) (unplain t.c) (.reshare t.sid o.1 t.S false))) := by
  refine act.2.trans (card_le_card fun j hj => mem_filter.2 ⟨act.1 hj, ?_⟩)
  by_cases c : w.Corrupt j
  · exact .inr fun z => (honest_iff ..).1 z c
  · obtain ⟨⟨run, st⟩, -⟩ := K.agreed j t (all j hj c)
    exact .inl ⟨j, rfl, run, by simpa only [Told.cmd, eo, Option.elim] using st⟩
theorem dealt (K : Known w b) (P : w.Born h₀) {t : ℕ} (c : Chain b t) :
    ∀ x, b.keyed t = some x → (model Q).Dealt old w h₀ (unhold ⟨h₀.key, x.c⟩) ∧ ∀ y, b.kept t = some y → y.1 = h₀.key := by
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
    have ag := told K et (act oh et) all
    rw [b3, k yo b2] at ag
    refine ⟨fits.2.2.1 ▸ r.next ⟨_, _, _, rfl⟩ ag, fun y hy => ?_⟩
    obtain ⟨x', e', a⟩ := K.kept _ y hy
    cases e.symm.trans e'
    obtain ⟨y', c1, c2⟩ := a _ eo
    cases b2.symm.trans c1
    exact c2 ▸ k yo b2
theorem won_end (a : Forgery τ') (s : RS Q) :
    mean (fixed g ((model Q).forgedBy old (fun w => (model Q).New w (Sent w) false 4) a s)) ind =
    mean (verdict g a.origin.key a.msg a.sig) fun ok => ind (ok ∧ (model Q).Keeps old s.log a.origin ∧
      (model Q).New s.log (Sent s.log) false 4 a) := by
  simp only [Model.forgedBy, Hop.fixed_bind, Hop.fixed_pure, mean_bind, mean_pure]; rfl
attribute [local irreducible] win Model.forgedBy Model.answer in
theorem under (Q C A) : forgery Q C A ≤ Refused.forgery Q C A := by
  unfold Refused.forgery forgery Model.adv Env.Pr
  set won := (model Q).forgedBy old fun w => (model Q).New w (Sent w) false 4
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have e (G : Prog Oracle Oracle.Answer Prop) :
      (Env.random Oracle.law).law G True = lazy Oracle.law ((fun P : Prop => decide P) <$> G) (fun _ => none) true := by
    rw [lazy_eq_lawWith, Env.law_true, ← mean_ind_eq, mean_map]
    erw [mean_lawWith_map, mean_pure]
    simp only [decide_eq_true_eq]
  rw [e, e]
  have := Hop.lazy_le Oracle.law ((fun P : Prop => decide P) <$> (model Q).game C won A)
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
    (fun x s K r hr => (real_move x s r hr).2.2 K) _ (Refused.Proof.known_start C) r hr
  refine (won_end r.1 r.2).trans_le (le_trans (mean_ind_mono _ fun ok _ z => ?_) (Refused.Proof.real_end r.1 r.2).ge)
  exact ⟨⟨z.1, z.2.1.1, fun _ _ => trivial⟩, fun t x e => by
    simpa only [mem_order] using (fit_few (K.keyed t x e).1 (z.2.1.2 _ (dealt K z.2.1.1 (K.keyed t x e).2.1 x e).1)).2, z.2.2⟩
theorem between : Between := fun Q C A =>
  ⟨(Common.Threshold.Refused.Proof.between _ _ _ _ (model Q) old (.random _) C 4 (fun w => (model Q).New w (Sent w) false 4) A (by decide)).1,
    under Q C A⟩
end MoulinUnaided.Adaptive.Refused.Roles.Proof
