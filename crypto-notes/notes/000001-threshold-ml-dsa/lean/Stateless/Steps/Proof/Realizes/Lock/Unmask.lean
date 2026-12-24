import Stateless.Steps.Proof.Realizes.Lock.Masks
/-! # Two runs in step: reply `E + 3` -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B64)
open Stateless.Sessions (Index Pieces Book label)

variable {P : Setup} {s : Sess} {y : Place} {Memo τ : Type} {inbox : Place → Option (Payload P)}
section Code
variable {F : Pieces} {A : Mat} {l : Dig} {g : Index → Vec 5 (ZMod 8)} {z : Run P Memo}
theorem unmasker_pass {b d : Body P} (eb : inbox (across y) = some (.sealed b)) (ed : inbox 0 = some (.sealed d))
    (v : Verdicts y b d z) : (unmasker F A s l g y inbox z).run =
    (Option.map fun u => (.only (toOne (across y) (.sealed (planesOf u.1, 0, 0, 0, 0, u.2.1, 0))), { z with memo := some u.2.2 })) <$>
      ext (.unmask (ctxOf s l g y z) (z.views (s.C.E + 1)) (topsOf s (halfE F A s l y z)) z.macD) := by
  rw [unmasker, bodyFrom_of eb, bodyFrom_of ed, pure_bind, pure_bind, need, if_pos v, pure_bind, ← bind_pure_comp, OptionT.run_bind]
  exact bind_congr fun o => by cases o <;> rfl
theorem unmasker_fail (h : ∀ b d, inbox (across y) = some (.sealed b) → inbox 0 = some (.sealed d) → ¬ Verdicts y b d z) :
    (unmasker F A s l g y inbox z).run = pure none := by
  by_cases eb : ∃ b, inbox (across y) = some (.sealed b)
  · obtain ⟨b, eb⟩ := eb
    by_cases ed : ∃ d, inbox 0 = some (.sealed d)
    · obtain ⟨d, ed⟩ := ed
      rw [unmasker, bodyFrom_of eb, bodyFrom_of ed, pure_bind, pure_bind, need, if_neg (h b d eb ed)]; rfl
    · rw [unmasker, bodyFrom_of eb, bodyFrom_not (not_exists.1 ed)]; rfl
  · rw [unmasker, bodyFrom_not (not_exists.1 eb)]; rfl
end Code

namespace Fix
variable {X : Fix P} {G : Game P Memo τ} {σ : St P} {mu : Bytes} {views : ℕ → B64} {slots : ℕ → Slots} {n n' : ℕ} {z : Run P Memo}
  {msg : Msgs P} {stA stB : ℕ → Planes}
/-- Later draws keep the halves. -/
theorem Placed.redrawn (me : X.Placed G σ s mu views slots y n z msg) (hy : y ≠ 0) (hn : s.C.E + 1 ≤ n')
    (d : X.Drew σ s mu y n' slots { z with views, stA, stB }) :
    halfE G.F X.A s (label mu) y { z with views, stA, stB } = halfE G.F X.A s (label mu) y z := by
  rcases place_cases hy with rfl | rfl
  · have := (d.stA (by decide)).2
    rw [min_eq_right hn, ← me.stA (by decide)] at this
    simp only [halfE, if_true, ← this]
  · have := (d.stB (by decide)).2
    rw [min_eq_right hn, ← me.stB (by decide)] at this
    simp only [halfE, show ¬ (2 : Place) = 1 by decide, if_false, ← this]
/-- The record of reply `E + 3` in one game. -/
theorem Placed.three (me : X.Placed G σ s mu views slots y (s.C.E + 2) z msg) (hy : y ≠ 0)
    (hh : halfE G.F X.A s (label mu) y { z with views, stA, stB } = halfE G.F X.A s (label mu) y z)
    (tr : let h := X.canon G.F σ.2.S s (label mu) views (s.C.E + 1)
      ∀ k i, s.Uses k i → halfE G.F X.A s (label mu) y z k i = h y k i ∧ ∀ j < s.C.opens.length,
        (z.mine + z.theirs).at k i j = s.C.opened (h 1 k i) (h 2 k i) (X.r G.F s (label mu) k i) (s.C.E + 1) j) :
    let u := G.um s mu y (views (s.C.E + 1)) (topsOf s (halfE G.F X.A s (label mu) y { z with views, stA, stB })) z.macD
    Tight s u.1 → X.Own G σ s mu y (s.C.E + 3) { z with views, stA, stB, memo := some u.2.2 }
      (extend s msg (s.C.E + 3) y inbox (toOne (across y) (.sealed (planesOf u.1, 0, 0, 0, 0, u.2.1, 0)))) := by
  intro u tight
  have hh' : halfE G.F X.A s (label mu) y { z with views, stA, stB, memo := some u.2.2 } = halfE G.F X.A s (label mu) y z := hh
  have old {m x x'} (hm : m ≤ s.C.E + 1) : extend s msg (s.C.E + 3) y inbox
      (toOne (across y) (.sealed (planesOf u.1, 0, 0, 0, 0, u.2.1, 0))) m x x' = msg m x x' := extend_old (by omega)
  have o := me.own
  have m₁ : min (s.C.E + 3) (s.C.E + 1) = min (s.C.E + 2) (s.C.E + 1) := by omega
  have m₂ : min (s.C.E + 3) (s.C.E + 2) = min (s.C.E + 2) (s.C.E + 2) := by omega
  have v₀ := me.seen 0 (by omega)
  have v₁ := me.seen (s.C.E + 1) (by omega)
  refine ⟨fun c => ?_, fun _ => ?_, fun _ => ?_, fun _ m hm => ?_, fun c => absurd c hy, fun c => absurd c hy, fun _ c => by omega,
    fun c => absurd c hy, fun _ _ => ?_, fun _ _ => ?_, fun _ c => by omega, fun _ _ c => ?_, fun _ _ => ?_, fun _ _ => ?_⟩
  · rw [m₁, sum_congr rfl fun m hm => by rw [old (by have := mem_range.1 hm; omega)]]; exact o.got c
  · rw [m₂, sum_congr rfl fun m hm => by rw [old (by have := mem_Ico.1 hm; omega)]]; exact o.theirs hy
  · rw [m₁, sum_congr rfl fun m hm => by rw [old (by have := mem_Icc.1 hm; omega)]]; exact o.mine hy
  · rw [hh', old (by have := mem_Icc.1 hm; omega)]; exact o.shares hy m (m₁ ▸ hm)
  · rw [old le_rfl]; have := o.checkO hy le_rfl; rwa [v₀, v₁] at this
  · rw [hh', old le_rfl]; have := o.checkD hy le_rfl; rwa [v₀, v₁] at this
  · have := o.fromD hy le_rfl c
    rwa [canon_congr fun m hm => me.seen m (by omega), v₁] at this
  · rw [hh']; exact tr
  · exact ⟨rfl, by rw [extend_out, toOne, if_pos rfl, bodyOf_sealed]; exact tight.shape hy _⟩
theorem tight_two {V t} {η : Tops} (h : Tight s η) : Tight s (X.two.um s mu y V η t).1 := by
  simp only [two]
  split_ifs
  · intro k i j c
    simp only [Pi.add_apply, h k i j c, shiftTo, if_neg c, add_zero]
  · exact h

variable {D : Recs P} {zs : Notes} {a : St P} {c : St P × Book} {d : Delivery P} {old old' : Msgs P} {w : Run P Unit} {w' : Run P Shown}
  {inbox' : Place → Option (Payload P)}
/-- The test of both verdicts fails in both games, or it holds in both and the replies make a record. -/
theorem Ready.verdicts (hX : X.Ok) (hc : X.CarSpec) (R : X.Ready D zs a c s mu y (s.C.E + 3) slots d old old' w w' inbox inbox')
    (hy : y ≠ 0) : ((∀ b d, inbox (across y) = some (.sealed b) → inbox 0 = some (.sealed d) → ¬ Verdicts y b d w) ∧
      ∀ b d, inbox' (across y) = some (.sealed b) → inbox' 0 = some (.sealed d) → ¬ Verdicts y b d w') ∨
    (∃ b d, inbox (across y) = some (.sealed b) ∧ inbox 0 = some (.sealed d) ∧ Verdicts y b d w) ∧
    (∃ b d, inbox' (across y) = some (.sealed b) ∧ inbox' 0 = some (.sealed d) ∧ Verdicts y b d w') ∧
    (∀ x ≠ y, s.party x ≠ X.J → X.Started zs c.2 s mu x) ∧
    let u := X.one.um s mu y (w.views (s.C.E + 1)) (topsOf s (halfE X.one.F X.A s (label mu) y w)) w.macD
    let u' := X.two.um s mu y (w.views (s.C.E + 1)) (topsOf s (halfE X.two.F X.A s (label mu) y w')) w'.macD
    X.Spoke a a c.1 c.1 s mu y (s.C.E + 3) old old' w w' inbox inbox'
      (.only (toOne (across y) (.sealed (planesOf u.1, 0, 0, 0, 0, u.2.1, 0))), { w with memo := some u.2.2 })
      (.only (toOne (across y) (.sealed (planesOf u'.1, 0, 0, 0, 0, u'.2.1, 0))), { w' with memo := some u'.2.2 }) := by
  have ho := across_ne_zero y
  have st := R.started
  obtain ⟨ρ, eρ, -, -, -, -, -, rfl, rfl, -, ew, ew', -, hd⟩ := R.prev (s.C.E + 2) rfl
  obtain ⟨V, sA, sB, rfl⟩ : ∃ V sA sB, w = { ρ.one.z with views := V, stA := sA, stB := sB } := ⟨_, _, _, ew⟩
  obtain ⟨sA', sB', rfl⟩ : ∃ sA sB, w' = { ρ.two.z with views := V, stA := sA, stB := sB } := ⟨_, _, ew'⟩
  clear ew ew'
  dsimp only at eρ hd
  have H : Hist a.T s (label mu) V slots (s.C.E + 2) := R.drewA.hist.take (Nat.le_succ _)
  obtain ⟨A, B, rel, -⟩ := R.inv.placed eρ R.blank st.length H (Nat.le_succ _)
  have due {x} (h : x ≠ y) : s.Due (s.C.E + 2) x y := Sess.due_two.2 ⟨h, hy⟩
  rcases hd.sealed_or (due (across_ne y)) with ⟨u, u'⟩ | ⟨mo, mo', eo, eo', ko⟩
  · exact .inl ⟨fun _ _ e => absurd e (u _), fun _ _ e => absurd e (u' _)⟩
  rcases hd.sealed_or (due hy.symm) with ⟨u, u'⟩ | ⟨md, md', ed, ed', kd⟩
  · exact .inl ⟨fun _ _ _ e => absurd e (u _), fun _ _ _ e => absurd e (u' _)⟩
  have other {x} (h : x ≠ y) : x = 0 ∨ x = across y := by clear * - hy h; revert x y; decide
  have sealed : Sealed s y (s.C.E + 3) inbox inbox' := fun m x e k => by
    rcases other k.ne with rfl | rfl
    exacts [⟨_, _, ed, ed'⟩, ⟨_, _, eo, eo'⟩]
  have car (out out') := hc D zs a c s mu y _ slots d _ _ _ _ inbox inbox' out out' R sealed
  have lo := (car inbox inbox _ (Nat.lt_succ_self _) _ y (.inr rfl) (due (across_ne y))).2.2
  have ld := (car inbox inbox _ (Nat.lt_succ_self _) _ y (.inr rfl) (due hy.symm)).2.2
  rw [extend_in, extend_in] at lo ld
  rw [eo, eo'] at lo; rw [ed, ed'] at ld
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := rel.checks hy le_rfl
  have same : Verdicts y mo md ρ.one.z ↔ Verdicts y mo' md' ρ.two.z := by
    rw [Verdicts, Verdicts, c₁, c₂, c₃, c₄]
    exact Iff.of_eq (by rw [show md.2.2.2.1 = md'.2.2.2.1 from ld.hash, show md.2.2.2.2.1 = md'.2.2.2.2.1 from ld.pair,
      show mo.2.2.2.1 = mo'.2.2.2.1 from lo.hash, show mo.2.2.2.2.1 = mo'.2.2.2.2.1 from lo.pair])
  by_cases v : Verdicts y mo md ρ.one.z
  swap
  · refine .inl ⟨fun _ _ e e' => ?_, fun _ _ e e' => ?_⟩
    · cases eo.symm.trans e; cases ed.symm.trans e'; exact v
    · cases eo'.symm.trans e; cases ed'.symm.trans e'; exact mt same.2 v
  have met {x m m'} (k : if s.party x = X.J then m = m' else ∃ ρ, D (s.party x, V (s.C.E + 2)) = some ρ ∧
      m = ρ.one.msg (s.C.E + 2) x y ∧ m' = ρ.two.msg (s.C.E + 2) x y) (h : s.party x ≠ X.J) :
      (∃ z msg, X.Placed X.one a s mu V slots x (s.C.E + 2) z msg ∧ m = msg (s.C.E + 2) x y) ∧
      (∃ z msg, X.Placed X.two c.1 s mu V slots x (s.C.E + 2) z msg ∧ m' = msg (s.C.E + 2) x y) ∧ X.Started zs c.2 s mu x := by
    rw [if_neg h] at k
    obtain ⟨ρ', e, e₁, e₂⟩ := k
    obtain ⟨A', B', -, st'⟩ := R.inv.placed e R.blank st.length H (Nat.le_succ _)
    exact ⟨⟨_, _, A', e₁⟩, ⟨_, _, B', e₂⟩, st'⟩
  have tA (k i) (hu : s.Uses k i) := truth offJ_one R.inv.twins.liveA st.valid R.blank (H.take (Nat.le_succ _)) hy A v
    (fun h => (met kd h).1) (fun h => (met ko h).1) hu
  have tB (k i) (hu : s.Uses k i) := truth (offJ_two hX) R.inv.twins.liveB st.valid R.blank (R.inv.twins.T ▸ H.take (Nat.le_succ _))
    hy B (same.1 v) (fun h => (met kd h).2.1) (fun h => (met ko h).2.1) hu
  have hA := A.redrawn hy (by omega) R.drewA
  have hB := B.redrawn hy (by omega) R.drewB
  refine .inr ⟨⟨_, _, eo, ed, v⟩, ⟨_, _, eo', ed', same.1 v⟩, fun x h k => ?_, ?_⟩
  · rcases other h with rfl | rfl
    exacts [(met kd k).2.2, (met ko k).2.2]
  intro u u'
  have ownA := A.three (inbox := inbox) hy hA tA (tight_topsOf _)
  have ownB := B.three (inbox := inbox') hy hB tB (tight_two (tight_topsOf _))
  have uu : u.1 = u'.1 ∧ u.2.1 = u'.2.1 := by
    simp only [u, u', hA, hB]
    by_cases k : s.party (across y) = X.J
    · have e₁ := topsOf_congr fun k i hu t => congrArg (s.C.eta · t) (tA k i hu).1
      have e₂ := topsOf_congr fun k i hu t => congrArg (s.C.eta · t) (tB k i hu).1
      have sh := tops_shift hX st.valid hy st.honest k fun k' i hu j hj =>
        ((tA k' i hu).2 j hj).symm.trans ((congrArg (fun x : Planes => x.at k' i j) (A.seen_eq B rel hy k)).trans ((tB k' i hu).2 j hj))
      have mac := (A.own.fromD hy le_rfl fun e => ho (st.valid.party_inj (k.trans e.symm))).1
      rw [canon_congr fun m hm => A.seen m (by omega), A.seen _ (by omega)] at mac
      rw [e₁, e₂, mac]
      simp only [two, if_pos k]
      exact ⟨sh, congrArg (P.mac _) sh⟩
    · rw [A.tops_eq B hy k, c₅ k]
      simp only [two, if_neg k]
      exact ⟨rfl, rfl⟩
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, sealed, fun x => ?_, ⟨rfl, rfl, rfl, rfl⟩, ownA, ownB, rfl,
    fun m hm x k => (car _ _ m hm x y (.inr rfl) k).2.2, fun m hm x k => ?_, fun _ _ => ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩⟩
  · simp only [Sess.due_three, Said.only, toOne, ne_eq, hy, not_false_eq_true, true_and]
    split_ifs
    exacts [⟨_, _, rfl, rfl⟩, ⟨rfl, rfl⟩]
  · rcases hm.eq_or_lt with rfl | hm
    · rw [extend_out, extend_out, uu.1, uu.2]; exact .rfl
    · exact (car _ _ m hm y x (.inl rfl) k).2.2

/-- **Reply `E + 3`.** -/
theorem unmaskSpec (hX : X.Ok) (hc : X.CarSpec) (hs : X.SignSpec) : X.UnmaskSpec := by
  intro D z a b s y g slots d old old' w w' inbox inbox' mu R ask
  have hy := ask.place
  have st := R.started
  rcases R.verdicts hX hc hy with ⟨h, h'⟩ | ⟨⟨mo, md, eo, ed, v⟩, ⟨mo', md', eo', ed', v'⟩, others, spoke⟩
  · rw [unmasker_fail h, unmasker_fail h']
    exact Both.pure ⟨rfl, rfl, .rfl, R.inv.book, .inl ⟨rfl, rfl⟩⟩
  rw [unmasker_pass eo ed v, unmasker_pass eo' ed' v']
  obtain ⟨e, full, through, app, pas⟩ := hs.five b.2 (ctxOf s (label mu) g y w') (w'.views (s.C.E + 1))
    (topsOf s (halfE X.two.F X.A s (label mu) y w')) w'.macD st.valid hy st.honest rfl fun k => ⟨⟨st.valid.1, fun e he ne => by
      have o := fun h => (others _ (across_ne y) h).facts (across_ne_zero y) k
      simp only [mem_insert, mem_singleton] at he
      rcases place_cases hy with rfl | rfl <;> rcases he with rfl | rfl
      exacts [st.facts hy k, o ne, o ne, st.facts hy k]⟩, ask.true' k⟩
  conv_rhs at e => rw [R.views]
  obtain ⟨b₁, b₂, b₃, b₄⟩ := R.inv.book
  refine Both.map (Both.hook ⟨rfl, rfl, full, ⟨fun m hm => ?_, pas.trans ?_, fun m hm => ?_, fun S hS => ?_⟩,
    .inr ⟨_, _, rfl, congrArg _ e, through, spoke, rfl, rfl⟩⟩)
  · rcases app hm with rfl | hm
    · obtain ⟨x, hx, h⟩ : ∃ x ≠ y, s.blank.party x ≠ X.J := by
        by_cases k : s.blank.party 0 = X.J
        · exact ⟨_, across_ne y, fun e => across_ne_zero y (st.valid.party_inj (e.trans k.symm))⟩
        · exact ⟨0, hy.symm, k⟩
      exact ⟨_, _, fun e => hx (st.valid.party_inj e), (others x hx h).took, st.took⟩
    · exact b₁ m hm
  · split_ifs with k
    exacts [Set.insert_subset (ask.started k) b₂, b₂]
  · exact (app hm).elim (fun e => e ▸ ask.asked) (b₃ m)
  · exact (b₄ S hS).imp_right fun ⟨e, u, v, f⟩ => ⟨e, u, v, factsHold_mono full.2.2 f⟩
end Fix
end Stateless.Steps.Ops
