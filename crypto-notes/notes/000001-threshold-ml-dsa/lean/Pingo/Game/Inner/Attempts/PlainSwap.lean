import Pingo.Game.Inner.Attempts.Clean
import Pingo.Game.Inner.Ledger.Host
import JointTest.Proof.Store

/-! # Pingo: the plain game reads a draw through the joint distributions of nonce and score

The value of a run is affine in the distributions of a score that was not yet drawn, and it does not read them afterwards. -/
noncomputable section
namespace JointTest.Test
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
open Pingo.Game (Fips fipsRo)
variable {T : Test} {N : Counts} {k : Key} {dr dr' : T.Drawer}

theorem pair_apply {Y Z : Type} (m : PMF Y) (g : Y → PMF Z) (y : Y) (n : Z) :
    (m.bind fun y => (g y).map (y, ·)) (y, n) = m y * g y n := by
  rw [PMF.bind_apply, tsum_eq_single y fun b hb => mul_eq_zero_of_right _ (by
    rw [PMF.map_apply]; exact ENNReal.tsum_eq_zero.2 fun c' => if_neg fun e => hb (Prod.ext_iff.1 e).1.symm),
    PMF.map_apply, tsum_eq_single n fun c' hc' => by simp [hc'.symm]]
  simp
/-- A test that is affine in the distributions reads a draw through the joint distributions alone. -/
theorem mean_draw_eq {Y : Type} {D D' : PMF ((Chal → PMF ℤ) × Y)}
    (e : ∀ c, (D.bind fun d => (d.1 c).map (d.2, ·)) = D'.bind fun d => (d.1 c).map (d.2, ·)) {Φ : (Chal → PMF ℤ) × Y → ℝ≥0∞}
    (aff : ∀ y (μ : PMF (Chal → PMF ℤ)), mean μ (fun l => Φ (l, y)) = Φ (fun c => μ.bind (· c), y)) : mean D Φ = mean D' Φ := by
  have split (D : PMF ((Chal → PMF ℤ) × Y)) :
      D = (D.map (·.2)).bind fun y => (Store.after (D.map Prod.swap) y).map (·, y) := by
    have := congrArg (PMF.map Prod.swap) (Store.split_after (D.map Prod.swap))
    simp only [PMF.map_bind, PMF.map_comp, comp_def, Prod.swap_swap] at this
    exact (PMF.map_id D).symm.trans this.symm
  have joint (D : PMF ((Chal → PMF ℤ) × Y)) (c) : (D.bind fun d => (d.1 c).map (d.2, ·)) =
      (D.map (·.2)).bind fun y => ((Store.after (D.map Prod.swap) y).bind (· c)).map (y, ·) := by
    conv_lhs => rw [split D]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, comp_def]
  have fst : D.map (·.2) = D'.map (·.2) := by
    have := congrArg (PMF.map Prod.fst) (e 0)
    have c (p : PMF ℤ) (y : Y) : p.map (fun _ => y) = .pure y := PMF.map_const p y
    simp only [PMF.map_bind, PMF.map_comp, comp_def, c] at this
    exact this
  rw [split D, split D', mean_bind, mean_bind, ← fst]
  refine mean_congr _ fun y hy => ?_
  rw [mean_map, mean_map, aff, aff]
  congr 2; funext c; ext n
  have := congrArg (· (y, n)) (e c)
  simp only [joint, pair_apply, ← fst] at this
  exact (ENNReal.mul_right_inj hy (PMF.apply_ne_top _ _)).1 this

def Clean.set (z : T.Clean) (i : T.Member) (l : Chal → PMF ℤ) : T.Clean := { z with law := update z.law i l }
abbrev Core.put (s : T.Core) (a : ℕ) (z : T.Clean) : T.Core := (update s.1 a (some z), s.2)
/-- What one call leaves of an attempt. -/
theorem mem_act {x : T.Act} {z : T.Clean} {t : Fips} {r} (hr : r ∈ (lawWith fipsRo (T.cleanAct k dr x z) t).support) :
    (∀ i, z.scored i ≠ none → r.1.2.scored i ≠ none) ∧ (z.closed ≠ none ∨ x.msgs ≠ [] → r.1.2.closed ≠ none) := by
  cases x with
  | start | release => obtain rfl := mem_lawWith_pure.1 hr; exact ⟨fun _ h => h, fun h => h.resolve_right fun h => h rfl⟩
  | toss | draw => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨fun _ h => h, fun h => h.resolve_right fun h => h rfl⟩
  | last =>
    obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    exact ⟨fun _ h => h, fun _ => Option.some_ne_none _⟩
  | score j c =>
    have (i) (h : z.scored i ≠ none) : update z.scored j (some c) i ≠ none := by
      by_cases e : i = j
      · subst e; simp
      · rwa [update_of_ne e]
    obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    dsimp only at hr
    split_ifs at hr
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr; exact ⟨this, fun h => h.resolve_right fun h => h rfl⟩
    · obtain rfl := mem_lawWith_pure.1 hr; exact ⟨this, fun h => h.resolve_right fun h => h rfl⟩
/-- A call passes the distributions of `i` on, overwrites them, or is the score of `i`. -/
theorem act_set (i : T.Member) (x : T.Act) (z : T.Clean) :
    (∀ l, T.cleanAct k dr x (z.set i l) = (fun r => (r.1, r.2.set i l)) <$> T.cleanAct k dr x z) ∨
    (∀ l, T.cleanAct k dr x (z.set i l) = T.cleanAct k dr x z) ∨ ∃ c, x = .score i c := by
  have comm {j} (e : j ≠ i) (l d) : (z.set i l).opened k.1.2 j d = (z.opened k.1.2 j d).set i l := by
    simp only [Clean.opened, Clean.set, update_comm e]
  have idem (l d) : (z.set i l).opened k.1.2 i d = z.opened k.1.2 i d := by simp only [Clean.opened, Clean.set, update_idem]
  cases x with
  | start => exact .inl fun _ => rfl
  | toss => exact .inl fun _ => by simp only [cleanAct, Functor.map_map]; rfl
  | release => exact .inl fun _ => rfl
  | draw j =>
    by_cases e : j = i
    · subst e; exact .inr (.inl fun _ => by simp only [cleanAct, idem]; rfl)
    · exact .inl fun _ => by simp only [cleanAct, Functor.map_map, comm e]; rfl
  | last j =>
    by_cases e : j = i
    · subst e; exact .inr (.inl fun _ => by simp only [cleanAct, idem]; rfl)
    · exact .inl fun _ => by simp only [cleanAct, map_bind, map_pure, comm e]; rfl
  | score j c =>
    by_cases e : j = i
    · exact .inr (.inr ⟨c, by rw [e]⟩)
    · refine .inl fun l => ?_
      have : (z.set i l).law j = z.law j := update_of_ne e ..
      simp only [cleanAct, this, map_bind]
      refine congrArg _ (funext fun n => ?_)
      by_cases o : z.Others j (z.scored · ≠ none)
      · rw [if_pos o, if_pos (show (z.set i l).Others j ((z.set i l).scored · ≠ none) from o), Functor.map_map]; rfl
      · rw [if_neg o, if_neg (show ¬ (z.set i l).Others j ((z.set i l).scored · ≠ none) from o)]; rfl

variable (N k dr) in
/-- The value of a run. -/
def value (p : T.Forger) (s : T.Core × Fips) : ℝ≥0∞ := mean (lawWith (T.cleanAt N k dr) p s) fun r => won k r.1 r.2.1.2.2 r.2.2
theorem mean_allowed {a : ℕ} {x : T.Act} {s : T.Core} {z} (e : s.1 a = some z) (ok : z.Allows x ∧ (x.isRelease → s.2.1 < N.s))
    (t : Fips) (φ) : mean (T.cleanAt N k dr (.inr (.inr (a, x))) (s, t)) φ = mean (lawWith fipsRo (T.cleanAct k dr x z) t) fun r =>
      φ (r.1.1, (update s.1 a (some r.1.2), s.2.1 + x.isRelease.toNat, x.msgs ++ s.2.2), r.2) := by
  simp only [cleanAt, under, cleanHost, e, if_pos ok, mean_map, mean_lawWith_map]
theorem mean_refused {a : ℕ} {x : T.Act} {s : T.Core} {z} (e : s.1 a = some z) (no : ¬ (z.Allows x ∧ (x.isRelease → s.2.1 < N.s)))
    (t : Fips) (φ) : mean (T.cleanAt N k dr (.inr (.inr (a, x))) (s, t)) φ = φ (x.refuse, s, t) := by
  simp only [cleanAt, under, cleanHost, e, if_neg no, mean_map, mean_lawWith_pure]
theorem mean_none {a : ℕ} {x : T.Act} {s : T.Core} (e : s.1 a = none) (t : Fips) (φ) :
    mean (T.cleanAt N k dr (.inr (.inr (a, x))) (s, t)) φ = φ (x.refuse,
      ((match x with | .start A => if a < N.a then update s.1 a (some { team := A }) else s.1 | _ => s.1), s.2), t) := by
  simp only [cleanAt, under, cleanHost, e, mean_map, mean_lawWith_pure]
  cases x <;> rfl
/-- A call that names another attempt. -/
theorem mean_other {a a' : ℕ} (ne : a' ≠ a) (x : T.Act) (s : T.Core) (z) (t : Fips) (φ) :
    mean (T.cleanAt N k dr (.inr (.inr (a', x))) (s.put a z, t)) φ =
      mean (T.cleanAt N k dr (.inr (.inr (a', x))) (s, t)) fun r => φ (r.1, r.2.1.put a z, r.2.2) := by
  have e : (s.put a z).1 a' = s.1 a' := update_of_ne ne ..
  rcases h : s.1 a' with _ | z'
  · rw [mean_none (e.trans h), mean_none h]
    cases x <;> try rfl
    simp only [Core.put]; split_ifs
    · rw [update_comm ne]
    · rfl
  · by_cases ok : z'.Allows x ∧ (x.isRelease → s.2.1 < N.s)
    · rw [mean_allowed (e.trans h) ok, mean_allowed h ok]
      simp only [Core.put, update_comm ne]
    · rw [mean_refused (e.trans h) ok, mean_refused h ok]
theorem value_ask (x) (f) (s : T.Core × Fips) :
    value N k dr (.ask x f) s = mean (T.cleanAt N k dr x s) fun r => value N k dr (f r.1) r.2 := mean_bind ..
/-- The value is affine in the distributions of a score, and does not read them once the score is drawn. -/
theorem value_set (a : ℕ) (i : T.Member) (p : T.Forger) (s : T.Core) (z : T.Clean) (t : Fips) (μ : PMF (Chal → PMF ℤ))
    (l₀ : Chal → PMF ℤ) (h : z.scored i ≠ none ∨ ∀ c, μ.bind (· c) = l₀ c) :
    mean μ (fun l => value N k dr p (s.put a (z.set i l), t)) = value N k dr p (s.put a (z.set i l₀), t) := by
  induction p generalizing s z t μ l₀ with
  | ret r => simp only [value, lawWith, mean_pure]; exact mean_const μ (won k r s.2.2 t)
  | draw d f ih =>
    simp only [value, lawWith, mean_bind]
    rw [mean_comm]
    exact mean_congr _ fun b _ => ih b s z t μ l₀ h
  | ask x f ih =>
    simp only [value_ask]
    rcases x with y | x | ⟨a', x⟩
    · simp only [cleanAt_hash, mean_map]
      rw [mean_comm]
      exact mean_congr _ fun r _ => ih _ s z _ μ l₀ h
    · simp only [cleanAt, under, cleanHost, mean_map, mean_lawWith_pure]
      exact ih _ s z t μ l₀ h
    by_cases e : a' = a
    swap
    · simp only [mean_other e]
      rw [mean_comm]
      exact mean_congr _ fun r _ => ih _ _ z _ μ l₀ h
    subst e
    have at' (l) : (s.put a' (z.set i l)).1 a' = some (z.set i l) := update_self ..
    by_cases ok : z.Allows x ∧ (x.isRelease → s.2.1 < N.s)
    swap
    · simp only [fun l => mean_refused (dr := dr) (k := k) (at' l) ok]
      exact ih _ s z t μ l₀ h
    simp only [fun l => mean_allowed (dr := dr) (k := k) (at' l) ok]
    simp only [Core.put, update_idem]
    rcases act_set (k := k) (dr := dr) i x z with q | q | ⟨c, rfl⟩
    · simp only [q, mean_lawWith_map]
      rw [mean_comm]
      exact mean_congr _ fun r hr => ih r.1.1 (s.1, s.2.1 + x.isRelease.toNat, x.msgs ++ s.2.2) r.1.2 r.2 μ l₀ (h.imp_left fun h => (mem_act hr).1 i h)
    · simp only [q, mean_const]
    have h := h.resolve_left fun n => n ok.1.2.1
    have law (l) : (z.set i l).law i = l := by simp only [Clean.set, update_self]
    have sc : update z.scored i (some c) i ≠ none := by simp
    simp only [cleanAct, law, mean_lawWith_sample_seq]
    rw [← h c, mean_bind]
    refine mean_congr _ fun l _ => mean_congr _ fun n _ => ?_
    by_cases o : z.Others i (z.scored · ≠ none)
    · have o' (l) : ((z.set i l).Others i ((z.set i l).scored · ≠ none)) = True := eq_true o
      simp only [o', if_true, mean_lawWith_map, mean_lawWith_sample]
      exact mean_congr _ fun E _ => (mean_pure (l) _).symm.trans (ih _ (s.1, s.2.1 + 0, [] ++ s.2.2) { z with
        scored := update z.scored i (some c), score := update z.score i n,
        shown := some (E.1 + ∑ j ∈ T.crew z.team, update z.score i n j) } t (.pure l) l₀ (.inl sc))
    · have o' (l) : ((z.set i l).Others i ((z.set i l).scored · ≠ none)) = False := eq_false o
      simp only [o', if_false, mean_lawWith_pure]
      exact (mean_pure l _).symm.trans (ih _ (s.1, s.2.1 + 0, [] ++ s.2.2) { z with
        scored := update z.scored i (some c), score := update z.score i n } t (.pure l) l₀ (.inl sc))
theorem value_open (a : ℕ) (i : T.Member) (p : T.Forger) (s : T.Core) (z : T.Clean) (t : Fips) (μ : PMF (Chal → PMF ℤ)) (y c) :
    mean μ (fun l => value N k dr p (s.put a { z.opened k.1.2 i (l, y) with closed := c }, t)) =
      value N k dr p (s.put a { z.opened k.1.2 i (fun c => μ.bind (· c), y) with closed := c }, t) := by
  have := value_set (N := N) (k := k) (dr := dr) a i p s { z.opened k.1.2 i (fun _ => pure 0, y) with closed := c } t μ _
    (.inr fun _ => rfl)
  simp only [Clean.set, Clean.opened, update_idem] at this ⊢
  exact this
/-- **Drawers with the same joint distributions give one value.** -/
theorem value_eq (e : ∀ A, ∀ i ∈ T.crew A, ∀ tw c,
    ((dr A i tw).bind fun d => (d.1 c).map (d.2, ·)) = (dr' A i tw).bind fun d => (d.1 c).map (d.2, ·))
    (p : T.Forger) (s : T.Core × Fips) : value N k dr p s = value N k dr' p s := by
  induction p generalizing s with
  | ret r => rfl
  | draw d f ih => simp only [value, lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b s
  | ask x f ih =>
    obtain ⟨s, t⟩ := s
    simp only [value_ask, ih]
    rcases x with y | x | ⟨a, x⟩
    · rfl
    · rfl
    rcases h : s.1 a with _ | z
    · simp only [cleanAt, under, cleanHost, h]
    by_cases ok : z.Allows x ∧ (x.isRelease → s.2.1 < N.s)
    swap
    · rw [mean_refused h ok, mean_refused h ok]
    rw [mean_allowed h ok, mean_allowed h ok]
    cases x with
    | draw i tw =>
      simp only [cleanAct, mean_lawWith_map, mean_lawWith_sample]
      refine mean_draw_eq (e _ i ok.1.1 tw) fun y μ => ?_
      exact value_open (N := N) (k := k) (dr := dr') a i (f (some (image k.1.2 y))) (s.1, s.2.1 + 0, [] ++ s.2.2) z t μ y z.closed
    | last i tw msg shift =>
      simp only [cleanAct, mean_lawWith_sample_seq]
      refine mean_draw_eq (e _ i ok.1.1 tw) fun y μ => ?_
      simp only [mean_lawWith_seq, mean_lawWith_pure]
      rw [mean_comm]
      refine mean_congr _ fun u _ => ?_
      rw [mean_comm]
      exact mean_congr _ fun v _ => value_open (N := N) (k := k) (dr := dr') a i (f (some (image k.1.2 y)))
        (s.1, s.2.1 + 0, [msg] ++ s.2.2) z v.2 μ y (some (v.1.map (·.c), z.Others i (z.images · ≠ none)))
    | _ => rfl
end JointTest.Test
