import MoulinMajority.Sealed.Identify.Proof.OpensTop
import MoulinMajority.Sealed.Identify.Proof.Clash
import MoulinMajority.Sealed.Identify.Proof.SureTop
/-! # A kept key whose stored shares are broken costs the error of the set-up alone -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types mine Shares)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinMajority.Linking.Mch
open scoped ENNReal
variable {G : Setup} {V α β : Type} {D : Form G V}
/-- The stored shares under the key lie on polynomials through one valid key, and each party stores one share. -/
def Whole (st : Party G → Shares G) (A : Mat) (key : KeyInfo) : Prop := (∃ s, Through st A key s) ∧ ∀ j y y', (j, key, y) ∈ st j → (j, key, y') ∈ st j → y = y'
theorem mem_mine {l : Shares G} {j key y} : (j, key, y) ∈ mine l j ↔ (j, key, y) ∈ l := by
  refine ⟨fun u => ?_, fun u => List.mem_map.2 ⟨_, u, if_pos rfl⟩⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.1 u
  split_ifs at e with c
  exacts [e ▸ hx, (c (congrArg Prod.fst e)).elim]
theorem whole_of {s : State G} {A key} {keep : KeyInfo → Bool} (k : keep key) (u : Intact s A key) : Whole (mine (s.stored.filter (keep ·.2.1))) A key :=
  let ⟨⟨x, rng, pass, im, c, c0, hc⟩, one⟩ := u
  ⟨⟨x, rng, pass, im, c, c0, fun j hj => mem_mine.2 (List.mem_filter.2 ⟨hc j hj, k⟩)⟩,
    fun j y y' a b => one j y y' (List.mem_filter.1 (mem_mine.1 a)).1 (List.mem_filter.1 (mem_mine.1 b)).1⟩
theorem base_serve {w : World D} (p : Prog (Threshold.Move (layered D)) Threshold.Move.Reply α) :
    ∀ z : St D, Base w z → ∀ r ∈ (fixed w.o (p.serve (model D).answer z.1)).support, Base w (r.2, z.2) := by
  induction p with
  | ret a => intro z b r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact b
  | draw q k ih => intro z b r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y z b r hr
  | ask x k ih =>
    intro z b r hr
    rw [Prog.serve, show ∀ (p : Prog _ _ _) f, Prog.bind p f = p >>= f from fun _ _ => rfl, Hop.fixed_bind, fixed_answer, PMF.pure_bind] at hr
    exact ih (does w.o x z).1 (does w.o x z).2 (base_steady.1 x z b) r hr
/-- A program on the left oracles. -/
abbrev up (p : X β) : On G β := p.via fun z => .ask (.inl z) .ret
theorem lazy_up (p : X β) : ∀ (U : (z : Oracle G) → Option (Oracle.Ans G z)) (T : (z : Ora) → Option z.Ans), (∀ z, U (.inl z) = T z) →
    lazy (Oracle.law G) (up p) U = lazy Ora.law p T := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | draw q k ih => exact fun U T e => congrArg q.bind (funext fun b => ih b U T e)
  | ask x k ih =>
    intro U T e
    show lazy (Oracle.law G) (.ask (.inl x) fun y => up (k y)) U = _
    simp only [lazy]
    rw [e x]
    cases hx : T x with
    | some v => exact ih v U T e
    | none =>
      refine congrArg (Ora.law x).bind (funext fun v => ih v _ _ fun z => ?_)
      by_cases c : z = x
      · subst c; exact (@update_self _ _ (fun a b => propDecidable (a = b)) (Sum.inl z) (some v) U).trans (update_self z (some v) T).symm
      · exact (@update_of_ne _ _ (fun a b => propDecidable (a = b)) (Sum.inl z) (Sum.inl x) (fun u => c (Sum.inl.inj u)) (some v) U).trans
          ((e z).trans (update_of_ne c (some v) T).symm)
/-- Some reported key is not intact. -/
def spoiled (z : GameState G) : X Bool := do
  let l ← z.2.reports.mapM fun x => (x.2, ·) <$> call (Ora.a x.2.rho)
  pure (decide (∃ x ∈ l, ¬ Intact z.2 x.2 x.1))
theorem spoiled_at (g : (z : Ora) → z.Ans) (z : GameState G) :
    fixed g (spoiled z) = .pure (decide (∃ x ∈ z.2.reports, ¬ Intact z.2 (g (.a x.2.rho)) x.2)) := by
  rw [Hop.fixed_eval g (p := spoiled z) (Hop.noDraw_bind (noDraw_mapM (fun x : Party G × KeyInfo => Hop.noDraw_map (p := call (Ora.a x.2.rho)) _ fun _ => trivial) _) fun _ => trivial), spoiled, eval_bind,
    Seen.eval_mapM, eval_pure]
  refine congrArg PMF.pure (decide_eq_decide.2 ⟨fun ⟨_, m, u⟩ => ?_, fun ⟨x, m, u⟩ => ⟨_, List.mem_map.2 ⟨x, m, rfl⟩, u⟩⟩)
  obtain ⟨x, m', rfl⟩ := List.mem_map.1 m
  exact ⟨x, m', u⟩
/-- The set-up with this test. -/
def tried (D : Form G V) : X Bool := D.driver.serve Sessions.core GameState.init >>= fun r => spoiled r.2
theorem tried_le (hG : G.Ok) : (lazy Ora.law (tried D) (fun _ => none) true).toReal ≤ blameError G := by
  have := Correct.chance_le hG (fun _ z => spoiled z) (fun _ => D.driver) true fun g y z hz _ whole => by
    suffices no : ¬ ∃ x ∈ (Correct.drop z).2.reports, ¬ Intact (Correct.drop z).2 (g (.a x.2.rho)) x.2 by rw [spoiled_at, decide_eq_false no]; simp
    rintro ⟨x, m, bad⟩
    obtain ⟨k, hk⟩ : ∃ k, ∀ y ∈ z.2.1.reports, y.2.keyNo = x.2.keyNo → z.2.1.Consistent (g (.a y.2.rho)) y.2 k := by_contra fun e => whole rfl ⟨_, e⟩
    exact bad ⟨⟨k, hk _ m rfl⟩, fun i => (glob hG (planned G hG) hz).single i _⟩
  rw [Correct.watched, Hop.chance_on] at this
  exact this.trans_eq (by simp only [if_true, blameError]; ring)
theorem play_split (A : Threshold.Adversary (layered D) α) : ∃ k, (model D).play G.corrupt A = up (D.driver.serve Sessions.core GameState.init) >>= k ∧
    ∀ (o : Table G) r, ∀ y ∈ (fixed o (k r)).support, ∃ w : World D, w.o = o ∧ w.recs = r.2.2.stored.filter (r.1.2 ·.2.1) ∧ Base w (y.2, []) := by
  refine ⟨_, LawfulMonad.bind_assoc .., fun o ⟨⟨v, keep⟩, s⟩ y hy => ?_⟩
  obtain ⟨⟨pub, st, sh⟩, hs, hy⟩ := mem_bind hy
  obtain ⟨K, -, hs⟩ := mem_bind hs
  obtain ⟨hedge, -, hs⟩ := mem_bind hs
  cases (PMF.mem_support_pure_iff ..).1 hs
  let w : World D := ⟨o, K, s.2.stored.filter (keep ·.2.1), hedge, ((s.2.stored.filter (keep ·.2.1)).map (·.2.1), v)⟩
  exact ⟨w, rfl, rfl, base_serve (w := w) _ (⟨⟨w.pub, G.corrupt.toList.map .corrupt⟩, fun i => (w.st i, {}), ()⟩, [])
    ⟨rfl, fun i => by simp [Log.Corrupt], fun _ => rfl, rfl⟩ y hy⟩
/-- At each table, a broken kept key shows in the set-up. -/
theorem key_le (rep : Reported D) (A : Threshold.Adversary (layered D) α) (o : Table G) :
    ∑' y, fixed o ((model D).play G.corrupt A) y * (if ∃ key ∈ y.2.log.pub.1, ¬ Whole (fun i => (y.2.state i).1.1) (o (.inl (.a key.rho))) key then 1 else 0) ≤
      fixed o (up (tried D)) true := by
  obtain ⟨k, e, u⟩ := play_split A
  have one : ∑' y, fixed o ((model D).play G.corrupt A) y * (if ∃ key ∈ y.2.log.pub.1, ¬ Whole (fun i => (y.2.state i).1.1) (o (.inl (.a key.rho))) key then 1 else 0) =
      fixed o ((model D).play G.corrupt A >>= fun y => pure (decide (∃ key ∈ y.2.log.pub.1, ¬ Whole (fun i => (y.2.state i).1.1) (o (.inl (.a key.rho))) key))) true := by
    rw [Hop.fixed_bind, PMF.bind_apply]
    refine tsum_congr fun y => congrArg _ ?_
    show _ = PMF.pure _ true
    split_ifs with c <;> simp [c]
  rw [one, e, LawfulMonad.bind_assoc, tried, up, up, Hop.via_bind, Hop.fixed_bind, Hop.fixed_bind, PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases m : r ∈ (fixed o (up (G := G) (D.driver.serve Sessions.core GameState.init))).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]
  refine mul_le_mul_right ?_ _
  rw [fixed_left o (spoiled r.2), spoiled_at]
  by_cases bad : ∃ x ∈ r.2.2.reports, ¬ Intact r.2.2 (o (.inl (.a x.2.rho))) x.2
  · rw [decide_eq_true bad, PMF.pure_apply_self]; exact PMF.coe_le_one _ _
  refine le_of_eq_of_le ((PMF.apply_eq_zero_iff _ _).2 fun t => ?_) zero_le
  obtain ⟨y, hy, t⟩ := mem_bind t
  obtain ⟨key, kept, no⟩ := of_decide_eq_true ((PMF.mem_support_pure_iff ..).1 t).symm
  obtain ⟨w, -, recs, b⟩ := u o r y hy
  rw [show y.2.log.pub = w.pub from b.pub, b.kept, recs] at kept
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 kept
  obtain ⟨j, hj⟩ := rep _ r (fixed_left o _ ▸ m) x (List.mem_filter.1 hx).1 (List.mem_filter.1 hx).2
  refine no ?_
  rw [show (fun i => (y.2.state i).1.1) = mine w.recs from funext fun i => congrArg (·.1) (b.st i), recs]
  exact whole_of (List.mem_filter.1 hx).2 (by_contra fun c => bad ⟨_, hj, c⟩)
/-- If at each table a win shows a clash or a broken kept key, it costs the error over ideal channels and two collisions. -/
theorem clash_or_key (hG : G.Ok) (rep : Reported D) {A : Threshold.Adversary (layered D) (α × List (Read G))} {M} {v : Gains} (gr : Grows v)
    (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M)
    (tally : ∀ z, Tally (!·.isOracle) G.n (A z) 0 fun y k => y.2.length ≤ k) (W : Goal (layered D) (α × List (Read G))) (still : ∀ y g, NoDraw (W y g))
    (h : ∀ o : Table G, ∀ y ∈ (fixed o ((model D).play G.corrupt A)).support, eval o (W y.1 y.2) → (∃ x ∈ y.1.2, x.Clash o fun i => (y.2.state i).1.2.1) ∨
      ∃ key ∈ y.2.log.pub.1, ¬ Whole (fun i => (y.2.state i).1.1) (o (.inl (.a key.rho))) key) :
    (model D).adv (.random (Oracle.law G)) G.corrupt W A ≤
      blameError G + (v.collide 1 (Sealed.own G M) (1 / 2 ^ 384) + v.collide 1 (Sealed.own G M) (1 / 2 ^ 512)) := by
  have := countable_oracle (G := G)
  refine le_trans ?_ (add_le_add (tried_le (D := D) hG) (add_le_add (clash_le hG false gr hv hM le_rfl tally) (clash_le hG true gr hv hM le_rfl tally)))
  rw [adv_eq', ← lazy_up (G := G) (tried D) (fun _ => none) (fun _ => none) fun _ => rfl]
  simp only [Hop.chance_on, play_eq]
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩⟩) ?_
  refine three _ _ _ _ _ fun o => le_trans ?_ (add_le_add (key_le rep A o) le_rfl)
  simp only [Hop.fixed_bind, PMF.bind_apply, ← ENNReal.tsum_add, ← mul_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases m : y ∈ (fixed o ((model D).play G.corrupt A)).support
  swap; · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]
  refine mul_le_mul_right ?_ _
  rw [Hop.fixed_eval o (Hop.noDraw_map _ (still _ _)), eval_map]
  by_cases w : eval o (W y.1 y.2)
  swap; · exact le_of_eq_of_le (by simp [w]) zero_le
  refine (PMF.coe_le_one _ _).trans ?_
  rcases h o y m w with ⟨x, mx, u⟩ | u
  · obtain ⟨b, e⟩ := test_true o _ u
    obtain ⟨r, e', u⟩ := any_true o (test_sure o (fun i => (y.2.state i).1.2.1) b) y.1.2
    cases u x mx e
    cases b <;> rw [e', PMF.pure_apply_self]
    exacts [le_add_left le_self_add, le_add_left le_add_self]
  · rw [if_pos u]; exact le_self_add
end MoulinMajority.Sealed.Identify.Sure
