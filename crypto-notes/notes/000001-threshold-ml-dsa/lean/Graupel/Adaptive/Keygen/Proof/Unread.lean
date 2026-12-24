import Graupel.Adaptive.Keygen.Proof.Plan
import Graupel.Keygen.Whole.Proof.ItemsTools
/-! # The game with one party: shares that a run does not read before h sends in a round -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Unread
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Keygen.Whole (Held Names View Reply Message Stream Coin Lead Others Point handed honest lead)
open Graupel.Keygen.Whole.Late (seen)
open Graupel.Keygen.Whole.Items (one)
open Graupel.Release (Entry)
open scoped ENNReal
variable {T N : ℕ} {h : Party}

/-! ## The share of h -/
theorem lead_others (fit : Fit T N h) : lead N (others N h) = h := by
  have e : honest N (others N h) = {h} := by
    ext j
    simp only [honest, others, mem_filter, mem_univ, true_and, mem_singleton, not_and, not_not]
    exact ⟨fun a => a.2 a.1, fun a => ⟨a ▸ fit.2.2.2.trans_le fit.2.1, fun _ => a⟩⟩
  have m : (honest N (others N h)).Nonempty := e ▸ singleton_nonempty h
  rw [lead, dif_pos m]
  exact mem_singleton.1 (e ▸ min'_mem _ m)
theorem handed_eq (fit : Fit T N h) (σ : Names) (w : Held) :
    handed N (others N h) σ w h = w + handed N (others N h) σ 0 h := by
  rw [Graupel.Keygen.Whole.Unread.handed_eq σ w, if_pos (lead_others fit).symm]

/-! ## One step on other shares -/
/-- The state s with the shares x. -/
def holds (s : Solo) (x : Held) : Solo := { s with held := x }
variable (T N h) in
/-- The result of a step, once the reply has moved the view to v. -/
def after (C : Finset Party) (s : Solo) (r : Reply) (v : View) : Option Message × Solo :=
  if s.Passes T v s.round then let y := (s.note T N h C r).send T N h C (s.round + 1) v; (some y.1, y.2)
  else (none, { s with round := 0 })
theorem step_eq (C : Finset Party) (s : Solo) (r : Reply) : s.step T N h C r = if s.round = 31 then pure (none, s) else
    (s.view.take s.round r).elim (pure (none, s)) fun p => after T N h C s r <$> onViews p := rfl
theorem note_holds (C : Finset Party) (s : Solo) (x : Held) (r : Reply) :
    (holds s x).note T N h C r = holds (s.note T N h C r) x := by cases r <;> rfl
theorem note_draw (C : Finset Party) (s : Solo) (r : Reply) : (s.note T N h C r).draw = s.draw := by cases r <;> rfl
theorem send_holds (C : Finset Party) (s : Solo) {x x' : Held} (ι : ℕ) (v : View)
    (e : ∀ one, v.share x s.draw.own one ι = v.share x' s.draw.own one ι) :
    ((holds s x).send T N h C ι v).1 = ((holds s x').send T N h C ι v).1 := by
  unfold Solo.send
  dsimp only [holds]
  rw [e]
  rfl

variable {E : Evaluator} {F : Primitives E} {w w' : Held} {K : Party × Party → Key}
/-- Party h has sent in round ι. -/
def Sent (ι : ℕ) (u : Stage T N F) : Prop := (u.2.1.sent ι).isSome
/-- The answer and the state of the game after a step with the result y. -/
def post (n : Option Names) (u : Config (scheme F T N) × List Entry) (y : Option Message × Solo) : Option Message × Stage T N F :=
  (y.1, n, { y.2 with held := 0 }, u)
theorem fixed_reply (r : Reply) (n s u) : fixed T N h F w K (.inl (.reply r)) (n, s, u) =
    post n u <$> (holds s (handed N (others N h) (n.getD 0) w h)).step T N h (fallen T N F u.1) r :=
  Functor.map_map _ _ ((holds s (handed N (others N h) (n.getD 0) w h)).step T N h (fallen T N F u.1) r)
theorem seen_open {σ β : Type} {P : σ → Prop} {y y' : β × σ} (p : P y.2) (e : y.2 = y'.2) : seen P id y = seen P id y' := by
  rw [seen, seen, if_pos p, if_pos (e ▸ p), e]
theorem post_send (C n) (u : Config (scheme F T N) × List Entry) (s : Solo) (x x' : Held) (ι v m m') :
    (post (F := F) n u (m, ((holds s x).send T N h C ι v).2)).2 = (post n u (m', ((holds s x').send T N h C ι v).2)).2 := by
  simp only [post, Solo.send, holds]
theorem after_seen {ι : ℕ} (C n) (u : Config (scheme F T N) × List Entry) (s : Solo) {x x' : Held} (r : Reply) (v : View)
    (e : s.round + 1 ≠ ι → ∀ one, v.share x s.draw.own one (s.round + 1) = v.share x' s.draw.own one (s.round + 1)) :
    seen (Sent ι) id (post (F := F) n u (after T N h C (holds s x) r v)) =
      seen (Sent ι) id (post n u (after T N h C (holds s x') r v)) := by
  unfold after
  by_cases p : s.Passes T v s.round
  swap
  · rw [if_neg (show ¬ (holds s x).Passes T v (holds s x).round from p), if_neg (show ¬ (holds s x').Passes T v (holds s x').round from p)]
    rfl
  rw [if_pos (show (holds s x).Passes T v (holds s x).round from p), if_pos (show (holds s x').Passes T v (holds s x').round from p),
    note_holds, note_holds]
  by_cases l : s.round + 1 = ι
  · have op (x : Held) : Sent ι (post (F := F) n u (some ((holds (s.note T N h C r) x).send T N h C (s.round + 1) v).1,
        ((holds (s.note T N h C r) x).send T N h C (s.round + 1) v).2)).2 := by
      show (update (s.note T N h C r).sent (s.round + 1) (some v) ι).isSome
      rw [← l, update_self]; rfl
    exact seen_open (op x) (post_send ..)
  · exact congrArg (fun m => seen (Sent ι) id (some m, n, _, u)) (send_holds C _ _ v (note_draw C s r ▸ e l))
variable (N h) in
/-- In each next round other than ι, the shares of w and w' give one message. -/
def Agree (w w' : Held) (ι : ℕ) (u : Stage T N F) : Prop := u.2.1.round ≠ 31 ∧ (u.2.1.round + 1 ≠ ι → ∀ (v : View) own one,
  v.share (handed N (others N h) (u.1.getD 0) w h) own one (u.2.1.round + 1) =
    v.share (handed N (others N h) (u.1.getD 0) w' h) own one (u.2.1.round + 1))
theorem fixed_seen {ι : ℕ} (x : Solo.Call T N F ⊕ Names) (u : Stage T N F) (hw : Agree N h w w' ι u) :
    seen (Sent ι) id <$> fixed T N h F w K x u = seen (Sent ι) id <$> fixed T N h F w' K x u := by
  obtain ⟨n, s, g, l⟩ := u
  rcases x with (m | z | r | i | i | d) | σ
  · refine congrArg _ ?_
    have e (w : Held) : fixed T N h F w K (.inl (.move m)) (n, s, g, l) = if s.Open T N h F m then
        (fun r => (r.1, n, { s with held := 0 }, r.2)) <$> signing T N F m (g, l)
        else pure (refusal T N F m, n, { s with held := 0 }, g, l) := by
      have o : (s.holding N h n w).Open T N h F m ↔ s.Open T N h F m := by cases m <;> rfl
      simp only [fixed, Solo.answer, o]
      split_ifs
      · exact Functor.map_map _ _ (signing T N F m (g, l))
      · rfl
    rw [e, e]
  · rfl
  · have last (x : Held) : ¬ (holds s x).round = 31 := hw.1
    rw [fixed_reply, fixed_reply, step_eq, step_eq, if_neg (last _), if_neg (last _)]
    show _ <$> _ <$> (s.view.take s.round r).elim _ _ = _ <$> _ <$> (s.view.take s.round r).elim _ _
    rcases s.view.take s.round r with _ | p
    · rfl
    · simp only [Option.elim_some, Functor.map_map]
      exact congrArg (· <$> onViews p) (funext fun v => after_seen _ n _ s r v fun a one => hw.2 a v _ one)
  · rfl
  · rfl
  · have e (w : Held) : fixed T N h F w K (.inl (.change d)) (n, s, g, l) = pure ((), n, { s with held := 0 }, g, l) := by
      have : ¬ (s.holding N h n w).Ready N h := fun a => hw.1 a.2.1
      simp only [fixed, Solo.answer, if_neg this]
      rfl
    rw [e, e]
  · rfl
theorem served_seen {ι : ℕ} (x : Solo.Call T N F ⊕ Names) (u : Stage T N F × Answers) (hw : Agree N h w w' ι u.1) :
    (served T N h F w K x u).map (seen (fun u => Sent ι u.1) id) = (served T N h F w' K x u).map (seen (fun u => Sent ι u.1) id) := by
  have e : ∀ w, (served T N h F w K x u).map (seen (fun u => Sent ι u.1) id) =
      (lawWith (ro dist) (seen (Sent ι) id <$> fixed T N h F w K x u.1) u.2).map
        fun y => y.1.elim (fun k => .inl (k, y.2)) fun r => .inr (r.1, r.2, y.2) := fun w => by
    rw [served, Common.under, lawWith_map, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    simp only [comp_apply, seen]
    split_ifs <;> rfl
  rw [e, e, fixed_seen x u.1 hw]
/-- Before round 31 a message reads the values of the long row and one coin. -/
theorem agree (fit : Fit T N h) {ι : ℕ} {u : Stage T N F} (last : u.2.1.round ≠ 31) (a : u.2.1.round + 1 ≠ ι → u.2.1.round + 1 ≠ 31)
    (e : w.1 = w'.1) (e' : ∀ k : Fin 4, u.2.1.round + 1 = 23 + 2 * k.val → u.2.1.round + 1 ≠ ι → w.2.2.1 k = w'.2.2.1 k) :
    Agree N h w w' ι u := ⟨last, fun ne v own one => by
  rw [handed_eq fit _ w, handed_eq fit _ w']
  exact Graupel.Keygen.Whole.Unread.share_congr v own one (a ne) (congrArg (· + _) e) fun k hk => congrArg (· + _) (e' k hk ne)⟩

/-! ## Whole runs -/
section
variable (H : Orders) (fit : Fit T N h)
include H fit
theorem good_step (x : Solo.Call T N F ⊕ Names) (u : Stage T N F × Answers) (hu : Good T N h F w u) :
    ∀ r ∈ (served T N h F w K x u).support, Good T N h F w r.2 := fun r hr => ((H T N h E F fit).2.1 w K x u hu r hr).1
theorem later_step (x : Solo.Call T N F ⊕ Names) (u : Stage T N F × Answers) (hu : Good T N h F w u) :
    ∀ r ∈ (served T N h F w K x u).support, Later T N F u r.2 := fun r hr => ((H T N h E F fit).2.1 w K x u hu r hr).2
theorem later_run {α : Type} (p : Prog _ _ α) {u : Stage T N F × Answers} (hu : Good T N h F w u) :
    ∀ r ∈ (lawWith (served T N h F w K) p u).support, Good T N h F w r.2 ∧ Later T N F u r.2 :=
  lawWith_inv (Inv := fun u' => Good T N h F w u' ∧ Later T N F u u') (fun x u' a r hr =>
    let b := later_step H fit x u' a.1 r hr
    ⟨good_step H fit x u' a.1 r hr, fun σ e => b.names σ (a.2.names σ e), fun ι v e => b.sent ι v (a.2.sent ι v e),
      fun z y e => b.table z y (a.2.table z y e), fun e => b.changed (a.2.changed e), a.2.fallen.trans b.fallen,
      b.draws.1.trans a.2.draws.1, b.draws.2.trans a.2.draws.2⟩)
    p ⟨hu, fun _ => id, fun _ _ => id, fun _ _ => id, id, subset_rfl, rfl, rfl⟩
theorem settled {u : Stage T N F × Answers} (hu : Good T N h F w u) (last : u.1.2.1.round = 31) :
    Settled T (u.1.2.1.holding N h u.1.1 w) u.2 u.1.2.1.view := (H T N h E F fit).2.2 _ _ hu.order last
theorem good_start (f x y t) : Good T N h F w ((none, .start f x y, first T N F, []), t) := (H T N h E F fit).1 w f x y t
theorem sent_of_last {u : Stage T N F × Answers} (hu : Good T N h F w u) (last : u.1.2.1.round = 31) {ι : ℕ} (a : 23 ≤ ι)
    (b : ι ≤ 31) : Sent ι u.1 := (settled H fit hu last).all ι a b
end
theorem last_of_changed {u : Stage T N F × Answers} (hu : Good T N h F w u) (e : u.1.2.1.changed) : u.1.2.1.round = 31 :=
  (hu.order.changed e).1
theorem view_last {s : Solo} (e : s.round = 31) : s.view = s.at 31 := by rw [Solo.view, e]; rfl
/-- Once h has sent in a round, the named shares and the view of that round stay. -/
theorem later_fixed {u u' : Stage T N F × Answers} (a : Later T N F u u') (hu : Good T N h F w u) {ι : ℕ} (op : Sent ι u.1) :
    u'.1.1 = u.1.1 ∧ u'.1.2.1.at ι = u.1.2.1.at ι ∧ Sent ι u'.1 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 op
  refine ⟨?_, by rw [Solo.at, Solo.at, a.sent _ _ hv, hv], by rw [Sent, a.sent _ _ hv]; rfl⟩
  rcases e : u.1.1 with _ | σ
  · have b := hu.order.range _ _ hv
    have c : (u.1.2.1.holding N h u.1.1 w).round = 21 := hu.waits e
    omega
  · exact a.names σ e
theorem sent_below {s : Solo} {t : Answers} (o : Orderly T N h s t) {ι κ : ℕ} (a : 23 ≤ ι) (b : ι ≤ κ) (e : (s.sent κ).isSome) :
    (s.sent ι).isSome := by
  induction κ, b using Nat.le_induction with
  | base => exact e
  | succ κ b ih =>
    obtain ⟨v', hv⟩ := Option.isSome_iff_exists.1 e
    obtain ⟨v, hv, -⟩ := o.next κ v' (a.trans b) hv
    exact ih (by rw [hv]; rfl)
/-- Until h has sent in round ι, its round lies below ι. -/
theorem round_lt {u : Stage T N F × Answers} (hu : Good T N h F w u) {ι : ℕ} (a : 23 ≤ ι) (op : ¬ Sent ι u.1) :
    u.1.2.1.round < ι := by
  by_contra l
  exact op (sent_below hu.order a (not_lt.1 l) (hu.order.now (a.trans (not_lt.1 l))).2)
theorem not_sent_zero {u : Stage T N F × Answers} (hu : Good T N h F w u) : ¬ Sent 0 u.1 := fun e => by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 e
  exact absurd (hu.order.range _ v hv).1 (by omega)
/-- A test of the last state of h, as a mean over the run of the caller alone. -/
theorem mean_outcome {c : Count} (B : (solo T N h F c).Adversary) (t : Answers) (L : Lead) (ω : Fin 4 → Coin) (R : Others)
    (y : Party → Point) (ψ : Solo → ℝ≥0∞) : mean (outcome T N h F c B t L ω R y) (fun r => ψ r.2) =
      mean (lawWith (served T N h F (L.whole ω R) R.keys) (B ()) ((none, .start L.draw (R.streams h) y, first T N F, []), t))
        fun r => ψ (r.2.1.2.1.holding N h r.2.1.1 (L.whole ω R)) := by
  rw [outcome, mean_map, program, mean_lawWith_seq]
  refine (mean_lawWith_serve ..).trans (mean_congr _ fun r _ => (mean_lawWith_seq ..).trans ?_)
  exact (mean_congr _ fun _ _ => mean_lawWith_pure ..).trans (mean_const _ (ψ _))

/-! ## The chance that the table holds the stream of a uniform coin -/
/-- The chance that the table t holds the stream g c of a uniform coin c. -/
def hit (g : Coin → Stream) (t : Answers) : ℝ≥0∞ := mean (unif Coin) fun c => ind (t (.inr (g c)) ≠ none)
/-- The table t with the answer a at the point z. -/
def written (t : Answers) (z : Ask) (a : z.Ans) : Answers := @update _ _ (fun _ _ => propDecidable _) t z (some a)
theorem written_self (t z a) : written t z a z = some a := @update_self _ _ (_) ..
theorem written_ne (t) {y z} (e : y ≠ z) (a) : written t z a y = t y := @update_of_ne _ _ (_) _ _ e ..
theorem grows_put {t : Answers} {z} (e : t z = none) (a) (y b) (e' : t y = some b) : written t z a y = some b := by
  rw [written_ne _ (fun e'' => by subst e''; rw [e] at e'; cases e'), e']
theorem good_put {u : Stage T N F × Answers} (hu : Good T N h F w u) {z} (e : u.2 z = none) (a) :
    Good T N h F w (u.1, written u.2 z a) :=
  ⟨{ hu.order with next := fun ι v' a' b =>
      let ⟨v, c, d, e'⟩ := hu.order.next ι v' a' b
      ⟨v, c, Graupel.Keygen.Whole.Order.next_mono (fun | .inl y => grows_put e a (.inl (.inl y)) | .inr y => grows_put e a (.inr y)) d, e'⟩ },
    hu.waits, hu.empty, hu.few⟩
theorem hit_ro {g : Coin → Stream} (hg : Injective g) (z : Ask) (t : Answers) :
    mean (ro dist z t) (fun r => hit g r.2) ≤ hit g t + z.isRight.toNat * one := by
  refine mean_le _ fun r hr => ?_
  rw [show r.2 = written t z r.1 from (mem_ro dist hr).1]
  rcases z with z | z
  · refine (mean_congr _ fun c _ => ?_).le.trans le_self_add
    rw [written_ne _ Sum.inr_ne_inl]
  · calc _ ≤ mean (unif Coin) fun c => ind (t (.inr (g c)) ≠ none) + ind (c ∈ {c | g c = z}) := mean_mono _ fun c _ => by
          refine (ind_mono fun e => ?_).trans (ind_or_le ..)
          by_cases hc : g c = z
          · exact .inr hc
          · rw [written_ne _ fun e => hc (Sum.inr.inj e)] at e; exact .inl e
      _ ≤ _ := by
          rw [mean_add]
          exact add_le_add le_rfl (mean_ind_mem_le _ (fun c => (unif_apply c).le) _ 1
            (Set.encard_le_one_iff.2 fun a b ha hb => hg (ha.trans hb.symm)))
/-- Each answer reads at most one stream. -/
theorem fixed_calls (x : Solo.Call T N F ⊕ Names) (u : Stage T N F) : Law.Calls Sum.isRight (fixed T N h F w K x u) 1 := by
  obtain ⟨n, s, g, l⟩ := u
  rcases x with (m | z | r | i | i | d) | σ
  · refine Law.calls_map.2 (calls_ite (Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono ?_ zero_le_one))) trivial)
    exact calls_via (k := 0) (Prog.Calls.none _ 0).law fun _ => ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · rw [fixed_reply, step_eq]
    refine Law.calls_map.2 (calls_ite trivial ?_)
    rcases e : (holds s (handed N (others N h) (n.getD 0) w h)).view.take (holds s (handed N (others N h) (n.getD 0) w h)).round r
      with _ | p
    · trivial
    · refine Law.calls_map.2 ?_
      exact calls_via (k := 1) (Graupel.Keygen.Whole.Items.take_calls e) fun z => by
        cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
  all_goals trivial
theorem hit_step {g : Coin → Stream} (hg : Injective g) (x : Solo.Call T N F ⊕ Names) (u : Stage T N F × Answers) :
    mean (served T N h F w K x u) (fun r => hit g r.2.2) ≤ hit g u.2 + one := by
  rw [served, Common.under, mean_map]
  simpa only [Nat.cast_one, one_mul] using mean_lawWith_le_calls (Ψ := hit g) (Inv := fun _ _ => True) (c := fun _ => false)
    (fun _ _ _ _ _ _ _ => trivial) (fun z t _ _ _ => hit_ro hg z t) (fixed_calls x u.1) (Prog.Calls.none _ 0).law trivial
theorem hit_falls {g : Coin → Stream} (hg : Injective g) {n : ℕ} (x : Solo.Call T N F ⊕ Names) (u : Stage T N F × Answers)
    (l : true.toNat ≤ n) :
    mean (served T N h F w K x u) (fun r => hit g r.2.2 + (n - true.toNat : ℕ) * one) ≤ hit g u.2 + n * one := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [mean_add_const, Nat.add_sub_cancel, Nat.cast_add, add_mul, add_comm (_ * _), ← add_assoc]
  simpa using add_le_add (hit_step hg x u) le_rfl
theorem hit_none (g : Coin → Stream) : hit g (fun _ => none) = 0 := by
  simp only [hit, ne_eq, not_true, ind_false, mean_const]
/-- An answer that the table lacks may be drawn before the rest of a run. -/
theorem served_early {α : Type} (p : Prog _ _ α) (u : Stage T N F × Answers) {z : Ask} (e : u.2 z = none)
    (φ : Stage T N F → ℝ≥0∞) : mean (lawWith (served T N h F w K) p u) (fun r => φ r.2.1) = mean (dist z) fun a =>
      mean (lawWith (served T N h F w K) p (u.1, written u.2 z a)) fun r => φ r.2.1 := by
  have b := ro_early dist z (p.serve (fixed T N h F w K) u.1) u.2 e (φ := fun r => φ r.1.2) fun _ _ _ => rfl
  simp only [mean_lawWith_serve] at b
  exact b
/-- The same as a bound, which pays for the case that the table holds the answer. -/
theorem fresh {α : Type} (p : Prog _ _ α) (u : Stage T N F × Answers) (z : Ask) (φ : Stage T N F → Prop) {β : ℝ≥0∞}
    (e : u.2 z = none → mean (dist z) (fun a => mean (lawWith (served T N h F w K) p (u.1, written u.2 z a)) fun r => ind (φ r.2.1)) ≤ β) :
    mean (lawWith (served T N h F w K) p u) (fun r => ind (φ r.2.1)) ≤ ind (u.2 z ≠ none) + β := by
  by_cases a : u.2 z = none
  · exact ((served_early p u a fun s => ind (φ s)).le.trans (e a)).trans le_add_self
  · exact (mean_ind_le_one ..).trans ((ind_pos a).ge.trans le_self_add)
end Graupel.Adaptive.Keygen.Unread
