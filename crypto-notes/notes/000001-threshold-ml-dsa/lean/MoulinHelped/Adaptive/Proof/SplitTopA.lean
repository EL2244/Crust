import MoulinHelped.Adaptive.Proof.SplitPlan
import MoulinHelped.Adaptive.Proof.LiesTop
/-! # From the static game to the game with falls: states of chance 0, and the price of a first miss -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart (Went plays)
open MoulinHelped.Adaptive.Liar (drawn_up val_mono val_plus val_mul)
open MoulinHelped.Adaptive.Tags (land)
open MoulinHelped.Adaptive.Chk (pick)
open scoped ENNReal
variable {G : Setup} {α β : Type} {g : Oracles}

theorem val_then {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin : β → σ → ℝ≥0∞) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    val h fin (p >>= f) s = val h (fun o z => val h fin (f o) z) p s := by
  induction p generalizing s with
  | ret a => rw [val_ret]; rfl
  | draw q k ih => rw [val_draw]; exact (val_draw ..).trans (congrArg _ (funext fun b => ih b s))
  | ask x k ih => rw [val_ask]; exact (val_ask ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem flags_mem {x : Act G} {z : Flagged G} {r} (hr : r ∈ (flags g x z).support) :
    (r.1, r.2.1.1) ∈ (plays g z.1.1 x).support ∧ (r.2.2 = false → z.2 = false) := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  exact ⟨Apart.plays_eq x z.1.1 ▸ hy, fun e => (Bool.or_eq_false_iff.1 e).1⟩
theorem reach_step (x : Act G) (z : Flagged G) (h : Reach g z.1.1) : ∀ r ∈ (flags g x z).support, Reach g r.2.1.1 := fun _ hr =>
  h.tail (Apart.went_of (flags_mem hr).1)
theorem val_reach {f f' : α → Flagged G → ℝ≥0∞} (le : ∀ o z, Reach g z.1.1 → f o z ≤ f' o z) (A : Prog (Act G) Act.Reply α) :
    val (flags g) f A ((.init, ()), false) ≤ val (flags g) f' A ((.init, ()), false) :=
  val_le_on (fun z : Flagged G => Reach g z.1.1) reach_step le A _ .refl
theorem Reach.tidy {z : Stand G} (h : Reach g z) : z.Tidy := by
  induction h with
  | refl => exact Stand.tidy_init
  | tail _ w ih => exact w.tidy ih
theorem flags_look (z : Flagged G) : flags g (.move (.online .look)) z =
    PMF.pure ((z.1.1.s.tags, z.1.1.s.runs.map (·.log.head?.elim .other (·.1.step)), z.1.1.s.stored.map fun y => (y.1, y.2.1)), z) := by
  unfold flags flagged realHost
  rw [Apart.plays_eq]
  refine (congrArg (PMF.map _) (PMF.pure_map ..)).trans ((PMF.pure_map ..).trans (congrArg PMF.pure ?_))
  have : ¬ z.1.1.Spoils z.1.1 := fun h => lt_irrefl _ h.1
  simp only [this, decide_false, Bool.or_false]
theorem ind_le {p : Prop} {_ : Decidable p} {c x : ℝ≥0∞} (h : p → c ≤ x) : (if p then c else 0) ≤ x := by
  split_ifs with e; exacts [h e, zero_le]
theorem ind_one {p : Prop} {_ : Decidable p} : (if p then 1 else 0 : ℝ≥0∞) ≤ 1 := ind_le fun _ => le_rfl

/-- At the set D the state is not nice, or it is spoilt with no miss. -/
def OddAt (D : Finset (Party G)) (s : State G) : Prop := ¬ NiceAt D s ∨ ¬ BrokenAt D s ∧ SpoiltAt D s
def Odd (z : Stand G) : Prop := ∃ D, Open z D ∧ OddAt D z.s
variable (both : WrapsBoth) (mirrors : Mirrors) (fells : Fells) (fit : G.Fit)
include both mirrors fit in
theorem odd_at (nices : ∀ [Bad], Nices) (wholes : ∀ [Bad], Wholes) {D} (bears : G.Bears D) (A : Prog (Act G) Act.Reply α) :
    fallsOn g D (fun _ s => if OddAt D s then 1 else 0) A = 0 := by
  let _ := Bad.of D
  have ok := ok_at fit bears
  obtain ⟨B, hB⟩ := both G α g D A fit bears
  let p₁ (_ : α × List (Party G)) (s : State G) : ℝ≥0∞ := if Nice s then 0 else 1
  let p₂ (_ : α × List (Party G)) (s : State G) : ℝ≥0∞ := if ¬ Broken s ∧ Spoilt s then 1 else 0
  let p (_ : α × List (Party G)) (s : State G) : ℝ≥0∞ := if ¬ Nice s ∨ ¬ Broken s ∧ Spoilt s then 1 else 0
  refine le_antisymm (((hB _ p).1 fun o z s' _ _ m => ?_).trans ((drawn_up ok (heldOf_ok g fun _ _ => ind_one) B).trans ?_)) zero_le
  · obtain ⟨m1, m2, m3, -⟩ := mirrors G g D z.s s' m
    exact ind_le fun c => (if_pos (c.imp (mt m1) fun c => ⟨mt m2 c.1, m3 c.2⟩)).ge
  refine le_trans (val_mono (f' := fun o z => heldOf g p₁ o z.2 + heldOf g p₂ o z.2) (fun o z => ?_) ..) ?_
  · unfold heldOf
    split_ifs
    · exact zero_le
    rcases o with _ | o
    · exact zero_le
    refine ind_le fun c => c.elim (fun c => ?_) fun c => ?_
    exacts [(if_neg c).ge.trans le_self_add, (if_pos c).ge.trans le_add_self]
  rw [val_plus]
  exact (add_le_add (nices G _ g B ok).le (wholes G _ g B ok).le).trans_eq (add_zero 0)
include both mirrors fells fit in
theorem odd_never (nices : ∀ [Bad], Nices) (wholes : ∀ [Bad], Wholes) (A : Prog (Act G) Act.Reply α) :
    val (flags g) (fun _ z => if z.2 = false ∧ Odd z.1.1 then 1 else 0) A ((.init, ()), false) = 0 := by
  refine le_antisymm ((val_reach (f' := fun _ z => ∑ D with G.Bears D, val (flags g) (fun _ z => if z.2 = false ∧ z.1.1.fallen = D ∧ z.1.1.Capped then
    (if OddAt D z.1.1.s then 1 else 0) else 0) (fell D.toList) z) (fun o z re => ind_le fun c => ?one) A).trans_eq ?two) zero_le
  case one =>
    obtain ⟨fl, D, op, odd⟩ := c
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_filter.2 ⟨mem_univ D, op.2.1⟩))
    refine (Up.mean_const _ 1).ge.trans (Up.mean_mono _ fun y hy => ?_)
    have e : z.1.1.fallen ∪ D = D := union_eq_right.2 op.1
    obtain ⟨h1, -, -, -, h⟩ := fells G g z.1.1 z.2 D y hy
    obtain ⟨h2, h3, h4, h5, h6, -⟩ := h fit re (e.symm ▸ op)
    rw [e] at h2 h4 h5 h6
    dsimp only
    rw [if_pos ⟨h1.trans fl, h2, h3⟩]
    exact (if_pos (odd.imp (mt h4) fun c => ⟨mt h5 c.1, h6 c.2⟩)).ge
  case two =>
    rw [val_sum]
    refine sum_eq_zero fun D hD => Eq.trans ?_ (odd_at (g := g) both mirrors fit nices wholes (mem_filter.1 hD).2 (A >>= fun _ => fell D.toList))
    rw [fallsOn, val_then]

/-- After the cut: the parties of P fall, the new parties outside C pass, and the move is named. -/
def tail (I : SessionId G) (P C : Finset (Party G)) (o : Option (Act G)) : Prog (Act G) Act.Reply (Option (Shot G)) :=
  .ask (.move (.online .look)) fun v => fell P.toList >>= fun _ => pass I (I.1.receivers \ C).toList >>= fun _ =>
    .ret ((o.bind shotOf).filter (·.1 < v.2.1.length))
theorem val_tail (I : SessionId G) (P C : Finset (Party G)) (o) (fin : Option (Shot G) → Flagged G → ℝ≥0∞) (z : Flagged G) :
    val (flags g) fin (tail I P C o) z = avg (lawWith (flags g) (fell P.toList) z) fun y =>
      avg (lawWith (flags g) (pass I (I.1.receivers \ C).toList) y.2) fun y' => fin ((o.bind shotOf).filter (·.1 < z.1.1.s.runs.length)) y'.2 := by
  rw [tail, val_ask, flags_look, avg_pure, val_then]
  simp only [val_then, val_ret, List.length_map]
  rfl
/-- The move m decides a first miss at the set with the part number i in the committee of the test. -/
def Hits (g : Oracles) (z : Stand G) (k i : ℕ) (I : SessionId G) (m : Shot G) : Prop := let C := z.fallen ∪ pick G i (land I.1)
  Open z C ∧ ¬ BrokenAt C z.s ∧ Fires g z C k I m
include both mirrors fit in
theorem strike_at (rates : ∀ [Bad], Rates) (small : G.maxRuns ≤ 2 ^ 340) {k} (hk : k ∈ [2, 4, 5]) (I) {C} (bears : G.Bears C)
    (A : Prog (Act G) Act.Reply (Option (Shot G))) :
    fallsOn g C (fun o s => if ¬ BrokenAt C s ∧ ∃ m ∈ o, StrikesAt g C s k I m then 1 else 0) A ≤
      fallsOn g C (fun o s => if ∃ m ∈ o, Tries g s k I m then 400 / 2 ^ 346 else 0) A := by
  let _ := Bad.of C
  have ok := ok_at fit bears
  obtain ⟨B, hB⟩ := both G _ g C A fit bears
  let aim (o : Option (Shot G) × List (Party G)) : Option (Shot G) :=
    o.1.bind fun m => if ∃ j ∈ o.2[m.1]?, j ∉ C then some (handle C o.2 m.1, m.2) else none
  have one (o) (s : State G) : (if ∃ m ∈ aim o, Tries g s k I m then 400 / 2 ^ 346 else 0 : ℝ≥0∞) ≤ 1 :=
    ind_le fun _ => ENNReal.div_le_of_le_mul (by
      rw [one_mul]; exact le_trans (by norm_num : (400 : ℝ≥0∞) ≤ 2 ^ 9) (pow_le_pow_right₀ one_le_two (by decide)))
  refine ((hB _ _).1 fun o z s' _ _ m => ?_).trans ((drawn_up ok (heldOf_ok g fun _ _ => ind_one) B).trans
    ((rates G _ g B aim I k hk ok small).trans ((back G _ _ _ B _ ok (heldOf_ok g one) (heldOf_ok g one).most).trans
      ((hB _ _).2 fun o z s' _ _ m => ?_))))
  · obtain ⟨-, m2, -, m4⟩ := mirrors G g C z.s s' m
    refine ind_le fun ⟨nb, x, hx, st⟩ => ?_
    obtain ⟨a, of, y, sm, co, seat, -⟩ := id st
    obtain ⟨b, hb, co⟩ := Option.bind_eq_some_iff.1 co
    have ea : b = a := by
      split at co
      · split at co
        exacts [(Prod.ext_iff.1 (Option.some.inj co)).1, nomatch co]
      · cases co
    have out : b.party ∉ C := by have := (mem_sdiff.1 seat).2; rwa [corrupt_of, ← ea] at this
    refine (if_pos ⟨mt m2 nb, _, ?_, (m4 k I x b hb out).1 st⟩).ge
    show (o.bind _) = _
    rw [hx]
    exact if_pos ⟨b.party, by rw [List.getElem?_map, hb]; rfl, out⟩
  · obtain ⟨-, -, -, m4⟩ := mirrors G g C z.s s' m
    refine ind_le fun ⟨x, hx, tr⟩ => ?_
    obtain ⟨y, hy, hx⟩ := Option.bind_eq_some_iff.1 hx
    split_ifs at hx with h
    obtain ⟨j, hj, out⟩ := h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ hj)
    cases hx
    exact (if_pos ⟨y, hy, (m4 k I y a ha out).2 tr⟩).ge
include both mirrors fells fit in
theorem strike_le (fills : Fills) (rates : ∀ [Bad], Rates) (small : G.maxRuns ≤ 2 ^ 340) {k} (hk : k ∈ [2, 4, 5]) (i I)
    (A : Prog (Act G) Act.Reply (Option (Act G))) :
    val (flags g) (fun o z => if z.2 = false ∧ ∃ m ∈ o.bind shotOf, Hits g z.1.1 k i I m then 1 else 0) A ((.init, ()), false) ≤
      val (flags g) (fun o z => if ∃ m ∈ o.bind shotOf, Tries g z.1.1.s k I m then 400 / 2 ^ 346 else 0) A ((.init, ()), false) := by
  let P := pick G i (land I.1)
  let onC (C : Finset (Party G)) (pay : Option (Shot G) → State G → ℝ≥0∞) (o : Option (Shot G)) (z : Flagged G) : ℝ≥0∞ :=
    if z.2 = false ∧ z.1.1.fallen = C ∧ z.1.1.Capped then pay o z.1.1.s else 0
  have e (pay : Finset (Party G) → Option (Shot G) → State G → ℝ≥0∞) : val (flags g) (fun o z => ∑ C with G.Bears C,
      val (flags g) (onC C (pay C)) (tail I P C o) z) A ((.init, ()), false) = ∑ C with G.Bears C, fallsOn g C (pay C) (A >>= tail I P C) := by
    rw [val_sum]; exact sum_congr rfl fun C _ => by rw [fallsOn, val_then]
  refine (val_reach (fun o z re => ind_le fun c => ?one) A).trans ((e _).trans_le
    ((sum_le_sum fun C hC => strike_at both mirrors fit rates small hk I (mem_filter.1 hC).2 _).trans
      ((e _).ge.trans (val_mono (fun o z => ?two) ..))))
  case one =>
    obtain ⟨fl, m, hm, op, nb, fi⟩ := c
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_filter.2 ⟨mem_univ _, op.2.1⟩))
    rw [val_tail]
    refine (Up.mean_const _ 1).ge.trans (Up.mean_mono _ fun y hy => (Up.mean_const _ 1).ge.trans (Up.mean_mono _ fun y' hy' => ?_))
    obtain ⟨h1, h2, -, -, h⟩ := fells G g z.1.1 z.2 P y hy
    obtain ⟨h3, h4, -, h5, -, h6⟩ := h fit re op
    obtain ⟨f1, -, f⟩ := fills G g y.2.1.1 y.2.2 I _ y' hy'
    obtain ⟨f2, f3, f4, f5⟩ := f k hk m fit (h2 re) (by rw [h3]) h4 (h3 ▸ mt h5 nb) (h3 ▸ h6 k I m fi)
    rw [h3] at f1 f4 f5
    have lt : m.1 < z.1.1.s.runs.length := by
      obtain ⟨a, of, x, sm, co, -⟩ := fi
      obtain ⟨b, hb, -⟩ := Option.bind_eq_some_iff.1 co
      exact (List.getElem?_eq_some_iff.1 hb).1
    simp only [onC]
    rw [if_pos ⟨f2.trans (h1.trans fl), f1, f3⟩, if_pos ⟨f4, m, by rw [hm]; simp [Option.filter, lt], f5⟩]
  case two =>
    simp only [val_tail]
    refine (mean_sum ..).ge.trans (Up.mean_le _ fun y hy => ?_)
    obtain ⟨-, -, h3, h4, -⟩ := fells G g z.1.1 z.2 P y hy
    refine (sum_le_sum (g := fun C => if C = y.2.1.1.fallen then (if ∃ m ∈ o.bind shotOf, Tries g z.1.1.s k I m then 400 / 2 ^ 346 else 0) else 0)
      fun C _ => Up.mean_le _ fun y' hy' => ?_).trans ?_
    · obtain ⟨f1, f2, -⟩ := fills G g y.2.1.1 y.2.2 I _ y' hy'
      refine ind_le fun c => ind_le fun ⟨m, hm, tr⟩ => ?_
      obtain ⟨hm, lt⟩ := Option.mem_filter_iff.1 hm
      rw [if_pos (c.2.1.symm.trans f1), if_pos ⟨m, hm, h4 k I m (f2 k m (h3 ▸ of_decide_eq_true lt) tr)⟩]
    · rw [sum_ite_eq']; exact ind_le fun _ => le_rfl
end MoulinHelped.Adaptive.Rift
