import Rime.Estimates.Repair.Proof.LongDigest.SimBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Cd
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen.Toss
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {f : (z : Masks G) → z.Ans} {y : Key × Dig × Mat}
  {g : (z : (Bool × Place G) ⊕ Low₀ T) → Far T z} {s : Box' T}
variable (C' ld f y g s) in
def Sim (x : Op T) : Prop := ∀ (F : x.Reply × Box' T → ℝ≥0∞) (F' : x.Reply × (Dig × Opened G) × Box' T → ℝ≥0∞),
  (∀ r s', Bad s' → F (r, s') = 0) → (∀ r s', Inv s' → F (r, s') ≤ F' (r, twin f y g s')) →
  avg (fixed (left f y g s.toss) (answer C' ld 10 x s)) F ≤
    avg (ran C' ld f g (host x (twin f y g s).1) (twin f y g s).2) fun r => F' (r.1.1, r.1.2, r.2)
theorem pub_sim (hh : Honest G.W.h) (I : Inv s) (z : Ora T) : Sim C' ld f y g s (.pub z) := fun F F' _ le => by
  have n (d : Opened G) : NoDraw (reads (T := T) d z) := by
    rcases z with x | _ | _ | _ <;> (try cases x) <;> (try simp only [reads]) <;> (repeat' split) <;>
      first | exact noDraw_call _ | trivial | exact fun _ _ => trivial
  rw [answer, host, ran_map, ran_look _ _ _ _ (n _), fixed_map, fixed_eval _ (plain_noDraw (ask_once ..)), pub_eq hh, PMF.pure_map,
    PMF.pure_map, avg_pure, avg_pure]
  exact le _ _ I
theorem refuse_sim {x : Op T} (hx : framed x) (t t') {F F' : Option x.Value × Box' T → ℝ≥0∞} (z : ∀ r s', Bad s' → F (r, s') = 0)
    (still : F (none, s) ≤ F' (none, reset y t s)) (le : ∀ a s', Kept x s s' → F (some a, s') ≤ F' (some a, reset y t s')) :
    avg (fixed (left f y g t') (refuse C' ld 10 s x)) F ≤ avg (fixed (boxTab g) (refuse C' ld 11 (reset y t s) x)) F' := by
  unfold refuse
  by_cases d : s.lost ∨ s.won
  · rw [if_pos d, if_pos d, fixed_pure, fixed_pure, avg_pure, avg_pure]; exact still
  rw [if_neg d, if_neg d, fixed_map, fixed_map, avg_map, avg_map]
  refine Lock.fixed (act_lock C' ld y t s x hx) (left_quiet f y g t') ?_
  rintro _ _ (⟨rfl, k⟩ | _)
  · exact le _ _ k
  · exact (z none { s with lost := true } ⟨rfl, fun w => d (.inr w)⟩).le.trans zero_le
theorem twin_kept {s' : Box' T} (I : Inv s) (a : s'.toss = s.toss) (b : s'.pid = s.pid) (c : s'.mine = s.mine) :
    Inv s' ∧ twin f y g s' = ((twin f y g s).1, reset y (twin f y g s).2.toss s') := by
  unfold Inv twin at *; rw [a, b, c]; exact ⟨I, rfl⟩
theorem make_sim (I : Inv s) (m i p b) : Sim C' ld f y g s (.make m i p b) := fun F F' z le => by
  rw [host, ran_map, ran_relay, avg_map]
  refine refuse_sim (x := .make m i p b) trivial _ _ z (le _ _ I) fun a s' ⟨k, e, o⟩ => (le _ s' ⟨by simp [e], by simp [e]⟩).trans_eq ?_
  have : s.toss.map (relisted f g p) = s.toss.map (relisted f g (s.pid.getD 0)) := by
    rcases h : s.toss with _ | t
    · rfl
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (I.2 (by simp [h])); rw [hq, o q hq]; rfl
  simp only [twin, k, e, Option.getD_some, this]; rfl
theorem refuse_off {lv} {x : Op T} (d : s.lost ∨ s.won) : refuse C' ld lv s x = pure (none, s) := if_pos d
theorem refuse_on {lv} {x : Op T} (d : ¬ (s.lost ∨ s.won)) : refuse C' ld lv s x =
    (fun r => (r.map (·.1), (r.map (·.2)).getD { s with lost := true })) <$> (act C' ld lv s x).run := if_neg d
theorem toss_eq {lv V cs ds} (l : 10 ≤ lv) (d : ¬ (s.lost ∨ s.won)) (h : s.toss = none ∧ s.mine.isSome) : refuse C' ld lv s (.toss V cs ds) =
    .draw (unif Key) fun k => .ret (some k, { s with toss := some (k, V, cs, ds) }) := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 h.2
  have e : got s.mine = (pure m : Act T ℕ) := by rw [hm]; rfl
  simp only [refuse_on d, act, must, discard_eq, if_pos (show 5 ≤ lv by omega), if_pos h.1, e]; rfl
theorem toss_fails {V cs ds} (d : ¬ (s.lost ∨ s.won)) (h : ¬ (s.toss = none ∧ s.mine.isSome)) :
    refuse C' ld 10 s (.toss V cs ds) = pure (none, { s with lost := true }) := by
  simp only [refuse_on d, act, must, discard_eq, Nat.reduceLeDiff, if_true]
  split
  · have e : got s.mine = (failure : Act T ℕ) := by rw [show s.mine = none by simpa [‹s.toss = none›] using h]; rfl
    rw [e]; rfl
  · rfl
theorem toss_sim (hh : Honest G.W.h) (I : Inv s) (V cs ds) : Sim C' ld f y g s (.toss V cs ds) := fun F F' z le => by
  have e : Hop.eval (view ld f g (twin f y g s).2) (openings cs ds) = opening f cs ds := by
    funext j; simp only [openings, eval_each, opening]; split <;> rfl
  have e' (k) : Hop.eval (view ld f g (twin f y g s).2) (relist (s.pid.getD 0) (opening f cs ds)) =
      (relisted f g (s.pid.getD 0) (k, V, cs, ds)).2.2.2 := by
    funext j; simp only [relist, eval_each, relisted]; split
    · rfl
    · simp only [ora, eval_call, view, ask, coin_corrupt hh ‹_›]; rfl
  have n : NoDraw (openings (T := T) cs ds) := noDraw_each fun j => by split; exacts [trivial, noDraw_map _ (noDraw_call _)]
  have n' (p e) : NoDraw (relist (T := T) p e) := noDraw_each fun j => by split; exacts [trivial, noDraw_call _]
  simp only [host, ran_bind, ran_look _ _ _ _ n, ran_look _ _ _ _ (n' ..), PMF.pure_bind, e, avg_bind]
  rw [show (twin f y g s).1.1 = s.pid.getD 0 from rfl, e' 0, ran_relay]
  show avg (fixed _ (refuse C' ld 10 s (.toss V cs ds))) F ≤ avg (fixed _ (refuse C' ld 11 (twin f y g s).2 (.toss V cs _))) _
  by_cases d : s.lost ∨ s.won
  · rw [refuse_off d, refuse_off (s := (twin f y g s).2) d, fixed_pure, fixed_pure, avg_pure, avg_pure]
    exact (le _ _ I).trans (Eq.ge (avg_pure ..))
  by_cases h : s.toss = none ∧ s.mine.isSome
  swap
  · rw [toss_fails d h, fixed_pure, avg_pure]; exact (z none { s with lost := true } ⟨rfl, fun w => d (.inr w)⟩).le.trans zero_le
  rw [toss_eq le_rfl d h, toss_eq (s := (twin f y g s).2) (by omega) d ⟨by simp [twin, h.1], h.2⟩]
  refine (avg_bind ..).trans_le (le_trans (avg_le_avg fun k _ => ?_) (avg_bind ..).ge)
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  have := read_opened (ld := ld) (f := f) (y := y) (g := g) hh (t := (k, V, cs, ds))
    (b := { (twin f y g s).2 with toss := some (relisted f g (s.pid.getD 0) (k, V, cs, ds)) }) rfl
  dsimp only
  rw [ran_map, ran_look _ _ _ _ (p := ora (.h (.rho ..))) (noDraw_call _), PMF.pure_map, avg_pure]
  refine (le (some k) { s with toss := some (k, V, cs, ds) } ⟨I.1, fun _ => I.1 h.2⟩).trans_eq (congrArg F' ?_)
  exact congrArg (fun r => (some k, (s.pid.getD 0, some ((V, update (opening f cs ds) G.W.h k), r)), _)) this.symm
theorem must_noDraw (p : Prop) : NoDraw (must p : Act T Unit).run := by unfold must; split <;> trivial
theorem up_noDraw {α} {p : Low T α} (h : NoDraw p) : NoDraw (up p).run := noDraw_bind h fun _ => trivial
theorem seen_noDraw {lv} {s : Box' T} (h : ∀ z, NoDraw (ask ld lv s z)) (k) : NoDraw (act C' ld lv s (.seen k)).run := by
  simp only [act, discard_eq, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  exact noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ =>
    noDraw_optionBind (up_noDraw (coins_noDraw ..)) fun _ => noDraw_optionBind (must_noDraw _) fun _ =>
    noDraw_optionBind (up_noDraw (h (.h (.rho ..)))) fun _ => noDraw_optionBind (up_noDraw (h _)) fun _ => trivial
theorem must_eval (g) (p : Prop) : Hop.eval g (must p : Act T Unit).run = if p then some () else none := by unfold must; split <;> rfl
theorem up_eval {α} (g) (p : Low T α) : Hop.eval g (up p).run = some (Hop.eval g p) := eval_optionLift ..
theorem got_eval {α} (g) (x : Option α) : Hop.eval g (got x : Act T α).run = x := rfl
theorem seen_pass (hh : Honest G.W.h) (k) {r} (h : Hop.eval (left f y g s.toss) (act C' ld 10 s (.seen k)).run = some r) :
    ∃ x, r.2 = { s with seen := x } ∧
      Hop.eval (boxTab g) (act C' ld 11 (twin f y g s).2 (.seen k)).run = some (r.1, { (twin f y g s).2 with seen := x }) := by
  simp only [act, hash, discard_eq, eval_optionBind, got_eval, up_eval, must_eval, Option.bind_eq_some_iff, Option.bind_some,
    eval_optionPure, Option.ite_none_right_eq_some, Option.some.injEq, eval_each] at h
  obtain ⟨⟨k₀, V, cs, ds⟩, ht, pid, hp, _, ⟨ms, hs, -⟩, _, ⟨⟨hk, hd, hx⟩, -⟩, rfl⟩ := h
  have o (j) (n : j ≠ G.W.h) : k j = opening f cs ds j := by
    have := hd j
    unfold opening; split
    · rw [if_pos ‹_›] at this; exact this n
    · rw [if_neg ‹_›, if_neg ‹_›] at this
      simp only [base, eval_call, left, route, if_neg ‹¬ Honest j›, eval_pure, formOf] at this
      rw [← this, drop_glue, take_glue, xor_cancel]
  have a : k = (opened f y (k₀, V, cs, ds)).1.2 := by
    funext j
    by_cases n : j = G.W.h
    · subst n; simp only [opened, update_self]; exact hk
    · exact (o j n).trans (update_of_ne n ..).symm
  have b := read_opened (ld := ld) (f := f) (y := y) (g := g) hh (t := (k₀, V, cs, ds)) (b := (twin f y g s).2) (by simp [twin, ht])
  rw [← a] at b
  have p (z) := pub_eq (ld := ld) (f := f) (y := y) (g := g) hh s z
  have p₁ : Hop.eval (left f y g s.toss) (read ld 10 s (.rho V k)) = (y.1, y.2.1) := by
    refine (p (.h (.rho V k))).trans ?_
    simp only [reads, twin, ht, Option.map_some, ← a, ne_eq, not_true, if_false]
    rw [if_pos (by rw [a]; rfl)]; rfl
  refine ⟨_, rfl, ?_⟩
  have t₁ : (twin f y g s).2.toss = some (relisted f g pid (k₀, V, cs, ds)) := by simp [twin, ht, hp]
  simp only [act, hash, discard_eq, eval_optionBind, got_eval, up_eval, must_eval, Option.bind_some, eval_optionPure, eval_each, p]
  rw [t₁, show (twin f y g s).2.pid = some pid from hp, show (twin f y g s).2.star = some ms from hs]
  simp only [Option.bind_some]
  rw [if_pos, Option.bind_some, show (relisted f g pid (k₀, V, cs, ds)).2.1 = V from rfl, b, p₁]
  · simp only [reads, ora, eval_call, view]; rfl
  refine ⟨hk, fun j => ?_, hx⟩
  have := hd j
  split
  · rwa [if_pos ‹_›] at this
  · simp only [relisted, if_neg ‹_›]; rw [o j fun n => ‹¬ _› (n ▸ hh)]; rfl
theorem seen_sim (hh : Honest G.W.h) (I : Inv s) (k) : Sim C' ld f y g s (.seen k) := fun F F' z le => by
  rw [show host (.seen k) _ = (·, (twin f y g s).1) <$> relay (.seen k) from rfl, ran_map, ran_relay, avg_map]
  show avg (fixed _ (refuse C' ld 10 s (.seen k))) F ≤ avg (fixed _ (refuse C' ld 11 (twin f y g s).2 (.seen k))) _
  by_cases d : s.lost ∨ s.won
  · rw [refuse_off d, refuse_off (s := (twin f y g s).2) d, fixed_pure, fixed_pure, avg_pure, avg_pure]; exact le _ _ I
  rw [refuse_on d, refuse_on (s := (twin f y g s).2) d, fixed_map, fixed_map, fixed_eval _ (seen_noDraw (fun _ => plain_noDraw (ask_once ..)) k),
    fixed_eval _ (seen_noDraw (ask_noDraw ld _) k), PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
  rcases h : Hop.eval (left f y g s.toss) (act C' ld 10 s (.seen k)).run with _ | r
  · exact (z none { s with lost := true } ⟨rfl, fun w => d (.inr w)⟩).le.trans zero_le
  obtain ⟨x, a, b⟩ := seen_pass hh k h
  rw [b]; obtain ⟨r, _⟩ := r; cases a
  exact le _ { s with seen := x } I
theorem step_sim (hh : Honest G.W.h) (I : Inv s) (x : Op T) : Sim C' ld f y g s x := by
  cases x
  case pub z => exact pub_sim hh I z
  case make => exact make_sim I _ _ _ _
  case toss => exact toss_sim hh I _ _ _
  case seen => exact seen_sim hh I _
  all_goals
    intro F F' z le
    rw [show host _ _ = (·, (twin f y g s).1) <$> relay _ from rfl, ran_map, ran_relay, avg_map]
    refine refuse_sim (by trivial) _ _ z (le _ _ I) fun a s' k => ?_
    obtain ⟨i, e⟩ := twin_kept (f := f) (y := y) (g := g) I k.1 k.2.1 k.2.2
    exact (le _ _ i).trans_eq (by rw [e]; rfl)
theorem lost_stays (g : (z : _) → Below T z) (x : Op T) (h : s.lost) : ∀ r ∈ (fixed g (answer C' ld 10 x s)).support, r.2 = s := by
  have k (x : Op T) : ∀ r ∈ (fixed g (refuse C' ld 10 s x)).support, r.2 = s := by simp [refuse, h, fixed_pure]
  cases x with
  | pub z => intro r hr; rw [answer, fixed_map] at hr; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
  | _ => exact k _
variable (C' ld) (c : Win) (B : Caller T) (f)
theorem sim (hc : ∀ x, Countable (T.A x)) (hh : Honest G.W.h) (y y₀ : Key × Dig × Mat) :
    pr (far T) (routed C' ld c B f y (start y₀)) ≤ pr (far T) ((layered C' ld c B y).via (settle f)) := by
  have (z : (Bool × Place G) ⊕ Low₀ T) : Countable (Far T z) := by
    rcases z with z | z
    exacts [inferInstance, countable_low hc z]
  refine pr_le _ fun g => ?_
  rw [fixed_via g (settle_noDraw f), routed, layered, fixed_run (l := fun o s => (ending c o s).via (route f y s.toss)),
    fixed_run (l := fun o (s : _ × Box' T) => second (ending c o s.2))]
  simp only [fixed_via g (route_noDraw f y _)]
  refine val_le_lost Bad (fun x s b r hr => by rwa [lost_stays _ x b.1 r hr]) (fun a s b => ?_) (fun s t => t = twin f y g s ∧ Inv s)
    ?_ ?_ _ _ _ ⟨rfl, by simp [Inv, start]⟩
  · simp [ending, b.1, b.2, fixed_pure]
  · rintro x s _ F F' ⟨rfl, I⟩ z le
    refine (step_sim hh I x F F' z fun r s' i => le _ _ _ ⟨rfl, i⟩).trans_eq ?_
    rw [nested, Law.nest, fixed_map, avg_map]; rfl
  · rintro a s _ ⟨rfl, -⟩
    rw [second, fixed_via _ fun _ => noDraw_call _]
    exact (congrArg (· true) (fixed_congr (ending_quiet c s a) (left_quiet f y g _))).le
end Rime.Estimates.Repair.Still.Keygen.Cd
