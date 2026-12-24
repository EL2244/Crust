import Ml87.Glaze.Groups.Proof.Session.StepsShares
import Ml87.Glaze.Groups.Proof.Session.Basics
-- A copy of `Ml87.Glaze.Joined.Proof.Session.Late` for keys on small groups.
/-! # Sessions: hidden cells may be drawn when they are read -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {B : Order Γ} {α β : Type}

/-- Each tracked distribution is that of the late store. -/
def Tracks (t : Track Γ) (s : Laws Γ) : Prop := ∀ x p, t.law x = some p → s x = some p
theorem Tracks.set {t : Track Γ} {s : Laws Γ} (h : Tracks t s) (x : Name Γ) {o o' : Option (PMF (Cell Γ))} (e : ∀ p, o = some p → o' = some p)
    (dl rd) : Tracks ⟨update t.law x o, dl, rd⟩ (update s x o') := fun y p hy => by
  by_cases c : y = x
  · subst c; rw [update_self]; exact e p ((update_self y o t.law).symm.trans hy)
  · rw [update_of_ne c]; exact h y p ((update_of_ne c o t.law).symm.trans hy)
/-- A read of a whole cell, on the late store. -/
theorem later_read {t : Track Γ} {s : Laws Γ} (h : Tracks t s) {x p} (e : t.law x = some p) :
    lawWith later ((fun r => (r.getD (Cell.share 0), { t with law := update t.law x none })) <$> cellOp (.ask x fun c => pure (c, c))) s =
      p.map fun y => ((y, ({ t with law := update t.law x none } : Track Γ)), update s x (some (.pure y))) := by
  rw [lawWith_map, cellOp, lawWith_call, later_whole (h x p e), PMF.map_comp]; rfl
theorem take_tracks (x : Take Γ) (u : Track Γ × Laws Γ) (h : Tracks u.1 u.2) :
    ∀ r ∈ (under later take x u).support, Tracks r.2.1 r.2.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
  cases x <;> simp only [take] at hy <;> split_ifs at hy with c
  · rw [later_read h c] at hy; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact h.set _ (fun _ e => by cases e) _ _
  · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy; rw [(mem_lawWith_sample.1 hv).2]; exact h
  · rw [later_read h c.1] at hy; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; exact h.set _ (fun _ e => by cases e) _ _
  · obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy; rw [(mem_lawWith_sample.1 hv).2]; exact h
theorem take_whole {t : Track Γ} {s : Laws Γ} (h : Tracks t s) (x p) (φ : Cell Γ → ℝ≥0∞) :
    mean (lawWith later (take (.whole x p) t) s) (fun r => φ r.1.1) = mean p φ := by
  simp only [take]; split_ifs with c
  · rw [later_read h c, mean_map]
  · rw [mean_lawWith_map, mean_lawWith_sample]
theorem take_coin {t : Track Γ} {s : Laws Γ} (h : Tracks t s) (id n B) (φ : ℤ × Bool → ℝ≥0∞) :
    mean (lawWith later (take (.coin id n B) t) s) (fun r => φ r.1.1.toCoin) = mean B.line.coin φ := by
  simp only [take]; split_ifs with c
  · rw [later_read h c.1, mean_map, ← shareLaw_coin (t.dealt (id, n)) (t.read (id, n)), mean_map]
  · rw [mean_lawWith_map, mean_lawWith_sample]; rfl

/-- A program on late cells gives what a program with plain draws gives. -/
def Gives (p : Prog (Take Γ) (fun _ => Cell Γ) α) (p' : Prog Empty (fun e => e.elim) α) : Prop := ∀ t s, Tracks t s → ∀ φ : α → ℝ≥0∞,
  mean (lawWith (under later take) p (t, s)) (fun r => φ r.1) = mean (lawWith void p' ()) fun r => φ r.1
theorem Gives.pure (a : α) : Gives (Γ := Γ) (pure a) (pure a) := fun _ _ _ _ => by simp only [mean_lawWith_pure]
theorem Gives.sample (l : PMF α) : Gives (Γ := Γ) (sample l) (sample l) := fun _ _ _ _ => by simp only [mean_lawWith_sample]
theorem Gives.bind {p p'} {f : α → Prog (Take Γ) (fun _ => Cell Γ) β} {f'} (h : Gives p p') (hf : ∀ a, Gives (f a) (f' a)) :
    Gives (p >>= f) (p' >>= f') := fun t s ht φ => by
  rw [mean_lawWith_seq, mean_lawWith_seq, ← h t s ht fun a => mean (lawWith void (f' a) ()) fun r => φ r.1]
  exact mean_congr _ fun r hr => hf r.1 _ _ (lawWith_inv (Inv := fun u => Tracks u.1 u.2) take_tracks p ht r hr) φ
theorem Gives.map {p : Prog (Take Γ) (fun _ => Cell Γ) α} {p'} (f : α → β) (h : Gives p p') : Gives (f <$> p) (f <$> p') :=
  h.bind fun _ => .pure _
theorem Gives.ite {c : Prop} {_ : Decidable c} {p q : Prog (Take Γ) (fun _ => Cell Γ) α} {p' q'} (h : Gives p p') (h' : Gives q q') :
    Gives (if c then p else q) (if c then p' else q') := by split_ifs; exacts [h, h']

variable (U : PieceSet Γ.ρ) (Z : ℝ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
theorem gives_nonce (id n A i w) : Gives (nonceFrom U Z d a id n A i w) (sample ((Γ.test U Z).draw d (keyOf d a) A i w)) := by
  intro t s ht φ
  rw [nonceFrom, mean_lawWith_call_seq, under, mean_map, mean_lawWith_sample]
  let ψ : Cell Γ → ℝ≥0∞ := fun | .drawn y => φ y | _ => mean ((Γ.test U Z).draw d (keyOf d a) A i w) φ
  refine (congrArg _ (funext fun r => (?_ : _ = ψ r.1.1))).trans ((take_whole ht _ _ ψ).trans ?_)
  · rcases r with ⟨⟨c, t'⟩, s'⟩; cases c <;> first | exact mean_pure _ _ | exact mean_lawWith_sample ..
  · simp only [ψ, drawLaw, listLaw, growth, mean_bind, mean_map, mean_bind', mean_pure']
theorem gives_coin (id n) (B : Order Γ) :
    Gives (Cell.toCoin <$> call (R := fun _ => Cell Γ) (Take.coin id n B)) (sample B.line.coin) := fun t s ht φ => by
  rw [mean_lawWith_map, lawWith_call, under, mean_map, mean_lawWith_sample]; exact take_coin ht id n B φ
theorem gives_core {nonce nonce' coin coin'} (h1 : ∀ A i w, Gives (Γ := Γ) (nonce A i w) (nonce' A i w))
    (h2 : ∀ A, Gives (Γ := Γ) (coin A) (coin' A)) (x c) : Gives (Γ := Γ) (coreBy U Z g N d a nonce coin x c) (coreBy U Z g N d a nonce' coin' x c) := by
  refine Gives.map _ ?_
  rcases x with _ | ⟨b, A, e⟩ | ⟨b, n, x⟩
  · exact .pure _
  · rw [route_start, route_start]; exact .ite (.map _ (.map _ (.sample _))) (.pure _)
  rcases e : c.1.blocks b with _ | ⟨p, z⟩
  · rw [route_none e, route_none e]; exact .pure _
  rw [route_some e, route_some e]
  refine Gives.ite (Gives.map _ ?_) (.pure _)
  cases x with
  | release => exact .pure _
  | draw i tw => exact (h1 _ _ _).bind fun _ => .pure _
  | last i tw msg shift => exact .ite ((h1 _ _ _).bind fun _ => .pure _) (.pure _)
  | score i c' =>
    simp only [actBy]
    split
    · exact .pure _
    · exact (Gives.sample _).bind fun _ => .ite ((h2 _).bind fun _ => .pure _) (.pure _)

/-- The low layer on the three stores. -/
abbrev lowNow := under now (celled U Z g N d a)
abbrev lowLater := under later (celled U Z g N d a)
abbrev lowPlain := under void (plain U Z g N d a)
theorem later_deal {id n S due} (h : (S \ U.1).Nonempty) (c : Core U Z × Track Γ) (s : Laws Γ) :
    lowLater U Z g N d a (.deal id n S due B) (c, s) = (Common.unif (Party Γ.ρ → Score)).map fun u =>
      let known l := if l ∈ S ∩ U.1 then some (u l) else none
      (u, (c.1, ⟨update c.2.law (.coin id n) (some (shareLaw (S, due) B known)), update c.2.dealt (id, n) (S, due), update c.2.read (id, n) known⟩),
        update s (.coin id n) (some (shareLaw (S, due) B known))) := by
  obtain ⟨l₀, hl⟩ := _root_.id h
  simp only [under, celled, if_pos h, cellOp, lawWith_call_seq, later.eq_1]
  rw [show ∀ x f, (pure x : PMF _).bind f = f x from PMF.pure_bind, later_ask (update_self ..) _ _ (fun _ _ => Cell.shares.inj)
    (shareLaw_deal (mem_sdiff.1 hl).1 fun c => (mem_sdiff.1 hl).2 (mem_inter.1 c).2), PMF.bind_map, PMF.map_bind]
  simp only [comp_def, lawWith_pure, PMF.pure_map, update_idem]; rfl
/-- The test under which a hidden share is read from its cell. -/
def Hides (t : Track Γ) (id : Sid) (n : ℕ) (B : Order Γ) (i : Party Γ.ρ) : Prop :=
  t.law (.coin id n) = some (shareLaw (t.dealt (id, n)) B (t.read (id, n))) ∧ i ∈ (t.dealt (id, n)).1 ∧ t.read (id, n) i = none ∧
    ∃ l ∈ (t.dealt (id, n)).1, l ≠ i ∧ t.read (id, n) l = none
theorem later_hide {id n i} {c : Core U Z × Track Γ} {s : Laws Γ} (ht : Tracks c.2 s) (h : Hides c.2 id n B i) :
    lowLater U Z g N d a (.hide id n B i) (c, s) = (Common.unif Score).map fun y =>
      let known := update (c.2.read (id, n)) i (some y)
      (y + (((slotAt c.1 id B n).bind (·.scores i)).elim 0 (·.1) : ℤ),
        (c.1, { c.2 with law := update c.2.law (.coin id n) (some (shareLaw (c.2.dealt (id, n)) B known)), read := update c.2.read (id, n) known }),
        update s (.coin id n) (some (shareLaw (c.2.dealt (id, n)) B known))) := by
  obtain ⟨h1, -, h2, l₀, h3, h4, h5⟩ := _root_.id h
  unfold Hides at h
  simp only [under, celled, if_pos h, cellOp, lawWith_call_seq]
  rw [later_ask (ht _ _ h1) _ _ (fun _ _ => Cell.share.inj) (shareLaw_hide h2 h3 h4 h5), PMF.bind_map, PMF.map_bind]
  simp only [comp_def, lawWith_pure, PMF.pure_map]; rfl
theorem low_tracks (x) (u : (Core U Z × Track Γ) × Laws Γ) (h : Tracks u.1.2 u.2) :
    ∀ r ∈ (lowLater U Z g N d a x u).support, Tracks r.2.1.2 r.2.2 := by
  intro r hr
  obtain ⟨c, s⟩ := u
  have plain {β : Type} {l : PMF β} {y} (hy : y ∈ (lawWith later ((·, c) <$> sample l) s).support) : Tracks y.1.2.2 y.2 := by
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy; rw [(mem_lawWith_sample.1 hv).2]; exact h
  cases x with
  | deal id n S due B =>
    by_cases e : (S \ U.1).Nonempty
    · rw [later_deal U Z g N d a e] at hr; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h.set _ (fun _ e => e) _ _
    · obtain ⟨y, hy, rfl⟩ := mem_under.1 hr; simp only [celled, if_neg e] at hy; exact plain hy
  | hide id n B i =>
    by_cases e : Hides c.2 id n B i
    · rw [later_hide U Z g N d a h e] at hr; obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h.set _ (fun _ e => e) _ _
    · obtain ⟨y, hy, rfl⟩ := mem_under.1 hr; unfold Hides at e; simp only [celled, if_neg e] at hy; exact plain hy
  | hash x => obtain ⟨y, hy, rfl⟩ := mem_under.1 hr; rw [mem_lawWith_pure.1 hy]; exact h
  | core id n x =>
    obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
    exact lawWith_serve_inv (Inv := Tracks) (fun x t s h r hr => take_tracks x (t, s) h _ (mem_under.2 ⟨r, hr, rfl⟩)) _ h v hv
  | seed x =>
    obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
    exact take_tracks _ (c.2, s) h _ (mem_under.2 ⟨v, hv, rfl⟩)
  | list | arm =>
    obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
    rw [cellOp, lawWith_call] at hv
    rw [(PMF.mem_support_pure_iff ..).1 hv]; exact h.set _ (fun _ e => e) _ _
  | grow id n S B i w =>
    obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
    obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hy
    rw [cellOp, lawWith_call] at hv
    rw [(PMF.mem_support_pure_iff ..).1 hv]
    refine h.set _ (fun p e => ?_) _ _
    obtain ⟨q, e', rfl⟩ := Option.map_eq_some_iff.1 e
    rw [h _ q e']; rfl
theorem low_later_plain (x) {c : Core U Z × Track Γ} {s : Laws Γ} (h : Tracks c.2 s) (φ : x.Ans → Core U Z → ℝ≥0∞) :
    mean (lowLater U Z g N d a x (c, s)) (fun r => φ r.1 r.2.1.1) = mean (lowPlain U Z g N d a x (c.1, ())) fun r => φ r.1 r.2.1 := by
  cases x with
  | deal id n S due B =>
    by_cases e : (S \ U.1).Nonempty
    · simp only [later_deal U Z g N d a e, under, plain, mean_map, mean_lawWith_map, mean_lawWith_sample]
    · simp only [under, celled, if_neg e, plain, mean_map, mean_lawWith_map, mean_lawWith_sample]
  | hide id n B i =>
    by_cases e : Hides c.2 id n B i
    · simp only [later_hide U Z g N d a h e, under, plain, mean_map, mean_lawWith_map, mean_lawWith_sample]
      exact mean_unif_equiv (Equiv.addRight _) fun y => φ y c.1
    · unfold Hides at e; simp only [under, celled, if_neg e, plain, mean_map, mean_lawWith_map, mean_lawWith_sample]
  | hash x => simp only [under, celled, plain, mean_map, mean_lawWith_pure]
  | core id n x =>
    simp only [under, celled, plain, mean_map, mean_lawWith_map, mean_lawWith_serve]
    exact gives_core U Z g N d a (gives_nonce U Z d a id n) (fun A => gives_coin id n A.order) x c.1 c.2 s h fun r => φ r.1 r.2
  | seed x =>
    simp only [under, celled, plain, mean_map, mean_lawWith_map, mean_lawWith_sample]
    exact (take_whole h _ _ fun y => φ y.toSeed c.1).trans (mean_map ..)
  | list | arm | grow =>
    simp only [under, celled, plain, mean_map, mean_lawWith_map, cellOp, lawWith_call, later, mean_pure', mean_lawWith_pure]
theorem run_plain (p : OnLow U Z α) {c : Core U Z × Track Γ} {s : Laws Γ} (h : Tracks c.2 s) (φ : α → Core U Z → ℝ≥0∞) :
    mean (lawWith (lowLater U Z g N d a) p (c, s)) (fun r => φ r.1 r.2.1.1) =
      mean (lawWith (lowPlain U Z g N d a) p (c.1, ())) fun r => φ r.1 r.2.1 := by
  induction p using Prog.induction_do generalizing c s with
  | hp a => simp only [mean_lawWith_pure]
  | hs β l k ih => simp only [mean_lawWith_sample_seq, ih _ h]
  | hc x k ih =>
    rw [mean_lawWith_call_seq, mean_lawWith_call_seq, ← low_later_plain U Z g N d a x h fun y c =>
      mean (lawWith (lowPlain U Z g N d a) (k y) (c, ())) fun r => φ r.1 r.2.1]
    exact mean_congr _ fun r hr => ih r.1 (low_tracks U Z g N d a x (c, s) h r hr)
/-- A run on eager cells is a run on late cells, after which the cells are drawn. -/
theorem run_later (p : OnLow U Z α) (c : Core U Z × Track Γ) (φ : α → Core U Z × Track Γ → Stock Γ → ℝ≥0∞) :
    mean (lawWith (lowNow U Z g N d a) p (c, fun _ => none)) (fun r => φ r.1 r.2.1 r.2.2) =
      mean (lawWith (lowLater U Z g N d a) p (c, fun _ => none)) fun r => mean (drawnFrom r.2.2) (φ r.1 r.2.1) := by
  have := congrArg (mean · fun r => φ r.1.1 r.1.2 r.2) (run_store (p.serve (celled U Z g N d a) c) finite_none)
  simpa only [filled_none, PMF.pure_bind, mean_bind, mean_map, mean_lawWith_serve] using this
variable (j : Party Γ.ρ) (K : Keys Γ)
theorem now_later (p : OnInner Γ α) (φ : α → Sim Γ × Marks → Core U Z × Track Γ → Stock Γ → ℝ≥0∞) :
    mean (lawWith (nowHost U Z g N d a j K) p (now₀ U Z)) (fun r => φ r.1 r.2.1 r.2.2.1 r.2.2.2) =
      mean (lawWith (laterHost U Z g N d a j K) p (later₀ U Z)) fun r => mean (drawnFrom r.2.2.2) (φ r.1 r.2.1 r.2.2.1) := by
  have := run_later U Z g N d a (p.serve (mid U Z j ((Γ.test U Z).seen d) K) ({}, {})) (core₀ U Z, {}) fun r => φ r.1 r.2
  simp only [mean_lawWith_serve] at this
  exact this

/-- **Cells may be drawn when they are read.** -/
theorem late : Late := fun Γ n U B _ g j d a K φ => by
  refine (now_later U n.Z g n.counts d a j K _ fun r _ c _ => φ r c.1).trans ?_
  have := run_plain U n.Z g n.counts d a ((outer U n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K).serve
    (mid U n.Z j ((Γ.test U n.Z).seen d) K) ({}, {})) (c := (core₀ U n.Z, {})) (s := fun _ => none) nofun fun r => φ r.1
  simp only [mean_lawWith_serve] at this
  simp only [mean_const]
  exact this

end Glaze.Game.Joined.Sess
