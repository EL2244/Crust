import Sylvanite.Proof.Math.Passwords.WebRaid.HallDefs
import Sylvanite.Proof.Math.Passwords.LimitKit
/-! From the raid with a look to the raid. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Harden
open Sylvanite.Comp hiding pure
variable {Leak G α β γ : Type} {RG : G → Type} {M : Model Bytes H} (T : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)

theorem bis_world {Φ : β → γ → Prop} {c : Hon T.CK T.St T.SK β} {c' : Hon T.CK T.St T.SK γ} (h : Bis Φ c c') (l) :
    Bis (fun o o' => Φ o.1 o'.1 ∧ o.2 = o'.2) (c.sim (world T hard) l) (c'.sim (world T hard) l) := by
  induction h generalizing l with
  | pure y => exact .pure ⟨y, rfl⟩
  | query q _ ih => exact (Bis.refl _).bind fun a _ e => e ▸ ih _ _
  | sample p _ ih => exact .sample p fun r => ih r _

theorem bis_support {Q σ : Type} {R : Q → Type} {P : β → Prop} {c : Comp Q R β} {c' : Comp Q R γ}
    (h : Bis (fun a _ => P a) c c') (k : ∀ q, σ → PMF (R q × σ)) (t : σ) : ∀ o ∈ (c.run k t).support, P o.1 := by
  induction h generalizing t with
  | pure y => intro o ho; simp at ho; subst ho; exact y
  | query q _ ih =>
    intro o ho
    obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih _ _ o hx
  | sample p _ ih =>
    intro o ho
    obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih _ _ o hx

/-- Two games that agree until the first is lost or the second is won for good. -/
theorem Game.play_until {g g' : Game G RG α} (Φ : g.σ T.CK T.St T.SK → g'.σ T.CK T.St T.SK → Prop)
    (lost : g.σ T.CK T.St T.SK → Prop) (won : g'.σ T.CK T.St T.SK → Prop)
    (tk : ∀ n (s : g.σ T.CK T.St T.SK), g.tick n s = s) (tk' : ∀ n (s : g'.σ T.CK T.St T.SK), g'.tick n s = s)
    (init : Bis Φ g.init g'.init)
    (keep : ∀ q s, lost s → Bis (fun o _ => lost o.2) (g.step q s) (g.step q s))
    (keep' : ∀ q s, won s → Bis (fun o _ => won o.2) (g'.step q s) (g'.step q s))
    (step : ∀ q s t, Φ s t → Bis (fun o o' => lost o.2 ∨ won o'.2 ∨ o.1 = o'.1 ∧ Φ o.2 o'.2) (g.step q s) (g'.step q t))
    (judge : ∀ a s a' t, lost s ∨ won t ∨ a = a' ∧ Φ s t → g.judge a s → g'.judge a' t)
    (A : Adv M Leak G RG α) : g.play T hard A true ≤ g'.play T hard A true := by
  rw [Game.play_whole, Game.play_whole, run_map', run_map', ← pr_true_eq, ← pr_true_eq, Privacy.Pr_map, Privacy.Pr_map]
  have keeps {g : Game G RG α} (P : g.σ T.CK T.St T.SK → Prop) (tk : ∀ n (s : g.σ T.CK T.St T.SK), g.tick n s = s)
      (keep : ∀ q s, P s → Bis (fun o _ => P o.2) (g.step q s) (g.step q s)) (q) (s : (g.σ T.CK T.St T.SK × List Leak) × M.σ)
      (h : P s.1.1) : ∀ o ∈ (compose (g.replies T hard) M.step q s).support, P o.2.1.1 := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    refine bis_support (P := fun o => P o.2.1) (c' := g.replies T hard q s.1) ?_ _ _ x hx
    rcases q with q | q | q
    · exact Bis.both _ fun _ => by rw [tk]; exact h
    · exact Bis.subst ((bis_world T hard (keep q _ h) _).map fun _ _ y => y.1) _
    · exact .pure h
  refine le_of_le_of_eq (Lift.pr_le (Φ := fun o o' => lost o.2.1 ∨ won o'.2.1 ∨ o.1 = o'.1 ∧ Φ o.2.1 o'.2.1) (ε := 0)
    (run_lift_of fun t => ?_) fun a b x => judge _ _ _ _ x) (add_zero _)
  simp only [Game.whole, run_bind]
  refine Final.Lift.bind0 (bis_lift ((bis_world T hard init []).subst _) _ t) ?_
  rintro ⟨⟨s, l⟩, t⟩ - ⟨⟨s', _⟩, _⟩ ⟨⟨r, rfl⟩, rfl⟩
  dsimp only
  rw [run_sim, run_sim]
  refine Lift.map_iff ((run_until_bad (fun x y => Φ x.1.1 y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2) (lost ·.1.1) (won ·.1.1)
    (keeps lost tk keep) (keeps won tk' keep') ?_ A ⟨r, rfl, rfl⟩).mono
    (fun _ _ x => x.imp_right (.imp_right fun y => ⟨y.1, y.2.1⟩)) le_rfl)
  rintro q ⟨⟨s, l⟩, t⟩ ⟨⟨s', _⟩, _⟩ ⟨r, rfl, rfl⟩ - -
  refine Lift.map_iff ((bis_lift (Φ := fun o o' => (lost o.2.1 ∨ won o'.2.1 ∨ o.1 = o'.1 ∧ Φ o.2.1 o'.2.1) ∧ o.2.2 = o'.2.2)
    ?_ M.step t).mono (fun _ _ x => x.1.1.imp_right (.imp_right fun y => ⟨y.1, y.2, x.1.2, x.2⟩)) le_rfl)
  rcases q with q | q | q
  · exact Bis.both _ fun _ => ⟨.inr (.inr ⟨rfl, by rw [tk, tk']; exact r⟩), rfl⟩
  · exact Bis.subst ((bis_world T hard (step q _ _ r) _).map fun _ _ y => y) _
  · exact .pure ⟨.inr (.inr ⟨rfl, r⟩), rfl⟩

namespace Web
variable [Raid.Channel] {K St SK : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (g : ℕ) (p : ℝ≥0∞)

theorem Hall.stop_keeps (b q) (s : Hall K St SK) {x} (h : s.stop = some x) :
    Bis (fun o _ => o.2.stop = some x) (s.step shape rates b q) (s.step shape rates b q) := by
  rcases q with q | y | ⟨c, a, y⟩
  · exact Bis.both _ fun _ => h
  · exact .pure (by simp [Hall.note, h])
  · exact Bis.both _ fun o => by dsimp only; split <;> simp [Hall.note, h]

section
variable (win : ∀ {K St SK}, α → Raid.Site K St SK → Prop)

theorem frozen (q) (t : Raid.Site K St SK) {P : Bool × Raid.Site K St SK → Prop} (h : P (true, t)) :
    Bis (fun o _ => P o.2) (((Raid.raid shape rates false win).still.through quiet).step q (true, t))
      (((Raid.raid shape rates false win).still.through quiet).step q (true, t)) := by
  rcases q with q | y | ⟨c, a, y⟩ <;> exact .pure h

def Alike (u v : Raid.Site K St SK) : Prop := u = { v with jobs := u.jobs }

omit [Raid.Channel] in
theorem pad_length (k : Bytes) : (pad k).length = 32 := by unfold pad; split <;> simp [*, zeros]

/-- The data key to seal enters only the new call. -/
theorem enrol_any (s : Raid.Site K St SK) (c a) {k k' : Bytes} (hk : k.length = 32) (hk' : k'.length = 32) :
    Bis (fun (o o' : Except Err Bytes × Raid.Site K St SK) => (o.1 = o'.1 ∧ Alike o.2 o'.2 ∧
      (¬ o.1.isOk → o.2 = o'.2)) ∧ o.2.opened = s.opened)
      (Raid.Site.step shape rates false (.enrol c a k k) s) (Raid.Site.step shape rates false (.enrol c a k' k') s) := by
  let Y : Party K St SK (Bytes × Waiting St) := do
    let w ← c.web s.keys
    let pw ← need .malformed s.pw
    let r := w.blank (← rand 32)
    let n ← enrolment shape r.kref
    start shape w a (← input pw.2) r n
  have e (k : Bytes) (hk : k.length = 32) : (c.web s.keys >>= fun w => do
      check .malformed (k.length = 32 ∧ k.length = 32)
      Prod.map id (Prod.map id Raid.Kind.set) <$> enrol shape w a (← need .malformed s.pw).2
        (some (if false then k else k)) : Party K St SK _) = (fun o => (o.1, o.2, .set k)) <$> Y := by
    simp only [Y, enrol, check, hk, and_self, decide_true, if_true, pure_bind, map_bind, ite_self, Option.elim,
      bind_pure_comp, Functor.map_map, Prod.map, id]
  simp only [Raid.Site.step, Raid.Site.begin]
  rw [e k hk, e k' hk', ExceptT.run_map, ExceptT.run_map, bind_map_left, bind_map_left]
  refine (Bis.refl _).bind ?_
  rintro (_ | _) _ rfl
  · exact .pure ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl⟩
  · exact .pure ⟨⟨rfl, rfl, fun h => (h rfl).elim⟩, rfl⟩

theorem quiet_step (q) (s : Hall K St SK) (h : s.stop = none) :
    Bis (fun o (o' : _ × Bool × Raid.Site K St SK) => o.2.stop = some none ∨ (∃ u, o.2.stop = some (some u) ∧ o'.2.1 = true ∧
        Alike u o'.2.2) ∨ o.1 = o'.1 ∧ o'.2 = (false, o.2.site) ∧ o.2.stop = none)
      (s.step shape rates true q) (((Raid.raid shape rates false win).still.through quiet).step q (false, s.site)) := by
  rcases q with q | y | ⟨c, a, y⟩
  · simp only [Game.through, quiet, Hall.step, Bool.false_eq_true, if_false]
    erw [sim_map, sim_ask, Functor.map_map (x := Raid.Site.step ..)]
    exact Bis.both _ fun _ => .inr (.inr ⟨rfl, rfl, h⟩)
  · refine .pure ?_
    rcases y with _ | k
    · exact .inr (.inl ⟨s.site, by simp [Hall.note, h], rfl, rfl⟩)
    · by_cases e : k = s.truth
      · exact .inr (.inr ⟨e.symm, rfl, by simp [Hall.note, h, e]⟩)
      · exact .inl (by simp [Hall.note, h, e])
  simp only [Game.through, quiet, Hall.step, Bool.false_eq_true, if_false]
  erw [sim_map, sim_ask, Functor.map_map (x := (Raid.raid shape rates false win).step _ s.site)]
  by_cases e : y = some s.truth
  · subst e
    refine Bis.map (Φ := fun (o o' : Except Err Bytes × Raid.Site K St SK) => o = o' ∧ o.2.opened = s.site.opened) ?_ ?_
    · refine (Bis.refl _).bind ?_
      rintro (_ | _) _ rfl <;> exact .pure ⟨rfl, rfl⟩
    rintro o _ ⟨rfl, x⟩
    refine .inr (.inr ⟨rfl, ?_⟩)
    dsimp only
    split <;> simp [Hall.note, Hall.truth, h, x] <;> rfl
  refine Bis.map (enrol_any shape rates s.site c a (pad_length (s.told true y)) (pad_length (y.getD zeros))) ?_
  rintro ⟨r, t⟩ ⟨_, t'⟩ ⟨⟨rfl, x, z⟩, w⟩
  dsimp only at x z w ⊢
  rcases r with _ | m
  · exact .inr (.inr ⟨rfl, by rw [z (by simp [Except.isOk, Except.toBool])]; rfl, h⟩)
  rcases y with _ | k
  · exact .inr (.inl ⟨t, by simp [Hall.note, h, Except.isOk, Except.toBool], rfl, x⟩)
  · refine .inl ?_
    have : k ≠ Hall.truth { s with site := t } := fun y => e (by rw [y]; simp [Hall.truth, w])
    rw [h] at this
    simp [Hall.note, h, Except.isOk, Except.toBool, this]

variable {win} in
theorem raid_through (hw : ∀ {K St SK} a (s : Raid.Site K St SK) c, c.map Prod.fst = s.corrupt.map Prod.fst →
      (win a { s with corrupt := c } ↔ win a s)) (A : Adv M Leak Loud Loud.Ans α) :
    (Raid.raid shape rates false win).play T hard (quiet.adv A) =
      ((Raid.raid shape rates false win).still.through quiet).play T hard A := by
  rw [(Raid.untimed shape rates false win hw).play, play_through]
end

theorem guessed_le (A : Adv M Leak _ _ _) : (hall shape rates true (guessed g p)).play T hard A true ≤
    (Raid.guessing shape rates false g p).play T hard (quiet.adv A) true := by
  rw [Raid.guessing, raid_through T hard shape rates fun _ s c e => and_congr .rfl (s.fair_untimed c e ..)]
  refine Game.play_until T hard (g := hall shape rates true (guessed g p)) (g' := (Raid.guessing shape rates false g p).still.through quiet)
    (fun (s : Hall ..) (t : Bool × _) => t = (false, s.site) ∧ s.stop = none) (fun s : Hall .. => s.stop ≠ none) (fun _ => False)
    (fun _ _ => rfl) (fun _ _ => rfl) (.pure ⟨rfl, rfl⟩) (fun q s h => ?_) nofun ?_ ?_ A
  · obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 h
    exact (Hall.stop_keeps shape rates true q s e).mono fun _ _ y => by simp [y]
  · rintro q s _ ⟨rfl, h⟩
    refine (quiet_step shape rates _ q s h).mono ?_
    rintro _ _ (x | ⟨_, x, -⟩ | x)
    exacts [.inl (by simp [x]), .inl (by simp [x]), .inr (.inr x)]
  · intro a s a' t h j
    have j : guessed g p a s := @of_decide_eq_true _ (Classical.propDecidable _) j
    rcases h with h | h | ⟨rfl, rfl, -⟩
    exacts [(h j.2.2).elim, h.elim, @decide_eq_true _ (Classical.propDecidable _) ⟨j.1, j.2.1⟩]

theorem caught_le (A : Adv M Leak _ _ _) : (hall shape rates true (caught g p)).play T hard A true ≤
    (Raid.forging shape rates false g p).play T hard (quiet.adv A) true := by
  rw [Raid.forging, raid_through T hard shape rates fun _ s c e => and_congr .rfl (s.fair_untimed c e ..)]
  refine Game.play_until T hard (g := hall shape rates true (caught g p)) (g' := (Raid.forging shape rates false g p).still.through quiet)
    (fun (s : Hall ..) (t : Bool × _) => t = (false, s.site) ∧ s.stop = none)
    (fun s : Hall .. => s.stop ≠ none ∧ ¬ caught g p () s) (fun t : Bool × Raid.Site .. => t.1 = true ∧ t.2.forged ∧ t.2.Fair false g g p)
    (fun _ _ => rfl) (fun _ _ => rfl) (.pure ⟨rfl, rfl⟩) (fun q s h => ?_) ?_ ?_ ?_ A
  · obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 h.1
    exact (Hall.stop_keeps shape rates true q s e).mono fun _ _ y => ⟨by simp [y], by
      have := h.2; unfold caught at this ⊢; rwa [y, ← e]⟩
  · rintro q ⟨_, t⟩ ⟨rfl, h⟩
    exact frozen shape rates _ q t (P := fun t => t.1 = true ∧ t.2.forged ∧ t.2.Fair false g g p) ⟨rfl, h⟩
  · rintro q s _ ⟨rfl, h⟩
    refine (quiet_step shape rates _ q s h).mono ?_
    rintro o o' (x | ⟨u, x, y, z⟩ | x)
    · exact .inl ⟨by simp [x], by simp [caught, x]⟩
    · by_cases c : caught g p () o.2
      · obtain ⟨u', e, c⟩ := c
        cases x.symm.trans e
        rw [z] at c
        exact .inr (.inl ⟨y, c⟩)
      · exact .inl ⟨by simp [x], c⟩
    · exact .inr (.inr x)
  · intro a s a' t h j
    have j : caught g p a s := @of_decide_eq_true _ (Classical.propDecidable _) j
    rcases h with h | h | ⟨-, -, h⟩
    · exact (h.2 j).elim
    · exact @decide_eq_true _ (Classical.propDecidable _) h.2
    · obtain ⟨_, e, -⟩ := j; cases h.symm.trans e

theorem hall_or (w w' : ∀ {K St SK}, α → Hall K St SK → Prop) (A : Adv M Leak _ _ _) :
    (hall shape rates true fun x s => w' x s ∨ w x s).play T hard A true ≤
    (hall shape rates true w).play T hard A true + (hall shape rates true w').play T hard A true := by
  have e (v : ∀ {K St SK}, α → Hall K St SK → Prop) : (hall shape rates true v).whole T hard A =
      (hall shape rates true w).whole T hard A := by
    rw [Game.whole, Game.whole]; congr 2; funext q s; rcases q with _ | _ | _ <;> rfl
  simp only [Game.play_whole, run_map', ← pr_true_eq]
  rw [e, e w']
  simp only [Pr, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.measure_mono fun o h => ?_) (MeasureTheory.measure_union_le _ _)
  rcases (@of_decide_eq_true _ (Classical.propDecidable _) h : w' o.1 o.2.1 ∨ w o.1 o.2.1) with x | x
  exacts [.inr (@decide_eq_true _ (Classical.propDecidable _) x), .inl (@decide_eq_true _ (Classical.propDecidable _) x)]

omit [Raid.Channel] in
theorem quiet_bounds {A : Adv M Leak _ _ α} {b} (hb : Loud.weights.Bounds A b) :
    Raid.Op.weights.Bounds (quiet.adv A) b := by
  refine (Front.bounds (F := quiet) ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩ hb).1
  rintro (q | y | ⟨c, a, y⟩) w <;> dsimp only [quiet]
  · split
    exacts [⟨.pure .., .pure .., .pure .., .pure ..⟩,
      ⟨(Cost.ask _).map _, (Cost.ask _).map _, (Cost.ask _).map _, (Cost.ask _).map _⟩]
  · exact ⟨.pure .., .pure .., .pure .., .pure ..⟩
  · split
    exacts [⟨.pure .., .pure .., .pure .., .pure ..⟩,
      ⟨(Cost.ask _).map _, (Cost.ask _).map _, (Cost.ask _).map _, (Cost.ask _).map _⟩]

end Web
end Sylvanite.Pw
