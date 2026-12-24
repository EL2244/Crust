import RobustTables.Proof.Chain.Over.OfferBase

/-! # The start of a run: all parties that are ready hold the digest of the first pass -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {σ : Type}
open Batch.Over.Cover (recorded_fits at_attempt)
namespace Offer
variable {X : Rules F C C'} {N : ℕ} {code : F.Dg → Bytes} {g : Fns Y E} {sd : Side R C σ} {key : Key} {c : Guess F}
  {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F} {l : HallL E R σ} {r : HallR E R σ} {ε : ℝ}

/-- A batch with enough preparers fixes its name. -/
theorem lot_name (ok : Y.Ok) (most : 0 < F.most) {rid rid' S S'} (h : p.T ≤ #S) (h' : p.T ≤ #S') (e : Y.lot rid S = Y.lot rid' S') : rid = rid' := by
  obtain ⟨a, at'⟩ := ((ok.lots rid' S' h').2 _).1 (e ▸ ((ok.lots rid S h).2 _).2 ⟨⟨0, most⟩, .inl rfl⟩)
  exact (ok.names _ _ _ _ _ _ (at_attempt at')).1
theorem passed_left {a b : (F.setting C C').Stand} (h : StandRel a b) {out} (e : a = .passed out) : ∃ out', b = .passed out' := by
  subst e; cases b <;> first | exact h.elim | exact ⟨_, rfl⟩
theorem passed_right {a b : (F.setting C C').Stand} (h : StandRel a b) {out} (e : b = .passed out) : ∃ out', a = .passed out' := by
  subst e; cases a <;> first | exact h.elim | exact ⟨_, rfl⟩
variable (t : Ties X code g key c υ ω l r) {j : p.Party} {n : ℕ} {rid : F.Dg} {o : Request F} (run : l.1.home.runs j n = some (rid, o))
include t run
theorem first_left {out} (e : l.2.1.2.stand j n = .passed out) : ∃ B y, l.2.1.2.records rid = some B ∧ B.first = some (out.digest, y) := by
  rcases (t.base.noted.runs j n rid o run).2.1 with h | ⟨_, h⟩ | h | ⟨out', B, y, _, h, a, b, -⟩
  any_goals cases e.symm.trans h
  exact ⟨B, y, a, b⟩
theorem first_right {out} (e : r.1.1.func.stand j n = .passed out) : ∃ B y, l.2.1.2.records rid = some B ∧ B.first = some (out.digest, y) := by
  have same : r.1.1.func.records = l.2.1.2.records := by rw [t.base.twin.same]
  rcases t.ends j n rid o (t.base.copied.runs ▸ run) with h | ⟨_, h⟩ | h | ⟨out', B, y, h, a, b⟩
  any_goals cases e.symm.trans h
  exact ⟨B, y, same ▸ a, b⟩
/-- Both sides hold one digest. -/
theorem digest_iff (x) : (∃ out, r.1.1.func.stand j n = .passed out ∧ x = code out.digest) ↔ ∃ out, l.2.1.2.stand j n = .passed out ∧ x = code out.digest := by
  have one {out out'} (e : l.2.1.2.stand j n = .passed out) (e' : r.1.1.func.stand j n = .passed out') : out.digest = out'.digest := by
    obtain ⟨B, y, a, b⟩ := first_left t run e
    obtain ⟨B', y', a', b'⟩ := first_right t run e'
    obtain rfl := Option.some.inj (a.symm.trans a')
    exact (Prod.mk.inj (Option.some.inj (b.symm.trans b'))).1
  constructor
  · rintro ⟨out', e', rfl⟩
    obtain ⟨out, e⟩ := passed_right (t.base.twin.stand j n) e'
    exact ⟨out, e, by rw [one e e']⟩
  · rintro ⟨out, e, rfl⟩
    obtain ⟨out', e'⟩ := passed_left (t.base.twin.stand j n) e
    exact ⟨out', e', by rw [one e e']⟩
/-- The string of the first start is this digest. -/
theorem string_eq (T : Tied E R X ε) {out} (e : l.2.1.2.stand j n = .passed out) : ∀ y ∈ r.2.track.string (Y.lot rid o.crew), y = code out.digest := by
  intro y hy
  obtain ⟨rid', o', B', d, z, rec, b, a', f', rfl⟩ := t.string _ y hy
  obtain rfl := lot_name T.joined.names T.most (recorded_fits (t.base.noted.runs j n rid o run).1).2.1 (recorded_fits rec).2.1 b
  obtain ⟨B, _, a, f⟩ := first_left t run e
  obtain rfl := Option.some.inj (a.symm.trans a')
  rw [(Prod.mk.inj (Option.some.inj (f.symm.trans f'))).1]
omit run
theorem runs_iff (j b) : Runs r.1.1.home j b ↔ Runs l.1.home j b := by
  simp only [Runs, show r.1.1.home.front.stage = l.1.home.front.stage from t.base.copied.stage, show r.1.1.home.takers = l.1.home.takers from t.base.copied.takers]
omit t
/-- What a party reads of its run. -/
def resultOf : (F.setting C C').Stand → E.Answer | .passed out => .result (some out) | _ => .result none
theorem runL_result (m : E.Mem) (s : E.Sim) (f : (F.setting C C').Func) :
    runL X g (lift (α := E.Answer) (ports.ask (.inr (.result j n)))) ((m, s), f) = .pure (resultOf (f.stand j n), (m, s), f) := by
  refine (runL_ask _ _).trans ((eng_result ..).trans ?_)
  cases f.stand j n <;> rfl
theorem result_iff (s : (F.setting C C').Stand) (x) :
    (∃ out, (resultOf s : E.Answer) = .result (some out) ∧ x = code out.digest) ↔ ∃ out, s = .passed out ∧ x = code out.digest := by
  cases s <;> simp [resultOf]

theorem agree_start (h : Grounds) (T : Tied E R X ε) (j b x) : Agrees X N code g sd key c υ ω (.run (.start j b x) : Act E R) := fun l r t => by
  have main {μ} := close (N := N) (sd := sd) (x := .start j b x) (μ := μ) (fun _ => id) t
  have un : r.1.1.home.under = l.1.home.under := t.base.copied.under
  obtain ⟨s, ⟨⟨m, sim⟩, f⟩, u⟩ := l
  simp only [Chain.running, beside_onOwn, lawWith_seq, beside_below, runL_result, PMF.pure_map, PMF.pure_bind, result_iff] at main
  show Coupled _ 1 0 _ (if Runs r.1.1.home j b ∧ _ then _ else _)
  rw [runs_iff t, un]
  by_cases go : Runs s.home j b
  swap
  · rw [if_neg fun a => go a.1, refused]
    refine main ?_
    simp only [if_neg go]
    split <;> exact stay t none
  obtain ⟨rid, o, run, rfl⟩ := t.under j b (.inr go.1)
  rw [digest_iff t run]
  simp only [if_pos go] at main
  by_cases d : ∃ out, f.stand j (s.home.under j (Y.lot rid o.crew)) = .passed out ∧ x = code out.digest
  swap
  · rw [if_neg fun a => d a.2, refused]
    refine main ?_
    simp only [d, and_false, if_false]
    split <;> exact stay t none
  rw [if_pos ⟨go, d⟩, inGame_eq _ _ rfl]
  refine main ?_
  have st : (unnamed r.1.2.1 r.2.cut).stage j (Y.lot rid o.crew) = .ready := (t.base.fronts.stage j _).2.1.2 go.1
  simp only [Course.running, onBatch, show r.2.track.known = s.track.known from t.known, show r.2.track.offers _ = (s.track.offers _).map _ from t.offers _, if_pos st]
  rcases s.track.known with _ | k
  · exact stay t none
  rcases ho : s.track.offers (Y.lot rid o.crew) with _ | w
  · exact stay t none
  obtain ⟨out, e, rfl⟩ := d
  refine alike g.right t (.ite ?_ (fun _ => (Alike.onExtra _).bind ?_) fun _ => .pure ?_)
  rotate_left 2
  · exact ⟨rfl, rfl, rfl, tracks t⟩
  · rw [show r.2.track.runs = s.track.runs from t.runs]
    exact and_congr_right fun _ => iff_of_true ⟨out, e, rfl⟩ (string_eq t run T e)
  rintro v _ rfl
  have G := (h _ _ _ _ _ E R X code N ε T g key c υ ω _ _ j _ k w ⟨v, v, []⟩ _ t.base go t.cuts (t.offered _ (ho.trans_ne nofun)).2).1
  dsimp only at G ⊢
  rw [G]
  refine (Alike.onTool _).bind ?_
  rintro a _ rfl
  refine .pure ⟨rfl, rfl, rfl, t.known, ?_, t.offers, t.offered, fun b' y hy => ?_, fun j' b' u' ph hr ne => ?_⟩
  · show update _ _ _ = update _ _ _
    rw [show r.2.track.runs = s.track.runs from t.runs]
  · by_cases q : b' = Y.lot rid o.crew
    · subst q
      obtain rfl := Option.some.inj ((update_self _ _ r.2.track.string).symm.trans hy)
      obtain ⟨B, z, a, b⟩ := first_left t run e
      exact ⟨rid, o, B, _, z, (t.base.noted.runs _ _ _ _ run).1, rfl, a, b, rfl⟩
    · exact t.string b' y ((update_of_ne q ..).symm.trans hy)
  · by_cases q : j' = j ∧ b' = Y.lot rid o.crew
    · obtain ⟨rfl, rfl⟩ := q
      simp only [Track.put, update_self] at hr
      cases hr
      exact .inl ⟨rfl, rfl⟩
    · refine t.sets j' b' u' ph (Eq.trans ?_ hr) ne
      by_cases q' : j' = j
      · subst q'; simp only [Track.put, update_self, update_of_ne fun a => q ⟨rfl, a⟩]
      · simp only [Track.put, update_of_ne q']
end Offer
open Offer

theorem onOffer_of (h : Grounds) : OnOffer := by
  intro p F Y C C' E R _ _ X code N ε T g σ sd key c υ ω x _ hx
  rcases x with _ | x | _ <;> try exact hx.elim
  cases x <;> try exact hx.elim
  exacts [agree_ask _, agree_fix _, agree_offer T.joined _ _, agree_start h T _ _ _]

end RobustTables.Chain.Onto
