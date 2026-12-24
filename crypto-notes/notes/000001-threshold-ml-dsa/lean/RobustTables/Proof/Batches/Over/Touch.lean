import RobustTables.Proof.Batches.Over.Touch.Start

/-! # The moves at which a name appears: both sides agree -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
open MoulinCores (coupled_maps)
namespace Touching
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {X : Rules F C C'} {N : ℕ}
  {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}

theorem agree_read (ok : Y.Ok) (rid S) : Agree X N g key c υ ω (.read rid S) := by
  rintro ⟨s, u, f⟩ r R
  have e : left X N g key υ (.read rid S) (s, u, f) =
      .pure (if s.fixed.isSome ∧ s.held.desk.book.key ≠ none ∧ p.T ≤ #S then some (υ rid S) else none, s, u, f) := by
    simp only [left, turn, runL_pure, PMF.pure_map]
  have a : r.1.home.fixed = s.fixed := R.copied.fixed
  have b : r.1.key = s.held.desk.book.key := R.copied.key
  rw [e, ahead, a, b]
  refine Coupled.pure (.inr ?_)
  split_ifs with h
  · have R' := rel_touched rid S ok R h.1
    refine ⟨?_, R'⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (touched_some (key := key) (r := r) rid S (ω.1 rid S))
    have := (R'.stocked.values rid S z hz).2 (Request.program ⟨⟨0, 0, 0, fun _ => rid⟩, ∅⟩ (X.layout ⟨⟨0, 0, 0, fun _ => rid⟩, ∅⟩))
    dsimp only
    rw [hz]
    exact congrArg some (funext₂ fun U a => by rw [(this a).1])
  · exact ⟨rfl, R⟩

/-- The record that a start finds or makes. -/
def entry (X : Rules F C C') (h : Hashes E) (t : Bytes) (o : Request F) (f : (F.setting C C').Func) : (F.setting C C').Record :=
  (f.records (h (.inl (.name (.inr t))))).getD ⟨.inr t, ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩, fun _ c => c.elim,
    f.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩
theorem started_eq {h : Hashes E} {t o} (e : X.request t = some o) (j) (f : (F.setting C C').Func) : started X h j t f =
    if j ∈ o.crew ∧ f.salt j = some (o.salt j) then (let B := entry X h t o f; let rid : F.Dg := h (.inl (.name (.inr t)))
      if B.x = .inr t ∧ B.priv j = none then (some (rid, f.count j), joined f j rid B) else (none, spent f j)) else (none, f) := by
  rw [started, e]; rfl
theorem entry_copy {f f' : (F.setting C C').Func} (tw : Twin c f f') (h : Hashes E) (t o) : entry X h t o f' = entry X h t o f := by
  rw [tw.same]; rfl

theorem agree_start (ok : Y.Ok) (j t) : Agree X N g key c υ ω (.start j t) := by
  rintro ⟨s, ⟨m, sim⟩, f⟩ r R
  have a : r.1.home.fixed = s.fixed := R.copied.fixed
  have b : r.1.key = s.held.desk.book.key := R.copied.key
  by_cases h : s.fixed.isSome ∧ s.held.desk.book.key ≠ none
  swap
  · rw [ahead, a, b, if_neg h]
    simp only [left, turn, if_neg h, runL_pure, PMF.pure_map]
    exact Coupled.pure (Or.inr ⟨rfl, R⟩)
  rw [ahead, a, b, if_pos h]
  simp only [left, turn, if_pos h, runL_map]
  erw [runL_ask]
  simp only [eng_start]
  rcases e : X.request t with _ | o
  · simp only [started, e, Option.elim_none, PMF.pure_map]
    exact Coupled.pure (Or.inr ⟨rfl, R⟩)
  set rid : F.Dg := g.hash (.inl (.name (.inr t))) with hrid
  have R' := rel_touched rid o.crew ok R h.1
  have hf := touched_func (key := key) (r := r) rid o.crew (ω.1 rid o.crew)
  have hh := touched_home (key := key) (r := r) rid o.crew (ω.1 rid o.crew)
  have hs := touched_some (key := key) (r := r) rid o.crew (ω.1 rid o.crew)
  simp only [Option.elim_some]
  rw [← hf, ← hh]
  generalize touched key true (ω.1 rid o.crew) r rid o.crew = r' at R' hs ⊢
  clear hf hh a b R r
  obtain ⟨d, w⟩ := r'
  obtain ⟨rfl, rfl⟩ : d.mem = m ∧ d.sim = sim := Prod.ext_iff.1 R'.sim
  have tw : Twin c f d.func := R'.twin
  have sl : d.func.salt = f.salt := by rw [tw.same]
  have ct : d.func.count = f.count := by rw [tw.same]
  have rc : d.func.records = f.records := records_copy tw
  simp only [engOn, eng_start, started_eq e, entry_copy tw, sl, ct]
  by_cases fit : j ∈ o.crew ∧ f.salt j = some (o.salt j)
  swap
  · simp only [if_neg fit, Option.elim_none, PMF.pure_map]
    rw [if_neg fun q => q.2 q.1]
    exact Coupled.pure (Or.inr ⟨rfl, R'⟩)
  simp only [if_pos fit]
  by_cases new : (entry X g.hash t o f).x = .inr t ∧ (entry X g.hash t o f).priv j = none
  swap
  · simp only [if_neg new, Option.elim_none, PMF.pure_map]
    rw [if_neg fun q => q.2 q.1]
    have := rel_frame (u₁ := (d.mem, d.sim)) R' (keeps_spent j) s.runs R'.noted.runs (sound_spent R'.sound j) (twin_spent tw j) R'.stocked.recorded
    have q : ({ d.home with runs := s.runs } : Home Y) = d.home := by rw [← show d.home.runs = s.runs from R'.copied.runs]
    rw [q] at this
    exact Coupled.pure (Or.inr ⟨rfl, this⟩)
  simp only [if_pos new, Option.elim_some, PMF.map_comp]
  refine coupled_maps (joining X g.hash j t rid (f.count j) (d.mem, d.sim)) fun z _ => ?_
  dsimp only [comp]
  have sj : (f.salt j).isSome := by rw [fit.2]; rfl
  obtain ⟨jC, kn, idle⟩ := R'.sound.salt j sj
  set B := entry X g.hash t o f with hB
  have only : ∀ D, f.records rid = some D → D = B := fun D q => by rw [hB, entry, ← hrid, q]; rfl
  have k := keeps_joined (j := j) only
  have mine : Recorded X (joined f j rid B) rid o := ⟨_, t, (joined_records _).trans (if_pos rfl), new.1, e⟩
  have runs : ∀ l n rid' o', update s.runs j (update (s.runs j) (s.salts j) (some (rid, o))) l n = some (rid', o') →
      Recorded X (joined f j rid B) rid' o' ∧ Bound (joined f j rid B) l n rid' ∧ l ∈ o'.crew \ C ∧ s.held.desk.book.key ≠ none := fun l n rid' o' q => by
    have q' := (Run.Over.Quiet.put_apply (G := F.setting C C') s.runs j (s.salts j) (some (rid, o)) l n).symm.trans q
    split_ifs at q' with y
    · cases q'
      have sc : s.salts = f.count := R'.noted.salts
      exact ⟨mine, .inl ((joined_stand ..).trans (if_pos ⟨y.1, y.2.trans (congrFun sc j)⟩)), y.1 ▸ mem_sdiff.2 ⟨fit.1, jC⟩, h.2⟩
    · obtain ⟨a₁, a₂, a₃⟩ := R'.noted.runs l n rid' o' q'
      exact ⟨k.recorded a₁, bound_joined idle only a₂, a₃⟩
  have stock : ∀ rid' o', Recorded X (joined f j rid B) rid' o' → (d.rounds rid' o'.crew).isSome := by
    rintro rid' o' ⟨D, t', a₁, a₂, a₃⟩
    rw [joined_records] at a₁
    split_ifs at a₁ with y
    · cases a₁
      obtain rfl : t = t' := Sum.inr.inj (new.1.symm.trans a₂)
      obtain rfl : o = o' := Option.some.inj (e.symm.trans a₃)
      exact y ▸ hs
    · exact R'.stocked.recorded rid' o' ⟨D, t', a₁, a₂, a₃⟩
  have hr : d.home.runs = s.runs := R'.copied.runs
  have hsl : d.home.salts = s.salts := R'.copied.salts
  rw [← hrid, show update d.home.runs j (update (d.home.runs j) (d.home.salts j) (some (rid, o))) =
    update s.runs j (update (s.runs j) (s.salts j) (some (rid, o))) by rw [hr, hsl]]
  rcases q : f.records rid with _ | D
  · rw [if_pos ⟨rc ▸ q, by rw [joined_records, if_pos rfl]; nofun⟩]
    have b₀ : B = ⟨.inr t, ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩, fun _ c => c.elim,
      f.store.at none, fun _ => none, 0, 0, fun _ _ => none, fun _ _ => none, fun _ => none, False, none⟩ := by rw [hB, entry, ← hrid, q]; rfl
    have pr : B.req.prog = o.program (X.layout o) := by rw [b₀]
    have sound := sound_joined (rid := rid) (B := B) R'.sound sj ⟨by rw [b₀]; exact fun _ => rfl, ⟨t, o, new.1, e, pr⟩, by rw [b₀]; exact fun z => (z rfl).elim⟩
    by_cases hc : ∃ b, c rid = some (withRounds (knownAt f B.req.prog rid) 0, B.req.prog.preparers, b)
    swap
    · exact .inl ⟨kn, rid, _, (joined_records _).trans (if_pos rfl), fun b y => (hc ⟨b, y⟩).elim⟩
    obtain ⟨b, hc⟩ := hc
    obtain ⟨z₀, hz⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨k₀, hk⟩ := R'.noted.known kn
    have kk : withRounds (withRounds (knownAt f B.req.prog rid) 0) (υ rid B.req.prog.preparers) = knownAt f B.req.prog rid := by
      rw [show knownAt f B.req.prog rid = _ from hk _ rid]; rfl
    have L := R'.linked.streams rid _ _ b hc
    dsimp only at L
    rw [kk] at L
    have kc : knownAt d.func B.req.prog rid = knownAt f B.req.prog rid := by simp only [knownAt, known_copy tw]
    have ez : z₀.2 = fun a => (kitsOf C' (withRounds (knownAt f B.req.prog rid) 0) (ω.1 rid B.req.prog.preparers) a).reply := funext fun a => by
      rw [((R'.stocked.values rid o.crew z₀ hz).2 B.req.prog a).1, pr]; rfl
    obtain ⟨H, eH, dl⟩ : ∃ H, H = dialed (C' := C') (knownAt f B.req.prog rid) (ω.2 rid)
          (fun a => (kitsOf C' (withRounds (knownAt f B.req.prog rid) 0) (ω.1 rid B.req.prog.preparers) a).reply) ∧
        ∀ a : Copy Y E, a.func.known = d.func.known → a.func.hid = d.func.hid → a.rounds = d.rounds →
          dealt X a rid o (ω.2 rid) = { a with func := { a.func with hid := update d.func.hid rid H } } := by
      refine ⟨_, rfl, fun a h₁ h₂ h₃ => ?_⟩
      have kn' : a.known rid (o.program (X.layout o)) = knownAt f B.req.prog rid := by rw [← kc, pr, Copy.known, h₁]; rfl
      rw [dealt, kn', h₂, h₃, hz, ← ez]; rfl
    rw [← eH] at L
    rw [dl { d with mem := z.2.1, sim := z.2.2, func := joined d.func j rid B } rfl rfl rfl]
    have eh : update d.func.hid rid H rid = H := update_self ..
    refine .inr ⟨rfl, rel_frame (u₁ := z.2) R' k _ runs sound (twin_joined tw (update d.func.hid rid H) (fun _ y => update_of_ne y ..) ?_) stock⟩
    refine ⟨b, hc, by rw [b₀]; nofun, by rw [b₀]; exact fun z => (z rfl).elim, fun y => (L.1 y).trans eh.symm, fun y hy => ?_⟩
    rw [streams_eq kn, streams_eq (by exact known_copy tw ▸ kn)]
    exact (L.2.1 y hy).trans (congrArg₂ (fun a b => shown (pick (G := F.setting C C') a b) 0 y) eh.symm kc.symm)
  · rw [if_neg fun y => by cases (rc ▸ q).symm.trans y.1]
    obtain rfl := only D q
    obtain ⟨-, a₁, a₂⟩ := R'.sound.request rid _ q
    exact .inr ⟨rfl, rel_frame (u₁ := z.2) R' k _ runs (sound_joined R'.sound sj ⟨a₁, a₂, R'.sound.first rid _ q⟩)
      (twin_joined tw d.func.hid (fun _ _ => rfl) (tw.link rid _ q)) stock⟩
end Touching

theorem simTouch : SimTouch := fun _ _ _ _ _ _ _ _ _ J _ _ _ _ _ x _ h => by
  cases x <;> try exact h.elim
  exacts [Touching.agree_read J.names _ _, Touching.agree_start J.names _ _]

end RobustTables.Batch.Over
