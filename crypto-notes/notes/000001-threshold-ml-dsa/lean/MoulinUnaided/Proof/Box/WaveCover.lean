import MoulinUnaided.Proof.Box.WaveTurn
import MoulinUnaided.Proof.Box.WaveVeil
open Common MoulinUnaided.Box MoulinUnaided.Box.Waves
noncomputable section
namespace Moulin.Proof
namespace Up
namespace Waves
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal)
open scoped ENNReal
variable {G : Setup} {O : Table} {D : Duo G} {c : ℕ} {a : Request G} {P : Finset (Party G)} {key : StoredShare} {K : Known}
  {v : Noise} {i : Tn} {y : Tn → F} {ts : Tn → Option Covered}

def _root_.MoulinUnaided.Box.Waves.Opens (K : Known) (a : Request G) (y : Tn → F) (i : Tn) : Prop := (a.out4 = none ∧ K.Clean i a) ∧ y i = (K.note i).sm
def _root_.MoulinUnaided.Box.Waves.plainFive (K : Known) (a : Request G) (y : Tn → F) (i : Tn) (p : Covered × Chal) : Vec 5 Fp :=
  answered (p.1.y1 + modq ((K.τ i).y.1 + scale p.2 K.s.1)) a.ks p.2 + coverOn p.1.cover (y i)
def _root_.MoulinUnaided.Box.Waves.picked (a : Request G) (ts : Tn → Option Covered) (i : Tn) : Option (Covered × Chal) :=
  (ts i).bind fun t => (a.picks i).map (t, ·)
def _root_.MoulinUnaided.Box.Waves.simFive (K : Known) (a : Request G) (y : Tn → F) (i : Tn) (p : Covered × Chal) (u : Vec 5 Fp) : Vec 5 Fp :=
  if Opens K a y i then plainFive K a y i p else u
def _root_.MoulinUnaided.Box.Waves.covering (K : Known) (a : Request G) (y : Tn → F) (ts : Tn → Option Covered) (i : Tn) : Moves (Vec 5 Fp) :=
  (picked a ts i).elim keep fun p => if Opens K a y i then keep else onCover (plainFive K a y i p) (veilAt K a i · + y i)
theorem _root_.MoulinUnaided.Box.Waves.carries_covering (hv : Covers) (hs : Spreads) :
    Carries (MoulinUnaided.Box.Waves.covering K a y ts i) (if (ts i).isSome then unit else 0) := by
  unfold MoulinUnaided.Box.Waves.covering
  cases e : picked a ts i with
  | none => exact carries_keep.mono zero_le
  | some p =>
    have hi : (ts i).isSome := by cases ht : ts i <;> simp_all [picked]
    rw [Option.elim, if_pos hi]
    split_ifs with ho
    · exact carries_keep.mono zero_le
    · refine (carries_onCover hv _ _).mono ?_
      by_cases hc : a.out4 = none ∧ K.Clean i a
      · refine mean_le _ fun x _ => (if_neg ?_).trans_le zero_le
        rw [veilAt, if_pos hc, neg_add_eq_zero]
        exact fun h => ho ⟨hc, h.symm⟩
      · simp only [veilAt, if_neg hc]
        exact (veil_hits hs _).le
theorem _root_.MoulinUnaided.Box.Waves.covering_keeps (p : Spare (Vec 5 Fp)) :
    (MoulinUnaided.Box.Waves.covering K a y ts i p).1.veil = p.1.veil ∧ (MoulinUnaided.Box.Waves.covering K a y ts i p).1.spare = p.1.spare := by
  unfold MoulinUnaided.Box.Waves.covering
  cases picked a ts i with
  | none => exact ⟨rfl, rfl⟩
  | some p => rw [Option.elim]; split_ifs <;> exact ⟨rfl, rfl⟩
theorem _root_.MoulinUnaided.Box.Waves.five_eq (hv : Covers) (w : Local × Vec 5 Fp) :
    (((ts i).map (K.covered v i a)).bind fun t => (a.picks i).map fun ch =>
      answered t.y1 (a.ks + modq K.s.1) ch + coverOn t.cover (y i)) =
    (picked a ts i).map (simFive K a y i · (MoulinUnaided.Box.Waves.covering K a y ts i (v.try i, w)).2) := by
  unfold MoulinUnaided.Box.Waves.covering picked
  cases ts i with
  | none => rfl
  | some t => cases a.picks i with
    | none => rfl
    | some ch =>
      simp only [Option.map_some, Option.bind_some, Option.elim, covered_eq, coverOn_covers hv, answered_plus, simFive,
        ← add_assoc]
      split_ifs with ho
      · rw [veilAt, if_pos ho.1, ho.2, neg_add_cancel, hv.2.2.2.1, add_zero, ← ho.2, plainFive]
      · simp only [onCover, plainFive]
theorem _root_.MoulinUnaided.Box.Waves.four_lift (ht : a.attempts = .four ts) {ω : Tn → Local} (hω : ∀ x ∈ a.out4, ∀ i, (x.2 i).isSome →
      (ω i).spare = Local.spare (v.try i) ∧ (ω i).veil = Local.veil (v.try i) + if K.Clean i a then (ω i).spare else 0) :
    (afterFour (K.wave v a) y fun i => (ts i).map (K.covered v i a)).2.1 = K.wave (v.setTry ω) (afterFour a y ts).2.1 := by
  have same : Same a (afterFour a y ts).2.1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine wave_ext rfl rfl rfl rfl (same.out2 K v _ rfl) (same.out3 K v _ rfl) ?_
  rcases h4 : a.out4 with _ | ⟨L, x⟩
  · exact out4_none K v _ h4 h4
  · refine (out4_eq K v h4).trans (Eq.trans (congrArg (fun z => some (L, z)) (funext fun i => MoulinUnaided.Box.Waves.map_congr fun hi =>
      funext fun z => ?_)) (out4_eq (a := (afterFour a y ts).2.1) K _ h4).symm)
    obtain ⟨e1, e2⟩ := hω _ h4 i hi
    rw [if_neg (c := (∃ ts', (afterFour a y ts).2.1.attempts = .four ts') ∧ _) fun h => by simp [afterFour] at h]
    refine Eq.trans ?_ (congrArg₂ (z + · - ·) e1 (e2.trans (by rw [e1]))).symm
    simp only [ht, Attempts.four.injEq, exists_eq', true_and]
    split_ifs <;> ring
theorem _root_.MoulinUnaided.Box.Waves.uses_iff (w : D.Waved O a key K) (ht : a.attempts = .four ts) (hi : (ts i).isSome) :
    (a.Uses (K.note i) i (y i) → ∃ p, a.picks i = some p.c ∧
      D.At key.of a.run i (.gated a.mu (Common.image a.A (K.τ i).y) (some p) p.c (K.gvOn i a))) ∧
    (Opens K a y i ↔ a.Uses (K.note i) i (y i) ∧ Accepts K.row (K.gvOn i a) (K.τ i).gr) := by
  have late : a.attempts.Late i := ht ▸ hi
  obtain ⟨took, l2, l3, l4⟩ := w.late i late
  refine ⟨fun ⟨h2, h3, _, hW, _⟩ => ?_, fun ⟨⟨h4, hW, hg, acc⟩, hy⟩ => ?_, fun ⟨⟨h2, h3, h4, hW, hg, hy⟩, acc⟩ => ?_⟩
  · have at' := ((w.shown h2 i took).2.2 h3 late).2
    rw [wTilde, hW] at l4
    rw [l4, Option.isSome_map] at l3
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 l3
    rw [hp] at l4
    exact ⟨p, l4, by simpa only [hp, l4, Option.map_some, Option.getD_some] using at'⟩
  · have h3 := w.four ts ht h4
    obtain ⟨e1, -, e3⟩ := w.shown (l2 h3) i took
    exact ⟨⟨l2 h3, h3, h4, hW.trans e1.symm, by rw [(e3 h3 late).1]; exact hg, hy⟩, acc⟩
  · obtain ⟨e1, -, e3⟩ := w.shown h2 i took
    exact ⟨⟨h4, hW.trans e1, by rw [← (e3 h3 late).1]; exact hg, acc⟩, hy⟩
def _root_.MoulinUnaided.Box.Waves.boxFive (m : Sim G) (of : ℕ) (a : Request G) (y : Tn → F) (i : Tn) (p : Covered × Chal) : Boxed (Vec 5 Fp) := do
  let z ← if a.Uses (m.notes a.run i) i (y i) then under of (.use (.release (blockNo a.run i) i.2)) none else pure none
  z.elim (sample (unif _)) fun z => pure (answered (p.1.y1 + z) a.ks p.2 + coverOn p.1.cover (y i))
theorem _root_.MoulinUnaided.Box.Waves.cover_eq (m : Sim G) (u : Run G) : m.cover u c a y ts = (fun o => (some (.cover o),
    { m with s := m.s.request c (afterFour a y ts).2.1 })) <$> onAttempts (picked a ts) (boxFive m u.of a y) :=
  congrArg (fun f => _ <$> onAttempts (picked a ts) f) (funext₂ fun _ ⟨_, _⟩ => rfl)
theorem _root_.MoulinUnaided.Box.Waves.onBox_cover (f : D.Facts O) (h : Led D c a P key) (ht : a.attempts = .four ts) :
    ∃ l, onBox G O (D.1.cover (.batch P key) c a y ts) D.2 = (unif (Tn → Vec 5 Fp)).map (fun u => ((some (.cover fun i =>
      (picked a ts i).map (simFive (D.known O 0 a.run (.batch P key)) a y i · (u i))),
        { D.1 with s := D.1.s.request c (afterFour a y ts).2.1 }), l)) ∧ Along D key.of a.run a.took 32 l := by
  have w := h.waved f 0
  have has := (f.runs _ _ h.run).batch P key rfl
  rw [cover_eq]
  refine (onBox_onTries (G := G) (O := O) (picked a ts) (boxFive D.1 key.of a y)
    (simFive (D.known O 0 a.run (.batch P key)) a y) (Along D key.of a.run a.took) (fun _ _ => Along.skip) ?_ D.2
    (.zero has.lt)).imp fun l hl => ⟨by
      rw [onBox_map, show onBox G O (onAttempts _ (boxFive D.1 (Run.batch P key).of a y)) D.2 = _ from hl.1, PMF.map_comp]
      rfl, hl.2⟩
  rintro i l ⟨t, ch⟩ hp hl
  obtain ⟨hi, hc⟩ : ts i = some t ∧ a.picks i = some ch := by
    cases e : ts i <;> cases e' : a.picks i <;> simp_all [picked]
  obtain ⟨u1, u2⟩ := uses_iff (y := y) w ht (Option.isSome_of_mem hi)
  by_cases hu : a.Uses (D.1.notes a.run i) i (y i)
  · obtain ⟨p, hp, τ, hτ, st⟩ := u1 hu
    obtain rfl : p.c = ch := Option.some.inj (hp.symm.trans hc)
    obtain ⟨l', e, hl'⟩ := hl.use (O := O) has.lt has.live (w.late i (ht ▸ Option.isSome_of_mem hi)).1 hτ none
      fun t ht _ => gives_next3 ht st
    rw [← try_eq hτ, show (D.holder key.of).cls = _ from (f.runs _ _ h.run).cls] at e
    refine ⟨l', ?_, hl'⟩
    simp only [boxFive, if_pos hu, onBox_bind]
    refine (congrArg (PMF.bind · _) e).trans ((PMF.pure_bind ..).trans ?_)
    by_cases acc : Accepts (G.cls key.home).row ((D.known O 0 a.run (.batch P key)).gvOn i a) (D.try key.of a.run i).gr
    · simp only [simFive, if_pos (u2.2 ⟨hu, acc⟩)]
      exact (congrArg (fun z => onBox G O (Option.elim z _ _) l') (if_pos acc)).trans (PMF.map_const ..).symm
    · simp only [simFive, if_neg fun ho => acc (u2.1 ho).2]
      exact congrArg (fun z => onBox G O (Option.elim z _ _) l') (if_neg acc)
  · refine ⟨l, ?_, hl.skip⟩
    simp only [boxFive, if_neg hu, simFive, if_neg fun ho => hu (u2.1 ho).1]
    rfl
theorem _root_.MoulinUnaided.Box.Waves.couples_four (hv : Covers) (hs : Spreads) (f : D.Facts O) (h : Led D c a P key) (ht : a.attempts = .four ts) (y) :
    Couples O D (.turn c (.four y)) := by
  let K := D.known O 0 a.run (.batch P key)
  have w := h.waved f 0
  obtain ⟨l, e, hl⟩ := onBox_cover (y := y) f h ht
  refine couples_moved (f.run_lt h.run) (ε := fun i => if (ts i).isSome then unit else 0)
    (φ := fun i p => if i ∈ a.took ∧ K.Clean i a then MoulinUnaided.Box.Waves.fold (MoulinUnaided.Box.Waves.covering K a y ts i p) else MoulinUnaided.Box.Waves.covering K a y ts i p) (fun i => ?_) ?_
    (S := fun u => (some (.cover fun i => (picked a ts i).map (simFive K a y i · (u i))),
      { D.1 with s := D.1.s.request c (afterFour a y ts).2.1 }, l)) ?_ fun n u => ?_
  · have := carries_covering (K := K) (a := a) (y := y) (ts := ts) (i := i) hv hs
    by_cases hc : i ∈ a.took ∧ K.Clean i a
    · simp only [if_pos hc]; exact this.then carries_fold
    · simp only [if_neg hc]; exact this
  · simp only [State.lawCost, h.led, Option.elim, ht, somes, ← sum_filter, sum_const, nsmul_eq_mul, le_refl]
  · have e' : Sim.judged D.Valid (.turn c (.four y)) D.1 = D.1.cover (.batch P key) c a y ts := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := a
      cases ht
      simp only [Sim.judged, h.led]
    rw [fixed_both, e', e, PMF.map_comp]; rfl
  · have clean (i) : (D.known O n a.run (.batch P key)).Clean i a = K.Clean i a :=
      Agree.clean (n := 0) (n' := 0) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ a
    rw [answer_turn O (h.plus n) h.run]
    simp only [turnAt, tries_four _ _ ht]
    refine congrArg PMF.pure (congrArg₂ Prod.mk (congrArg (fun m => some (Msg.cover m)) (funext fun i => ?_)) (Eq.symm ?_))
    · simp only [Agree.covered (K := K) (K' := D.known O n a.run (.batch P key)) (n := nth n a.run) (n' := nth n a.run)
        (i := i) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ a]
      refine (five_eq (K := K) hv (u i)).trans (congrArg (fun z => Option.map (simFive K a y i · z) _) ?_)
      simp only [drawn]
      split_ifs <;> rfl
    · refine (plus_frame (D' := ({ D.1 with s := D.1.s.request c (afterFour a y ts).2.1 }, l)) (tg := D.1.s.tags)
        (b := (afterFour a y ts).2.1) f h rfl rfl (fun _ _ _ => rfl) (hl.alike _) rfl rfl n fun i hi => ?_).trans
        (congrArg (reset _ c · _) ((wave_alike (hl.alike _) (by rfl) ..).trans
          (four_lift (K := D.known O n a.run (.batch P key)) ht fun x hx i hi => ?_).symm))
      · have e : picked a ts i = none := by
          rw [picked, show ts i = none from Option.not_isSome_iff_eq_none.1 fun hs => hi (w.late i (ht ▸ hs)).1]; rfl
        simp only [MoulinUnaided.Box.Waves.moved, hi, false_and, if_false, MoulinUnaided.Box.Waves.covering, e, Option.elim, keep]
      · have k := covering_keeps (K := K) (a := a) (y := y) (ts := ts) (i := i) ((nth n a.run).try i, u i)
        simp only [MoulinUnaided.Box.Waves.moved, (w.out4 x hx i).1 hi, true_and, clean]
        split_ifs
        exacts [⟨k.2, congrArg (· + _) k.1⟩, ⟨k.2, k.1.trans (add_zero _).symm⟩]
theorem _root_.MoulinUnaided.Box.Waves.turn_cases (a : Request G) (x : Item G) : (∃ y ts, x = .two y ∧ a.attempts = .two ts) ∨
    (∃ y ts, x = .three y ∧ a.attempts = .three ts) ∨ (∃ y ts, x = .four y ∧ a.attempts = .four ts) ∨
    (¬ ∃ y ts, x = .four y ∧ a.attempts = .four ts) ∧
      ∀ O u, turnAt O u a x = none ∧ ∀ (K : Known) v, turnAt O u (K.wave v a) x = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, tries, _, _, _⟩ := a
  cases x <;> cases tries <;> first
    | exact .inl ⟨_, _, rfl, rfl⟩
    | exact .inr (.inl ⟨_, _, rfl, rfl⟩)
    | exact .inr (.inr (.inl ⟨_, _, rfl, rfl⟩))
    | exact .inr (.inr (.inr ⟨by simp, fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩))
theorem _root_.MoulinUnaided.Box.Waves.couples_idle (h : Led D c a P key) {x : Item G} (hx : ¬ ∃ y ts, x = .four y ∧ a.attempts = .four ts)
    (e : ∀ O u, turnAt O u a x = none ∧ ∀ (K : Known) v, turnAt O u (K.wave v a) x = none) : Couples O D (.turn c x) :=
  couples_play (judged_play h hx) fun n => by
    rw [answer_turn O (h.plus n) h.run, answer_turn O h.wave h.run, (e _ _).1, (e _ _).2, PMF.pure_map]; rfl
end Waves
open MoulinUnaided.Box.Waves in
theorem _root_.MoulinUnaided.Box.couplesWave (hg : Gates) (hc : Cells) (hs : Spreads) (hv : Covers) : CouplesWave := fun G O D _ f => by
  refine ⟨fun c x => ?_, fun c => ?_⟩ <;> rcases led_cases f c with ⟨a, P, key, h⟩ | ⟨hl, h⟩
  · rcases turn_cases a x with ⟨y, ts, rfl, ht⟩ | ⟨y, ts, rfl, ht⟩ | ⟨y, ts, rfl, ht⟩ | ⟨e, e'⟩
    exacts [couples_two hg f h ht y, couples_three hc hv f h ht y, couples_four hv hs f h ht y, couples_idle h e e']
  · exact (couples_other hl h).1 x
  · rcases unpad_cases a (D.1.s.Tagged P a.run ·) with ⟨x, h2, ht⟩ | ⟨L, x, h2, h3, ht⟩ | ⟨L, x, h2, h3, h4, ht⟩ | ⟨e, e'⟩
    exacts [couples_show2 f h h2 ht, couples_show3 f h h2 h3 ht, couples_show4 f h h2 h3 h4 ht, couples_hidden h e e']
  · exact (couples_other hl h).2
end Up
end Moulin.Proof
