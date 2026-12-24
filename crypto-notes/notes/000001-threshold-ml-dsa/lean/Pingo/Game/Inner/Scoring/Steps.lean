import Pingo.Game.Inner.Scoring.Even

/-! # Pingo: stages 12 and 13 over one host that leaves the unread values undrawn

The host `mid` is stage 13, where the bits of a pool are drawn when it gets its layout. In both stages the fair bits and the table are
uniform among the values that fit the state of `mid`. -/
noncomputable section
namespace Pingo.Game.Scoring
open Classical Finset Function
open Common Coin Relation Ledger
open scoped ENNReal
variable {Γ : Family} {n : ℕ} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {f : Prop} {s : St Γ}
  {t : Fips} {pid : Dig} {L : Layout Γ}

variable (C key part) in
def mid : (z : Bytes ⊕ Inner Γ) → Whole Γ → PMF (Reply Γ z × Whole Γ)
  | .inr (.pool pid L), w => if w.1.1.layout pid = none then (Common.unif (Bits Γ)).map fun v =>
      ((), (⟨.pool pid L, ()⟩ :: w.1.1, w.1.2.1, { w.1.2.2 with hid := written w.1.2.2.hid pid v }), w.2)
    else hostAt 13 C key part _ w
  | z, w => hostAt 13 C key part z w
theorem mid_eq {z : Bytes ⊕ Inner Γ} {w : Whole Γ} (h : ∀ pid L, z = .inr (.pool pid L) → w.1.1.layout pid ≠ none) :
    mid C key part z w = hostAt 13 C key part z w := by
  rcases z with y | x
  · rfl
  · cases x <;> first | rfl | exact if_neg (h _ _ rfl)
def filled (w : Whole Γ) (ω : Unseen Γ) : Whole Γ := ((w.1.1, w.1.2.1, w.1.2.2.hiding ω), w.2)
variable (n C) in
def FitsAll (w : Whole Γ) : Unseen Γ → Prop := Fits n C w.1.1 w.1.2.2
variable (C l s) in
def Sound : Prop := Legal C l ∧ ∀ pid b k j, l.Has (.leaf pid b k j) → s.late pid b k j ≠ none
theorem mid_sound (z : Bytes ⊕ Inner Γ) (w : Whole Γ) (h : Sound C w.1.1 w.1.2.2) :
    ∀ r ∈ (mid C key part z w).support, Sound C r.2.1.1 r.2.1.2.2 := by
  by_cases e : ∃ pid L, z = .inr (.pool pid L) ∧ w.1.1.layout pid = none
  · obtain ⟨pid, L, rfl, e⟩ := e
    intro r hr
    rw [mid, if_pos e] at hr
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨.cons (T := w.1.2.2.tapes) (pick := w.1.2.2.pick) _ h.1 e, fun p b k j m => h.2 p b k j (by simpa using m)⟩
  rw [mid_eq fun pid L q u => e ⟨pid, L, q, u⟩]
  refine hostAt_keeps (I := Sound C) (fun l s t x h ok r hr => ⟨.cons _ h.1 ok, fun p b k j m => ?_⟩) z w h
  exact ((stage_stays x).law t r hr).late p b k j ((has_cons.1 m).imp Eq.symm (h.2 p b k j))

variable (n C key part) in
/-- The step of the two hosts on a call. -/
def StepOn (z : Bytes ⊕ Inner Γ) (w : Whole Γ) : Prop := ∀ F : Reply Γ z × Whole Γ → ℝ≥0∞,
  among (FitsAll n C w) (fun ω => mean (hostAt n C key part z (filled w ω)) F) =
    mean (mid C key part z w) fun r => among (FitsAll n C r.2) fun ω => F (r.1, filled r.2 ω)
theorem step_hash (y : Bytes) (w : Whole Γ) : StepOn n C key part (.inl y) w := fun F => by
  rw [mid_eq (fun _ _ q => by cases q), mean_hostAt_hash]
  refine (among_congr fun ω _ => mean_hostAt_hash y (filled w ω) F).trans ?_
  exact among_mean (fipsRo y w.2) fun r ω => F (r.1, (filled w ω).1, r.2)
theorem step_refused {x : Inner Γ} (h : ¬ l.Allows C s.tapes s.pick x) : StepOn n C key part (.inr x) ((l, f, s), t) := fun F => by
  rw [mid_eq (fun pid L q u => by cases q; exact h u), mean_hostAt_refused h]
  exact among_congr fun ω _ => mean_hostAt_refused (s := s.hiding ω) h F
theorem step_plain {x : Inner Γ} (ok : l.Allows C s.tapes s.pick x) (hp : ∀ {p L}, x ≠ .pool p L)
    (h : ∀ ω, Fits n C l s ω →
      (stage C key part n l x (s.hiding ω)).Same ((fun r => (r.1, r.2.hiding ω)) <$> stage C key part 13 l x s))
    (h' : ∀ r ∈ (lawWith fipsRo (stage C key part 13 l x s) t).support, Fits n C (⟨x, r.1.1⟩ :: l) r.1.2 = Fits n C l s) :
    StepOn n C key part (.inr x) ((l, f, s), t) := fun F => by
  rw [mid_eq (fun pid L q u => by cases q; exact hp rfl), mean_hostAt_allowed ok]
  refine (among_congr fun ω e => ?_).trans ((among_mean (lawWith fipsRo (stage C key part 13 l x s) t) fun r ω =>
    F (r.1.1, (⟨x, r.1.1⟩ :: l, f, r.1.2.hiding ω), r.2)).trans (mean_congr _ fun r hr => ?_))
  · rw [filled, mean_hostAt_allowed (s := s.hiding ω) ok, h ω e, mean_lawWith_map]
  · simp only [FitsAll, h' r hr]; rfl
theorem step_pool (hn : n = 12 ∨ n = 13) (h : Legal C l) (e : l.layout pid = none) :
    StepOn n C key part (.inr (.pool pid L)) ((l, f, s), t) := fun F => by
  rw [mid, if_pos e, mean_map]
  simp only [FitsAll, fits_pool h e]
  refine (among_congr fun ω _ => ?_).trans (among_fibres (even_pool e) (strip C L) fun _ ω =>
    F ((), (⟨.pool pid L, ()⟩ :: l, f, s.hiding ω), t))
  rw [filled, mean_hostAt_allowed (x := .pool pid L) e]
  rcases hn with rfl | rfl <;> exact mean_lawWith_pure ..
theorem coins_twelve (hL : l.layout pid = some L) (ω : Unseen Γ) : stage C key part 12 l (.coins pid) (s.hiding ω) =
    pure (cutTo L (coinsOf C L s.tapes pid (ω.1 pid) (bitsOf ω.2 pid)), s.hiding ω) := by
  have : cutTo L (coinsOf C L s.tapes pid (ω.1 pid) (bitsOf ω.2 pid)) =
      Ideal.coins ⟨merge C L s.tapes ω.2, ω.1, fun _ _ _ => False, fun _ _ _ => none⟩ pid L := by
    funext b k
    simp only [Ideal.coins, cutTo, coinsOf, ← mask_merge]; rfl
  simp only [stage, base, truth, layoutFor, Nat.reduceLT, if_true, map_pure, hL, Option.elim, this]
  rfl
theorem step_coins (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (h : Legal C l) (ok : l.layout pid ≠ none) :
    StepOn 12 C key part (.inr (.coins pid)) ((l, f, s), t) := by
  obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.1 ok
  rcases c : l.got (.coins pid) with _ | d
  · intro F
    rw [mid_eq (fun _ _ q => by cases q), mean_hostAt_allowed (x := .coins pid) ok]
    have : (fun (d : Coins) b k => if ∃ L ∈ l.layout pid, b < L.blocks ∧ k < L.size then d b k else 0) = cutTo L := by
      funext d b k; simp [cutTo, hL]
    simp only [stage, Nat.reduceLT, if_false, c, Option.elim, mean_lawWith_map, mean_lawWith_sample, this, FitsAll, fits_coins hL c]
    refine (among_congr fun ω _ => ?_).trans (among_fibres (even_coins r few hL h c) (cutTo L) fun d ω =>
      F (d, (⟨.coins pid, d⟩ :: l, f, s.hiding ω), t))
    rw [filled, mean_hostAt_allowed (x := .coins pid) ok, coins_twelve hL, mean_lawWith_pure]
  · have : stage C key part 13 l (.coins pid) s = pure (d, s) := by simp only [stage, Nat.reduceLT, if_false, c, Option.elim, map_pure]
    refine step_plain (x := .coins pid) ok nofun (fun ω e => ?_) fun r hr => ?_
    · rw [coins_twelve hL, this, (e.2 rfl pid L hL).1 d c]; exact .refl _
    · rw [this] at hr; cases mem_lawWith_pure.1 hr
      refine fits_other (x := .coins pid) (T := s.tapes) (pick := s.pick) h ok (.of_eq (fun h => by cases h) ⟨rfl, rfl, rfl⟩) nofun (fun _ p => ?_) fun _ => nofun
      by_cases q : p = pid
      · subst q; rw [got_hit, c]
      · exact got_skip (by simpa using q)
theorem step_score (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (h : Sound C l s) {b k j c}
    (ok : l.Allows C s.tapes s.pick (.score pid b k j c)) : StepOn 12 C key part (.inr (.score pid b k j c)) ((l, f, s), t) := fun F => by
  obtain ⟨new, co, -, -, w, hw, -⟩ := id ok
  obtain ⟨leaf, L, hL, hon, hb, act, hk⟩ := before_score h.1 hw
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (h.2 _ _ _ _ leaf)
  replace hL : l.layout pid = some L := hL
  let G (y : ℤ × Pending Γ) (o : Score) (ω : Unseen Γ) := F (o, (⟨.score pid b k j c, o⟩ :: l, f,
    (s.keep pid b k j { a with held := y.2, score := y.1 }).hiding ω), t)
  have left ω : mean (hostAt 12 C key part (.inr (.score pid b k j c)) (filled ((l, f, s), t) ω)) F =
      mean (lateScore Γ (part (L.S j) (L.team b)) c a.held) fun y =>
        G y (shown y.1 (maskOf C L s.tapes pid b k j (bitsOf ω.2 pid b k j))) ω := by
    rw [filled, mean_hostAt_allowed (s := s.hiding ω) ok]
    simp only [stage, scores, Nat.reduceLT, if_false, if_true, hL, show (s.hiding ω).late = s.late from rfl, ha, Option.bind, Option.map,
      Option.elim, mean_lawWith_sample_seq, mean_lawWith_pure, ← mask_merge]
    rfl
  rw [mid_eq (fun _ _ q => by cases q), mean_hostAt_allowed ok, among_congr fun ω _ => left ω, among_mean]
  simp only [stage, scores, Nat.reduceLT, if_false, if_true, hL, ha, Option.bind, Option.map, Option.elim_some, mean_lawWith_sample_seq]
  refine mean_congr _ fun y _ => ?_
  split_ifs with all
  · simp only [mean_lawWith_sample_seq, mean_lawWith_pure, Row.flagged, flagged, mean_map, FitsAll, fits_score hL new]
    have last ω (e : Fits 12 C l s ω) := last_score hL act hon new (e.2 rfl pid L hL) co hb hk { a with held := y.2, score := y.1 } all
    refine (among_congr fun ω e => by rw [last ω e]).trans ((among_fibres (even_last r few hL act hon new)
      (lastOf C l (s.keep pid b k j { a with held := y.2, score := y.1 }) pid L b k) (G y)).trans
      (mean_congr _ fun v _ => ?_))
    refine (congrArg (among · _) (funext fun ω => propext (and_congr_right fun e => by rw [← last ω e]))).trans ?_
    rfl
  · simp only [mean_lawWith_map, mean_lawWith_sample, FitsAll, fits_score hL new]
    push Not at all
    obtain ⟨i, act', hon', ne, new'⟩ := all
    exact among_fibres (even_score r few hL act hon new y.1 (mem_actives.1 act') hon' ne new') id (G y)
theorem step_all (hn : n = 12 ∨ n = 13) (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (z : Bytes ⊕ Inner Γ) (w : Whole Γ)
    (h : Sound C w.1.1 w.1.2.2) : StepOn n C key part z w := by
  obtain ⟨⟨l, f, s⟩, t⟩ := w
  rcases z with y | x
  · exact step_hash y _
  by_cases ok : l.Allows C s.tapes s.pick x
  swap
  · exact step_refused ok
  by_cases p : ∃ p L, x = .pool p L
  · obtain ⟨p, L, rfl⟩ := p; exact step_pool hn h.1 ok
  have hp {q L} : x ≠ .pool q L := fun e => p ⟨q, L, e⟩
  rcases hn with rfl | rfl
  swap
  · exact step_plain ok hp (fun ω e => stage_set e.1 x) fun r hr => fits_other h.1 ok ((stage_stays x).law t r hr) hp nofun nofun
  by_cases c : ∃ p, x = .coins p
  · obtain ⟨p, rfl⟩ := c; exact step_coins r few h.1 ok
  by_cases o : ∃ p b k j c, x = .score p b k j c
  · obtain ⟨p, b, k, j, c, rfl⟩ := o; exact step_score r few h ok
  have ho {p b k j c} : x ≠ .score p b k j c := fun e => o ⟨p, b, k, j, c, e⟩
  refine step_plain ok hp (fun ω e => ?_) fun r hr => fits_other h.1 ok ((stage_stays x).law t r hr) hp
    (fun _ p => got_skip fun e => c ⟨p, e.symm⟩) fun _ => ho
  rw [stage_twelve (fun e => c ⟨_, e⟩) ho]; exact stage_set e.1 x
end Pingo.Game.Scoring
