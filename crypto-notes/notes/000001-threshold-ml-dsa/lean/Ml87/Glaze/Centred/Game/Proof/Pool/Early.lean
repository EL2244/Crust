import Ml87.Glaze.Centred.Game.Proof.Pool.EarlySeats
-- A copy of `Glaze.Centred.Game.Proof.Pool.Early` at the constants of ML-DSA-87.
/-! # The input of a toss is rarely read before it is set -/
noncomputable section
namespace Glaze.Game.Hybrid.Late
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type} {C : Finset (Party Γ.ρ)} {priv split : Bool} {w : Shapes Γ} {s : SecSt Γ} {t : TossSt Γ}

theorem make_risk {h : B32 × Party Γ.ρ} (e : s.made (0, h) = none) (x : Ext) :
    mean (Common.unif Dig) (fun v => risk C w { s with made := update s.made (0, h) (some (x, v)) } t) ≤ risk C w s t := by
  have ne {g : B32 × Party Γ.ρ} (n : g ≠ h) : ((0, g) : Name Γ) ≠ (0, h) := by rintro ⟨⟩; exact n rfl
  let m : ℝ≥0∞ := ∑' g, if g = h then 0 else ind (s.made (0, g) = none) * mean (Common.unif Dig) fun v => ind (Met s g v)
  calc _ ≤ mean (Common.unif Dig) fun v => ind (Lost C w s t ∨ Met s h v) + (guess s t + m) := by
        refine mean_mono _ fun v _ => add_le_add (ind_mono ?_) (add_le_add_right (ENNReal.tsum_le_tsum fun g => ?_) _)
        · rintro (b | ⟨g, y, u, b₁, b₂, b₃⟩ | b)
          · exact .inl (.inl b)
          · by_cases c : g = h
            · subst c; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at b₂; exact .inr (b₂.2 ▸ b₃)
            · exact .inl (.inr (.inl ⟨g, y, u, b₁, (update_of_ne (ne c) ..).symm.trans b₂, b₃⟩))
          · exact .inl (.inr (.inr b))
        · split_ifs with c
          · subst c; simp
          · simp only [update_of_ne (ne c)]; rfl
    _ ≤ ind (Lost C w s t) + mean (Common.unif Dig) (fun v => ind (Met s h v)) + (guess s t + m) := by
        rw [mean_add_const]; gcongr; exact (mean_ind_or_le ..).trans (by rw [mean_const])
    _ ≤ _ := by
        rw [add_assoc, add_left_comm _ (guess s t)]
        rw [risk, meet, tsum_drop _ h, ind_pos e, one_mul]
/-- The state once the secret `a` of the commitment `v` is shown. -/
def shown (s : SecSt Γ) (h : B32 × Party Γ.ρ) (v : Dig) (a : B32) : SecSt Γ :=
  { s with
    names := update s.names (0, h) (some a)
    table := update s.table ((0, h), 0, a) (some v)
    seen := update s.seen ((0, h), 0, a) (some v) }
section
variable {h g : B32 × Party Γ.ρ} {v u : Dig} {a : B32}
theorem shown_names (n : g ≠ h) : (shown s h v a).names (0, g) = s.names (0, g) := update_of_ne (by rintro ⟨⟩; exact n rfl) ..
theorem shown_met (n : g ≠ h) : Met (shown s h v a) g u ↔ Met s g u := by
  have (b : B32) : (shown s h v a).seen ((0, g), 0, b) = s.seen ((0, g), 0, b) := update_of_ne (by rintro ⟨⟩; exact n rfl) ..
  simp only [Met, this]
theorem shown_shows (J : Shows s) : Shows (shown s h v a) := fun g x b => by
  by_cases c : (((0, g), x, b) : Point Γ) = ((0, h), 0, a)
  · rw [c]; simp [shown]
  · simp only [shown, update_of_ne c, J g x b]
theorem show_risk (e : s.names (0, h) = none) (e' : s.made (0, h) ≠ none) :
    mean (Common.unif B32) (fun a => ind (Lost C w s t ∨ Tried t h a) + (guess (shown s h v a) t + meet (shown s h v a))) ≤
      risk C w s t := by
  let m : ℝ≥0∞ := ∑' g, if g = h then 0 else ind (s.names (0, g) = none) * mean (Common.unif B32) fun a => ind (Tried t g a)
  calc _ ≤ mean (Common.unif B32) fun a => ind (Lost C w s t ∨ Tried t h a) + (m + meet s) := by
        refine mean_mono _ fun a _ => add_le_add_right (add_le_add (ENNReal.tsum_le_tsum fun g => ?_) (ENNReal.tsum_le_tsum fun g => ?_)) _
        · split_ifs with c
          · subst c; simp [shown]
          · rw [shown_names c]
        · by_cases c : g = h
          · subst c; rw [ind_neg (p := (shown s g v a).made _ = none) e', zero_mul]; exact zero_le
          · simp only [shown_met c]; rfl
    _ ≤ ind (Lost C w s t) + mean (Common.unif B32) (fun a => ind (Tried t h a)) + (m + meet s) := by
        rw [mean_add_const]; gcongr; exact (mean_ind_or_le ..).trans (by rw [mean_const])
    _ ≤ _ := by
        rw [add_assoc, ← add_assoc _ m]
        rw [risk, guess, tsum_drop _ h, ind_pos e, one_mul]
end

/-- The list of the seat `p` is complete. -/
def Whole (C : Finset (Party Γ.ρ)) (id : B32) (p : Seat Γ) (up : Up Γ) (s : SecSt Γ) : Prop :=
  Due C (shapes up) id p.set p.lines ∧ ∀ l ∈ p.set, Met s (id, l) (p.lines l).2.1
variable {u : CoinSt Γ × BaseSt Γ} {up : Up Γ}
theorem completing_ends {tr id p r} (m : r ∈ (lawWith (lateLower C priv true split) (completing C tr id p up) u).support) :
    r.2.1 = u.1 ∧ r.2.2.2.1 = u.2.2.1 ∧ guess u.2.2.1 r.2.2.2.2 ≤ guess u.2.2.1 u.2.2.2 + price Γ ∧
    (¬ Whole C id p up u.2.2.1 ∧ r.1 = up ∧ r.2 = u ∨ Whole C id p up u.2.2.1 ∧ r.1 = { up with lists := update up.lists id (some p.lines) } ∧
      (r.2.2.2.2.early → u.2.2.2.early ∨ ∀ l ∈ p.set, ∃ a, u.2.2.1.seen ((0, id, l), 0, a) = some (p.lines l).2.1 ∧ Tried u.2.2.2 (id, l) a)) := by
  have iff : Whole C id p up u.2.2.1 ↔ up.lists id = none ∧
      (∀ l ∈ p.set \ C, ∃ p' ∈ up.seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) ∧
      ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set, u.2.2.1.seen ((0, id, l), 0, sd l) = some (p.lines l).2.1 := by
    rw [Whole, Due, and_assoc]
    refine and_congr_right fun _ => and_congr (forall₂_congr fun l _ => ?_) ⟨fun h => ?_, fun ⟨sd, h⟩ l hl => ⟨_, h l hl⟩⟩
    · simp [shapes, shape]
    · choose! sd h using h; exact ⟨sd, h⟩
  unfold completing at m
  obtain ⟨a, ha, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  rw [low_sec, late_seen, PMF.pure_map, PMF.mem_support_pure_iff] at ha
  subst ha
  dsimp only [Prog.bind] at m
  split_ifs at m with k
  · obtain ⟨a, ha, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain rfl := mem_lawWith_pure.1 m
    rw [low_named ha, low_toss, toss_fix, PMF.mem_support_map_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    split_ifs at hb
    · obtain ⟨tag, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
      exact ⟨rfl, rfl, guess_fixed, .inr ⟨iff.2 k, rfl, fun e => e.imp_right fun e l hl =>
        ⟨_, k.2.2.choose_spec l hl, _, _, _, _, _, e, if_pos hl⟩⟩⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hb
      exact ⟨rfl, rfl, le_self_add, .inr ⟨iff.2 k, rfl, .inl⟩⟩
  · obtain rfl := mem_lawWith_pure.1 m
    exact ⟨rfl, rfl, le_self_add, .inl ⟨mt iff.1 k, rfl, rfl⟩⟩

/-- A step keeps the invariant, and raises the potential by at most `n` prices. -/
def Good (C : Finset (Party Γ.ρ)) (P : PMF ((α × Up Γ) × CoinSt Γ × BaseSt Γ)) (up : Up Γ) (u : CoinSt Γ × BaseSt Γ) (n : ℕ) : Prop :=
  (∀ r ∈ P.support, Fine C (shapes r.1.2) r.2.1 r.2.2.2.1) ∧
  mean P (fun r => risk C (shapes r.1.2) r.2.2.2.1 r.2.2.2.2) ≤ risk C (shapes up) u.2.2.1 u.2.2.2 + n * price Γ
theorem Good.pure (f : Fine C (shapes up) u.1 u.2.2.1) (a : α) (n : ℕ) : Good C (lawWith (lateLower C priv true split) (pure (a, up)) u) up u n :=
  ⟨fun r m => by rw [mem_lawWith_pure.1 m]; exact f, (mean_pure ..).le.trans le_self_add⟩
variable (N : Γ.ρ.N < 64) (Qa Qr : ℕ) (f : Fine C (shapes up) u.1 u.2.2.1)
include f
theorem good_enter (i sent id e) (n : i ∉ C) :
    Good C (lawWith (lateLower C priv true split) (asking C Qa Qr i sent (.enter id e) up) u) up u 32 := by
  simp only [asking, Ask.pool]
  rcases o : up.seats i id with _ | p
  · exact .pure f _ _
  dsimp only
  split_ifs with k
  swap
  · exact .pure f _ _
  have o' : (shapes up).seats i id = some (shape p) := by simp [shapes, o]
  obtain ⟨e₁, e₂⟩ := f.fresh i id fun q e => by cases o'.symm.trans e; simp [shape, k]
  have paid : Paid (weight 100) (sec (.make (1, id, i) 0)) 0 := paid_call le_rfl
  have J (v : Dig) : Shows { u.2.2.1 with made := update u.2.2.1.made (0, id, i) (some (0, v)) } := f.shows
  constructor
  · intro r m
    obtain ⟨a, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [low_sec, late_make _ e₁ e₂, PMF.map_comp, PMF.mem_support_map_iff] at hb
    obtain ⟨v, -, rfl⟩ := hb
    obtain ⟨b, hb, m'⟩ := (mem_lawWith_seq (p := sec (.make (1, id, i) 0))).1 m
    obtain rfl := mem_lawWith_pure.1 m'
    have g := low_grows hb
    have kept := low_keeps paid (by omega) (by exact J v) hb
    refine Fine.keep ?_ g kept
    exact (shapes_sit ..).symm ▸ f.sit (f.seat _ _ (shape p) o') (fun h c => ⟨rfl, update_of_ne (by rintro ⟨⟩; exact c rfl) ..⟩)
      (fun c => by simp [shape] at c) (fun _ => ⟨e₁, update_self ..⟩) (J v)
  · refine (mean_bind ..).le.trans (mean_le _ fun a _ => (mean_bind ..).le.trans ?_)
    rw [low_sec, late_make _ e₁ e₂, PMF.map_comp, mean_map]
    refine le_trans (mean_mono _ fun v _ => ?_) ((make_risk e₂ 0).trans le_self_add)
    have rise := low_rise (C := C) (priv := priv) (split := split) (w := shapes up)
      (u := (u.1, u.2.1, { u.2.2.1 with made := update u.2.2.1.made (0, id, i) (some (0, v)) }, u.2.2.2)) paid (by omega) (J v)
    rw [Nat.cast_zero, zero_mul, add_zero] at rise
    refine (mean_lawWith_seq _ _ (sec (.make (1, id, i) 0)) ..).le.trans (le_trans (mean_mono _ fun b _ => (mean_pure ..).le.trans ?_) rise)
    exact (shapes_sit ..).symm ▸ risk_sit (mem_sdiff.2 ⟨(f.seat _ _ _ o').2.1, n⟩) (by simp [shape])
theorem good_refused (i tr id p) (o : up.seats i id = some p) :
    Good C (lawWith (lateLower C priv true split) ((none (α := Said₂ Γ), ·) <$> completing C tr id p up) u) up u 64 := by
  constructor
  · intro r m
    obtain ⟨a, m', rfl⟩ := mem_lawWith_map.1 m
    obtain ⟨e₁, e₂, -, ⟨-, e, -⟩ | ⟨-, e, -⟩⟩ := completing_ends m' <;> simp only [e₁, e₂, e]
    exacts [f, ⟨f.1, f.2, f.3, f.4⟩]
  · rw [mean_lawWith_map]
    refine mean_le _ fun r m => ?_
    obtain ⟨e₁, e₂, le, ⟨-, e, e'⟩ | ⟨b, -, -⟩⟩ := completing_ends m
    · rw [e, e']; exact le_self_add
    · simp only [risk, e₂]
      rw [ind_pos (p := Lost C (shapes up) _ _) (.inr (.inr ⟨i, id, shape p, by simp [shapes, o], b⟩)), add_assoc, add_right_comm]
      gcongr
      · exact ind_le_one _
      · exact le.trans (add_le_add_right (le_mul_of_one_le_left' (by norm_num)) _)
theorem good_show (i tr id p lines) (o : up.seats i id = some p) :
    Good C (lawWith (lateLower C priv true split) (pooling C i tr id p up (.pool2 id lines)) u) up u 64 := by
  simp only [pooling]
  split_ifs with k
  swap
  · exact good_refused f i tr id p o
  have o' : (shapes up).seats i id = some (shape p) := by simp [shapes, o]
  obtain ⟨e₁, e₂⟩ := f.made i id _ o' (by simp [shape, k.1])
  have late : lateHost (.show (0, id, i)) u.2.2.1 = (Common.unif B32).map fun a => (a, shown u.2.2.1 (id, i) p.own.2.1 a) := by
    rw [late_show e₁]; simp only [SecSt.named, e₂]; rfl
  have fine (a) : Fine C ((shapes up).sit i id (shape { p with step := 2, lines })) u.1 (shown u.2.2.1 (id, i) p.own.2.1 a) :=
    f.sit (f.seat _ _ (shape p) o') (fun h c => ⟨shown_names c, rfl⟩) (fun c => by simp [shape] at c) (fun c => by simp [shape] at c)
      (shown_shows f.shows)
  constructor
  · intro r m
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [low_sec, late, PMF.map_comp, PMF.mem_support_map_iff] at hb
    obtain ⟨a, -, rfl⟩ := hb
    obtain ⟨r, m', rfl⟩ := mem_lawWith_map.1 m
    have f := fine a
    rw [← shapes_sit] at f
    obtain ⟨e₁, e₂, -, ⟨-, e, -⟩ | ⟨-, e, -⟩⟩ := completing_ends m' <;> simp only [e₁, e₂, e] <;> exact ⟨f.1, f.2, f.3, f.4⟩
  · refine (mean_bind ..).le.trans ?_
    rw [low_sec, late, PMF.map_comp, mean_map]
    refine le_trans (mean_mono _ fun a _ => ?_) ((mean_add_const _ _ (price Γ)).le.trans (add_le_add
      (show_risk (v := p.own.2.1) e₁ (by simp [e₂])) (le_mul_of_one_le_left' (by norm_num))))
    refine (mean_lawWith_map ..).le.trans (mean_le _ fun r m => ?_)
    obtain ⟨-, e₃, le, cases⟩ := completing_ends m
    simp only [Function.comp] at e₃ le cases
    simp only [risk, e₃]
    rw [add_assoc, add_right_comm]
    refine add_le_add (ind_mono ?_) (add_le_add_left le _)
    have seats : (shapes r.1).seats = ((shapes up).sit i id (shape { p with step := 2, lines })).seats := by
      rw [← shapes_sit]; rcases cases with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] <;> rfl
    have mem := (f.seat _ _ _ o').2.1
    rintro (b | ⟨g, y, v, b₁, b₂, b₃⟩ | ⟨j, id', q, b₁, b₂, b₃⟩)
    · rcases cases with ⟨-, -, e⟩ | ⟨-, -, e⟩
      · rw [e] at b; exact .inl (.inl b)
      · rcases e b with b | b
        · exact .inl (.inl b)
        obtain ⟨a', b, b'⟩ := b i mem
        by_cases c : a' = a
        · exact .inr (c ▸ b')
        · refine .inl (.inr (.inl ⟨(id, i), 0, _, e₁, e₂, a', ?_⟩))
          simp only [shown, k.2] at b
          rwa [update_of_ne (by rintro ⟨⟩; exact c rfl)] at b
    · have c : g ≠ (id, i) := by rintro rfl; simp [shown] at b₁
      exact .inl (.inr (.inl ⟨g, y, v, (shown_names c).symm.trans b₁, b₂, (shown_met c).1 b₃⟩))
    · rw [seats] at b₁
      obtain ⟨l₁, l₂⟩ := b₂
      rw [seats] at l₂
      by_cases c : id' = id
      · subst c
        rcases cases with ⟨n, e, -⟩ | ⟨-, e, -⟩
        swap
        · rw [e] at l₁; simp [shapes] at l₁
        obtain ⟨-, -, q₁, c₁, d₁, -⟩ := (fine a).seat _ _ _ b₁
        obtain ⟨hi, -, q₂, c₂, d₂, -⟩ := f.seat _ _ _ o'
        cases c₁.symm.trans c₂
        have set : q.set = p.set := d₁.symm.trans d₂
        rw [set] at l₂ b₃
        obtain ⟨_, own, -, same⟩ := l₂ i (mem_sdiff.2 ⟨mem, hi⟩)
        simp only [Shapes.sit, and_self, if_true, Option.mem_def, Option.some.injEq] at own
        subst own
        refine (n ⟨⟨e ▸ l₁, fun l hl => ?_⟩, fun l hl => ?_⟩).elim
        · obtain ⟨x, x₁, x₂, x₃⟩ := l₂ l hl
          exact ⟨x, by rw [← e, seats]; exact x₁, x₂, x₃.trans same.symm⟩
        · have := congrFun same l
          simp only [onSet, if_pos (show l ∈ p.set from hl), Option.some.injEq, shape] at this
          exact show Met _ _ (lines l).2.1 from this ▸ b₃ l hl
      · simp only [Shapes.sit, c, and_false, if_false] at b₁ l₂
        refine .inl (.inr (.inr ⟨j, id', q, b₁, ⟨?_, l₂⟩, fun l hl => (shown_met (by rintro ⟨⟩; exact c rfl)).1 (b₃ l hl)⟩))
        rcases cases with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] at l₁
        exacts [l₁, (update_of_ne c ..).symm.trans l₁]
include N
theorem good_upper (x : Mid Γ) : Good C (lawWith (lateLower C priv true split) (upper C Qa Qr x up) u) up u (cost x) := by
  have lt : cost x < 100 := by unfold cost; split <;> omega
  have other (n : ¬ Special x) (h : ∀ r ∈ (lawWith (lateLower C priv true split) (upper C Qa Qr x up) u).support,
      Shows r.2.2.2.1 ∧ Kept u.2.2.1 r.2.2.2.1 → Fine C (shapes r.1.2) r.2.1 r.2.2.2.1 ∧
        risk C (shapes r.1.2) r.2.2.2.1 r.2.2.2.2 ≤ risk C (shapes up) r.2.2.2.1 r.2.2.2.2) :
      Good C (lawWith (lateLower C priv true split) (upper C Qa Qr x up) u) up u (cost x) := by
    have paid := paid_upper C N Qa Qr x up (big := 100) (.inl n)
    exact ⟨fun r m => (h r m (low_keeps paid lt f.shows m)).1,
      (mean_mono _ fun r m => (h r m (low_keeps paid lt f.shows m)).2).trans (low_rise paid lt f.shows)⟩
  by_cases plain : Plain x
  · refine other (fun n => ?_) fun r m k => ?_
    · unfold Special at n; split at n <;> first | exact plain | exact n
    · rw [(upper_plain Qa Qr plain up).law _ r m]; exact ⟨f.keep (low_grows m) k, le_rfl⟩
  unfold Plain at plain
  split at plain
  · simp only [upper]; split_ifs with n
    exacts [.pure f _ _, good_enter Qa Qr f _ _ _ _ n]
  · rename_i i sent id S B
    refine other (fun n => n) fun r m k => ?_
    have g := low_grows m
    simp only [upper, asking] at m
    split_ifs at m with n
    · obtain rfl := mem_lawWith_pure.1 m; exact ⟨f, le_rfl⟩
    swap
    · obtain rfl := mem_lawWith_pure.1 m; exact ⟨f, le_rfl⟩
    obtain ⟨⟨_ | a, v⟩, ha, m₁⟩ := (PMF.mem_support_bind_iff ..).1 m
    · obtain rfl := mem_lawWith_pure.1 m₁; exact ⟨f.keep g k, le_rfl⟩
    obtain ⟨new, mem, q, e, set, tk⟩ := low_take ha (by simp)
    obtain ⟨q', e', set', tk'⟩ := low_grows m₁ id q e
    dsimp only [Prog.bind] at m₁
    obtain ⟨b, -, m₂⟩ := mem_lawWith_seq.1 m₁
    obtain rfl := mem_lawWith_pure.1 m₂
    have fresh := (f.keep g k).fresh i id fun p e => by
      obtain ⟨-, -, q, e, -, tk⟩ := f.seat _ _ _ e
      exact absurd tk (new q e)
    refine (shapes_sit ..).symm ▸ ⟨(f.keep g k).sit ⟨n, mem, q', e', set'.trans set, tk' tk⟩ (fun _ _ => ⟨rfl, rfl⟩) (fun _ => fresh)
      (fun c => by simp [shape] at c) k.1, risk_sit (mem_sdiff.2 ⟨mem, n⟩) (by simp [shape])⟩
  · simp only [upper]; split_ifs with n
    · exact .pure f _ _
    rename_i i tr id id' lines
    rcases o : up.seats i id with _ | p
    · exact .pure f _ _
    · exact good_show (up := { up with tr := some (up.tr.getD tr) }) f i _ id p lines o
  · exact absurd trivial plain

end Glaze.Game.Hybrid.Late
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Late
theorem early : Early := fun Γ C Qa Qr D m row _ paid => by
  have N := rows_small row
  refine (late_odds C N Qa Qr true true true paid fun _ => Iff.rfl).trans ?_
  have : mean (lateRun C Qa Qr true true true D) (fun e => ind e.2.2.2.early) ≤ m * price Γ := by
    rw [mean_lateRun]
    refine mean_le _ fun K _ => (Paid.potential (Inv := fun _ s => Fine C (shapes s.1) s.2.1 s.2.2.2.1)
      (Ψ := fun n s => risk C (shapes s.1) s.2.2.2.1 s.2.2.2.2 + n * price Γ) (fun x s n _ i r hr => ?_) (fun x s n le i => ?_)
      (fun _ _ _ _ => ?_) paid ?_).trans ?_
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (good_upper N Qa Qr i x).1 y hy
    · rw [mean_add_const]
      refine (add_le_add_left ((mean_map ..).le.trans (good_upper N Qa Qr i x).2) _).trans (le_of_eq ?_)
      rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' le]
    · exact ((ind_mono .inl).trans le_self_add).trans le_self_add
    · exact ⟨fun _ _ _ e => (by cases e), fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ e => (by cases e), fun _ _ _ => rfl⟩
    · simp [risk, Lost, Pre, Opened, shapes, guess, meet, Tried, Met]
  have top : (m * price Γ) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (by simp))
  have real := ENNReal.toReal_mono top this
  simp only [price, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at real
  have le : (m : ℝ) ≤ calls Γ.ρ.N Qa m := by unfold calls; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  calc _ ≤ (m : ℝ) * (Γ.ρ.N * (2 ^ 256)⁻¹) + m / 2 ^ 256 := add_le_add_left real _
    _ = (Γ.ρ.N + 1) * m / 2 ^ 256 := by ring
    _ ≤ (Γ.ρ.N + 1) * calls Γ.ρ.N Qa m / 2 ^ 256 := by gcongr
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

end Glaze.Game.Hybrid
