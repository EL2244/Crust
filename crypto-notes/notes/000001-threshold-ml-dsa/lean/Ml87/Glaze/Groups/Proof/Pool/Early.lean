import Ml87.Glaze.Groups.Proof.Pool.EarlySeats
import Ml87.Glaze.Groups.Proof.Pool.Dup
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.Early` for keys on small groups.
/-! # The input of a toss is rarely read before it is set -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lazy
open Common hiding Vec
open Common.Threshold Function Classical
open Glaze.Game.Hybrid (Paid Ends odds)
open Glaze.Game.Hybrid.Late (tsum_drop paid_call)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type} {C : Finset (Party Γ.ρ)} {priv split : Bool} {w : Outlines Γ} {s : SecSt Γ} {t : TossSt Γ}

theorem make_risk {h : Name Γ} (e : s.made h = none) :
    mean (Common.unif Dig) (fun v => risk C w { s with made := update s.made h (some v) } t) ≤ risk C w s t := by
  let m : ℝ≥0∞ := ∑' g, if g = h then 0 else ind (s.made g = none) * mean (Common.unif Dig) fun v => ind (Met s g v)
  calc _ ≤ mean (Common.unif Dig) fun v => ind (Lost C w s t ∨ Met s h v) + (guess s t + m) := by
        refine mean_mono _ fun v _ => add_le_add (ind_mono ?_) (add_le_add_right (ENNReal.tsum_le_tsum fun g => ?_) _)
        · rintro (b | ⟨g, u, b₁, b₂, b₃⟩ | b)
          · exact .inl (.inl b)
          · by_cases c : g = h
            · subst c; simp only [update_self, Option.some.injEq] at b₂; exact .inr (b₂ ▸ b₃)
            · exact .inl (.inr (.inl ⟨g, u, b₁, (update_of_ne c ..).symm.trans b₂, b₃⟩))
          · exact .inl (.inr (.inr b))
        · split_ifs with c
          · subst c; simp
          · simp only [update_of_ne c]; rfl
    _ ≤ ind (Lost C w s t) + mean (Common.unif Dig) (fun v => ind (Met s h v)) + (guess s t + m) := by
        rw [mean_add_const]; gcongr; exact (mean_ind_or_le ..).trans (by rw [mean_const])
    _ ≤ _ := by
        rw [add_assoc, add_left_comm _ (guess s t)]
        rw [risk, meet, tsum_drop _ h, ind_pos e, one_mul]
/-- The state once the secret `a` of the commitment `v` is shown. -/
def shown (s : SecSt Γ) (h : Name Γ) (v : Dig) (a : B32) : SecSt Γ :=
  { s with names := update s.names h (some a), table := update s.table (h, a) (some v), seen := update s.seen (h, a) (some v) }
section
variable {h g : Name Γ} {v u : Dig} {a : B32}
theorem shown_names (n : g ≠ h) : (shown s h v a).names g = s.names g := update_of_ne n ..
theorem shown_met (n : g ≠ h) : Met (shown s h v a) g u ↔ Met s g u := by
  have (b : B32) : (shown s h v a).seen (g, b) = s.seen (g, b) := update_of_ne (fun c => n (congrArg Prod.fst c)) ..
  simp only [Met, this]
theorem shown_shows (J : Shows s) : Shows (shown s h v a) := by unfold Shows shown; rw [J]
theorem show_risk (e : s.names h = none) (e' : s.made h ≠ none) :
    mean (Common.unif B32) (fun a => ind (Lost C w s t ∨ Tried t h a) + (guess (shown s h v a) t + meet (shown s h v a))) ≤
      risk C w s t := by
  let m : ℝ≥0∞ := ∑' g, if g = h then 0 else ind (s.names g = none) * mean (Common.unif B32) fun a => ind (Tried t g a)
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
def Complete (C : Finset (Party Γ.ρ)) (id : Sid) (p : Seat Γ) (up : Up Γ) (s : SecSt Γ) : Prop :=
  Due C (outlines up) id p.set p.lines ∧ ∀ l ∈ p.set, Met s (id, l) (p.lines l).commit
variable {u : CoinSt Γ × BaseSt Γ} {up : Up Γ}
theorem completing_ends {tr id p r} (m : r ∈ (lawWith (lateLower C priv true split) (completing C tr id p up) u).support) :
    r.2.1 = u.1 ∧ r.2.2.2.1 = u.2.2.1 ∧ guess u.2.2.1 r.2.2.2.2 ≤ guess u.2.2.1 u.2.2.2 + fare Γ ∧
    (¬ Complete C id p up u.2.2.1 ∧ r.1 = up ∧ r.2 = u ∨ Complete C id p up u.2.2.1 ∧ r.1 = { up with lists := update up.lists id (some p.lines) } ∧
      (r.2.2.2.2.early → u.2.2.2.early ∨ ∀ l ∈ p.set, ∃ a, u.2.2.1.seen ((id, l), a) = some (p.lines l).commit ∧ Tried u.2.2.2 (id, l) a)) := by
  have iff : Complete C id p up u.2.2.1 ↔ up.lists id = none ∧
      (∀ l ∈ p.set \ C, ∃ p' ∈ up.seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) ∧
      ∃ sd : Party Γ.ρ → B32, ∀ l ∈ p.set, u.2.2.1.seen ((id, l), sd l) = some (p.lines l).commit := by
    rw [Complete, Due, and_assoc]
    refine and_congr_right fun _ => and_congr (forall₂_congr fun l _ => ?_) ⟨fun h => ?_, fun ⟨sd, h⟩ l hl => ⟨_, h l hl⟩⟩
    · simp [outlines, outline]
    · choose! sd h using h; exact ⟨sd, h⟩
  unfold completing at m
  obtain ⟨a, ha, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  rw [low_sec, late_seen, PMF.pure_map, PMF.mem_support_pure_iff] at ha
  subst ha
  dsimp only [Prog.bind] at m
  split_ifs at m with k
  · obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain rfl := mem_lawWith_pure.1 m
    rw [low_toss, toss_fix, PMF.mem_support_map_iff] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    split_ifs at hb
    · obtain ⟨tag, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
      exact ⟨rfl, rfl, guess_fixed, .inr ⟨iff.2 k, rfl, fun e => e.imp_right fun e l hl =>
        ⟨_, k.2.2.choose_spec l hl, _, _, _, _, e, if_pos hl⟩⟩⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hb
      exact ⟨rfl, rfl, le_self_add, .inr ⟨iff.2 k, rfl, .inl⟩⟩
  · obtain rfl := mem_lawWith_pure.1 m
    exact ⟨rfl, rfl, le_self_add, .inl ⟨mt iff.1 k, rfl, rfl⟩⟩

/-- A step keeps the invariant, and raises the potential by at most `n` prices. -/
def Good (C : Finset (Party Γ.ρ)) (P : PMF ((α × Up Γ) × CoinSt Γ × BaseSt Γ)) (up : Up Γ) (u : CoinSt Γ × BaseSt Γ) (n : ℕ) : Prop :=
  (∀ r ∈ P.support, Fine C (outlines r.1.2) r.2.1 r.2.2.2.1) ∧
  mean P (fun r => risk C (outlines r.1.2) r.2.2.2.1 r.2.2.2.2) ≤ risk C (outlines up) u.2.2.1 u.2.2.2 + n * fare Γ
theorem Good.mono {P : PMF ((α × Up Γ) × CoinSt Γ × BaseSt Γ)} {a n : ℕ} (h : Good C P up u a) (le : a ≤ n) : Good C P up u n :=
  ⟨h.1, h.2.trans (by gcongr)⟩
variable (N : Γ.ρ.N ≤ 25) (ν : PMF (Option Trial)) (Qa : ℕ) (f : Fine C (outlines up) u.1 u.2.2.1)
include f
theorem Good.pure (a : α) (n : ℕ) : Good C (lawWith (lateLower C priv true split) (pure (a, up)) u) up u n :=
  ⟨fun r m => by rw [mem_lawWith_pure.1 m]; exact f, (mean_pure ..).le.trans le_self_add⟩
/-- Calls that neither make nor show a secret, nor set a toss, may come first. -/
theorem Good.first {β : Type} {p : Low Γ β} {g : β → Low Γ (α × Up Γ)} {a n : ℕ} {P : β → Prop} (paid : Paid (weight 1000) p a) (lt : a < 1000) (ends : Ends P p)
    (h : ∀ b u', P b → Fine C (outlines up) u'.1 u'.2.2.1 → Good C (lawWith (lateLower C priv true split) (g b) u') up u' n) :
    Good C (lawWith (lateLower C priv true split) (p >>= g) u) up u (a + n) := by
  have next (r) (m : r ∈ (lawWith (lateLower C priv true split) p u).support) :=
    h r.1 r.2 (ends.law _ r m) (f.keep (low_grows m) (low_keeps paid lt f.shows m))
  refine ⟨fun r m => let ⟨x, hx, m⟩ := mem_lawWith_seq.1 m; (next x hx).1 r m, ?_⟩
  rw [mean_lawWith_seq]
  refine (mean_mono _ fun x hx => (next x hx).2).trans ?_
  rw [mean_add_const]
  refine (add_le_add_left (low_rise paid lt f.shows) _).trans (le_of_eq ?_)
  rw [add_assoc, ← add_mul, ← Nat.cast_add]
theorem good_enter (i marked id e) (n : i ∉ C) :
    Good C (lawWith (lateLower C priv true split) (asking ν C Qa i marked (.enter id e) up) u) up u 32 := by
  simp only [asking, Ask.pool]
  rcases o : up.seats i id with _ | p
  · exact .pure f _ _
  dsimp only
  split_ifs with k
  swap
  · exact .pure f _ _
  have o' : (outlines up).seats i id = some (outline p) := by simp [outlines, o]
  refine .mono (.first f (a := 0) (n := 0 + 0) (paid_call le_rfl) (by omega) (.all _ fun _ => trivial) fun _ u _ f =>
    .first f (paid_posting ν C _ _ _) (by omega) (posting_plain ν _ _ _) fun b u same f => ?_) (by omega)
  obtain ⟨e₁, e₂⟩ := f.fresh i id fun q e => by cases o'.symm.trans e; simp [outline, k]
  constructor
  · intro r m
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [low_sec, late_make e₁ e₂, PMF.map_comp, PMF.mem_support_map_iff] at hb
    obtain ⟨v, -, rfl⟩ := hb
    obtain rfl := mem_lawWith_pure.1 m
    refine ((outlines_sit ..).trans (by rw [same])).symm ▸ f.sit (f.seat _ _ (outline p) o') (fun h c => ⟨rfl, update_of_ne c ..⟩)
      (fun c => by simp [outline] at c) (fun _ => ⟨e₁, update_self ..⟩) f.shows
  · refine (mean_bind ..).le.trans ?_
    rw [low_sec, late_make e₁ e₂, PMF.map_comp, mean_map]
    refine le_trans (mean_mono _ fun v _ => (mean_pure ..).le.trans ?_) ((make_risk e₂).trans le_self_add)
    exact ((outlines_sit ..).trans (by rw [same])).symm ▸ risk_sit (mem_sdiff.2 ⟨(f.seat _ _ _ o').2.1, n⟩) (by simp [outline])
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
      rw [ind_pos (p := Lost C (outlines up) _ _) (.inr (.inr ⟨i, id, outline p, by simp [outlines, o], b⟩)), add_assoc, add_right_comm]
      gcongr
      · exact ind_le_one _
      · exact le.trans (add_le_add_right (le_mul_of_one_le_left' (by norm_num)) _)
include N
theorem good_show (i tr id id' p lines) (o : up.seats i id = some p) :
    Good C (lawWith (lateLower C priv true split) (pooling C i tr id p up (.toss id' lines)) u) up u 64 := by
  simp only [pooling]
  split_ifs with k
  swap
  · exact good_refused f i tr id p o
  refine .mono (.first f (n := 0 + 1) (paid_accepts ..) (by omega) (.all _ fun _ => trivial) fun _ u _ f =>
    .first f (paid_call le_rfl) (by omega) (.all _ fun _ => trivial) fun _ u _ f => ?_) (by omega)
  have o' : (outlines up).seats i id = some (outline p) := by simp [outlines, o]
  obtain ⟨e₁, e₂⟩ := f.made i id _ o' (by simp [outline, k.1])
  have late : lateHost (.show (id, i)) u.2.2.1 = (Common.unif B32).map fun a => (a, shown u.2.2.1 (id, i) p.own.commit a) := by
    rw [late_show e₁]; simp only [named, e₂]; rfl
  have fine (a) : Fine C ((outlines up).sit i id (outline { p with step := 2, lines })) u.1 (shown u.2.2.1 (id, i) p.own.commit a) :=
    f.sit (f.seat _ _ (outline p) o') (fun h c => ⟨shown_names c, rfl⟩) (fun c => by simp [outline] at c) (fun c => by simp [outline] at c)
      (shown_shows f.shows)
  constructor
  · intro r m
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [low_sec, late, PMF.map_comp, PMF.mem_support_map_iff] at hb
    obtain ⟨a, -, rfl⟩ := hb
    obtain ⟨r, m', rfl⟩ := mem_lawWith_map.1 m
    have f := fine a
    rw [← outlines_sit] at f
    obtain ⟨e₁, e₂, -, ⟨-, e, -⟩ | ⟨-, e, -⟩⟩ := completing_ends m' <;> simp only [e₁, e₂, e] <;> exact ⟨f.1, f.2, f.3, f.4⟩
  · refine (mean_bind ..).le.trans ?_
    rw [low_sec, late, PMF.map_comp, mean_map, Nat.cast_one, one_mul]
    refine le_trans (mean_mono _ fun a _ => ?_) ((mean_add_const _ _ (fare Γ)).le.trans (add_le_add_left
      (show_risk (v := p.own.commit) e₁ (by simp [e₂])) _))
    refine (mean_lawWith_map ..).le.trans (mean_le _ fun r m => ?_)
    obtain ⟨-, e₃, le, cases⟩ := completing_ends m
    simp only [Function.comp] at e₃ le cases
    simp only [risk, e₃]
    rw [add_assoc, add_right_comm]
    refine add_le_add (ind_mono ?_) (add_le_add_left le _)
    have seats : (outlines r.1).seats = ((outlines up).sit i id (outline { p with step := 2, lines })).seats := by
      rw [← outlines_sit]; rcases cases with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] <;> rfl
    have mem := (f.seat _ _ _ o').2.1
    rintro (b | ⟨g, v, b₁, b₂, b₃⟩ | ⟨j, id', q, b₁, b₂, b₃⟩)
    · rcases cases with ⟨-, -, e⟩ | ⟨-, -, e⟩
      · rw [e] at b; exact .inl (.inl b)
      · rcases e b with b | b
        · exact .inl (.inl b)
        obtain ⟨a', b, b'⟩ := b i mem
        by_cases c : a' = a
        · exact .inr (c ▸ b')
        · refine .inl (.inr (.inl ⟨(id, i), _, e₁, e₂, a', ?_⟩))
          simp only [shown, k.2.1] at b
          rwa [update_of_ne (fun d => c (congrArg Prod.snd d))] at b
    · have c : g ≠ (id, i) := by rintro rfl; simp [shown] at b₁
      exact .inl (.inr (.inl ⟨g, v, (shown_names c).symm.trans b₁, b₂, (shown_met c).1 b₃⟩))
    · rw [seats] at b₁
      obtain ⟨l₁, l₂⟩ := b₂
      rw [seats] at l₂
      by_cases c : id' = id
      · subst c
        rcases cases with ⟨n, e, -⟩ | ⟨-, e, -⟩
        swap
        · rw [e] at l₁; simp [outlines] at l₁
        obtain ⟨-, -, q₁, c₁, d₁⟩ := (fine a).seat _ _ _ b₁
        obtain ⟨hi, -, q₂, c₂, d₂⟩ := f.seat _ _ _ o'
        cases c₁.symm.trans c₂
        have set : q.set = p.set := d₁.symm.trans d₂
        rw [set] at l₂ b₃
        obtain ⟨_, own, -, same⟩ := l₂ i (mem_sdiff.2 ⟨mem, hi⟩)
        simp only [Outlines.sit, and_self, if_true, Option.mem_def, Option.some.injEq] at own
        subst own
        refine (n ⟨⟨e ▸ l₁, fun l hl => ?_⟩, fun l hl => ?_⟩).elim
        · obtain ⟨x, x₁, x₂, x₃⟩ := l₂ l hl
          exact ⟨x, by rw [← e, seats]; exact x₁, x₂, x₃.trans same.symm⟩
        · have := congrFun same l
          simp only [onSet, if_pos (show l ∈ p.set from hl), Option.some.injEq, outline] at this
          exact show Met _ _ (lines l).commit from this ▸ b₃ l hl
      · simp only [Outlines.sit, c, and_false, if_false] at b₁ l₂
        refine .inl (.inr (.inr ⟨j, id', q, b₁, ⟨?_, l₂⟩, fun l hl => (shown_met (fun d => c (congrArg Prod.fst d))).1 (b₃ l hl)⟩))
        rcases cases with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] at l₁
        exacts [l₁, (update_of_ne c ..).symm.trans l₁]
theorem good_upper (x : Mid Γ) : Good C (lawWith (lateLower C priv true split) (upper ν C Qa x up) u) up u (cost x) := by
  have lt : cost x < 1000 := by unfold cost; split <;> omega
  have other (n : ¬ Special x) (h : ∀ r ∈ (lawWith (lateLower C priv true split) (upper ν C Qa x up) u).support,
      Shows r.2.2.2.1 ∧ Kept u.2.2.1 r.2.2.2.1 → Fine C (outlines r.1.2) r.2.1 r.2.2.2.1 ∧
        risk C (outlines r.1.2) r.2.2.2.1 r.2.2.2.2 ≤ risk C (outlines up) r.2.2.2.1 r.2.2.2.2) :
      Good C (lawWith (lateLower C priv true split) (upper ν C Qa x up) u) up u (cost x) := by
    have paid := paid_upper ν C N Qa x up (big := 1000) (.inl n)
    exact ⟨fun r m => (h r m (low_keeps paid lt f.shows m)).1,
      (mean_mono _ fun r m => (h r m (low_keeps paid lt f.shows m)).2).trans (low_rise paid lt f.shows)⟩
  by_cases plain : Plain x
  · refine other (fun n => ?_) fun r m k => ?_
    · unfold Special at n; split at n <;> first | exact plain | exact n
    · rw [(upper_plain ν Qa plain up).law _ r m]; exact ⟨f.keep (low_grows m) k, le_rfl⟩
  unfold Plain at plain
  split at plain
  · simp only [upper]; split_ifs with n
    exacts [.pure f _ _, good_enter ν Qa f _ _ _ _ n]
  · rename_i i marked id S B
    refine other (fun n => n) fun r m k => ?_
    have g := low_grows m
    simp only [upper, asking] at m
    split_ifs at m with n new
    · obtain rfl := mem_lawWith_pure.1 m; exact ⟨f, le_rfl⟩
    swap
    · obtain rfl := mem_lawWith_pure.1 m; exact ⟨f, le_rfl⟩
    obtain ⟨⟨_ | a, v⟩, ha, m₁⟩ := (PMF.mem_support_bind_iff ..).1 m
    · obtain rfl := mem_lawWith_pure.1 m₁; exact ⟨f.keep g k, le_rfl⟩
    obtain ⟨mem, q, e, set⟩ := low_take ha (by simp)
    obtain ⟨q', e', set'⟩ := low_grows m₁ id q e
    dsimp only [Prog.bind] at m₁
    obtain ⟨b, -, m₂⟩ := mem_lawWith_seq.1 m₁
    obtain rfl := mem_lawWith_pure.1 m₂
    have fresh := (f.keep g k).fresh i id fun p e => by simp [outlines, new.2.2] at e
    refine (outlines_sit ..).symm ▸ ⟨(f.keep g k).sit ⟨n, mem, q', e', set'.trans set⟩ (fun _ _ => ⟨rfl, rfl⟩) (fun _ => fresh)
      (fun c => by simp [outline] at c) k.1, risk_sit (mem_sdiff.2 ⟨mem, n⟩) (by simp [outline])⟩
  · simp only [upper]; split_ifs with n
    · exact .pure f _ _
    rename_i i tr id id' lines
    rcases o : up.seats i id with _ | p
    · exact .pure f _ _
    · exact good_show N (up := { up with tr := some (up.tr.getD tr) }) f i _ id id' p lines o
  · exact absurd trivial plain

end Glaze.Game.Joined.Hybrid.Lazy
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Glaze.Game.Hybrid (Paid)
open Lazy
theorem early : Early := fun Γ ν C Qa D m row _ paid => by
  have N := N_le row
  refine (late_odds ν C N Qa true true true paid (·.early)).trans ?_
  have : mean (lateRun ν C Qa true true true D) (fun e => ind e.2.2.2.early) ≤ m * fare Γ := by
    rw [mean_lateRun]
    refine mean_le _ fun K _ => (Paid.potential (Inv := fun _ s => Fine C (outlines s.1) s.2.1 s.2.2.2.1)
      (Ψ := fun n s => risk C (outlines s.1) s.2.2.2.1 s.2.2.2.2 + n * fare Γ) (fun x s n _ i r hr => ?_) (fun x s n le i => ?_)
      (fun _ _ _ _ => ?_) paid ?_).trans ?_
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact (good_upper N ν Qa i x).1 y hy
    · rw [mean_add_const]
      refine (add_le_add_left ((mean_map ..).le.trans (good_upper N ν Qa i x).2) _).trans (le_of_eq ?_)
      rw [add_assoc, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' le]
    · exact ((ind_mono .inl).trans le_self_add).trans le_self_add
    · exact ⟨fun _ _ _ e => (by cases e), fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ e => (by cases e), rfl⟩
    · simp [risk, Lost, Pre, Lazy.Opened, outlines, guess, meet, Tried, Met]
  have top : (m * fare Γ) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (by simp))
  have real := ENNReal.toReal_mono top this
  simp only [fare, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at real
  have le := cost_le Γ.ρ.N Qa m
  calc _ ≤ (m : ℝ) * (Γ.ρ.N * (2 ^ 256)⁻¹) + m / 2 ^ 256 := add_le_add_left real _
    _ = (Γ.ρ.N + 1) * m / 2 ^ 256 := by ring
    _ ≤ (Γ.ρ.N + 1) * calls Γ.ρ.N Qa m / 2 ^ 256 := by gcongr
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

end Glaze.Game.Joined.Hybrid
