-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxRareStep`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxRareInv
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief.Hid
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {l : Trail G} {B : Box G} {c : Call G} {t : St G} {F : Option Vals × Box G × Bool → ℝ≥0∞}

theorem avg_K (g : Box G × Bool → ℝ≥0∞) : avg t.K g = avg (unif (Noise G)) fun δ => g (t.lift δ, false) := Up.mean_map ..
theorem flag_send (h : c.holds (B.last c)) (nl : ¬ Lies B (.inr c)) : avg (flagged (.inr c) (B, false)) F = avg (unif Flat) fun u =>
    F ((B.sends c (nth u) (ideal c B (nth u))).1, (B.sends c (nth u) (ideal c B (nth u))).2, false) := by
  simp only [flagged, lazy, if_pos h, Up.mean_map, decide_eq_false nl, Bool.or_false]
theorem flag_fail (h : ¬ c.holds (B.last c)) : avg (flagged (.inr c) (B, false)) F = F (none, B, false) := by
  have nl : ¬ Lies B (.inr c) := fun e => h e.2.1
  simp only [flagged, lazy, if_neg h, Up.mean_map, decide_eq_false nl, Bool.or_false, Up.mean_pure']
def After (l : Trail G) (z : Ask G) (F : Option Vals × Box G × Bool → ℝ≥0∞) : Prop :=
  ∀ r t', Fits z r → Inv ((z, r.isSome) :: l) t' → avg (St.K t') (fun s => F (r, s)) ≤ St.Φ t'
def Goal (t : St G) (z : Ask G) (F : Option Vals × Box G × Bool → ℝ≥0∞) : Prop := avg t.K (fun s => avg (flagged z s) F) ≤ t.Φ

theorem step_open (I : Inv l t) {no} (o : Ok l (.inl no)) (H : After l (.inl no) F) : Goal t (.inl no) F := by
  unfold Goal
  have nl (B : Box G) : decide (Lies B (.inl no)) = false := decide_eq_false id
  simp only [avg_K, flagged, lazy, Up.mean_map, nl, Bool.or_false]
  rw [Up.mean_comm]
  refine Up.mean_le _ fun u _ => ?_
  have := H none ⟨{ t.b with guards := update t.b.guards no (nth u) }, t.act, t.T⟩ rfl
    (I.quiet o nofun ⟨rfl, rfl, rfl⟩ fun _ h => .inl h)
  rw [avg_K] at this; exact this
theorem step_fail (I : Inv l t) (o : Ok l (.inr c)) (H : After l (.inr c) F) (k : stage c.step = 3)
    (h : ∀ δ, ¬ c.holds ((t.lift δ).last c)) : Goal t (.inr c) F := by
  unfold Goal
  simp only [avg_K, flag_fail (h _)]
  have := H none ⟨t.b, t.act, t.T⟩ (fun e => by omega) (I.quiet (r := false) o (fun _ e => by cases e) ⟨rfl, rfl, rfl⟩ fun _ h => .inl h)
  rw [avg_K] at this; exact this
abbrev Entry (G : Setup) := Option (Call G × (ℕ → Prop) × Prop)
def Entry.w (a : Entry G) (δ : Noise G) : Vals := a.elim 0 fun a => vec a.1 a.2.1 δ
def Entry.n (a : Entry G) (δ : Noise G) : Vals := a.elim 0 fun a => if a.2.2 then vec a.1 a.2.1 δ else 0
theorem lift_update (b : Box G) (d) (a : Entry G) (T δ) :
    St.lift ⟨b, update t.act d a, T⟩ δ = shift (update (t.sh δ) d (a.w δ)) (update (t.ns δ) d (a.n δ)) b := by
  unfold St.lift
  congr 1 <;> funext d' <;> by_cases e : d' = d
  all_goals first | (subst e; simp only [St.sh, St.ns, update_self]; rfl) | simp only [St.sh, St.ns, update_of_ne e]
theorem msg_shift {s n : Transcript G → Vals} {b : Box G} {h} (hs : s c.dg = 0 ∨ (b.pads c.dg).isSome) (L : Lead c.dg h) (u v : Vals) :
    msg c (shift s n b) u v = if b.Last c then msg c b u v - (if h = c.seat then 0 else s c.dg) else u := by
  unfold msg; rw [shift_Last, sum_sent hs L]
  split_ifs <;> first | rfl | abel
theorem Inv.pads (I : Inv l t) (d δ) : t.sh δ d = 0 ∨ (t.b.pads d).isSome := by
  rcases e : t.act d with _ | a
  exacts [.inl (sh_none e), .inr (I.act d a e).2.2.2.2.1]
theorem step_send (I : Inv l t) (o : Ok l (.inr c)) (H : After l (.inr c) F) (h : ∀ δ, c.holds ((t.lift δ).last c))
    (nl : ∀ δ, ¬ Lies (t.lift δ) (.inr c)) (a : Entry G) (x : Noise G → Vals) (hx : ∀ δ (u : Flat), nth (u + flat (x δ)) = nth u + x δ)
    (hi : ∀ δ u, t.b.Last c → ideal c t.b (u + x δ) = ideal c t.b u + x δ)
    (hw : ∀ δ, if Lead c.dg c.seat then a.w δ = x δ ∧ ∀ v, c.shown (v + x δ) = c.shown v else
      a.w δ = t.sh δ c.dg ∧ x δ = if t.b.Last c then t.sh δ c.dg else 0)
    (hn : ∀ δ, a.n δ = if t.b.Last c then x δ else t.ns δ c.dg)
    (ha : ∀ y ∈ a, (y.1 = c ∨ (.inr y.1, true) ∈ l) ∧ y.1.dg = c.dg ∧ stage y.1.step = 2 ∧ Lead c.dg y.1.seat ∧
      (∀ τ ∈ y.1.live, y.2.1 τ ∨ Sure l t.b y.1 τ) ∧ (y.2.2 → t.b.Last c))
    (some' : (t.act c.dg).isSome ∨ stage c.step = 2 ∧ Lead c.dg c.seat → a.isSome)
    (pass : stage c.step = 3 → Lead c.dg c.seat → ∀ τ ∈ c.live, Sure l t.b c τ) : Goal t (.inr c) F := by
  obtain ⟨j, L⟩ := exists_lead o.1.seat.1
  let r (u : Flat) := t.b.sends c (nth u) (ideal c t.b (nth u))
  have key (δ) (u : Flat) : (t.lift δ).sends c (nth (u + flat (x δ))) (ideal c (t.lift δ) (nth (u + flat (x δ)))) =
      ((r u).1, St.lift ⟨(r u).2, update t.act c.dg a, t.T⟩ δ) := by
    have w := hw δ
    have hy : msg c (t.lift δ) (nth u + x δ) (ideal c t.b (nth u + x δ)) =
        msg c t.b (nth u) (ideal c t.b (nth u)) + if Lead c.dg c.seat then a.w δ else 0 := by
      rw [St.lift, msg_shift (I.pads _ δ) L]
      by_cases ld : Lead c.dg c.seat
      · rw [if_pos ld] at w ⊢
        rw [if_pos (L.uniq ld), w.1]; unfold msg
        split_ifs with la
        · rw [hi δ _ la]; abel
        · rfl
      · rw [if_neg ld] at w ⊢
        rw [if_neg fun e : j = c.seat => ld (e ▸ L)]; unfold msg
        split_ifs with la
        · rw [hi δ _ la, w.2, if_pos la]; abel
        · rw [w.2, if_neg la]
    rw [lift_update, hx, I.ideal o]
    refine sends_shift (I.pads _ δ) (fun ld => ((if_neg ld).mp w).1) hy ?_ ?_
    · rw [hn]; split_ifs with la
      exacts [hi δ _ la, rfl]
    · rw [show shift (t.sh δ) (t.ns δ) t.b = t.lift δ from rfl, hy]
      split_ifs at w ⊢
      · rw [w.1, add_right_comm, w.2]
      all_goals rw [add_zero]
  unfold Goal
  simp only [avg_K, flag_send (h _) (nl _)]
  rw [Up.mean_congr _ fun δ _ => (Up.mean_unif_add (flat (x δ)) _).symm]
  simp only [key]
  rw [Up.mean_comm]
  refine Up.mean_le _ fun u _ => ?_
  have := H (r u).1 ⟨(r u).2, update t.act c.dg a, t.T⟩ (fun _ => rfl) (I.sends o _ _ a ha some' pass)
  rw [avg_K] at this; exact this
theorem flat_zero (u : Flat) : nth (u + flat (0 : Vals)) = nth u + 0 := by rw [add_zero]; exact congrArg nth (add_zero u)
theorem step_keep (I : Inv l t) (o : Ok l (.inr c)) (H : After l (.inr c) F) (h : ∀ δ, c.holds ((t.lift δ).last c))
    (nl : ∀ δ, ¬ Lies (t.lift δ) (.inr c)) (e : t.act c.dg = none ∨ ¬ t.b.Last c ∧ ¬ Lead c.dg c.seat)
    (k : ¬ (stage c.step = 2 ∧ Lead c.dg c.seat)) (pass : stage c.step = 3 → Lead c.dg c.seat → ∀ τ ∈ c.live, Sure l t.b c τ) :
    Goal t (.inr c) F := by
  refine step_send I o H h nl (t.act c.dg) 0 (fun _ => flat_zero) (fun _ _ _ => by simp) (fun δ => ?_) (fun δ => ?_) (fun y hy => ?_)
    (fun h => h.resolve_right k) pass
  · rcases e with e | e
    · have := sh_none (δ := δ) e
      split_ifs <;> simp [e, Entry.w, this]
    · rw [if_neg e.2, if_neg e.1]; exact ⟨rfl, rfl⟩
  · rcases e with e | e
    · have := ns_none (δ := δ) e
      split_ifs <;> simp [e, Entry.n, this]
    · rw [if_neg e.1]; rfl
  · obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := I.act _ y hy
    exact ⟨.inr h1, h2, h3, h4, h6, fun D => absurd (h7 D) (not_whole o)⟩
theorem holds_low (o : Ok l (.inr c)) (k : stage c.step < 3) (v : Vals) : c.holds v := by rw [o.1.holds, if_pos k]; trivial
theorem step_lead (I : Inv l t) (o : Ok l (.inr c)) (H : After l (.inr c) F) (k : stage c.step = 2) (L : Lead c.dg c.seat) :
    Goal t (.inr c) F := by
  have e : t.act c.dg = none := by
    rcases e : t.act c.dg with _ | a
    · rfl
    · obtain ⟨h1, h2, -, h4, -⟩ := I.act _ a e
      exact absurd ⟨a.1, h1, h4.uniq L, h2⟩ o.fresh
  let A (τ : ℕ) : Prop := t.b.Last c → ¬ t.b.True c τ
  refine step_send I o H (fun _ => holds_low o (by omega) _) (fun _ h => by have := h.1; omega) (some (c, A, t.b.Last c)) (vec c A)
    (fun δ u => nth_add_flat o.1 u A δ) (fun δ u la => ideal_add k ⟨rfl, rfl⟩ (fun τ h => h la) u) (fun δ => ?_) (fun δ => ?_) ?_
    (fun _ => rfl) (fun h => by omega)
  · rw [if_pos L]
    exact ⟨rfl, fun v => o.1.shown k _ _ fun n => ⟨add_zero _, fun h => by
      rw [Pi.add_apply, Prod.snd_add, vec_off fun h' => h h'.1, add_zero]⟩⟩
  · rw [ns_none e]; rfl
  · rintro _ ⟨⟩
    refine ⟨.inl rfl, rfl, k, L, fun τ _ => ?_, id⟩
    by_cases la : t.b.Last c
    · by_cases tr : t.b.True c τ
      exacts [.inr ⟨tr, I.whole_first o k la⟩, .inl fun _ => tr]
    · exact .inl fun h => absurd h la
theorem step_last (I : Inv l t) (o : Ok l (.inr c)) (H : After l (.inr c) F) {y} (e : t.act c.dg = some y) (la : t.b.Last c)
    (hA : ∀ τ, y.2.1 τ → ¬ t.b.True c τ) : Goal t (.inr c) F := by
  obtain ⟨h1, h2, h3, h4, -, h6, -⟩ := I.act _ y e
  have st := ((o.2.2.1 _ _ h1).same h2).2
  have k : stage c.step = 2 := st ▸ h3
  have nl : ¬ Lead c.dg c.seat := fun L => o.fresh ⟨y.1, h1, h4.uniq L, h2⟩
  have sh (δ) : t.sh δ c.dg = vec y.1 y.2.1 δ := by rw [St.sh, e]; rfl
  refine step_send I o H (fun _ => holds_low o (by omega) _) (fun _ h => by have := h.1; omega) (some (y.1, y.2.1, True)) (vec y.1 y.2.1)
    (fun δ u => nth_add_flat (I.good.formed h1) u _ δ) (fun δ u _ => ideal_add k ⟨h2, st⟩ hA u) (fun δ => ?_) (fun δ => ?_) ?_
    (fun _ => rfl) (fun h => by omega)
  · rw [if_neg nl, if_pos la, sh]; exact ⟨rfl, rfl⟩
  · rw [if_pos la]; exact if_pos trivial
  · rintro _ ⟨⟩; exact ⟨.inr h1, h2, h3, h4, h6, fun _ => la⟩
end MoulinHelped.Adaptive.Brief.Hid
