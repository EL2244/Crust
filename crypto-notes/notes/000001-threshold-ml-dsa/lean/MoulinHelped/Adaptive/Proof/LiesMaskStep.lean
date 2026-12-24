import MoulinHelped.Adaptive.Proof.LiesMaskBase
/-! # The box with uniform masks, beside the keys on which no MAC has missed -/
open MoulinMajority MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar.Mask
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief
open scoped ENNReal
variable {G : Setup} {l : Trail G} {b : Brief.Box G} {g : Ghost} {t : Truth G} {c : Call G} {τ : ℕ} {ok : (ℕ → Keys) → Prop} {fl : Bool}

/-- At a call that closes a round, the masks can be drawn again exactly when no MAC misses. -/
theorem fine_iff (T : Facts l b g) (K : Kept l b t) (o : Ok l (.inr c)) (hold : c.holds (b.last c)) (last : b.Last c) (nt : ¬ Tried t c)
    (ν : Noise G) : Fine (g.fix c.no) c b (keys (base ν c.no)) ↔ ¬ Slips (veiled b g ν) t c := by
  have w (k : 0 < stage c.step) := whole_prev T.good o T.marked last k
  refine ⟨fun fine ⟨τ, hτ, h⟩ => ?_, fun h => by_contra fun nf => h ?_⟩
  · have n : 0 < #c.dg.task.signers := card_pos.2 ⟨_, (mem_sdiff.1 o.1.seat.1).1⟩
    rcases h with ⟨k, f, z⟩ | ⟨k, f, z⟩
    · obtain ⟨φ, e, -⟩ := fixed2 T o hτ (w (by omega)) k
      have tr := (falseW_iff T.good K o (w (by omega)) (by omega)).1 f
      refine (fine τ 1).2 ⟨hτ, by simp [Call.start, k], by simp [Call.start, Call.size, k, n], by simp only [Brief.Bare, k]; exact fun B => tr B.1⟩ ?_
      rw [gap_snd T o hτ, e] at z
      simp only [multK, k, e]; exact z
    · obtain ⟨φ, e, -⟩ := fixed3 T o hτ (w (by omega)) k
      have tr := (falseV_iff T.good K o (w (by omega)) k).1 f
      refine (fine τ 1).1 ⟨hτ, by simp [Call.start, k], by simp [Call.start, Call.size, k],
        by simp only [Brief.Bare, k]; exact fun B => tr ⟨B.2.1, B.2.2.2⟩⟩ ?_
      rw [gap_fst T o hτ, e] at z
      simp only [multK, k, e]; exact z
  · obtain ⟨-, -, τ, hτ, ⟨k, tr, z⟩ | ⟨k, h⟩⟩ := Queue.cheats_of T o hold last ν nf
    · exact ⟨τ, hτ, .inl ⟨k, (falseW_iff T.good K o (w (by omega)) (by omega)).2 tr, z⟩⟩
    · rcases h with tr | ⟨z, f⟩
      · exact absurd ⟨k, τ, hτ, (falseW_iff T.good K o (w (by omega)) (by omega)).2 tr⟩ nt
      · exact ⟨τ, hτ, .inr ⟨k, (falseV_iff T.good K o (w (by omega)) k).2 f, z⟩⟩

abbrev Shade (G : Setup) := Seen G × Ghost × ((ℕ → Keys) → Prop)
def shade : Hosts G (Shade G)
  | .inl no, z => (boxI (.inl no) z.1.1).map fun r => (r.1, (r.2, z.1.2), z.2.1.opens no, z.2.2)
  | .inr c, z => let b := z.1.1; let t := z.1.2.1
    if c.holds (b.last c) then (unif Flat).map fun u => let v := ideal c b (nth u); let r := b.sends c (nth u) v
      (r.1, (r.2, learn t (.inr c), z.1.2.2 || decide (Tried t c)),
        if b.Last c then (z.2.1.after c b v, fun κ => z.2.2 κ ∧ Fine (z.2.1.fix c.no) c b (κ c.no)) else z.2)
    else pure (none, (b, learn t (.inr c), z.1.2.2), z.2)
theorem shade_fail (h : ¬ c.holds (b.last c)) : shade (.inr c) ((b, t, fl), g, ok) = pure (none, (b, learn t (.inr c), fl), g, ok) := if_neg h
theorem shade_early (h : c.holds (b.last c)) (last : ¬ b.Last c) : shade (.inr c) ((b, t, fl), g, ok) = (unif Flat).map fun u =>
    ((b.sends c (nth u) (ideal c b (nth u))).1, ((b.sends c (nth u) (ideal c b (nth u))).2, learn t (.inr c), fl || decide (Tried t c)), g, ok) :=
  (if_pos h).trans (by simp only [if_neg last])
theorem shade_last (h : c.holds (b.last c)) (last : b.Last c) : shade (.inr c) ((b, t, fl), g, ok) = (unif Flat).map fun u =>
    ((b.sends c (nth u) (ideal c b (nth u))).1, ((b.sends c (nth u) (ideal c b (nth u))).2, learn t (.inr c), fl || decide (Tried t c)),
      g.after c b (ideal c b (nth u)), fun κ => ok κ ∧ Fine (g.fix c.no) c b (κ c.no)) :=
  (if_pos h).trans (by simp only [if_pos last])
theorem shade_mean (x : Brief.Ask G) (z : Shade G) (F : Option Vals × Seen G → ℝ≥0∞) :
    avg (shade x z) (fun r => F (r.1, r.2.1)) = avg (watch boxI Passes x z.1) F := by
  obtain ⟨⟨b, t, fl⟩, g, ok⟩ := z
  rcases x with no | c
  · simp only [shade, watch, Brief.lazy, Up.mean_map, show Passes b t (.inl no) = False from rfl, decide_false, Bool.or_false, learn]
  by_cases h : c.holds (b.last c)
  · have e : boxI (.inr c) b = (unif Flat).map fun u => b.sends c (nth u) (ideal c b (nth u)) := if_pos h
    have p : decide (Passes b t (.inr c)) = decide (Tried t c) := decide_eq_decide.2 (and_iff_right h)
    rw [watch, e, p]
    by_cases last : b.Last c
    · simp only [shade_last h last, Up.mean_map]
    · simp only [shade_early h last, Up.mean_map]
  · have e : boxI (.inr c) b = pure (none, b) := if_neg h
    have p : decide (Passes b t (.inr c)) = false := decide_eq_false fun z => h z.1
    rw [watch, e, p, shade_fail h]
    simp only [Up.mean_map, Up.mean_pure', Bool.or_false]
def okAt (ok : (ℕ → Keys) → Prop) (ν : Noise G) : Prop := ok fun i => keys (base ν i)
/-- The test reads the keys of batches that have opened alone. -/
def Free (l : Trail G) (ok : (ℕ → Keys) → Prop) : Prop := ∀ κ κ', (∀ no, (∃ y, (.inl no, y) ∈ l) → κ no = κ' no) → (ok κ ↔ ok κ')
omit [Bad] in
theorem Free.cons (h : Free l ok) (e) : Free (e :: l) ok := fun κ κ' a => h κ κ' fun no ⟨y, m⟩ => a no ⟨y, List.mem_cons_of_mem _ m⟩
def risk (G : Setup) (ok : (ℕ → Keys) → Prop) : ℝ≥0∞ := avg (unif (Noise G)) fun ν => if okAt ok ν then 0 else 1
def start : Ghost := ⟨fun _ _ _ => (none, none), fun _ _ => 0, ∅, ∅⟩
structure Inv (l : Trail G) (z : Shade G) : Prop where
  facts : Facts l z.1.1 z.2.1
  kept : Kept l z.1.1 z.1.2.1
  free : Free l z.2.2
  room : z.1.2.2 = false → risk G z.2.2 + budget G z.2.1 ≤ budget G start
theorem holds_low (o : Ok l (.inr c)) (k : stage c.step < 3) (v : Vals) : c.holds v := by rw [o.1.holds, if_pos k]; trivial

theorem keep {z : Shade G} (I : Inv l z) {x} (o : Ok l x) : ∀ r ∈ (shade x z).support, Fits x r.1 ∧ Inv ((x, r.1.isSome) :: l) r.2 := by
  obtain ⟨⟨b, t, fl⟩, g, ok⟩ := z
  obtain ⟨T, K, F, room⟩ := I
  dsimp only at T K F room
  intro r hr
  rcases x with no | c
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact ⟨rfl, T.opens o _, K.opens _, F.cons _, room⟩
  by_cases hold : c.holds (b.last c)
  swap
  · rw [shade_fail hold] at hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨fun k => absurd (holds_low o k _) hold, T.still o T.marked.quiet rfl nofun, K.still T.marked o rfl nofun, F.cons _, room⟩
  by_cases last : b.Last c
  swap
  · rw [shade_early hold last] at hr
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨fun _ => rfl, T.still o (T.marked.sends (nth u) _) (if_neg last) fun _ => last, K.still T.marked o (if_neg last) fun _ => last, F.cons _,
      fun e => room (Bool.or_eq_false_iff.1 e).1⟩
  rw [shade_last hold last] at hr
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine ⟨fun _ => rfl, T.last o last _ _, K.last T.good o last _ _, fun κ κ' a => and_congr (F.cons _ κ κ' a) ?_, fun e => ?_⟩
  · rw [a c.no (o.2.1.imp fun _ => List.mem_cons_of_mem _)]
  obtain ⟨e1, e2⟩ := Bool.or_eq_false_iff.1 e
  have rare := T.rare o last fun k τ hτ => by_contra fun n => of_decide_eq_false e2
    ⟨k, τ, hτ, (falseW_iff T.good K o (whole_prev T.good o T.marked last (by omega)) (by omega)).2 n⟩
  refine le_trans ?_ ((add_le_add_right (budget_after T o (ideal c b (nth u))) _).trans (room e1))
  rw [add_comm (budget G _), ← add_assoc]
  refine add_le_add_left (le_trans ?_ (add_le_add_right rare _)) _
  rw [risk, risk, ← Up.mean_add]
  refine Up.mean_mono _ fun ν _ => ?_
  by_cases h1 : okAt ok ν
  · by_cases h2 : Fine (g.fix c.no) c b (keys (base ν c.no))
    · rw [if_pos (show okAt (fun κ => ok κ ∧ Fine (g.fix c.no) c b (κ c.no)) ν from ⟨h1, h2⟩)]; exact zero_le
    · rw [if_neg h2]; exact le_trans (by split_ifs; exacts [zero_le, le_rfl]) le_add_self
  · rw [if_neg h1]; exact le_trans (by split_ifs; exacts [zero_le, le_rfl]) le_self_add

theorem keys_x (T : Facts l b g) {i} (h : ∃ y, (.inl i, y) ∈ l) (u : Vals) : keys (g.x i u) = keys u := by
  rcases T.form i with ⟨-, e⟩ | ⟨x, r, -, -, e⟩
  · rw [e h]; rfl
  · rw [e, keys_adj]
theorem ok_spread (T : Facts l b g) (F : Free l ok) (no n f) (ν : Noise G) : ok (fun i => keys (spread g.x no n f ν i)) ↔ okAt ok ν :=
  F _ _ fun i h => by
    unfold spread
    by_cases e : i = no
    · subst e; rw [update_self, keys_adj]
    · rw [update_of_ne e, keys_x T h]

/-- One call, on the keys that have seen no miss. -/
theorem step (T : Facts l b g) (K : Kept l b t) (fr : Free l ok) {x} (o : Ok l x) (F : Option Vals × Brief.Box G → ℝ≥0∞) :
    avg (unif (Noise G)) (fun ν => if ¬ okAt ok ν ∨ Breaks (veiled b g ν) t x then 0 else avg (boxR x (veiled b g ν)) F) =
      avg (shade x ((b, t, false), g, ok)) fun r => avg (unif (Noise G)) fun ν =>
        if r.2.1.2.2 = true ∨ ¬ okAt r.2.2.2 ν then 0 else F (r.1, veiled r.2.1.1 r.2.2.1 ν) := by
  rcases x with no | c
  · simp only [shade, Brief.lazy, Up.mean_map, show ∀ s, Breaks s t (.inl no) = False from fun _ => rfl, or_false, Bool.false_eq_true, false_or]
    refine Eq.trans ?_ ((mean_open o.1 fun β => if ¬ ok (fun i => keys (β i)) then 0 else
      F (none, { b with guards := fun i => (g.opens no).x i (β i) })).trans (Up.mean_const ..).symm)
    refine Up.mean_congr _ fun ν _ => ?_
    have e (u : Brief.Guards) : ok (fun i => keys (update (base ν) no (nth u) i)) ↔ okAt ok ν := fr _ _ fun i ⟨y, m⟩ => by
      rw [update_of_ne fun z : i = no => o.2 y (z ▸ m)]
    simp only [e]
    split_ifs
    · refine Up.mean_congr _ fun u _ => congrArg (fun y => F (none, { b with guards := y })) (funext fun i => ?_)
      by_cases e : i = no
      · subst e; simp [Ghost.opens]
      · simp [Ghost.opens, veiled, update_of_ne e]
    · exact (Up.mean_const ..).symm
  have br (ν : Noise G) : Breaks (veiled b g ν) t (.inr c) = (c.holds (b.last c) ∧ (b.Last c ∧ Slips (veiled b g ν) t c ∨ Tried t c)) := rfl
  by_cases hold : c.holds (b.last c)
  swap
  · have (ν : Noise G) : boxR (.inr c) (veiled b g ν) = pure (none, veiled b g ν) := if_neg hold
    rw [shade_fail hold]
    simp only [this, Up.mean_pure', br, hold, false_and, or_false, Bool.false_eq_true, false_or]
  by_cases tr : Tried t c
  · by_cases last : b.Last c <;> [rw [shade_last hold last]; rw [shade_early hold last]] <;>
      simp only [br, hold, tr, or_true, and_true, if_true, Up.mean_map, decide_true, Bool.or_true, true_or, Up.mean_const]
  have R (ν : Noise G) : boxR (.inr c) (veiled b g ν) = (unif Flat).map fun u => (veiled b g ν).sends c (nth u) (real c (veiled b g ν) (nth u)) :=
    if_pos hold
  by_cases last : b.Last c
  swap
  · rw [shade_early hold last]
    simp only [br, last, tr, false_and, or_false, and_false, Up.mean_map, R, decide_false, Bool.or_false, Bool.false_eq_true, false_or]
    rw [Up.mean_comm (unif Flat)]
    refine Up.mean_congr _ fun ν _ => ?_
    split_ifs
    · refine Up.mean_congr _ fun u _ => ?_
      rw [sends_early (b := veiled b g ν) last _ _ (ideal c b (nth u))]; rfl
    · exact (Up.mean_const ..).symm
  let Γ (v : Vals) (y : ℕ → Vals) := if ok (fun i => keys (y i)) then F ((b.sends c 0 v).1, { (b.sends c 0 v).2 with guards := y }) else 0
  have left (ν : Noise G) : (if ¬ okAt ok ν ∨ Breaks (veiled b g ν) t (.inr c) then 0 else avg (boxR (.inr c) (veiled b g ν)) F) =
      if Fine (g.fix c.no) c b (keys (base ν c.no)) then
        Γ (veilOn (g.fix c.no) c b (base ν c.no)) (spread g.x c.no #c.dg.task.signers (g.fix c.no) ν) else 0 := by
    simp only [br, hold, last, tr, true_and, or_false, Γ, ok_spread T fr, fine_iff T K o hold last tr]
    by_cases h1 : okAt ok ν <;> by_cases h2 : Slips (veiled b g ν) t c <;> simp only [h1, h2, not_true, not_false_iff, or_self, or_true,
      true_or, if_true, if_false]
    rw [R, Up.mean_map]
    refine (Up.mean_congr _ fun u _ => ?_).trans (Up.mean_const ..)
    rw [sends_last (b := veiled b g ν) last, show real c (veiled b g ν) (nth u) = _ from real_adj (T.ready o last) _ (congrFun (T.map o) _) _]
    unfold spread
    rw [← T.map o, update_eq_self]
    rfl
  simp only [left]
  rw [resend (T.ready o last) (T.lt o) g.x Γ]
  rw [shade_last hold last]
  simp only [Up.mean_map, tr, decide_false, Bool.or_false, Bool.false_eq_true, false_or]
  refine Up.mean_congr _ fun u _ => Up.mean_congr _ fun ν _ => ?_
  simp only [Γ, ok_spread T fr]
  rw [show okAt (fun κ => ok κ ∧ Fine (g.fix c.no) c b (κ c.no)) ν = (okAt ok ν ∧ Fine (g.fix c.no) c b (keys (base ν c.no))) from rfl]
  by_cases h1 : okAt ok ν <;> by_cases h2 : Fine (g.fix c.no) c b (keys (base ν c.no)) <;>
    simp only [h1, h2, not_true, not_false_iff, and_self, and_true, and_false, if_true, if_false]
  rw [sends_last last (nth u)]; rfl
end MoulinHelped.Adaptive.Liar.Mask
