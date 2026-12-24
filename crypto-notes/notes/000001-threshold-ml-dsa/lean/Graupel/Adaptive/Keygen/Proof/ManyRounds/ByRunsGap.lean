import Graupel.Adaptive.Keygen.Proof.ManyRounds.ByRunsStrict
/-! # The guess among runs: the test on the last echo matters only at a guessed tag -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds.ByRuns
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Moulin.Engine (Crs Echo)
open Net (Seat Base Far World string)
open Rounds (Joint Nonces Tag Calm bottom)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {T N n Q : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {h : Seat N} {α : Type}
  {shown : J.KeyName → Prop}

/-! ## Guesses -/
def hit (Y : Sheet J) (g : Tag J × Key) : ℝ≥0∞ := (Y (.inr g.1)).elim (1 / 2 ^ 256) fun v : Key => ind (v = g.2)
def hits (L : List (Tag J × Key)) (Y : Sheet J) : ℝ≥0∞ := (L.map (hit Y)).sum
theorem hits_even (L : List (Tag J × Key)) (z) (Y : Sheet J) (e : Y z = none) :
    mean (laws (Wire.Cell.law J.late) (fun _ : Tag J => unif Key) z) (fun v => hits L (update Y z (some v))) = hits L Y := by
  induction L with
  | nil => exact mean_const ..
  | cons g L ih =>
    simp only [hits, List.map_cons, List.sum_cons] at ih ⊢
    rw [mean_add, ih]
    congr 1
    by_cases q : Sum.inr g.1 = z
    · subst q
      simp only [hit, update_self, e, Option.elim_some, Option.elim_none]
      exact (mean_ind_eq (unif Key) g.2).trans ((unif_apply _).trans (by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div]; norm_num))
    · simp only [hit, update_of_ne q, mean_const]
theorem truly_risk (L) (x) (u : Low T J F) : mean (truly T J loads F Q x u) (fun r => hits L r.2.2.1) ≤ hits L u.2.1 :=
  under_risk (w := fun s : Sheet J × Tosses.State (J.plan ∅) => hits L s.1) (both_risk _ _ _ fun z Y e => (hits_even L z Y e).le) _ x u
theorem truly_keeps {z v} (x) (u : Low T J F) (e : u.2.1 z = some v) : ∀ r ∈ (truly T J loads F Q x u).support, r.2.2.1 z = some v :=
  under_inv (I := fun s : Sheet J × Tosses.State (J.plan ∅) => s.1 z = some v) (fun x s e r m =>
    (both_step _ _ x s r m z).elim (·.trans e) fun f => nomatch f.2.symm.trans e) _ x u e
def Missing (j : Seat N) (i : ℕ) (u : Desk J) (y : Net.Run N × Seat N) : Prop :=
  (u.front.world.runs j)[i]? = some y.1 ∧ j.party ∉ u.fallen ∧ y.2 ≠ j ∧ y.2.party ∉ u.fallen ∧ ¬ Made u.front y.2 y.1.dg
def spot (j : Seat N) (i : ℕ) (u : Desk J) (y : Net.Run N × Seat N) : Tag J :=
  (((u.front.lines j i).names y.2.party, min j y.2, max j y.2), .final, y.2, j, y.1.dg, [])
def guessed : Move T J F → Desk J → List (Tag J × Key)
  | .pass j i t, u => if e : ∃ y, Missing j i u y then [(spot j i u e.choose, t e.choose.2)] else []
  | _, _ => []
def isPass : Move T J F → Bool | .pass .. => true | _ => false
variable (n) (s : Crs (Base N))
/-- The game with the test, which records the guesses. -/
def noting (x : Move T J F) (u : List (Tag J × Key) × Desk J) := (fun r => (r.1, guessed x u.2 ++ u.1, r.2)) <$> agreeing T n F s x u.2
abbrev Verdict (T : ℕ) (J : Joint N) (F : Primitives E) (α : Type) := α → Halls (N := N) (Stage T J F) → Rounds.Table' J → ℝ≥0∞
variable (loads Q) (φ : Verdict T J F α) (b : ℝ≥0∞)
/-- The verdict φ and b times the chance of the recorded guesses. -/
def worth (X : Prog (Move T J F) (Move.Ans T J F) α) (L : List (Tag J × Key)) (u : Desk J) (y : Low T J F) : ℝ≥0∞ :=
  mean (lawWith (under (truly T J loads F Q) (noting n s)) X ((L, u), y)) fun r => φ r.1 r.2.2.1 (fun z => r.2.2.2.1 (.inl z)) + b * hits r.2.1.1 r.2.2.2.1
def loose (X : Prog (Move T J F) (Move.Ans T J F) α) (u : Desk J) (y : Low T J F) : ℝ≥0∞ :=
  mean (lawWith (under (truly T J loads F Q) (ownMoves T J F n s)) X (u, y)) fun r => φ r.1 r.2.2.1 fun z => r.2.2.2.1 (.inl z)
variable {loads Q n s φ b}
theorem worth_ask (x k L u y) : worth n Q loads s φ b (.ask x k) L u y = mean (lawWith (truly T J loads F Q) (agreeing T n F s x u) y) fun r =>
    worth n Q loads s φ b (k r.1.1) (guessed x u ++ L) r.1.2 r.2 := by
  refine (mean_bind ..).trans ?_
  simp only [under, noting, lawWith_map, mean_map]
  rfl
theorem loose_ask (x k u y) : loose n Q loads s φ (.ask x k) u y = mean (lawWith (truly T J loads F Q) (ownMoves T J F n s x u) y) fun r =>
    loose n Q loads s φ (k r.1.1) r.1.2 r.2 := by
  refine (mean_bind ..).trans ?_
  simp only [under, mean_map]
  rfl
theorem worth_early (X L u v) (Y : Sheet J) (z) (t : Tag J) (e : Y (.inr t) = none) : worth n Q loads s φ b X L u (v, Y, z) =
    mean (unif Key) fun x => worth n Q loads s φ b X L u (v, update Y (.inr t) (some x), z) :=
  (((early_both (laws (Wire.Cell.law J.late) fun _ : Tag J => unif Key) (Tosses.host (P := J.plan ∅) true) (.inr t)).under
    (below T J loads F Q)).under (noting n s)).law X
    (fun r => φ r.1 r.2.2.1 (fun z => r.2.2.2.1 (.inl z)) + b * hits r.2.1.1 r.2.2.2.1) (fun a y c => by
    dsimp only
    rw [mean_add, mean_mul, hits_even _ _ _ c]
    refine congrArg (· + _) ((mean_const ..).symm.trans (congrArg _ (funext fun x => congrArg _ (funext fun z => ?_))))
    exact (update_of_ne Sum.inl_ne_inr ..).symm) ((L, u), v, Y, z) e
def IsTag : Asked T J F → Prop | .inr (.inl (.inr _)) => True | _ => False
theorem truly_tag (t : Tag J) (v) (Y : Sheet J) (z) : truly T J loads F Q (.inr (.inl (.inr t))) (v, Y, z) =
    (Rounds.ground J (.inr t) Y).map fun r => (r.1, v, r.2, z) := by
  simp only [under, below, lawWith_map, lawWith_call, Keygen.Links.both, PMF.map_comp]; rfl
theorem worth_touch {β : Type} {p : Prog _ _ β} (e : Calm (IsTag (T := T) (J := J) (F := F)) (fun _ => True) p) (X L u y) :
    mean (lawWith (truly T J loads F Q) p y) (fun r => worth n Q loads s φ b X L u r.2) = worth n Q loads s φ b X L u y := by
  induction p generalizing y with
  | ret a => exact mean_pure ..
  | draw l k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b (e b) y)).trans (mean_const ..))
  | ask x k ih =>
    refine (mean_bind ..).trans ((mean_congr _ fun r _ => ih r.1 (e.2 _) r.2).trans ?_)
    obtain ⟨v, Y, z⟩ := y
    rcases x with _ | (_ | t) | _ <;> try exact e.1.elim
    rw [truly_tag, mean_map]
    rcases q : Y (.inr t) with _ | x
    · rw [Rounds.ground, ro_none _ q, mean_map]; exact (worth_early _ _ _ _ _ _ t q).symm
    · rw [Rounds.ground, ro_some _ q, mean_pure]
theorem one_le_worth (X : Prog (Move T J F) (Move.Ans T J F) α) {L u} {y : Low T J F} {g} (m : g ∈ L) (e : y.2.1 (.inr g.1) = some g.2) :
    1 ≤ worth n Q loads s φ 1 X L u y := by
  refine (mean_const _ 1).ge.trans (mean_mono _ fun r q => ?_)
  obtain ⟨a, b⟩ := lawWith_inv (Inv := fun r : (List (Tag J × Key) × Desk J) × Low T J F =>
    g ∈ r.1.1 ∧ r.2.2.1 (.inr g.1) = some g.2) (fun x u i r q => ⟨by
      obtain ⟨_, q', rfl⟩ := (PMF.mem_support_map_iff ..).1 q
      obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 q'
      exact List.mem_append_right _ i.1,
    under_inv (I := fun y : Low T J F => y.2.1 (.inr g.1) = some g.2) truly_keeps _ x u i.2 r q⟩) X ⟨m, e⟩ r q
  refine le_add_left (le_trans ?_ ((List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem a)).trans_eq (one_mul _).symm))
  rw [hit, b]; exact (ind_pos rfl).ge
theorem each_post {Q σ β : Type} {R : Q → Type} {g : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R β} {P : Fin n → β → σ → Prop}
    (post : ∀ i u, ∀ r ∈ (lawWith g (f i) u).support, P i r.1 r.2) (keep : ∀ i a x u, P i a u → ∀ r ∈ (g x u).support, P i a r.2) (u) :
    ∀ r ∈ (lawWith g (each n f) u).support, ∀ i, P i (r.1 i) r.2 := by
  induction n generalizing u with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro r m i
    obtain ⟨a, m₁, m₂⟩ := mem_lawWith_seq.1 m
    obtain ⟨b, m₃, m₄⟩ := mem_lawWith_seq.1 m₂
    rw [mem_lawWith_pure.1 m₄]
    refine Fin.cases ?_ (fun i => ?_) i
    · exact lawWith_inv (keep 0 a.1) _ (post 0 u a m₁) b m₃
    · exact ih (fun i => post i.succ) (fun i => keep i.succ) _ b m₃ i
theorem tested_post {C l j e d x t} {k : Seat N} (ne : k ≠ j) (live : k.party ∉ C) (u : Low T J F) :
    ∀ r ∈ (lawWith (truly T J loads F Q) (Rounds.tested (own T J F s).tag C l j e d x t) u).support, r.1 →
      r.2.2.1 (.inr ((l.names k.party, min j k, max j k), e, k, j, d, x k)) = some (t k) := fun r m ok => by
  obtain ⟨y, m', rfl⟩ := mem_lawWith_map.1 m
  refine each_post (P := fun (i : Seat N) (a : Prop) (y : Low T J F) => i ≠ j ∧ i.party ∉ C → a →
    y.2.1 (.inr ((l.names i.party, min j i, max j i), e, i, j, d, x i)) = some (t i)) (fun i ⟨v, Y, z⟩ r m q a => ?_)
    (fun i a x u p r m q b => truly_keeps x u (p q b) r m) u y m' k ⟨ne, live⟩ (ok k)
  rw [if_pos q] at m
  obtain ⟨w, m₂, rfl⟩ := mem_lawWith_map.1 m
  erw [lawWith_call, truly_tag] at m₂
  obtain ⟨w, m₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₂
  dsimp only at a ⊢
  rw [(mem_ro _ m₃).1, update_self, a]

/-! ## The two games differ by the recorded guesses at most -/
theorem near_both (one : ∀ f v t, φ f v t ≤ 1) (X : Prog (Move T J F) (Move.Ans T J F) α) (L u y) :
    loose n Q loads s φ X u y ≤ worth n Q loads s φ 0 X L u y + worth n Q loads s (fun _ _ _ => 0) 1 X L u y ∧
    worth n Q loads s φ 0 X L u y ≤ loose n Q loads s φ X u y + worth n Q loads s (fun _ _ _ => 0) 1 X L u y := by
  induction X generalizing L u y with
  | ret a =>
    have e : worth n Q loads s φ 0 (.ret a) L u y = loose n Q loads s φ (.ret a) u y :=
      (mean_pure ..).trans (((congrArg _ (zero_mul _)).trans (add_zero _)).trans (mean_pure ..).symm)
    exact ⟨e.ge.trans le_self_add, e.le.trans le_self_add⟩
  | draw l k ih =>
    have a {ψ : Verdict T J F α} {c} : worth n Q loads s ψ c (.draw l k) L u y = mean l fun x => worth n Q loads s ψ c (k x) L u y := mean_bind ..
    have c : loose n Q loads s φ (.draw l k) u y = mean l fun x => loose n Q loads s φ (k x) u y := mean_bind ..
    rw [a, a, c, ← mean_add, ← mean_add]
    exact ⟨mean_mono _ fun x _ => (ih x L u y).1, mean_mono _ fun x _ => (ih x L u y).2⟩
  | ask x k ih =>
    rw [worth_ask, worth_ask, loose_ask]
    by_cases same : agreeing T n F s x u = ownMoves T J F n s x u
    · rw [same, ← mean_add, ← mean_add]
      exact ⟨mean_mono _ fun r _ => (ih _ _ _ _).1, mean_mono _ fun r _ => (ih _ _ _ _).2⟩
    rcases x with _ | _ | ⟨j, i, t⟩ | _ <;> try exact (same rfl).elim
    have no : ¬ Agreed u j i := fun q => same (if_pos q)
    have right : agreeing T n F s (.pass j i t) u = pure (false, u) := if_neg no
    rw [right] at same ⊢
    simp only [lawWith_pure, mean_pure]
    simp only [ownMoves, moves] at same ⊢
    rcases run : (u.front.world.runs j)[i]? with _ | a
    · rw [run] at same; exact (same rfl).elim
    rcases kept : a.kept with _ | e
    · simp only [run, kept, Option.bind_some, Option.bind_none, Option.elim_none] at same; exact (same trivial).elim
    rcases q : (u.front.lines j i).nonces with _ | ns
    · simp only [run, kept, q, Option.bind_some, Option.map_none, Option.elim_none] at same; exact (same trivial).elim
    simp only [run, kept, q, Option.bind_some, Option.map_some, Option.elim_some] at same ⊢
    split_ifs at same ⊢ with l
    · exact (same rfl).elim
    have some : ∃ y, Missing j i u y := by
      by_contra z
      exact no fun a' r k ne live => by_contra fun w => z ⟨(a', k), r, fun f => l (.inl f), ne, live, w⟩
    obtain ⟨p₁, -, p₂, p₃, -⟩ := some.choose_spec
    have tag : Calm (IsTag (T := T) (J := J) (F := F)) (fun _ => True)
        (Rounds.tested (own T J F s).tag u.fallen (u.front.lines j i) j .final a.dg (fun _ => []) t) :=
      .map (.each fun _ => .ite ⟨trivial, fun _ => trivial⟩ trivial) fun _ => trivial
    rw [mean_lawWith_seq, ← worth_touch tag, ← worth_touch (φ := fun _ _ _ => 0) tag, ← mean_add, ← mean_add]
    have met (r) (m : r ∈ (lawWith (truly T J loads F Q) (Rounds.tested (own T J F s).tag u.fallen (u.front.lines j i) j .final a.dg (fun _ => []) t) y).support)
        (ok : r.1) : 1 ≤ worth n Q loads s (fun _ _ _ => 0) 1 (k false) (guessed (.pass j i t : Move T J F) u ++ L) u r.2 := by
      refine one_le_worth _ (g := (spot j i u some.choose, t some.choose.2))
        (List.mem_append_left _ (by rw [guessed, dif_pos some]; exact List.mem_singleton_self _)) ?_
      rw [spot, ← Option.some.inj (run.symm.trans p₁)]
      exact tested_post p₂ p₃ _ r m ok
    refine ⟨mean_mono _ fun r m => ?_, mean_mono _ fun r m => ?_⟩ <;> split_ifs with ok
    · exact le_add_left ((mean_le_one _ fun _ => mean_le_one _ fun _ => one ..).trans (met r m ok))
    · exact (mean_pure ..).trans_le (ih false _ u r.2).1
    · exact le_add_left ((mean_le_one _ fun _ => by rw [zero_mul, add_zero]; exact one ..).trans (met r m ok))
    · exact le_trans (by exact (ih false _ u r.2).2) (add_le_add_left (Eq.ge (mean_pure ..)) _)

/-! ## The recorded guesses seldom meet their cells, and the cap is not read -/
theorem guessed_le (x : Move T J F) {u} {y : Low T J F} (ok : Sane n h shown u y) : hits (guessed x u) y.2.1 ≤ (isPass x).toNat / 2 ^ 256 := by
  rcases x with _ | _ | ⟨j, i, t⟩ | _ <;> try exact zero_le
  rw [guessed]
  split_ifs with e
  swap
  · exact zero_le
  obtain ⟨-, a, ne, b, d⟩ := e.choose_spec
  have blank : y.2.1 (.inr (spot j i u e.choose)) = none := by_contra fun q => (ok.only _ q rfl).elim b (·.elim a (·.elim d (ok.plain j i _ ne b)))
  simp [hits, hit, blank, isPass]
variable {s : Crs (Far N h)}
theorem gap_le (big : n ≤ Q) (X : Prog (Move T J F) (Move.Ans T J F) α) {M L u} {y : Low T J F} (fair : Discreet T J F shown u.fallen X) (few : Law.Calls isPass X M)
    (ok : Sane n h shown u y) : worth n Q loads (string s) (fun _ _ _ => 0) 1 X L u y ≤ hits L y.2.1 + M / 2 ^ 256 := by
  induction X generalizing M L u y with
  | ret a => exact (mean_pure ..).trans_le (by rw [zero_add, one_mul]; exact le_self_add)
  | draw l k ih => exact (mean_bind ..).trans_le (mean_le _ fun b m => ih b (fair b) (few b m) ok)
  | ask x k ih =>
    have step := (strict_step (loads := loads) s big x ok fair.1).2
    rw [worth_ask]
    refine (mean_mono _ fun r m => ih r.1.1 ((step r m).2 ▸ fair.2 _) (few.2 _) (step r m).1).trans ?_
    rw [mean_add_const]
    refine (add_le_add_left (NetBack.mean_risk _ (fun y : Low T J F => hits (guessed x u ++ L) y.2.1) (truly_risk _) _ y) _).trans ?_
    rw [hits, List.map_append, List.sum_append, add_comm (List.sum _), add_assoc]
    refine add_le_add_right ((add_le_add_left (guessed_le x ok) _).trans_eq ?_) _
    rw [← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_cancel' few.1]
theorem cap_eq (big : n ≤ Q) (X : Prog (Move T J F) (Move.Ans T J F) α) {L u} {y : Low T J F} (fair : Discreet T J F shown u.fallen X) (ok : Sane n h shown u y) :
    worth n Q loads (string s) φ b X L u y = worth n n loads (string s) φ b X L u y := by
  induction X generalizing L u y with
  | ret a => rfl
  | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun x _ => ih x (fair x) ok).trans (mean_bind ..).symm)
  | ask x k ih =>
    have step := strict_step (loads := loads) s big x ok fair.1
    rw [worth_ask, worth_ask, ← step.1]
    exact mean_congr _ fun r m => ih r.1.1 ((step.2 r m).2 ▸ fair.2 _) (step.2 r m).1
end Graupel.Adaptive.Keygen.ManyRounds.ByRuns
