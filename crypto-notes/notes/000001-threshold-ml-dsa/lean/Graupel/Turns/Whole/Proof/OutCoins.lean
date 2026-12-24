import Graupel.Proof.Top.OutCoins
import Graupel.Turns.Whole.Proof.OutHash
import Graupel.Turns.Whole.Proof.OutOwes
/-! # Graupel with tokens: coins and tokens are fresh draws unless a batch's string repeats -/
noncomputable section
namespace Graupel.Turns.Whole.Coins
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (serve_via leaves_then leaves_via serve_kept serve_map serve_then map_twice map_done map_then then_map
  then_assoc pure_then lazy_of_fixed)
open Graupel.Out (Slot leaves_fixed leaves_mono note freshen read_once shift left left_zero left_anti left_step avg_serve serve_onto)
open scoped ENNReal
variable {α β : Type} {E : Evaluator}

/-- The slot that a cell reads, if it is coins or a token. -/
def cellKey : Cell → Option Slot | .inl _ => none | .inr c => keySlot c.2
variable (F : Primitives E) (C : Finset Party)
theorem keyed_note (q : Secrets) (j x l) : Leaves (fun r => r.2 = l ∨ ∃ t ∈ keySlot x, r.2 = t :: l)
    ((keyed F C tabled q j x).serve (note cellKey) l) := by
  unfold keyed
  split_ifs
  · exact .inl rfl
  · intro v
    cases e : keySlot x with
    | none => exact .inl (by simp only [cellKey, e, Option.toList_none, List.nil_append])
    | some t => exact .inr ⟨t, rfl, by simp only [cellKey, e, Option.toList_some, List.singleton_append]⟩
theorem listing_note (q : Secrets) (x : Call E ⊕ Extra) (hl l) :
    Leaves (fun r => r.2 = l ∨ ∃ t ∈ callSlot x, r.2 = t :: l)
      ((listing F C cell tabled q x hl).serve (note cellKey) l) := by
  rw [listing, Proof.Text.serve_map]
  refine leaves_then (P := fun r => r.2 = l ∨ ∃ t ∈ callSlot x, r.2 = t :: l) ?_ fun _ h => h
  rcases x with (z | x | ⟨j, x⟩) | (z | x | ⟨j, x⟩ | ⟨j, x⟩)
  · exact fun _ => .inl (List.nil_append l)
  · exact .inl rfl
  · exact keyed_note F C q j (.inl x) l
  · exact fun _ => .inl (List.nil_append l)
  · exact .inl rfl
  · exact keyed_note F C q j (.inr x) l
  · simp only [routed]
    split_ifs
    exacts [.inl rfl, fun _ => .inl (List.nil_append l)]
/-- Code that reads slots of S, which the log lacks, leaves a log without repeats. -/
theorem uses_note {P : α → Prop} {p : Code E α} {S : Set Slot} (h : Uses p S P) (q : Secrets) (hl : Seen E) (l : List Slot)
    (d : ∀ t ∈ S, t ∉ l) (nd : l.Nodup) : Leaves (fun r => P r.1.1 ∧ r.2.Nodup ∧ ∀ t ∈ r.2, t ∈ l ∨ t ∈ S)
      ((p.serve (listing F C cell tabled q) hl).serve (note cellKey) l) := by
  induction p generalizing S hl l with
  | ret a => exact ⟨h, nd, fun t m => .inl m⟩
  | draw q k ih => exact fun b => ih b (h b) hl l d nd
  | ask x k ih =>
    show Leaves _ (((listing F C cell tabled q x hl) >>= fun r => (k r.1).serve _ r.2).serve (note cellKey) l)
    rw [serve_then]
    refine leaves_bind (listing_note F C q x hl l) fun r e => ?_
    have sub : S \ {t | t ∈ callSlot x} ⊆ S := Set.sdiff_subset
    rcases e with e | ⟨t, m, e⟩
    · rw [e]
      exact leaves_mono (ih r.1.1 (h.2 _) _ _ (fun t m => d t (sub m)) nd) fun y hy => ⟨hy.1, hy.2.1, fun t m =>
        (hy.2.2 t m).imp id fun m => sub m⟩
    · rw [e]
      have tS := h.1 t m
      refine leaves_mono (ih r.1.1 (h.2 _) _ _ (fun t' m' => ?_) (List.nodup_cons.2 ⟨d t tS, nd⟩)) fun y hy =>
        ⟨hy.1, hy.2.1, fun t' m' => ?_⟩
      · intro h'
        rcases List.mem_cons.1 h' with e' | m''
        · exact m'.2 (e' ▸ m)
        · exact d t' m'.1 m''
      · rcases hy.2.2 t' m' with m'' | m''
        · rcases List.mem_cons.1 m'' with rfl | m''; exacts [.inr tS, .inl m'']
        · exact .inr (sub m'')

/-! ## Places that owe slots, across all parties -/
variable (Z : Sizes)
abbrev Place := Party × (ℕ ⊕ Digest)
def owes (g : Conf F Z) : Place → Slot → Prop
  | (i, .inl r) => runOwes ((g.state i : State E).run r)
  | (i, .inr d) => batchOwes ((g.state i : State E).batch d)
/-- No slot is owed twice or owed after it was read, and all strings lie in W, which has at most one string a block. -/
structure Good (W : Finset Seed) (g : Conf F Z) (l : List Slot) : Prop where
  single : ∀ π π' t, owes F Z g π t → owes F Z g π' t → π = π'
  unread : ∀ π t, owes F Z g π t → t ∉ l
  nodup : l.Nodup
  strings : ∀ t, (t ∈ l ∨ ∃ π, owes F Z g π t) → t.1 ∈ W
  few : W.card ≤ blocks F Z g.log
theorem good_after {W W' : Finset Seed} {g : Conf F Z} {l l' : List Slot} {i : Party} {r : ℕ} {x} {y : Output × State E}
    {New S : Set Slot} (good : Good F Z W g l) (new : ∀ t ∈ New, t ∉ l ∧ ∀ π, ¬ owes F Z g π t)
    (src : ∀ t ∈ S, t ∈ New ∨ runOwes ((g.state i : State E).run r) t) (sh : Shifts (g.state i) r New S y.2)
    (log : l'.Nodup ∧ ∀ t ∈ l', t ∈ l ∨ t ∈ S) (ws : W ⊆ W') (nw : ∀ t ∈ New, t.1 ∈ W')
    (few : W'.card ≤ blocks F Z (after F Z g i r x y).log) : Good F Z W' (after F Z g i r x y) l' := by
  obtain ⟨o, runs, batches, each⟩ := sh
  have at_i : ((after F Z g i r x y).state i : State E) = y.2 := update_self ..
  have at_j (j) (h : j ≠ i) : ((after F Z g i r x y).state j : State E) = g.state j := update_of_ne h ..
  have key := shift (D := fun π : Place => π = (i, .inl r) ∨ ∃ d, o = some d ∧ π = (i, .inr d))
    (O' := owes F Z (after F Z g i r x y)) (l' := l') good.single good.unread new
    (fun t m => (src t m).imp id fun h => ⟨_, .inl rfl, h⟩) (fun ⟨j, ℓ⟩ d => ?_) (fun π d t h => ?_)
    (fun π π' d d' t h h' => ?_) log.2
  · refine ⟨key.1, key.2.1, log.1, fun t m => ?_, few⟩
    rcases key.2.2 t m with n | ml | ⟨π, h⟩
    exacts [nw t n, ws (good.strings t (.inl ml)), ws (good.strings t (.inr ⟨π, h⟩))]
  · by_cases e : j = i
    · subst e
      funext t
      rcases ℓ with r' | d'
      · show runOwes (((after F Z g j r x y).state j : State E).run r') t = _
        rw [at_i, runs r' fun e => d (.inl (by rw [e]))]; rfl
      · show batchOwes (((after F Z g j r x y).state j : State E).batch d') t = _
        rw [at_i, batches d' fun e => d (.inr ⟨d', e, rfl⟩)]; rfl
    · funext t; rcases ℓ with r' | d' <;> simp only [owes, at_j j e]
  · have now : runOwes (y.2.run r) t ∨ batchOwes (o.bind y.2.batch) t := by
      rcases d with rfl | ⟨d, rfl, rfl⟩ <;> simp only [owes, at_i] at h
      exacts [.inl h, .inr h]
    refine ⟨((each t).1 now).1, ((each t).1 now).2.imp id fun m => ?_⟩
    rcases m with m | m
    · exact ⟨(i, .inl r), .inl rfl, m⟩
    · rcases o with _ | b
      exacts [m.elim, ⟨(i, .inr b), .inr ⟨b, rfl, rfl⟩, m⟩]
  · rcases d with rfl | ⟨d, rfl, rfl⟩ <;> rcases d' with rfl | ⟨d', e, rfl⟩ <;> simp only [owes, at_i] at h h'
    · rfl
    · subst e; exact ((each t).2 ⟨h, h'⟩).elim
    · exact ((each t).2 ⟨h', h⟩).elim
    · cases e; rfl

/-! ## The chance of a repeat -/
/-- The game's answers, with the list of slots that were read. -/
abbrev noting := Law.nest (listed F Z C cell tabled) (note cellKey)
def risk (s : (Conf F Z × Seen E) × List Slot) : ℝ≥0∞ :=
  if ∃ W, Good F Z W s.1.1 s.2 then left (blocks F Z s.1.1.log) else 1
theorem risk_le_one (s) : risk F Z s ≤ 1 := by
  unfold risk; split_ifs
  · exact (left_anti (Nat.zero_le _)).trans (left_zero.trans_le (ENNReal.inv_le_one.2 (one_le_pow₀ one_le_two)))
  · rfl
theorem blocks_after (g : Conf F Z) (i r x y) : blocks F Z (after F Z g i r x y).log =
    blocks F Z (g.log.add (.step i r x Output.refused [])) := by
  rcases x with (_ | _ | _ | _ | (_ | _ | _ | _)) | _ <;> rfl
theorem blocks_le (g : Conf F Z) (i r x y) : blocks F Z g.log ≤ blocks F Z (after F Z g i r x y).log :=
  Nat.le_add_left ..
theorem input_start {p : Secrets} {x t} (h : input Z p x = some (.start t)) : x = .inl (.other (.start t)) := by
  unfold input at h
  split at h <;> (try split_ifs at h) <;> cases h
  · rfl
  · exact (‹∀ t', Input.start t = .start t' → False› t rfl).elim
/-- Code that reads owed or new slots keeps the invariant. -/
theorem fine_good {W W' : Finset Seed} {g : Conf F Z} {l : List Slot} {i : Party} {r : ℕ} {New : Set Slot}
    {p : Code E (Output × State E)} (x) (hl : Seen E) (good : Good F Z W g l) (fine : Fine (g.state i) r New p)
    (new : ∀ t ∈ New, t.1 ∉ W ∧ t.1 ∈ W') (ws : W ⊆ W') (few : ∀ y, W'.card ≤ blocks F Z (after F Z g i r x y).log) :
    Leaves (fun y => Good F Z W' (after F Z g i r x y.1.1) y.2)
      ((p.serve (listing F C cell tabled (g.state i : State E).secrets) hl).serve (note cellKey) l) := by
  obtain ⟨S, src, uses⟩ := fine
  have fresh (t) (m : t ∈ New) : t ∉ l ∧ ∀ π, ¬ owes F Z g π t :=
    ⟨fun h => (new t m).1 (good.strings t (.inl h)), fun π h => (new t m).1 (good.strings t (.inr ⟨π, h⟩))⟩
  exact leaves_mono (uses_note F C uses _ hl l (fun t m => (src t m).elim (fun n => (fresh t n).1) (good.unread (i, .inl r) t))
    good.nodup) fun y h => good_after F Z good fresh src h.1 h.2 ws (fun t m => (new t m).2) (few _)
theorem risk_falls (g) (x : Move (scheme F Z)) (s) :
    avg (fixed g (noting F C Z x s)) (fun r => risk F Z r.2) ≤ risk F Z s := by
  by_cases good : ∃ W, Good F Z W s.1.1 s.2
  swap; rw [risk, if_neg good]; exact Hyb.avg_le_one _ fun _ => risk_le_one ..
  obtain ⟨⟨c, hl⟩, l⟩ := s
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact (avg_pure ..).le
  swap; exact (avg_pure ..).le
  swap; exact x.elim
  rw [noting, Law.nest, listed_step]
  split_ifs with ok
  swap; exact (avg_pure ..).le
  erw [Proof.Text.serve_map, map_twice, fixed_map, avg_map]
  refine le_of_le_of_eq ?_ (if_pos good).symm
  dsimp only [Function.comp_def]
  obtain ⟨W, good⟩ := good
  have done {W' y l'} (hl') (h : Good F Z W' (after F Z c i n x y) l') :
      risk F Z ((after F Z c i n x y, hl'), l') = left (blocks F Z (after F Z c i n x y).log) := if_pos ⟨W', h⟩
  have calm {p} (fine : Fine (c.state i) n ∅ p) : avg (fixed g ((p.serve (listing F C cell tabled (c.state i : State E).secrets)
      hl).serve (note cellKey) l)) (fun y => risk F Z ((after F Z c i n x y.1.1, y.1.2), y.2)) ≤ left (blocks F Z c.log) :=
    (avg_le_avg fun y m => (done _ (leaves_fixed g (fine_good F C Z x hl good fine nofun subset_rfl fun y =>
      good.few.trans (blocks_le ..)) y m)).trans_le (left_anti (blocks_le ..))).trans_eq (avg_const ..)
  have code : Whole.moved Z (c.state i) n x =
    (input Z (c.state i : State E).secrets x).elim (pure (.refused, c.state i)) (step Z (c.state i) n) := rfl
  rcases e : input Z (c.state i : State E).secrets x with _ | y <;> rw [e] at code <;> erw [code]
  · exact calm (fine_pure shifts_refl)
  by_cases first : (c.state i : State E).run n = .idle ∧ ∃ t, y = .start t
  swap; exact calm (step_fine Z y fun h t e => first ⟨h, t, e⟩)
  obtain ⟨idle, t, rfl⟩ := first
  obtain ⟨b, _, rest, eq, fine⟩ := start_fine Z t idle
  erw [Option.elim_some, eq]
  split_ifs
  swap; exact calm (fine_pure shifts_refl)
  obtain rfl := input_start Z e
  have more (y) : blocks F Z c.log < blocks F Z (after F Z c i n (.inl (.other (.start t))) y).log :=
    Nat.lt_add_of_pos_left (Nat.succ_pos _)
  refine (Hyb.avg_bind' ..).trans_le ((avg_le_avg (F' := fun σ => (if σ ∈ W then 1 else 0) +
    left (blocks F Z (c.log.add (.step i n (.inl (.other (.start t))) Output.refused [])))) fun σ _ => ?_).trans ?_)
  · split_ifs with old
    · exact le_add_right (Hyb.avg_le_one _ fun _ => risk_le_one ..)
    · refine (avg_le_avg fun y m => (done _ (leaves_fixed g (fine_good F C Z (W' := insert σ W) _ hl good (fine σ)
        (fun t m => ?_) (Finset.subset_insert ..) fun y => ?_) y m)).le.trans_eq
          (congrArg left (blocks_after ..))).trans_eq ((avg_const ..).trans (zero_add _).symm)
      · rw [show t.1 = σ from m]; exact ⟨old, Finset.mem_insert_self ..⟩
      · exact (Finset.card_insert_le ..).trans (Nat.succ_le_of_lt (good.few.trans_lt (more y)))
  · rw [Hyb.avg_add, avg_const]
    refine le_trans (add_le_add_left ?_ _) (left_step good.few (more (.refused, c.state i)) ok.2.1.1)
    simp only [avg, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
    rw [tsum_eq_sum (s := W) fun σ h => if_neg h, Finset.sum_ite_of_true fun _ => id, Finset.sum_const, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-! ## The hop -/
theorem note_cell (p : Prog Oracle Oracle.Ans β) (l) : (p.via cell).serve (note cellKey) l = (·, l) <$> p.via cell := by
  rw [Proof.Text.serve_via, serve_kept (r := cell) fun _ => rfl]
theorem repeats (g) (A : Adversary F Z α) : avg (fixed g ((stage F Z C tabled A).serve (note cellKey) []))
    (fun r => indB !decide r.2.Nodup) ≤ (2 ^ 257)⁻¹ := by
  have idle : Leaves (fun y => Good F Z ∅ y.2 []) (opening F Z C fun z => cell (.inl z)) := by
    refine leaves_mono (leaves_opening F Z C _) fun y h => ?_
    obtain ⟨⟨-, share, s1, K, e⟩, -⟩ := h
    have none (π t) : ¬ owes F Z y.2 π t := by
      rcases π with ⟨i, r | b⟩
      · show ¬ runOwes ((y.2.state i : State E).run r) t; rw [e]; exact id
      · show ¬ batchOwes ((y.2.state i : State E).batch b) t; rw [e]; exact id
    exact ⟨fun π _ t o => (none π t o).elim, fun π t o => (none π t o).elim, List.nodup_nil,
      fun t m => m.elim nofun fun ⟨π, o⟩ => (none π t o).elim, Nat.zero_le _⟩
  have first : (opening F Z C fun z => cell (.inl z)).serve (note cellKey) [] = (·, []) <$> opening F Z C fun z => cell (.inl z) := by
    rw [opening, Proof.Text.serve_map, Proof.Text.serve_via, serve_kept (r := fun z => cell (.inl z)) fun _ => rfl, map_twice,
      map_twice]
  rw [stage, serve_then, first, map_then, fixed_bind, Hyb.avg_bind']
  refine (avg_le_avg fun y m => ?_).trans_eq (avg_const ..)
  have e := avg_serve g (noting F C Z) (fun r => indB !decide r.2.2.Nodup) (A y.1) ((y.2, []), [])
  rw [noting, Law.serve_serve, fixed_map, avg_map] at e
  refine (le_of_eq e).trans ((val_le_falls (risk F Z) (fun a s => ?_) (risk_falls F C Z g) _ _).trans ?_)
  · unfold risk; split_ifs with h
    · obtain ⟨W, h⟩ := h; simp [h.nodup, indB]
    · exact Hyb.ind_le _
  · exact (if_pos ⟨∅, leaves_fixed g idle y m⟩).trans_le ((left_anti (Nat.zero_le _)).trans_eq left_zero)
variable (win : Goal (scheme F Z) α)
theorem freshen_run (A : Adversary F Z α) :
    (stage F Z C tabled A >>= fun r => checked F Z win r.1 r.2).via (freshen Cell.dist cellKey) =
      stage F Z C freshly A >>= fun r => checked F Z win r.1 r.2 := by
  have e₁ : (fun z => (cell z).via (freshen Cell.dist cellKey)) = cell := funext fun z => via_call ..
  have e₂ : (fun c => (tabled c).via (freshen Cell.dist cellKey)) = freshly := funext fun c => (via_call ..).trans (by
    rcases c with ⟨_, (_ | _ | _) | (_ | _ | _)⟩ <;> rfl)
  rw [← recorded_stage, ← recorded_stage, recorded_via, e₁, e₂]
  simp only [checked, Hop.via_map, verdict_via, e₁]; rfl
theorem coins_le (A : Adversary F Z α) :
    (lazy Cell.dist (stage F Z C tabled A >>= fun r => checked F Z win r.1 r.2) (fun _ => none) true).toReal ≤
      (lazy Cell.dist (stage F Z C freshly A >>= fun r => checked F Z win r.1 r.2) (fun _ => none) true).toReal + 1 / 2 ^ 257 := by
  have top : ((2 ^ 257)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ 257 : ℝ) = ((2 ^ 257)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  rw [← freshen_run]
  refine le_trans ?_ (add_le_add_left (read_once Cell.dist cellKey _ [] _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl) _)
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le Cell.dist _ _ (pure false) 1 _ fun g => ?_)
  have plain : Prod.fst <$> (stage F Z C tabled A).serve (note cellKey) [] = stage F Z C tabled A := by
    have := serve_onto (H := note (V := Cell.Ans) cellKey) (h := fun z u => (·, u) <$> call z) (fun _ => ()) (fun _ _ => rfl)
      (stage F Z C tabled A) []
    rw [serve_kept (r := call) (s := ()) fun _ => rfl, via_self] at this
    simpa only [map_twice, id_map'] using congrArg (Prod.fst <$> ·) this
  have last (r : α × Conf F Z × Seen E) (l) :
      (checked F Z win r.1 r.2).serve (note cellKey) l = (·, l) <$> checked F Z win r.1 r.2 := by
    rw [checked, verdict, Proof.Text.serve_map, Proof.Text.serve_map, note_cell]; simp only [map_twice]
  conv_lhs => rw [← plain, map_then]
  rw [serve_then, then_map, fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left (repeats F C Z g A)) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [last, map_twice]
  by_cases h : r.2.Nodup
  · simp only [h, decide_true, Bool.and_true, id_map']; exact le_self_add
  · exact le_add_left ((PMF.coe_le_one ..).trans (by simp [h, indB]))
end Graupel.Turns.Whole.Coins
namespace Graupel.Turns.Whole
open Common
/-- From the real game to the game with fresh coins, for any goal that reads the log alone of the last state. -/
theorem outer_for {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)
    (win : Threshold.Goal (scheme F Z) (Threshold.Forgery types)) (log : ∀ a g g', g.log = g'.log → win a g = win a g')
    (A : Adversary F Z (Threshold.Forgery types)) : chance F Z win C A ≤
      advPairPrf F Z C win A + advCollision F Z C A + 1 / 2 ^ 257 + (idealFor F Z C win false).chance A := by
  have real := le_pair F Z C win log A
  have swap : (pairPrf F true).chance (fun _ => (toPairPrf F Z C win).run A ()) ≤
      (pairPrf F false).chance (fun _ => (toPairPrf F Z C win).run A ()) + advPairPrf F Z C win A :=
    sub_le_iff_le_add'.1 (le_abs_self _)
  have random := pair_random F Z C win A
  have hash := hashes F Z C win A
  have coins := Coins.coins_le F C Z win A
  have last := checked_le F Z C win A
  generalize (1 / 2 ^ 257 : ℝ) = e at coins ⊢
  linarith
theorem outer_holds : Outer := fun _ F Z C A _ _ => by
  beta_reduce
  rw [ideal_for]
  exact outer_for F Z C _ (fun a g g' e => by simp only [clean, goal, Threshold.Model.forged, barred, e]) A
end Graupel.Turns.Whole
