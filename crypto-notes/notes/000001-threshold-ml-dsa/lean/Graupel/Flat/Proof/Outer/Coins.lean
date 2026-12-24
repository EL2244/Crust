import Graupel.Flat.Proof.Outer.Count
import Graupel.Flat.Proof.Outer.Hash
open Common.Hop
/-! # Flat Graupel: the openers of the coin are fresh draws unless a batch's string repeats -/
noncomputable section
namespace Graupel.Flat.Outside
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (leaves_then leaves_via serve_kept serve_then map_twice map_done map_then then_map then_assoc)
open Graupel.Out (note freshen read_once leaves_fixed serve_onto avg_serve left left_zero left_anti left_step)
open scoped ENNReal
variable {α : Type} {E : Evaluator}

/-- The string under which a cell holds an opener. -/
def cellKey : Cell → Option Seed | .inr (_, .coins _ y .opener _) => some y | _ => none
variable (F : Primitives E) (C : Finset Party)
theorem listing_note (q : Secrets) (x : Call E) (h : mark false true x = false) (hl l) :
    Leaves (fun r => r.2 = l) ((listing F C cell tabled q x hl).serve (note cellKey) l) := by
  rcases x with z | x | ⟨j, x⟩
  · exact fun _ => rfl
  · rfl
  · simp only [listing, keyed]
    split_ifs
    · rfl
    · rcases x with _ | ⟨_, _, _ | _, _⟩
      exacts [fun _ => rfl, fun _ => rfl, nomatch h]
/-- Code that reads no opener leaves the list of strings as it is. -/
theorem quiet_note (g) (q : Secrets) {p : Code E α} (h : Law.Calls (mark false true) p 0) (hl l) :
    ∀ y ∈ (fixed g ((p.serve (listing F C cell tabled q) hl).serve (note cellKey) l)).support, y.2 = l := by
  induction p generalizing hl with
  | ret a => intro y m; rw [(PMF.mem_support_pure_iff ..).1 m]
  | draw p k ih => intro y m; obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b hb) hl y m
  | ask x k ih =>
    intro y (m : y ∈ (fixed g (((listing F C cell tabled q x hl) >>= fun r => (k r.1).serve _ r.2).serve (note cellKey) l)).support)
    rw [serve_then, fixed_bind] at m
    obtain ⟨r, hr, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [leaves_fixed g (listing_note F C q x (by simpa using h.1) hl l) r hr] at m
    exact ih r.1.1 (Law.calls_mono (h.2 _) (Nat.sub_le ..)) _ y m
/-- After its draw, step P1 reads at most the opener under the drawn string. -/
theorem start_note (q p : Secrets) (t y) (x : HashInput E) (f : Digest → Opener × Digest → α) (hl l) :
    Leaves (fun r => r.2 = l ∨ r.2 = y :: l) ((((Acts.own p).hash x >>= fun d => (Acts.own p).commit t y d >>= fun o =>
      pure (f d o)).serve (listing F C cell tabled q) hl).serve (note cellKey) l) := by
  show Leaves _ ((listing F C cell tabled q (.prf p.id (.coins p.id y .opener ⟨F.hash x, 0, 0⟩)) (x :: hl) >>= fun r =>
    (·, r.2) <$> (fun c => f (F.hash x) (r.1, c.1)) <$> cell (.inr ((F.hash x, p.id), r.1))).serve (note cellKey) l)
  simp only [listing, keyed]
  split_ifs
  exacts [fun _ => .inl rfl, fun _ _ => .inr rfl]
theorem start_eq (X : Acts (Call.Ans (E := E)) E) (s : State E) (r t) (h : s.run r = .idle) : ∃ (c : Prop) (_ : Decidable c) (x : HashInput E)
    (f : Seed → Digest → Opener × Digest → Output × State E), step X s r (.start t) = if c then sample (unif Seed) >>= fun y =>
      X.hash x >>= fun d => X.commit t y d >>= fun o => pure (f y d o) else pure (.refused, s) := by
  unfold step
  rw [h]
  exact ⟨_, _, _, _, rfl⟩

/-! ## The chance of a repeat -/
variable (T N : ℕ)
/-- The game's answers, with the list of strings under which an opener was read. -/
abbrev noting := Law.nest (host F T N cell (listing F C cell tabled)) (note cellKey)
/-- No string repeats, and there is at most one string a block. -/
def Good (w : Log (scheme F T N)) (l : List Seed) : Prop := l.Nodup ∧ l.length ≤ blocks F T N .own w
def risk (s : Scene F T N (Hashed E) × List Seed) : ℝ≥0∞ :=
  if Good F T N s.1.1.1 s.2 then left (blocks F T N .own s.1.1.1) else 1
theorem risk_le_one (s) : risk F T N s ≤ 1 := by
  unfold risk; split_ifs
  · exact (left_anti (Nat.zero_le _)).trans (left_zero.trans_le (ENNReal.inv_le_one.2 (one_le_pow₀ one_le_two)))
  · rfl
theorem blocks_le (g : Board F T N) (i r x y) : blocks F T N .own g.1 ≤ blocks F T N .own (after F T N g i r x y).1 :=
  Nat.le_add_left ..
theorem blocks_start (g : Board F T N) (i r t y) : blocks F T N .own (after F T N g i r (.inl (.other (.inl t))) y).1 =
    blocks F T N .own (g.1.add (.step i r (.inl (.other (.inl t))) Output.refused [])) := rfl
theorem input_start {p : Secrets} {x t} (h : input p x = some (.start t)) : x = .inl (.other (.inl t)) := by
  unfold input at h
  split at h <;> simp_all
theorem risk_falls (g) (x : Move (scheme F T N)) (s) :
    avg (fixed g (noting F C T N x s)) (fun r => risk F T N r.2) ≤ risk F T N s := by
  by_cases good : Good F T N s.1.1.1 s.2
  swap; rw [risk, if_neg good]; exact Hyb.avg_le_one _ fun _ => risk_le_one ..
  obtain ⟨c, l⟩ := s
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact (avg_pure ..).le
  swap; exact (avg_pure ..).le
  swap; exact x.elim
  rw [noting, Law.nest, host_step]
  split_ifs with ok
  swap; exact (avg_pure ..).le
  erw [Proof.Text.serve_map, map_twice, fixed_map, avg_map]
  refine le_of_le_of_eq ?_ (if_pos good).symm
  dsimp only [Function.comp_def] at good ok ⊢
  have done {y l'} (u) (h : Good F T N (after F T N c.1 i n x y).1 l') :
      risk F T N ((after F T N c.1 i n x y, u), l') = left (blocks F T N .own (after F T N c.1 i n x y).1) := if_pos h
  have calm {p : Code E (Output × State E)} (quiet : Law.Calls (mark false true) p 0) :
      avg (fixed g ((p.serve (listing F C cell tabled (c.1.2 i).secrets) c.2.2).serve (note cellKey) l))
        (fun y => risk F T N ((after F T N c.1 i n x y.1.1, c.2.1, y.1.2), y.2)) ≤ left (blocks F T N .own c.1.1) :=
    (avg_le_avg fun y m => (done _ (quiet_note F C g _ quiet _ l y m ▸ ⟨good.1, good.2.trans (blocks_le ..)⟩)).trans_le
      (left_anti (blocks_le ..))).trans_eq (avg_const ..)
  have code : moved (c.1.2 i) n x = (input (c.1.2 i).secrets x).elim (pure (.refused, c.1.2 i))
    (step (.own (c.1.2 i).secrets) (c.1.2 i) n) := rfl
  rcases e : input (c.1.2 i).secrets x with _ | y <;> rw [e] at code <;> erw [code]
  · exact calm (calls_pure _)
  by_cases first : (c.1.2 i).run n = .idle ∧ ∃ t, y = .start t
  swap; exact calm (openers_step _ _ _ y first)
  obtain ⟨idle, t, rfl⟩ := first
  obtain ⟨b, _, hx, f, eq⟩ := start_eq (.own (c.1.2 i).secrets) (c.1.2 i) n t idle
  erw [Option.elim_some, eq]
  split_ifs
  swap; exact calm (calls_pure _)
  obtain rfl := input_start e
  have more (y) : blocks F T N .own c.1.1 < blocks F T N .own (after F T N c.1 i n (.inl (.other (.inl t))) y).1 :=
    Nat.lt_add_of_pos_left (Nat.succ_pos _)
  refine (Hyb.avg_bind' ..).trans_le ((avg_le_avg (F' := fun σ => (if σ ∈ l.toFinset then 1 else 0) +
    left (blocks F T N .own (c.1.1.add (.step i n (.inl (.other (.inl t))) Output.refused [])))) fun σ _ => ?_).trans ?_)
  · split_ifs with old
    · exact le_add_right (Hyb.avg_le_one _ fun _ => risk_le_one ..)
    · refine (avg_le_avg fun y m => ((done _ ?_).trans (congrArg left (blocks_start ..))).le).trans_eq
        ((avg_const ..).trans (zero_add _).symm)
      rcases leaves_fixed g (start_note F C _ _ t σ hx (f σ) _ l) y m with e | e <;> rw [e]
      · exact ⟨good.1, good.2.trans (more _).le⟩
      · exact ⟨List.nodup_cons.2 ⟨mt List.mem_toFinset.2 old, good.1⟩, Nat.succ_le_of_lt (good.2.trans_lt (more _))⟩
  · rw [Hyb.avg_add, avg_const]
    refine le_trans (add_le_add_left ?_ _) (left_step ((List.toFinset_card_le l).trans good.2)
      (more (.refused, c.1.2 i)) ok.2.1.1)
    simp only [avg, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
    rw [tsum_eq_sum (s := l.toFinset) fun σ h => if_neg h, Finset.sum_ite_of_true fun _ => id, Finset.sum_const, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-! ## The hop -/
theorem note_cell (p : Prog Oracle Oracle.Ans α) (l) : (p.via cell).serve (note cellKey) l = (·, l) <$> p.via cell := by
  rw [Proof.Text.serve_via, serve_kept (r := cell) fun _ => rfl]
theorem repeats (g) (A : Player F T N) : avg (fixed g ((stage F T N C tabled A).serve (note cellKey) []))
    (fun r => indB !decide r.2.Nodup) ≤ (2 ^ 257)⁻¹ := by
  have first : (opening F T N C cell ([] : Hashed E)).serve (note cellKey) [] = (·, []) <$> opening F T N C cell [] := by
    rw [opening, Proof.Text.serve_map, note_cell, map_twice, map_twice]
  rw [stage, serve_then, first, map_then, fixed_bind, Hyb.avg_bind']
  refine (avg_le_avg fun y m => ?_).trans_eq (avg_const ..)
  have e := avg_serve g (noting F C T N) (fun r => indB !decide r.2.2.Nodup) (A y.1) (y.2, [])
  rw [noting, Law.serve_serve, fixed_map, avg_map] at e
  refine (le_of_eq e).trans ((val_le_falls (risk F T N) (fun a s => ?_) (risk_falls F C T N g) _ _).trans ?_)
  · unfold risk; split_ifs with h
    · simp [h.1, indB]
    · exact Hyb.ind_le _
  · exact (if_pos ⟨List.nodup_nil, Nat.zero_le _⟩).trans_le ((left_anti (Nat.zero_le _)).trans_eq left_zero)
theorem freshen_run (A : Player F T N) :
    (stage F T N C tabled A >>= fun r => checked F T N r.1 r.2).via (freshen Cell.dist cellKey) =
      stage F T N C renewed A >>= fun r => checked F T N r.1 r.2 := by
  have e₁ : (fun z => (cell z).via (freshen Cell.dist cellKey)) = cell := funext fun z => via_call ..
  have e₂ : (fun c => (tabled c).via (freshen Cell.dist cellKey)) = renewed := funext fun c => (via_call ..).trans (by
    rcases c with ⟨_, _ | ⟨_, _, _ | _, _⟩⟩ <;> rfl)
  rw [← run_stage, ← run_stage, listed_via, e₁, e₂]
  simp only [checked, Hop.via_map, verdict_via, e₁]; rfl
theorem coins_le (A : Player F T N) :
    (lazy Cell.dist (stage F T N C tabled A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal ≤
      (lazy Cell.dist (stage F T N C renewed A >>= fun r => checked F T N r.1 r.2) (fun _ => none) true).toReal + 1 / 2 ^ 257 := by
  have top : ((2 ^ 257)⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  rw [show (1 / 2 ^ 257 : ℝ) = ((2 ^ 257)⁻¹ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, top⟩) ?_
  rw [← freshen_run]
  refine le_trans ?_ (add_le_add_left (read_once Cell.dist cellKey _ [] _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl) _)
  have key {a b d : ℝ≥0∞} (h : a ≤ 1 * b + PMF.pure false true + d) : a ≤ b + d := by simpa using h
  refine key (lazy_le Cell.dist _ _ (pure false) 1 _ fun g => ?_)
  have plain : Prod.fst <$> (stage F T N C tabled A).serve (note cellKey) [] = stage F T N C tabled A := by
    have := serve_onto (H := note (V := Cell.Ans) cellKey) (h := fun z u => (·, u) <$> call z) (fun _ => ()) (fun _ _ => rfl)
      (stage F T N C tabled A) []
    rw [serve_kept (r := call) (s := ()) fun _ => rfl, via_self] at this
    simpa only [map_twice, id_map'] using congrArg (Prod.fst <$> ·) this
  have last (r : Forgery types × Scene F T N (Hashed E)) (l) :
      (checked F T N r.1 r.2).serve (note cellKey) l = (·, l) <$> checked F T N r.1 r.2 := by
    rw [checked, verdict, Proof.Text.serve_map, Proof.Text.serve_map, note_cell]; simp only [map_twice]
  conv_lhs => rw [← plain, map_then]
  rw [serve_then, then_map, fixed_bind, fixed_bind, bind_true, bind_true, one_mul, fixed_pure, add_assoc]
  refine le_trans ?_ (add_le_add_right (le_add_left (repeats F C T N g A)) _)
  rw [← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [last, map_twice]
  by_cases h : r.2.Nodup
  · simp only [h, decide_true, Bool.and_true, id_map']; exact le_self_add
  · exact le_add_left ((PMF.coe_le_one ..).trans (by simp [h, indB]))
end Graupel.Flat.Outside
