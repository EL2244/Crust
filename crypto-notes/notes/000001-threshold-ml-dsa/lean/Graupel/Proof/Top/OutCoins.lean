import Graupel.Proof.Top.OutHash
import Graupel.Proof.Top.OutOwes
open Common.Hop Graupel.Proof.Text
/-! # Graupel: coins are fresh draws unless a batch's string repeats -/
noncomputable section
namespace Graupel.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map)
open Common.Hop (play val raise)
open Common (Nothing)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (serve_via leaves_then leaves_via serve_kept serve_map serve_then map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed)
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} {E : Evaluator}

theorem leaves_fixed (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b m; rw [(PMF.mem_support_pure_iff ..).1 m]; exact h
  | draw q k ih => intro b m; obtain ⟨c, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih c (h c) b m
  | ask z k ih => exact ih (g z) (h (g z))
theorem leaves_mono {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun v => ih v (h v)
/-- The slot that a cell reads, if it is coins. -/
def cellKey : Cell → Option Slot | .inl _ => none | .inr c => slot c.2
variable (F : Primitives E) (C : Finset Party)
theorem listing_note (q : Secrets) (x : Call E) (hl l) :
    Leaves (fun r => r.2 = l ∨ ∃ t ∈ callSlot x, r.2 = t :: l)
      ((listing F C cell tabled q x hl).serve (note cellKey) l) := by
  rcases x with z | x | ⟨j, x⟩
  · exact fun _ => .inl (List.nil_append l)
  · exact .inl rfl
  · simp only [listing, keyed]
    split_ifs
    · exact .inl rfl
    · intro v
      cases e : slot x with
      | none => exact .inl (by simp only [cellKey, e, Option.toList_none, List.nil_append])
      | some t => exact .inr ⟨t, show t ∈ slot x by rw [e]; rfl, by simp only [cellKey, e, Option.toList_some, List.singleton_append]⟩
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
theorem shift {L : Type} {O O' : L → Slot → Prop} {D : L → Prop} {New S : Set Slot} {l l' : List Slot}
    (single : ∀ π π' t, O π t → O π' t → π = π') (unread : ∀ π t, O π t → t ∉ l)
    (new : ∀ t ∈ New, t ∉ l ∧ ∀ π, ¬ O π t) (src : ∀ t ∈ S, t ∈ New ∨ ∃ π, D π ∧ O π t) (out : ∀ π, ¬ D π → O' π = O π)
    (inside : ∀ π, D π → ∀ t, O' π t → t ∉ S ∧ (t ∈ New ∨ ∃ π, D π ∧ O π t))
    (one : ∀ π π', D π → D π' → ∀ t, O' π t → O' π' t → π = π') (log : ∀ t ∈ l', t ∈ l ∨ t ∈ S) :
    (∀ π π' t, O' π t → O' π' t → π = π') ∧ (∀ π t, O' π t → t ∉ l') ∧
      ∀ t, (t ∈ l' ∨ ∃ π, O' π t) → t ∈ New ∨ t ∈ l ∨ ∃ π, O π t := by
  have half (π π' t) (d : D π) (d' : ¬ D π') (h : O' π t) (h' : O' π' t) : False := by
    rw [out π' d'] at h'
    rcases (inside π d t h).2 with n | ⟨π₀, d₀, h₀⟩
    · exact (new t n).2 π' h'
    · exact d' (single π₀ π' t h₀ h' ▸ d₀)
  refine ⟨fun π π' t h h' => ?_, fun π t h m => ?_, fun t m => ?_⟩
  · by_cases d : D π <;> by_cases d' : D π'
    · exact one π π' d d' t h h'
    · exact (half π π' t d d' h h').elim
    · exact (half π' π t d' d h' h).elim
    · rw [out π d] at h; rw [out π' d'] at h'; exact single π π' t h h'
  · rcases log t m with ml | ms
    · by_cases d : D π
      · rcases (inside π d t h).2 with n | ⟨π₀, _, h₀⟩
        exacts [(new t n).1 ml, unread π₀ t h₀ ml]
      · rw [out π d] at h; exact unread π t h ml
    · by_cases d : D π
      · exact (inside π d t h).1 ms
      · rw [out π d] at h
        rcases src t ms with n | ⟨π₀, d₀, h₀⟩
        exacts [(new t n).2 π h, d (single π₀ π t h₀ h ▸ d₀)]
  · rcases m with m | ⟨π, h⟩
    · rcases log t m with ml | ms
      · exact .inr (.inl ml)
      · rcases src t ms with n | ⟨π₀, _, h₀⟩; exacts [.inl n, .inr (.inr ⟨π₀, h₀⟩)]
    · by_cases d : D π
      · rcases (inside π d t h).2 with n | ⟨π₀, _, h₀⟩; exacts [.inl n, .inr (.inr ⟨π₀, h₀⟩)]
      · rw [out π d] at h; exact .inr (.inr ⟨π, h⟩)
variable (T N : ℕ) (mo : Moment)
abbrev Place := Party × (ℕ ⊕ Digest)
def owes (g : Conf F T N) : Place → Slot → Prop
  | (i, .inl r) => runOwes ((g.state i : State E).run r)
  | (i, .inr d) => batchOwes ((g.state i : State E).batch d)
/-- No slot is owed twice or owed after it was read, and all strings lie in W, which has at most one string a block. -/
structure Good (W : Finset Seed) (g : Conf F T N) (l : List Slot) : Prop where
  single : ∀ π π' t, owes F T N g π t → owes F T N g π' t → π = π'
  unread : ∀ π t, owes F T N g π t → t ∉ l
  nodup : l.Nodup
  strings : ∀ t, (t ∈ l ∨ ∃ π, owes F T N g π t) → t.1 ∈ W
  few : W.card ≤ blocks F T N g.log
theorem good_after {W W' : Finset Seed} {g : Conf F T N} {l l' : List Slot} {i : Party} {r : ℕ} {x} {y : Output × State E}
    {New S : Set Slot} (good : Good F T N W g l) (new : ∀ t ∈ New, t ∉ l ∧ ∀ π, ¬ owes F T N g π t)
    (src : ∀ t ∈ S, t ∈ New ∨ runOwes ((g.state i : State E).run r) t) (sh : Shifts (g.state i) r New S y.2)
    (log : l'.Nodup ∧ ∀ t ∈ l', t ∈ l ∨ t ∈ S) (ws : W ⊆ W') (nw : ∀ t ∈ New, t.1 ∈ W')
    (few : W'.card ≤ blocks F T N (after F T N g i r x y).log) : Good F T N W' (after F T N g i r x y) l' := by
  obtain ⟨o, runs, batches, each⟩ := sh
  have at_i : ((after F T N g i r x y).state i : State E) = y.2 := update_self ..
  have at_j (j) (h : j ≠ i) : ((after F T N g i r x y).state j : State E) = g.state j := update_of_ne h ..
  have key := shift (D := fun π : Place => π = (i, .inl r) ∨ ∃ d, o = some d ∧ π = (i, .inr d))
    (O' := owes F T N (after F T N g i r x y)) (l' := l') good.single good.unread new
    (fun t m => (src t m).imp id fun h => ⟨_, .inl rfl, h⟩) (fun ⟨j, ℓ⟩ d => ?_) (fun π d t h => ?_)
    (fun π π' d d' t h h' => ?_) log.2
  · refine ⟨key.1, key.2.1, log.1, fun t m => ?_, few⟩
    rcases key.2.2 t m with n | ml | ⟨π, h⟩
    exacts [nw t n, ws (good.strings t (.inl ml)), ws (good.strings t (.inr ⟨π, h⟩))]
  · by_cases e : j = i
    · subst e
      funext t
      rcases ℓ with r' | d'
      · show runOwes (((after F T N g j r x y).state j : State E).run r') t = _
        rw [at_i, runs r' fun e => d (.inl (by rw [e]))]; rfl
      · show batchOwes (((after F T N g j r x y).state j : State E).batch d') t = _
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
abbrev noting := Law.nest (hosting F T N cell (listing F C cell tabled)) (note cellKey)
/-- What is left of the bound on repeats after n blocks. -/
def left (n : ℕ) : ℝ≥0∞ := ((2 ^ 64) ^ 2 - n ^ 2 : ℕ) * (2 ^ 385 : ℝ≥0∞)⁻¹
theorem left_zero : left 0 = (2 ^ 257)⁻¹ := by
  rw [left, show ((2 ^ 64) ^ 2 - 0 ^ 2 : ℕ) = 2 ^ 128 by norm_num, show (2 ^ 385 : ℝ≥0∞) = 2 ^ 128 * 2 ^ 257 from pow_add _ 128 257,
    ENNReal.mul_inv (.inl (by positivity)) (.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), ← mul_assoc, Nat.cast_pow,
    Nat.cast_ofNat, ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
theorem left_anti {n n' : ℕ} (h : n ≤ n') : left n' ≤ left n :=
  mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le_sub_left (Nat.pow_le_pow_left h 2) _)) _
theorem left_step {n n' k : ℕ} (hk : k ≤ n) (h : n < n') (h' : n' ≤ 2 ^ 64) : k * (2 ^ 384 : ℝ≥0∞)⁻¹ + left n' ≤ left n := by
  have two : (2 ^ 384 : ℝ≥0∞)⁻¹ = 2 * (2 ^ 385)⁻¹ := by
    rw [show (2 ^ 385 : ℝ≥0∞) = 2 * 2 ^ 384 from pow_succ' _ 384, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top),
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [two, left, left, ← mul_assoc, ← add_mul]
  refine mul_le_mul_left ?_ _
  have a : n ^ 2 + 2 * n + 1 ≤ n' ^ 2 := by nlinarith
  have b : n' ^ 2 ≤ (2 ^ 64) ^ 2 := Nat.pow_le_pow_left h' 2
  generalize (2 ^ 64) ^ 2 = m at b ⊢
  exact_mod_cast (by omega : k * 2 + (m - n' ^ 2) ≤ m - n ^ 2)
def risk (s : (Conf F T N × Seen E) × List Slot) : ℝ≥0∞ :=
  if ∃ W, Good F T N W s.1.1 s.2 then left (blocks F T N s.1.1.log) else 1
theorem risk_le_one (s) : risk F T N s ≤ 1 := by
  unfold risk; split_ifs
  · exact (left_anti (Nat.zero_le _)).trans (left_zero.trans_le (ENNReal.inv_le_one.2 (one_le_pow₀ one_le_two)))
  · rfl
theorem blocks_after (g : Conf F T N) (i r x y) : blocks F T N (after F T N g i r x y).log =
    blocks F T N (g.log.add (.step i r x Output.refused [])) := by
  rcases x with (_ | _ | _ | _ | (_ | _)) | _ <;> rfl
theorem blocks_le (g : Conf F T N) (i r x y) : blocks F T N g.log ≤ blocks F T N (after F T N g i r x y).log :=
  Nat.le_add_left ..
theorem input_start {p : Secrets} {x t} (h : input p x = some (.start t)) : x = .inl (.other (.inl t)) := by
  unfold input at h
  split at h <;> simp_all
/-- Code that reads owed or new slots keeps the invariant. -/
theorem fine_good {W W' : Finset Seed} {g : Conf F T N} {l : List Slot} {i : Party} {r : ℕ} {New : Set Slot}
    {p : Code E (Output × State E)} (x) (hl : Seen E) (good : Good F T N W g l) (fine : Fine (g.state i) r New p)
    (new : ∀ t ∈ New, t.1 ∉ W ∧ t.1 ∈ W') (ws : W ⊆ W') (few : ∀ y, W'.card ≤ blocks F T N (after F T N g i r x y).log) :
    Leaves (fun y => Good F T N W' (after F T N g i r x y.1.1) y.2)
      ((p.serve (listing F C cell tabled (g.state i : State E).secrets) hl).serve (note cellKey) l) := by
  obtain ⟨S, src, uses⟩ := fine
  have fresh (t) (m : t ∈ New) : t ∉ l ∧ ∀ π, ¬ owes F T N g π t :=
    ⟨fun h => (new t m).1 (good.strings t (.inl h)), fun π h => (new t m).1 (good.strings t (.inr ⟨π, h⟩))⟩
  exact leaves_mono (uses_note F C uses _ hl l (fun t m => (src t m).elim (fun n => (fresh t n).1) (good.unread (i, .inl r) t))
    good.nodup) fun y h => good_after F T N good fresh src h.1 h.2 ws (fun t m => (new t m).2) (few _)
theorem risk_falls (g) (x : Move (scheme F T N)) (s) :
    avg (fixed g (noting F C T N x s)) (fun r => risk F T N r.2) ≤ risk F T N s := by
  by_cases good : ∃ W, Good F T N W s.1.1 s.2
  swap; rw [risk, if_neg good]; exact Hyb.avg_le_one _ fun _ => risk_le_one ..
  obtain ⟨⟨c, hl⟩, l⟩ := s
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · exact (avg_pure ..).le
  swap; exact (avg_pure ..).le
  swap; exact x.elim
  rw [noting, Law.nest, hosting_step]
  split_ifs with ok
  swap; exact (avg_pure ..).le
  erw [Proof.Text.serve_map, map_twice, fixed_map, avg_map]
  refine le_of_le_of_eq ?_ (if_pos good).symm
  dsimp only [Function.comp_def]
  obtain ⟨W, good⟩ := good
  have done {W' y l'} (hl') (h : Good F T N W' (after F T N c i n x y) l') :
      risk F T N ((after F T N c i n x y, hl'), l') = left (blocks F T N (after F T N c i n x y).log) := if_pos ⟨W', h⟩
  have calm {p} (fine : Fine (c.state i) n ∅ p) : avg (fixed g ((p.serve (listing F C cell tabled (c.state i : State E).secrets)
      hl).serve (note cellKey) l)) (fun y => risk F T N ((after F T N c i n x y.1.1, y.1.2), y.2)) ≤ left (blocks F T N c.log) :=
    (avg_le_avg fun y m => (done _ (leaves_fixed g (fine_good F C T N x hl good fine nofun subset_rfl fun y =>
      good.few.trans (blocks_le ..)) y m)).trans_le (left_anti (blocks_le ..))).trans_eq (avg_const ..)
  have code : moved (c.state i) n x = (input (c.state i : State E).secrets x).elim (pure (.refused, c.state i)) (step (c.state i) n) := rfl
  rcases e : input (c.state i : State E).secrets x with _ | y <;> rw [e] at code <;> erw [code]
  · exact calm (fine_pure shifts_refl)
  by_cases first : (c.state i : State E).run n = .idle ∧ ∃ t, y = .start t
  swap; exact calm (step_fine y fun h t e => first ⟨h, t, e⟩)
  obtain ⟨idle, t, rfl⟩ := first
  obtain ⟨b, _, rest, eq, fine⟩ := start_fine t idle
  erw [Option.elim_some, eq]
  split_ifs
  swap; exact calm (fine_pure shifts_refl)
  obtain rfl := input_start e
  have more (y) : blocks F T N c.log < blocks F T N (after F T N c i n (.inl (.other (.inl t))) y).log :=
    Nat.lt_add_of_pos_left (Nat.succ_pos _)
  refine (Hyb.avg_bind' ..).trans_le ((avg_le_avg (F' := fun σ => (if σ ∈ W then 1 else 0) +
    left (blocks F T N (c.log.add (.step i n (.inl (.other (.inl t))) Output.refused [])))) fun σ _ => ?_).trans ?_)
  · split_ifs with old
    · exact le_add_right (Hyb.avg_le_one _ fun _ => risk_le_one ..)
    · refine (avg_le_avg fun y m => (done _ (leaves_fixed g (fine_good F C T N (W' := insert σ W) _ hl good (fine σ)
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
theorem note_cell (p : Prog Oracle Oracle.Ans α) (l) : (p.via cell).serve (note cellKey) l = (·, l) <$> p.via cell := by
  rw [Proof.Text.serve_via, serve_kept (r := cell) fun _ => rfl]
theorem repeats (g) (A : Adversary F T N) : avg (fixed g ((stage F T N C tabled A).serve (note cellKey) []))
    (fun r => indB !decide r.2.Nodup) ≤ (2 ^ 257)⁻¹ := by
  obtain ⟨X, pre, table, own, -, deal⟩ := deal_eq F T N
  have idle : Leaves (fun y => Good F T N ∅ y.2 []) (opening F T N C cell) := by
    rw [opening, deal]
    refine leaves_then (leaves_via (leaves_bind (leaves_true _) fun x _ => leaves_map (P := fun d : Table × (Party → State E) =>
      ∀ i, (∀ r, (d.2 i).run r = .idle) ∧ ∀ b, (d.2 i).batch b = none) _ fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) _) fun d h => ?_
    have none (π t) : ¬ owes F T N ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩ π t := by
      rcases π with ⟨i, r | b⟩
      · show ¬ runOwes ((d.2 i).run r) t; rw [(h i).1]; exact id
      · show ¬ batchOwes ((d.2 i).batch b) t; rw [(h i).2]; exact id
    exact ⟨fun π _ t o => (none π t o).elim, fun π t o => (none π t o).elim, List.nodup_nil,
      fun t m => m.elim nofun fun ⟨π, o⟩ => (none π t o).elim, Nat.zero_le _⟩
  have first : (opening F T N C cell).serve (note cellKey) [] = (·, []) <$> opening F T N C cell := by
    rw [opening, Proof.Text.serve_map, note_cell, map_twice, map_twice]
  rw [stage, serve_then, first, map_then, fixed_bind, Hyb.avg_bind']
  refine (avg_le_avg fun y m => ?_).trans_eq (avg_const ..)
  have e := avg_serve g (noting F C T N) (fun r => indB !decide r.2.2.Nodup) (A y.1) ((y.2, []), [])
  rw [noting, Law.serve_serve, fixed_map, avg_map] at e
  refine (le_of_eq e).trans ((val_le_falls (risk F T N) (fun a s => ?_) (risk_falls F C T N g) _ _).trans ?_)
  · unfold risk; split_ifs with h
    · obtain ⟨W, h⟩ := h; simp [h.nodup, indB]
    · exact Hyb.ind_le _
  · exact (if_pos ⟨∅, leaves_fixed g idle y m⟩).trans_le ((left_anti (Nat.zero_le _)).trans_eq left_zero)
theorem freshen_run (A : Adversary F T N) :
    (stage F T N C tabled A >>= fun r => checked F T N mo r.1 r.2).via (freshen Cell.dist cellKey) =
      stage F T N C freshly A >>= fun r => checked F T N mo r.1 r.2 := by
  have e₁ : (fun z => (cell z).via (freshen Cell.dist cellKey)) = cell := funext fun z => via_call ..
  have e₂ : (fun c => (tabled c).via (freshen Cell.dist cellKey)) = freshly := funext fun c => (via_call ..).trans (by
    rcases c with ⟨_, _ | _ | _⟩ <;> rfl)
  rw [← run_stage, ← run_stage, listed_via, e₁, e₂]
  simp only [checked, Hop.via_map, verdict_via, e₁]; rfl
theorem coins_le (A : Adversary F T N) :
    (lazy Cell.dist (stage F T N C tabled A >>= fun r => checked F T N mo r.1 r.2) (fun _ => none) true).toReal ≤
      (lazy Cell.dist (stage F T N C freshly A >>= fun r => checked F T N mo r.1 r.2) (fun _ => none) true).toReal + 1 / 2 ^ 257 := by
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
  have last (r : Forgery types × Conf F T N × Seen E) (l) : (checked F T N mo r.1 r.2).serve (note cellKey) l = (·, l) <$> checked F T N mo r.1 r.2 := by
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
end Graupel.Out
