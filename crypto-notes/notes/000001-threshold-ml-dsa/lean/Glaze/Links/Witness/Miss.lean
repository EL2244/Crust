import Glaze.Links.Proof.MissCount
import Glaze.Links.Proof.MissColumn
import Glaze.Samples.Witness.Lost

/-! # Lost marks on samples: plays that meet the count, and controls -/

noncomputable section

namespace Glaze.Links.Witness

open Finset Glaze.Samples Glaze.Samples.Witness
open Glaze.Lasting (chance chance_mono)
open scoped Classical

variable {n : ℕ}

/-- The event of `MissClaim`. -/
def Aborts (F B : ℕ) (plan : List (Reply n) → Note n) (Δ : Fin n → Digit) : Prop :=
  ∃ t, ((Stage.step F B plan Δ)^[t] Stage.start).abort

theorem card_digits : (Fintype.card (Fin n → Digit) : ℝ) = 2048 ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num

/-- The lowest 64 digits. -/
@[irreducible] def low : Finset Digit := ladder 0 1 64

theorem card_low : low.card = 64 := by
  unfold low
  exact card_ladder (by norm_num) fun i hi => by omega

/-- The shown digit of a column that has missed, and 64 digits for each other column. -/
@[irreducible] def named (v : List (Reply n)) (c : Fin n) : Finset Digit := if h : ∃ δ, Reply.miss c δ ∈ v then {h.choose} else low

theorem named_pos {v : List (Reply n)} {c : Fin n} (h : ∃ δ, Reply.miss c δ ∈ v) : named v c = {h.choose} := by
  unfold named; exact dif_pos h

theorem named_neg {v : List (Reply n)} {c : Fin n} (h : ¬ ∃ δ, Reply.miss c δ ∈ v) : named v c = low := by
  unfold named; exact dif_neg h

theorem card_named (v : List (Reply n)) (c : Fin n) : (named v c).card ≤ 64 := by
  by_cases h : ∃ δ, Reply.miss c δ ∈ v
  · rw [named_pos h, card_singleton]; norm_num
  · rw [named_neg h, card_low]

/-- Late messages that name these digits and no claim. -/
def scan (n : ℕ) (v : List (Reply n)) : Note n := ⟨True, named v, []⟩

theorem scan_aborts (F B : ℕ) (Δ : Fin n → Digit) (k : ℕ) : ∀ s : Stage n, ¬ s.stop →
    (∀ c δ, Reply.miss c δ ∈ s.view → δ = Δ c) → ((univ.filter fun c => Δ c ∉ low) \ s.missed).card ≤ k → s.fails + k ≤ F →
    ∃ t, ((Stage.step F B (scan n) Δ)^[t] s).abort := by
  have one : ∀ s : Stage n, ¬ s.stop → (∀ c δ, Reply.miss c δ ∈ s.view → δ = Δ c) → s.fails ≤ F →
      (∃ t, ((Stage.step F B (scan n) Δ)^[t] s).abort) ∨ ∃ c ∈ (univ.filter fun c => Δ c ∉ low) \ s.missed,
        Stage.step F B (scan n) Δ s = s.failed F (scan n s.view) (.miss c (Δ c)) := fun s ns seen hF => by
    by_cases ab : s.abort
    · exact .inl ⟨0, ab⟩
    have live : ¬ s.Over F := fun o => o.elim ab fun o => o.elim ns (not_lt.2 hF)
    have ref : ¬ (s.stored ∧ ¬ (scan n s.view).late) := fun h => h.2 trivial
    rcases Stage.first_cases (scan n s.view).column Δ with e | ⟨c, e⟩
    · refine .inl ⟨1, ?_⟩
      rw [Function.iterate_one, Stage.step_fit live ref (Stage.first_top.1 e), if_pos ⟨trivial, fun c =>
        (card_le_card inter_subset_right).trans (card_named s.view c)⟩]
      trivial
    · have out : Δ c ∉ named s.view c := (Stage.first_coe.1 e).1
      have new : ¬ ∃ δ, Reply.miss c δ ∈ s.view := fun h => out (by
        rw [named_pos h, mem_singleton]; exact (seen c _ h.choose_spec).symm)
      rw [named_neg new] at out
      exact .inr ⟨c, mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, out⟩, fun h => new (mem_filter.1 h).2⟩, Stage.step_miss live ref e⟩
  induction k with
  | zero =>
    intro s ns seen left hF
    refine (one s ns seen hF).elim id fun ⟨c, hc, _⟩ => absurd (card_pos.2 ⟨c, hc⟩) (by omega)
  | succ k ih =>
    intro s ns seen left hF
    refine (one s ns seen (by omega)).elim id fun ⟨c, hc, e⟩ => ?_
    obtain ⟨t, ht⟩ := ih (s.failed F (scan n s.view) (.miss c (Δ c))) ns (fun c' δ h => by
        rcases List.mem_cons.1 h with h | h
        · obtain ⟨rfl, rfl⟩ := Reply.miss.inj h; rfl
        · exact seen c' δ h)
      ((card_le_card (t := ((univ.filter fun c => Δ c ∉ low) \ s.missed).erase c) fun x hx => by
        rw [mem_sdiff] at hx
        refine mem_erase.2 ⟨fun e' => hx.2 ?_, mem_sdiff.2 ⟨hx.1, fun h => hx.2 (e ▸ Stage.missed_step Δ s h)⟩⟩
        rw [e']
        exact mem_filter.2 ⟨mem_univ _, Δ c, List.mem_cons_self⟩).trans (by rw [card_erase_of_mem hc]; omega))
      (((congrArg (· + k) (if_pos trivial)).trans (by omega)).trans_le hF)
    exact ⟨t + 1, by rwa [Function.iterate_succ_apply, e]⟩

theorem scan_few (F B : ℕ) (Δ : Fin n → Digit) (h : (univ.filter fun c => Δ c ∉ low).card ≤ F) : Aborts F B (scan n) Δ :=
  scan_aborts F B Δ F Stage.start id (fun _ _ h => nomatch h) ((card_le_card sdiff_subset).trans h) (Nat.zero_add F).le

theorem few_outside (n F : ℕ) {E : (Fin n → Digit) → Prop} (hE : ∀ Δ, (univ.filter fun c => Δ c ∉ low).card ≤ F → E Δ) :
    ∑ i ∈ range (F + 1), (n.choose i : ℝ) * 31 ^ i / 32 ^ n ≤ chance E := by
  let bad : (Fin n → Digit) → Finset (Fin n) := fun Δ => univ.filter fun c => Δ c ∉ low
  refine le_trans ?_ (chance_ge _ (univ.filter fun Δ => (bad Δ).card ≤ F) fun Δ h => hE Δ (mem_filter.1 h).2)
  have count : ∑ i ∈ range (F + 1), n.choose i * (1984 ^ i * 64 ^ (n - i)) ≤ (univ.filter fun Δ => (bad Δ).card ≤ F).card := by
    rw [card_eq_sum_card_fiberwise (f := fun Δ => (bad Δ).card) (t := range (F + 1)) fun Δ h =>
      mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 (mem_coe.1 h)).2))]
    refine sum_le_sum fun i hi => ?_
    rw [card_eq_sum_card_fiberwise (f := bad) (t := powersetCard i univ) fun Δ h =>
      mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 (mem_coe.1 h)).2⟩)]
    refine le_trans (by rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul])
      (card_nsmul_le_sum _ _ (1984 ^ i * 64 ^ (n - i)) fun I hI => ?_)
    have hI := (mem_powersetCard.1 hI).2
    refine le_trans (le_of_eq ?_) (card_le_card (s := Fintype.piFinset fun c => if c ∈ I then lowᶜ else low) fun Δ h => ?_)
    · rw [Fintype.card_piFinset, ← prod_mul_prod_compl I, prod_congr rfl (g := fun _ => 1984) fun c hc => by
          rw [if_pos hc, card_compl, card_low, Fintype.card_fin],
        prod_congr rfl (s₁ := Iᶜ) (g := fun _ => 64) fun c hc => by rw [if_neg (mem_compl.1 hc), card_low],
        prod_const, prod_const, card_compl, Fintype.card_fin, hI]
    · have e : bad Δ = I := by
        ext c
        have := Fintype.mem_piFinset.1 h c
        by_cases hc : c ∈ I <;> simpa [bad, hc] using this
      simp only [mem_filter, mem_univ, true_and, e, hI, and_true]
      exact Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [card_digits, le_div_iff₀ (by positivity), sum_mul]
  refine le_trans (le_of_eq ?_) (Nat.cast_le.2 count)
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_sub_cancel_left, show (2048 : ℝ) = 32 * 64 by norm_num, show (1984 : ℝ) = 31 * 64 by norm_num, mul_pow, mul_pow,
      pow_add 64]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 hi)]; simp

/-- The scan aborts wherever at most `F` digits lie outside the 64 that it names. -/
theorem scan_near (n F B : ℕ) : ∑ i ∈ range (F + 1), (n.choose i : ℝ) * 31 ^ i / 32 ^ n ≤ chance (Aborts F B (scan n)) :=
  few_outside n F (scan_few F B)

/-- After the bars, the digit whose bar failed, or the lowest 64. -/
@[irreducible] def found {M : ℕ} (x : Fin M → Fin n × Digit) (w : List Bool) (c : Fin n) : Finset Digit :=
  if h : ∃ j : Fin M, (x j).1 = c ∧ w.reverse[j.val]? = some false then {(x h.choose).2} else low

/-- All digits but one, if this one lies outside the lowest 64. -/
@[irreducible] def bar (p : Fin n × Digit) (c : Fin n) : Finset Digit := univ.filter fun δ => ¬ ((c, δ) = p ∧ δ ∉ low)

/-- A scan on verdicts alone: bar each digit outside the lowest 64 of each column in turn, and then name what was found. -/
def blind {M : ℕ} (x : Fin M → Fin n × Digit) (w : List Bool) : Note n :=
  ⟨True, if h : w.length < M then bar (x ⟨_, h⟩) else found x w, []⟩

/-- The verdicts of a view. -/
def verdicts (v : List (Reply n)) : List Bool := v.map fun r => decide (r = .pass)

theorem blind_few (F B : ℕ) {M : ℕ} (x : Fin M ≃ Fin n × Digit) (Δ : Fin n → Digit)
    (h : (univ.filter fun c => Δ c ∉ low).card ≤ F) : Aborts F B (fun v => blind x (verdicts v)) Δ := by
  refine by_contra fun never => ?_
  have na : ∀ t, ¬ ((Stage.step F B (fun v => blind x (verdicts v)) Δ)^[t] Stage.start).abort := fun t h => never ⟨t, h⟩
  let hit : ℕ → Prop := fun j => ∃ h : j < M, Δ (x ⟨j, h⟩).1 = (x ⟨j, h⟩).2 ∧ (x ⟨j, h⟩).2 ∉ low
  have few : ∀ i, ((range i).filter hit).card ≤ F := fun i => by
    refine le_trans (card_le_card_of_surjOn (fun c => (x.symm (c, Δ c)).val) fun j hj => ?_) h
    obtain ⟨hj, e, out⟩ := (mem_filter.1 (mem_coe.1 hj)).2
    exact ⟨(x ⟨j, hj⟩).1, mem_coe.2 (mem_filter.2 ⟨mem_univ _, e ▸ out⟩), by simp only [e, Prod.mk.eta, Equiv.symm_apply_apply]⟩
  have run : ∀ i ≤ M, let s := (Stage.step F B (fun v => blind x (verdicts v)) Δ)^[i] Stage.start
      verdicts s.view = ((List.range i).map fun j => decide (¬ hit j)).reverse ∧ s.fails = ((range i).filter hit).card ∧
        ¬ s.stop := fun i hi => by
    induction i with
    | zero => exact ⟨rfl, rfl, id⟩
    | succ i ih =>
      obtain ⟨e, e', ns⟩ := ih (by omega)
      have now := na i
      have next := na (i + 1)
      rw [Function.iterate_succ_apply'] at next ⊢
      generalize (Stage.step F B (fun v => blind x (verdicts v)) Δ)^[i] Stage.start = s at *
      have len : (verdicts s.view).length = i := by simp [e]
      have col : (blind x (verdicts s.view)).column = bar (x ⟨i, hi⟩) := by simp only [blind, len, dif_pos (show i < M from hi)]
      have mem : ∀ c, Δ c ∈ bar (x ⟨i, hi⟩) c ↔ ¬ ((c, Δ c) = x ⟨i, hi⟩ ∧ Δ c ∉ low) := fun c => by
        unfold bar; simp only [mem_filter, mem_univ, true_and]
      rw [List.range_succ, List.map_append, List.reverse_append, range_add_one, filter_insert, ← e]
      rcases Stage.cases F B (fun v => blind x (verdicts v)) Δ s with ⟨o, -⟩ | ⟨-, ⟨r, -⟩ | ⟨-, ⟨c, m, e₁⟩ |
        ⟨fit, ⟨-, e₁⟩ | ⟨-, ⟨b, -⟩ | ⟨-, ⟨-, e₁⟩ | ⟨p, -⟩⟩⟩⟩⟩⟩
      · exact (o.elim now fun o => o.elim ns (not_lt.2 (e' ▸ few i))).elim
      · exact absurd trivial r.2
      · have out := (Stage.first_coe.1 m).1
        rw [col, mem, not_not] at out
        have yes : hit i := ⟨hi, by rw [← out.1], by rw [← out.1]; exact out.2⟩
        rw [e₁, if_pos yes, card_insert_of_notMem (by simp), ← e']
        exact ⟨by simp [verdicts, Stage.failed, yes], if_pos trivial, ns⟩
      · rw [e₁] at next; exact absurd trivial next
      · obtain ⟨-, _, hC, -⟩ := b; exact nomatch hC
      · have no : ¬ hit i := fun ⟨_, e₂, out⟩ => by
          have := fit (x ⟨i, hi⟩).1
          rw [col, mem] at this
          exact this ⟨by rw [e₂], by rw [e₂]; exact out⟩
        rw [e₁, if_neg no]
        exact ⟨by simp [verdicts, Stage.passed, no], e', ns⟩
      · exact absurd (fun _ hC => nomatch hC) p
  obtain ⟨e, e', ns⟩ := run M le_rfl
  have now := na M
  have next := na (M + 1)
  rw [Function.iterate_succ_apply'] at next
  generalize (Stage.step F B (fun v => blind x (verdicts v)) Δ)^[M] Stage.start = s at *
  have col : (blind x (verdicts s.view)).column = found x (verdicts s.view) := by simp [blind, e]
  have read : ∀ j : Fin M, (verdicts s.view).reverse[j.val]? = some false ↔ hit j := fun j => by simp [e]
  have fit : ∀ c, Δ c ∈ found x (verdicts s.view) c ∧ (found x (verdicts s.view) c).card ≤ 64 := fun c => by
    unfold found
    split_ifs with hc
    · obtain ⟨_, e₂, -⟩ := (read _).1 hc.choose_spec.2
      exact ⟨mem_singleton.2 ((congrArg Δ hc.choose_spec.1).symm.trans e₂), (card_singleton _).trans_le (by norm_num)⟩
    · refine ⟨by_contra fun out => hc ⟨x.symm (c, Δ c), by simp, (read _).2 ⟨(x.symm (c, Δ c)).2, ?_⟩⟩, card_low.le⟩
      simpa using out
  rw [Stage.step_fit (fun o => o.elim now fun o => o.elim ns (not_lt.2 (e' ▸ few M))) (fun h => h.2 trivial)
    fun c => col ▸ (fit c).1, if_pos ⟨trivial, fun c => (card_le_card inter_subset_right).trans (col ▸ (fit c).2)⟩] at next
  exact next trivial

/-- Some plan that reads verdicts alone reaches the same chance. -/
theorem blind_near (n F B : ℕ) : ∃ g : List Bool → Note n,
    ∑ i ∈ range (F + 1), (n.choose i : ℝ) * 31 ^ i / 32 ^ n ≤ chance (Aborts F B fun v => g (verdicts v)) :=
  ⟨blind (Fintype.equivFin _).symm, few_outside n F (blind_few F B _)⟩

/-- At 20 columns the scan lies within 7% of the bound, for one and for two lost marks. -/
theorem scan_twenty :
    621 / 2 ^ 100 ≤ chance (Aborts 1 (2 ^ 88 + 1) (scan 20)) ∧ missBound 20 1 (2 ^ 88 + 1) < 643 / 2 ^ 100 ∧
    183211 / 2 ^ 100 ≤ chance (Aborts 2 (2 ^ 88 + 1) (scan 20)) ∧ missBound 20 2 (2 ^ 88 + 1) < 195203 / 2 ^ 100 := by
  refine ⟨le_trans ?_ (scan_near 20 1 _), ?_, le_trans ?_ (scan_near 20 2 _), ?_⟩ <;>
    norm_num [missBound, sum_range_succ, Nat.choose]

/-- Control: the count with no choice of the columns that miss fails. -/
theorem choice_needed : 1 / 2 ^ (5 * 20) + ∑ i ∈ range (1 + 1), ((1 : ℝ) / 2 ^ (5 * (20 - i)) + (1 + 1) * ((2 ^ 88 + 1) / 2 ^ (11 * (20 - i)))) <
    chance (Aborts 1 (2 ^ 88 + 1) (scan 20)) :=
  lt_of_lt_of_le (by norm_num [sum_range_succ]) scan_twenty.1

/-- Control: with as many lost marks as columns the scan aborts at all digits. -/
theorem cap_needed {F : ℕ} (h : n ≤ F) (B : ℕ) (Δ : Fin n → Digit) : Aborts F B (scan n) Δ :=
  scan_few F B Δ ((card_le_univ _).trans ((Fintype.card_fin n).trans_le h))

theorem not_thin (hn : 1 ≤ n) {s : Stage n} {m : Note n} (hG : ∀ c δ, δ ∈ s.G c) (hm : ∀ c δ, δ ∈ m.column c) : ¬ s.Thin m :=
  fun h => by
    have := h.2 ⟨0, hn⟩
    rw [eq_univ_of_forall (s := s.cut m ⟨0, hn⟩) fun δ => mem_inter.2 ⟨hG _ δ, hm _ δ⟩, card_univ, Fintype.card_fin] at this
    omega

/-- Messages that name all digits and one claim on all vectors, `k` early ones and then late ones, pass and never abort or stop. -/
theorem idle (hn : 1 ≤ n) (F B k : ℕ) (hB : B < 2048 ^ n) (Δ : Fin n → Digit) (U : Finset (Fin n → Digit)) (hU : ∀ x, x ∈ U)
    (t : ℕ) :
    let s := (Stage.step F B (fun v => ⟨k ≤ v.length, fun _ => univ, [U]⟩) Δ)^[t] Stage.start
    s.view = List.replicate t .pass ∧ (s.stored ↔ k < t) ∧ ¬ s.abort ∧ ¬ s.stop ∧ s.fails = 0 ∧ ∀ c δ, δ ∈ s.G c := by
  induction t with
  | zero => exact ⟨rfl, iff_of_false id (Nat.not_lt_zero k), id, id, rfl, fun _ _ => mem_univ _⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize (Stage.step F B (fun v => ⟨k ≤ v.length, fun _ => univ, [U]⟩) Δ)^[t] Stage.start = s at ih
    obtain ⟨e, st, na, ns, h0, hG⟩ := ih
    have len : s.view.length = t := by rw [e, List.length_replicate]
    have all : ∀ c δ, δ ∈ s.cut ⟨k ≤ s.view.length, fun _ => univ, [U]⟩ c := fun c δ => mem_inter.2 ⟨hG c δ, mem_univ _⟩
    have full : ∏ c, (s.cut ⟨k ≤ s.view.length, fun _ => univ, [U]⟩ c).card = 2048 ^ n := by
      rw [prod_congr rfl (g := fun _ => 2048) fun c _ => by rw [eq_univ_of_forall (all c), card_univ, Fintype.card_fin],
        prod_const, card_univ, Fintype.card_fin]
    have claim : ∀ C ∈ [U], (Fintype.piFinset (s.cut ⟨k ≤ s.view.length, fun _ => univ, [U]⟩) ∩ C).card = 2048 ^ n := fun C hC => by
      rw [List.mem_singleton.1 hC, inter_eq_left.2 fun x _ => hU x, Fintype.card_piFinset, full]
    have big : 2 ^ (6 * n) < 2048 ^ n := by rw [pow_mul]; exact Nat.pow_lt_pow_left (by norm_num) (by omega)
    intro s'
    have e' : s' = s.passed B ⟨k ≤ s.view.length, fun _ => univ, [U]⟩ := by
      refine (Stage.step_fit (fun o => o.elim na fun o => o.elim ns (by omega))
        (fun h => h.2 (len ▸ (st.1 h.1).le)) fun _ => mem_univ _).trans ?_
      rw [if_neg (not_thin hn hG fun _ _ => mem_univ _), if_neg fun ⟨_, C, hC, _, no⟩ => no fun x _ => by
        rw [List.mem_singleton.1 hC]; exact hU x, if_pos fun C hC => by rw [List.mem_singleton.1 hC]; exact hU _]
    rw [e']
    refine ⟨by rw [List.replicate_succ, ← e]; rfl, len ▸ Nat.lt_succ_iff.symm, fun h => ?_, ns, h0, all⟩
    by_cases l : k ≤ s.view.length
    · obtain ⟨C, hC, h⟩ := (if_pos l).mp h
      exact absurd ((claim C hC).symm.trans_le h) (not_le.2 hB)
    · rcases (if_neg l).mp h with h | ⟨C, hC, h⟩
      · exact absurd (full.symm.trans_le h) (not_le.2 big)
      · exact absurd ((claim C hC).symm.trans_le h) (not_le.2 big)

/-- Control: one late message with a claim on all vectors but one stops the game at all digits. -/
theorem stop_sure (hn : 1 ≤ n) (F B : ℕ) (hB : B + 1 < 2048 ^ n) (Δ x : Fin n → Digit) (U : Finset (Fin n → Digit))
    (hU : ∀ y, y ∈ U ↔ y ≠ x) : (Stage.step F B (fun _ => ⟨True, fun _ => univ, [U]⟩) Δ Stage.start).stop := by
  have all : ∀ y, y ∈ Fintype.piFinset ((Stage.start : Stage n).cut ⟨True, fun _ => univ, [U]⟩) := fun y =>
    Fintype.mem_piFinset.2 fun c => mem_inter.2 ⟨mem_univ _, mem_univ _⟩
  have bent : (Stage.start : Stage n).Bent B ⟨True, fun _ => univ, [U]⟩ := ⟨trivial, U, List.mem_singleton_self U, by
    rw [inter_eq_right.2 fun y _ => all y, show U = univ.erase x from by ext y; simp [hU], card_erase_of_mem (mem_univ x), card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    omega, fun h => (hU x).1 (h (all x)) rfl⟩
  rw [Stage.step_fit (fun o => o.elim id fun o => o.elim id (Nat.not_lt_zero F)) (fun h => h.1) fun _ => mem_univ _,
    if_neg (not_thin hn (fun _ _ => mem_univ _) fun _ _ => mem_univ _), if_pos bent]
  trivial

/-- The first term is met: an early message that names 64 digits for each column aborts with chance `2^(-5 n)` at least. -/
theorem early_met (n F B : ℕ) : 1 / 2 ^ (5 * n) ≤ chance (Aborts (n := n) F B fun _ => ⟨False, fun _ => low, []⟩) := by
  refine le_trans (le_of_eq ?_) (chance_ge _ (Fintype.piFinset fun _ => low) fun Δ h => ⟨1, ?_⟩)
  · rw [Fintype.card_piFinset, prod_const, card_low, card_univ, Fintype.card_fin, card_digits, pow_mul,
      show (2048 : ℝ) = 2 ^ 5 * 64 by norm_num, mul_pow]
    push_cast
    field_simp
  · have fit : ∀ c, Δ c ∈ low := Fintype.mem_piFinset.1 h
    rw [Function.iterate_one, Stage.step_fit (plan := fun _ => ⟨False, fun _ => low, []⟩)
      (fun o => o.elim id fun o => o.elim id (Nat.not_lt_zero F)) (fun h => h.1) fit, if_neg fun h => h.1, if_neg fun h => h.1, if_pos fun _ h => nomatch h]
    refine (if_neg id).mpr (.inl ?_)
    refine (prod_le_pow_card _ _ 64 fun c _ => (card_le_card inter_subset_right).trans card_low.le).trans_eq ?_
    rw [card_univ, Fintype.card_fin, pow_mul]
    rfl

/-- The game in which an early message may follow a late one. -/
def looseStep (F B : ℕ) (plan : List (Reply n) → Note n) (Δ : Fin n → Digit) (s : Stage n) : Stage n :=
  Stage.step F B plan Δ { s with stored := False }

theorem card_box_of (k : Column) (X : Finset Digit) :
    (Fintype.piFinset (Function.update (top k) k X)).card = X.card * 2 ^ 120 := by
  rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ k)]
  simp only [Function.update_self]
  rw [prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)], card_top]

/-- A late message that misses at the column `k`, and then early messages that name its digit and the sets `A`. -/
def lateThenEarly (A : Fin n → Finset Digit) (k : Fin n) (v : List (Reply n)) : Note n :=
  ⟨v = [], if v = [] then fun _ => ∅ else Function.update A k (named v k), []⟩

theorem loose_aborts (B : ℕ) (A : Fin n → Finset Digit) (k : Fin n) (least : ∀ c, k ≤ c) (Δ : Fin n → Digit)
    (h : ∀ c, c ≠ k → Δ c ∈ A c) (small : ∏ c, (Function.update A k {Δ k} c).card ≤ 2 ^ (6 * n)) :
    ((looseStep 1 B (lateThenEarly A k) Δ)^[1 + 1] Stage.start).abort := by
  have first : looseStep 1 B (lateThenEarly A k) Δ Stage.start =
      ⟨[.miss k (Δ k)], ([] : List (Reply n)) = [], 1, fun _ => univ, False, False⟩ := by
    refine (Stage.step_miss (c := k) (fun o => o.elim id fun o => o.elim id (Nat.not_lt_zero 1)) (fun h => h.1)
      (Stage.first_coe.2 ⟨notMem_empty _, fun c _ => least c⟩)).trans ?_
    simp only [Stage.failed, Stage.start, lateThenEarly, if_true]
  have col : (lateThenEarly A k [.miss k (Δ k)]).column = Function.update A k {Δ k} := by
    have seen : ∃ δ, Reply.miss k δ ∈ [Reply.miss k (Δ k)] := ⟨Δ k, List.mem_singleton_self _⟩
    simp only [lateThenEarly, reduceCtorEq, if_false, named_pos seen, (Reply.miss.inj (List.mem_singleton.1 seen.choose_spec)).2]
  have fit : ∀ c, Δ c ∈ (lateThenEarly A k [.miss k (Δ k)]).column c := fun c => by
    rw [col]
    by_cases hc : c = k
    · rw [hc, Function.update_self]; exact mem_singleton_self _
    · rw [Function.update_of_ne hc]; exact h c hc
  have early : ¬ (lateThenEarly A k [.miss k (Δ k)]).late := List.cons_ne_nil _ _
  rw [Function.iterate_succ_apply', Function.iterate_one, first, looseStep, Stage.step_fit (plan := lateThenEarly A k)
    (fun o => o.elim id fun o => o.elim id (lt_irrefl 1)) (fun h => h.1) fit, if_neg fun h => early h.1, if_neg fun h => early h.1,
    if_pos fun _ h => nomatch h]
  refine (if_neg early).mpr (.inl ((prod_le_prod' fun c _ => card_le_card inter_subset_right).trans ?_))
  exact (congrArg (fun A : Fin n → Finset Digit => ∏ c, (A c).card) col).trans_le small

/-- Control: if an early message may follow a late one, the bound fails at 20 columns and one lost mark. A late miss shows one
digit, and an early message then names `2^120` vectors among `2^209`. -/
theorem phases_needed : ∃ plan : List (Reply 20) → Note 20, missBound 20 1 (2 ^ 88 + 1) <
    chance fun Δ : Column → Digit => ∃ t, ((looseStep 1 (2 ^ 88 + 1) plan Δ)^[t] Stage.start).abort := by
  obtain ⟨U, hU⟩ : ∃ U : Finset Digit, U.card = 2048 := ⟨univ, by rw [card_univ, Fintype.card_fin]⟩
  obtain ⟨k, least⟩ : ∃ k : Column, ∀ c, k ≤ c := ⟨0, Fin.zero_le⟩
  refine ⟨lateThenEarly (top k) k, lt_of_lt_of_le ?_ (chance_ge _ (Fintype.piFinset (Function.update (top k) k U)) fun Δ h =>
    ⟨1 + 1, loose_aborts _ _ k least Δ (fun c hc => ?_) (card_box k (Δ k)).le⟩)⟩
  · rw [card_box_of, hU, card_digits]
    exact scan_twenty.2.1.trans (by norm_num)
  · have := Fintype.mem_piFinset.1 h c
    rwa [Function.update_of_ne hc] at this

/-- Late messages that name all digits and one claim each. -/
def claimed (C : ℕ → Finset (Fin n → Digit)) (v : List (Reply n)) : Note n := ⟨True, fun _ => univ, [C v.length]⟩

theorem claimed_aborts (hn : 1 ≤ n) {F B : ℕ} {C : ℕ → Finset (Fin n → Digit)} (hC : ∀ k, (C k).card ≤ B) (Δ : Fin n → Digit)
    (h : ∃ k, k ≤ F ∧ Δ ∈ C k) : Aborts F B (claimed C) Δ := by
  have step : ∀ s : Stage n, ¬ s.Over F → (∀ c δ, δ ∈ s.G c) → Stage.step F B (claimed C) Δ s =
      if Δ ∈ C s.view.length then s.passed B (claimed C s.view) else s.failed F (claimed C s.view) .claim := fun s live hG => by
    rw [Stage.step_fit live (fun h => h.2 trivial) fun _ => mem_univ _, if_neg (not_thin hn hG fun _ _ => mem_univ _),
      if_neg fun ⟨_, C', hC', big, _⟩ => absurd big (not_lt.2 ((card_le_card inter_subset_right).trans (by
        rw [List.mem_singleton.1 hC']; exact hC _)))]
    exact if_congr (by simp [claimed]) rfl rfl
  have early : ∀ i ≤ Nat.find h, let s := (Stage.step F B (claimed C) Δ)^[i] Stage.start
      s.view.length = i ∧ s.fails = i ∧ ¬ s.abort ∧ ¬ s.stop ∧ ∀ c δ, δ ∈ s.G c := fun i hi => by
    induction i with
    | zero => exact ⟨rfl, rfl, id, id, fun _ _ => mem_univ _⟩
    | succ i ih =>
      obtain ⟨e, e', na, ns, hG⟩ := ih (by omega)
      have le := (Nat.find_spec h).1
      rw [Function.iterate_succ_apply', step _ (fun o => o.elim na fun o => o.elim ns (by omega)) hG,
        if_neg fun hx => Nat.find_min h (by omega : i < _) ⟨by omega, e ▸ hx⟩]
      exact ⟨congrArg (· + 1) e, (if_pos trivial).trans (congrArg (· + 1) e'), na, ns, hG⟩
  obtain ⟨e, e', na, ns, hG⟩ := early _ le_rfl
  obtain ⟨le, mem⟩ := Nat.find_spec h
  refine ⟨Nat.find h + 1, ?_⟩
  rw [Function.iterate_succ_apply', step _ (fun o => o.elim na fun o => o.elim ns (by omega)) hG, if_pos (e.symm ▸ mem)]
  exact (if_pos trivial).mpr ⟨_, List.mem_singleton_self _, (card_le_card inter_subset_right).trans (hC _)⟩

/-- The term for claims is met where no column misses: `F + 1` claims on `B` vectors each abort with chance `(F + 1) B / 2^(11 n)`. -/
theorem claims_met (hn : 1 ≤ n) (F B : ℕ) (h : (F + 1) * B ≤ 2048 ^ n) : ∃ C : ℕ → Finset (Fin n → Digit),
    (∀ k, (C k).card ≤ B) ∧ (F + 1) * (B / 2 ^ (11 * n)) ≤ chance (Aborts F B (claimed C)) := by
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n → Digit))) (n := (F + 1) * B)
    (by rwa [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  let e : T ≃ Fin (F + 1) × Fin B := Fintype.equivOfCardEq (by simp [hT])
  let C : ℕ → Finset (Fin n → Digit) := fun k =>
    if hk : k < F + 1 then univ.image fun j : Fin B => (e.symm (⟨k, hk⟩, j)).1 else ∅
  have hC : ∀ k, (C k).card ≤ B := fun k => by
    simp only [C]
    split_ifs
    · exact card_image_le.trans (by simp)
    · exact Nat.zero_le _
  refine ⟨C, hC, le_trans (le_of_eq ?_) (chance_ge _ T fun Δ hΔ => claimed_aborts hn hC Δ
    ⟨(e ⟨Δ, hΔ⟩).1, Nat.lt_succ_iff.1 (e ⟨Δ, hΔ⟩).1.2, ?_⟩)⟩
  · rw [hT, card_digits, pow_mul]; push_cast; norm_num; ring
  · simp only [C, dif_pos (e ⟨Δ, hΔ⟩).1.2]
    exact mem_image.2 ⟨(e ⟨Δ, hΔ⟩).2, mem_univ _, by simp⟩

/-- The false linear claim `w = 0` on a straight place of value 1 passes late and aborts with chance `(2^88 + 1) / 2^220` at least. -/
theorem false_claim (F : ℕ) : ∃ y, (⟨1, 0⟩ : Place Q).Straight (fun _ => 0) (fun _ => univ) 1 ∧
    ((2 ^ 88 + 1 : ℕ) : ℝ) / 2048 ^ 20 ≤ chance (Aborts F (2 ^ 88 + 1)
      (claimed fun _ => linearPass (fun _ : Fin 1 => ⟨1, 0⟩) (fun _ _ => 0) (fun _ => univ) (fun _ => 1) 0 y)) := by
  obtain ⟨y, hs, hy⟩ := linear_tight
  refine ⟨y, hs 0, ?_⟩
  generalize linearPass (fun _ : Fin 1 => (⟨1, 0⟩ : Place Q)) (fun _ _ => 0) (fun _ => univ) (fun _ => 1) 0 y = C at hy
  refine le_trans (le_of_eq ?_) (chance_ge _ C fun Δ h => claimed_aborts (by norm_num) (fun _ => hy.le) Δ ⟨0, Nat.zero_le _, h⟩)
  rw [hy, card_digits]

/-- The game with no stop: a message that would stop it is tested like any other. -/
def freeStep (F B : ℕ) (plan : List (Reply n) → Note n) (Δ : Fin n → Digit) (s : Stage n) : Stage n :=
  if ¬ s.stop ∧ (Stage.step F B plan Δ s).stop then
    if ∀ C ∈ (plan s.view).claims, Δ ∈ C then s.passed B (plan s.view) else s.failed F (plan s.view) .claim
  else Stage.step F B plan Δ s

/-- Control: with no stop and one lost mark, claims on free sets that bar one vector after another lead to an abort at all digits. -/
theorem stop_needed (hn : 1 ≤ n) {B : ℕ} (hB : 1 ≤ B) :
    ∃ plan : List (Reply n) → Note n, ∀ Δ, ∃ t, ((freeStep 1 B plan Δ)^[t] Stage.start).abort := by
  obtain ⟨x, hx⟩ := exists_surjective_nat (Fin n → Digit)
  let plan : List (Reply n) → Note n := fun v =>
    ⟨True, fun _ => univ, [if Reply.claim ∈ v then {x (v.length - 1)} else univ.erase (x v.length)]⟩
  refine ⟨plan, fun Δ => by_contra fun never => ?_⟩
  have na : ∀ t, ¬ ((freeStep 1 B plan Δ)^[t] Stage.start).abort := fun t h => never ⟨t, h⟩
  have step : ∀ s : Stage n, ¬ s.Over 1 → (∀ c δ, δ ∈ s.G c) → freeStep 1 B plan Δ s =
      if ∀ C ∈ (plan s.view).claims, Δ ∈ C then s.passed B (plan s.view) else s.failed 1 (plan s.view) .claim := fun s live hG => by
    have ns : ¬ s.stop := fun e => live (.inr (.inl e))
    have e := Stage.step_fit (B := B) (plan := plan) (Δ := Δ) live (fun h => h.2 trivial) fun _ => mem_univ _
    rw [if_neg (not_thin hn hG fun _ _ => mem_univ _)] at e
    unfold freeStep
    split_ifs with h1 h2 h2
    · rfl
    · rfl
    · rw [e, if_neg fun b => h1 ⟨ns, by rw [e, if_pos b]; trivial⟩, if_pos h2]
    · rw [e, if_neg fun b => h1 ⟨ns, by rw [e, if_pos b]; trivial⟩, if_neg h2]
  have hk := Nat.find_spec (hx Δ)
  have early : ∀ i ≤ Nat.find (hx Δ), let s := (freeStep 1 B plan Δ)^[i] Stage.start
      s.view = List.replicate i .pass ∧ s.fails = 0 ∧ ¬ s.stop ∧ ∀ c δ, δ ∈ s.G c := fun i hi => by
    induction i with
    | zero => exact ⟨rfl, rfl, id, fun _ _ => mem_univ _⟩
    | succ i ih =>
      obtain ⟨e, e', ns, hG⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', step _ (fun o => o.elim (na i) fun o => o.elim ns (by omega)) hG, if_pos (by
        rw [e]
        simp only [plan, List.mem_singleton, forall_eq, List.mem_replicate, reduceCtorEq, and_false, if_false,
          List.length_replicate, mem_erase, mem_univ, and_true]
        exact fun e' => Nat.find_min (hx Δ) (by omega : i < _) e'.symm)]
      exact ⟨by rw [List.replicate_succ, ← e]; rfl, e', ns, fun c δ => mem_inter.2 ⟨hG c δ, mem_univ _⟩⟩
  obtain ⟨e, e', ns, hG⟩ := early _ le_rfl
  have fail := na (Nat.find (hx Δ) + 1)
  have last := na (Nat.find (hx Δ) + 1 + 1)
  rw [Function.iterate_succ_apply'] at last
  rw [Function.iterate_succ_apply', step _ (fun o => o.elim (na _) fun o => o.elim ns (by omega)) hG, if_neg (by
    rw [e]
    simp only [plan, List.mem_singleton, forall_eq, List.mem_replicate, reduceCtorEq, and_false, if_false,
      List.length_replicate, mem_erase, hk, ne_eq, not_true, false_and, not_false_eq_true])] at fail last
  generalize (freeStep 1 B plan Δ)^[Nat.find (hx Δ)] Stage.start = s at *
  have one : (s.failed 1 (plan s.view) .claim).fails = 1 := (if_pos trivial).trans (congrArg (· + 1) e')
  have named : (plan (s.failed 1 (plan s.view) .claim).view).claims = [{Δ}] := by
    simp only [Stage.failed, e, plan, List.mem_cons, true_or, if_true, List.length_cons, List.length_replicate,
      Nat.add_sub_cancel, hk]
  rw [step _ (fun o => o.elim fail fun o => o.elim ns (by omega)) hG, if_pos (by rw [named]; simp)] at last
  exact last ((if_pos trivial).mpr ⟨{Δ}, by rw [named]; simp, (card_le_card inter_subset_right).trans (by simpa using hB)⟩)

/-- The event of `NarrowColumnClaim`, with `k` for 64. -/
def NarrowFails (k : ℕ) {p V n : ℕ} (a : Fin V ⊕ Fin n → Place p) (θ : Fin V ⊕ Fin n → Column → ℝ) (Δ : Column → Digit)
    (χ : Fin n → Fin V → ZMod p) : Prop :=
  ∃ (u : Fin n → ZMod p) (y : Column → Fin n → ZMod p) (G : Column → Finset Digit),
    (∀ c, Δ c ∈ G c) ∧
    (∀ c, ∀ δ ∈ G c, ∀ l, ∑ v, χ l v * (a (.inl v)).key (θ (.inl v) c) δ + (a (.inr l)).key (θ (.inr l) c) δ
      - dig δ * u l = y c l) ∧
    (∃ c, k < (G c).card) ∧
    ¬ ∃ w : Fin V ⊕ Fin n → ZMod p,
      (∀ i, (a i).Straight (θ i) G (w i)) ∧ ∀ l, u l = ∑ v, χ l v * w (.inl v) + w (.inr l)

/-- The bad event of the column test has chance at least `p^-n` on one place with `f = 1/32`. -/
theorem narrow_errs (p n : ℕ) [Fact p.Prime] (hp : 2 ^ 22 < p) (Δ : Column → Digit) :
    1 / (p : ℝ) ^ n ≤ chance (NarrowFails 64 (bentTest p n) (fun _ _ => 0) Δ) :=
  (column_errs p n hp Δ).trans (chance_mono fun _ ⟨u, y, G, h1, h2, h3, h4⟩ => ⟨u, y, G, h1, h2, exists_gt _ h3, h4⟩)

/-- Control: if a set of just 64 digits counts too, the bad event holds under all weights. -/
theorem narrow_needed (p n : ℕ) [Fact p.Prime] (hp : 2 ^ 22 < p) (Δ : Column → Digit) (χ : Fin n → Fin 1 → ZMod p) :
    NarrowFails 63 (bentTest p n) (fun _ _ => 0) Δ χ := by
  obtain ⟨u, y, G, h1, h2, h3, h4⟩ := column_bound_needed p n hp Δ χ
  refine ⟨u, y, G, h1, h2, by_contra fun hn => ?_, h4⟩
  have := prod_le_pow_card univ (fun c => (G c).card) 63 fun c _ => not_lt.1 fun e => hn ⟨c, e⟩
  rw [card_univ, Fintype.card_fin] at this
  exact absurd (h3.trans_le this) (by norm_num)

theorem later_sets (F B : ℕ) (plan : List (Reply n) → Note n) (Δ : Fin n → Digit) (t k : ℕ) (c : Fin n) :
    ((Stage.step F B plan Δ)^[k + t] Stage.start).G c ⊆ ((Stage.step F B plan Δ)^[t] Stage.start).G c := by
  induction k with
  | zero => rw [Nat.zero_add]
  | succ k ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply']
    exact ((missPassedClaim n F B plan Δ (k + t)).1 c).2.trans ih

/-- The charge of the stop to the column test, at 20 columns, for one draw of weights and linear claims, where the test lies in
this message or in an earlier one that passed. -/
theorem stop_charged [Fact Q.Prime] (F V n : ℕ) (a : Fin V ⊕ Fin n → Place Q) (θ : Fin V ⊕ Fin n → Column → ℝ) (Δ : Column → Digit)
    (plan : (Fin n → Fin V → ZMod Q) → List (Reply 20) → Note 20) :
    chance (fun χ : Fin n → Fin V → ZMod Q => ∃ (t k : ℕ) (u : Fin n → ZMod Q) (y : Column → Fin n → ZMod Q),
      let r := (Stage.step F (2 ^ 88 + 1) (plan χ) Δ)^[t] Stage.start
      let s := (Stage.step F (2 ^ 88 + 1) (plan χ) Δ)^[k + t] Stage.start
      let m := plan χ s.view
      let G := fun c => s.G c ∩ m.column c
      (k = 0 ∨ (Stage.step F (2 ^ 88 + 1) (plan χ) Δ r).view = .pass :: r.view) ∧
      (∀ c, ∀ δ ∈ (plan χ r.view).column c, δ ∈ r.G c → ∀ l, ∑ v, χ l v * (a (.inl v)).key (θ (.inl v) c) δ +
        (a (.inr l)).key (θ (.inr l) c) δ - dig δ * u l = y c l) ∧
      (∀ C ∈ m.claims, ∃ γ ρ z, Fintype.piFinset G ∩ C = linearPass (fun v => a (.inl v)) (fun v => θ (.inl v)) G γ ρ z) ∧
      ¬ s.stop ∧ (Stage.step F (2 ^ 88 + 1) (plan χ) Δ s).stop) ≤ (2 : ℝ) ^ (23.7 : ℝ) / ((Q : ℕ) : ℝ) ^ n := by
  refine (chance_mono ?_).trans (narrowColumnClaim Q V n (by norm_num [Q]) a θ Δ)
  rintro χ ⟨t, k, u, y, hk, sums, sets, ns, st⟩
  obtain ⟨mem, stop, -⟩ := missPassedClaim 20 F (2 ^ 88 + 1) (plan χ) Δ (k + t)
  obtain ⟨fit, big⟩ := stop ns st
  have bent : Stage.Bent (2 ^ 88 + 1) ((Stage.step F (2 ^ 88 + 1) (plan χ) Δ)^[k + t] Stage.start)
      (plan χ ((Stage.step F (2 ^ 88 + 1) (plan χ) Δ)^[k + t] Stage.start).view) := by
    rcases Stage.cases F (2 ^ 88 + 1) (plan χ) Δ ((Stage.step F (2 ^ 88 + 1) (plan χ) Δ)^[k + t] Stage.start) with
      ⟨-, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, ⟨_, -, e⟩ | ⟨-, ⟨-, e⟩ | ⟨-, ⟨b, -⟩ | ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩⟩⟩⟩⟩
    on_goal 5 => exact b
    all_goals rw [e] at st; exact absurd st ns
  obtain ⟨-, C, hC, many, no⟩ := bent
  refine ⟨u, y, _, fun c => mem_inter.2 ⟨(mem c).1, fit c⟩, fun c δ hδ => ?_, big, fun ⟨w, hw, _⟩ => ?_⟩
  · obtain ⟨g, col⟩ := mem_inter.1 hδ
    refine sums c δ ?_ (later_sets F _ _ Δ t k c g)
    cases k with
    | zero => simpa using col
    | succ k =>
      rw [Nat.succ_add, ← Nat.add_succ] at g
      have := later_sets F _ _ Δ (t + 1) k c g
      rw [Function.iterate_succ_apply'] at this
      exact ((missPassedClaim 20 F _ (plan χ) Δ t).2.2 (hk.resolve_left (Nat.succ_ne_zero k))).1 c this
  · obtain ⟨γ, ρ, z, e⟩ := sets C hC
    rcases allOrFewClaim.1 V _ _ _ γ ρ z fun v => ⟨_, hw (.inl v)⟩ with h | h
    · exact no (inter_eq_left.1 (e.trans h))
    · exact absurd (many.trans_le ((congrArg card e).trans_le h)) (lt_irrefl _)

/-- At 20 columns a linear claim on straight places that passes late with no abort is true. -/
theorem late_linear (F : ℕ) (plan : List (Reply 20) → Note 20) (Δ : Column → Digit) (t V : ℕ) (a : Fin V → Place Q)
    (θ : Fin V → Column → ℝ) (w γ : Fin V → ZMod Q) (ρ y : ZMod Q) :
    let s := (Stage.step F (2 ^ 88 + 1) plan Δ)^[t] Stage.start
    let s' := Stage.step F (2 ^ 88 + 1) plan Δ s
    (plan s.view).late → s'.view = .pass :: s.view → ¬ s'.abort → (∀ v, (a v).Straight (θ v) s.G (w v)) →
    linearPass a θ s.G γ ρ y ∈ (plan s.view).claims → ∑ v, γ v * w v = ρ := by
  intro s s' l hv na hs hC
  by_contra ne
  have := ((((missPassedClaim 20 F _ plan Δ t).2.2 hv).2 na).2.2 l _ hC).2
  exact absurd (this.trans_le ((card_le_card inter_subset_right).trans (linearClaim V a θ _ w γ ρ y hs ne))) (lt_irrefl _)

end Glaze.Links.Witness

end
