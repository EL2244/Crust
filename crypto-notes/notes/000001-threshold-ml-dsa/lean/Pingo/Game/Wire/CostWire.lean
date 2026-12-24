import Pingo.Game.Wire.CostVault
import Pingo.Game.Plan

/-! # Pingo: the calls of the outer layer -/
noncomputable section
namespace Pingo.Game.Cost
open Classical Finset Function
open Common Common.Threshold
open scoped ENNReal
variable {Γ : Family} {α : Type} {v : Fees} {C : Finset (Party Γ)}

section Coins
variable {E : (Party Γ → Desk Γ) → (Party Γ → ℕ → Prop) → ℝ≥0∞} {U : Set (Title Γ)} {L : Layout Γ} {list : Place Γ → Salt} (j : Place Γ)
/-- A name that was counted pays for its call `pool`. -/
theorem w_start (hU : (L, list) ∈ U) (y z msg) (pid : Dig) (s : Book Γ) (h : s.table (.other (.digest (.pool L list))) = some pid) :
    worst v.of (vault C L j y z msg (.start pid) s) (fun r => pot v E U r.2) ≤ pot v E U s := by
  unfold vault
  show worst v.of ((if ¬ ∃ M i, s.started pid M i then _ else _ : Keeping Γ Unit) s) _ ≤ _
  have m (x) : Done s.table s.started x → Done s.table (fun p M i => s.started p M i ∨ (p, M, i) = (pid, L, L.S j)) x :=
    fun ⟨p, e, M, i, e'⟩ => ⟨p, e, M, i, .inl e'⟩
  split
  · rename_i n
    show ((v.pool * (L.blocks * L.size) : ℕ) : ℝ≥0∞) + ⨆ _ : Unit, E s.desk s.begun + (v.g * s.calls.length : ℕ) +
      v.pool * credit U s.table (fun p M i => s.started p M i ∨ (p, M, i) = (pid, L, L.S j)) ≤ _
    have : ((L.blocks * L.size : ℕ) : ℝ≥0∞) + credit U s.table (fun p M i => s.started p M i ∨ (p, M, i) = (pid, L, L.S j)) ≤
        credit U s.table s.started := by
      unfold credit
      rw [ENNReal.tsum_eq_add_tsum_ite (L, list), ENNReal.tsum_eq_add_tsum_ite (L, list) (f := fun x => if x ∈ U ∧ ¬ Done s.table s.started x then _ else _),
        if_neg fun t => t.2 ⟨pid, h, L, _, .inr rfl⟩, if_pos ⟨hU, fun ⟨p, e, e'⟩ => n (by cases e.symm.trans h; exact e')⟩, zero_add]
      refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun x => ?_)
      split
      · exact le_rfl
      · split
        · rename_i e; rw [if_pos ⟨e.1, fun d => e.2 (m x d)⟩]
        · exact zero_le
    rw [iSup_unique, pot, add_left_comm, Nat.cast_mul v.pool, ← mul_add]
    exact add_le_add le_rfl (mul_le_mul_right this _)
  · exact add_le_add le_rfl (mul_le_mul_right (credit_mono m) _)
theorem w_coins (hU : (L, list) ∈ U) (y z msg) {h : (x : Ora Γ ⊕ Act Γ) → Keeping Γ (Two Ora.Ans Act.Ans x)}
    (h1 : ∀ c, h (.inl c) = oracle c) (h2 : ∀ a, h (.inr a) = vault C L j y z msg a) (z' : Stage Γ) (s : Book Γ) :
    worst v.of ((pooling L j (.coins list) z').serve h s) (fun r => ((v.rates L).stage L r.1.2 : ℕ) + pot v E U r.2) ≤
      ((v.rates L).stage L z' : ℕ) + pot v E U s := by
  cases z' with
  | named x =>
    simp only [pooling]; split
    · show worst v.of (h (.inl (.other (.digest (.pool L list)))) s >>= fun r => h (.inr (.start r.1)) r.2 >>= fun r' =>
        pure ((some Said.done, Stage.started r.1), r'.2)) _ ≤ _
      rw [worst_bind, h1]
      refine (worst_le (c := ((v.rates L).started Γ.row.active L.blocks L.size : ℕ)) _ fun r => ?_).trans
        ((add_le_add le_rfl (w_name (v := v) (E := E) (U := U) L list s)).trans ?_)
      · split
        · rw [worst_bind, h2]
          exact le_of_eq_of_le (by rfl) ((worst_add ..).trans (add_le_add le_rfl (w_start j hU y z msg _ _ ‹_›)))
        · simp
      · rw [← add_assoc, ← Nat.cast_add]
        exact add_le_add (Nat.cast_le.2 (by simp only [Rates.stage, Rates.begun, Fees.rates]; omega)) le_rfl
    · exact add_le_add (Nat.cast_le.2 (Nat.zero_le _)) le_rfl
  | _ => exact add_le_add (Nat.cast_le.2 (Nat.zero_le _)) le_rfl
end Coins

/-- What the moves pay. -/
def Fees.price (v : Fees) (a : ℕ) : Price := ⟨v.o, 10 * v.o, a * v.kappa, 990 * v.o + v.toss + v.score + v.view, v.prove, v.respond⟩
theorem begun_le (L : Layout Γ) (h : 0 < L.blocks.val * L.size) : fee v.rates L (.inl (.other (some L))) ≤
    10 * v.o + Γ.row.active * v.kappa + (990 * v.o + v.toss + v.score + v.view) * (L.blocks * L.size) := by
  obtain ⟨S, e⟩ : ∃ S, L.size.val = S + 1 := ⟨L.size - 1, by have := Nat.pos_of_mul_pos_left h; omega⟩
  simp only [fee, Fees.rates, Rates.begun, Rates.started, Rates.listed, Rates.tossed, Rates.top, Rates.rooted, Rates.committed,
    Rates.bound, Rates.scored, Rates.last, e]
  ring_nf; omega
/-- The record of the tally fits the desks. -/
def Tied (C : Finset (Party Γ)) (u : Party Γ → ℕ → Option (Command (types Γ))) (d : Party Γ → Desk Γ) (g : Party Γ → ℕ → Prop) : Prop :=
  ∀ i ∉ C, ∀ n, (u i n ≠ none → g i n) ∧ ∀ r ∈ (d i).pool n, u i n = some (.other (some r.L))
def held (v : Fees) (C : Finset (Party Γ)) (u : Party Γ → ℕ → Option (Command (types Γ))) (d : Party Γ → Desk Γ)
    (g : Party Γ → ℕ → Prop) : ℝ≥0∞ := if Tied C u d g then desks v.rates d else ⊤
theorem credit_insert (y : Title Γ) (U : Set (Title Γ)) (t w) :
    credit (insert y U) t w ≤ (if y ∈ U then 0 else y.1.blocks * y.1.size : ℕ) + credit U t w := by
  split
  · rw [Set.insert_eq_of_mem ‹_›]; exact le_add_self
  · rw [← tsum_ite_eq y fun x : Title Γ => ((x.1.blocks * x.1.size : ℕ) : ℝ≥0∞), credit, credit, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x => ?_
    split
    · rename_i e
      rcases e.1 with rfl | e'
      · rw [if_pos rfl]; exact le_self_add
      · rw [if_pos (c := x ∈ _ ∧ _) ⟨e', e.2⟩]; exact le_add_self
    · exact zero_le
theorem credit_naming (x : Move (scheme Γ)) (u : Named Γ) (t w) : credit (naming x u).2.2 t w ≤ (naming x u).1 + credit u.2 t w := by
  unfold naming; split
  · exact le_add_self
  · split
    · exact credit_insert ..
    · exact le_add_self
  · exact le_add_self
/-- The first commands after a step. -/
theorem naming_step (i : Party Γ) (n : ℕ) (x) (u : Named Γ) : (naming (.step i n x) u).2.1 =
    x.elim (fun t => if u.1 i n = none then update u.1 i (update (u.1 i) n (some t)) else u.1) fun _ => u.1 := by
  rcases x with t | y
  · rfl
  · cases y <;> try rfl
    simp only [naming]; split <;> rfl
theorem tied_step {u : Named Γ} {d : Party Γ → Desk Γ} {g g' : Party Γ → ℕ → Prop} (h : Tied C u.1 d g) (i : Party Γ) (n : ℕ) (x) (d' : Desk Γ)
    (hg : ∀ l m, g l m → g' l m) (hx : i ∉ C → x.isLeft → g' i n) (hd : ∀ m ≠ n, d'.pool m = (d i).pool m)
    (hn : i ∉ C → ∀ r ∈ d'.pool n, (∃ r' ∈ (d i).pool n, r'.L = r.L) ∨ ¬ g i n ∧ x = .inl (.other (some r.L))) :
    Tied C (naming (.step i n x) u).2.1 (update d i d') g' := fun l hl m => by
  rw [naming_step]
  by_cases e : (l, m) = (i, n)
  · cases e
    simp only [update_self]
    rcases x with t | y
    · refine ⟨fun _ => hx hl rfl, fun r hr => ?_⟩
      rcases hn hl r hr with ⟨r', a, b⟩ | ⟨a, b⟩
      · have := (h i hl n).2 r' a
        simp only [Sum.elim_inl, this, b, reduceCtorEq, if_false]
      · cases b
        simp only [Sum.elim_inl, if_pos (not_not.1 (mt (h i hl n).1 a)), update_self]
    · refine ⟨fun a => hg _ _ ((h i hl n).1 a), fun r hr => ?_⟩
      rcases hn hl r hr with ⟨r', a, b⟩ | ⟨-, b⟩
      · exact b ▸ (h i hl n).2 r' a
      · cases b
  · have a : (x.elim (fun t => if u.1 i n = none then update u.1 i (update (u.1 i) n (some t)) else u.1) fun _ => u.1) l m = u.1 l m := by
      rcases x with t | y
      · simp only [Sum.elim_inl]; split
        · rcases eq_or_ne l i with rfl | b
          · rw [update_self, update_of_ne fun b => e (by rw [b])]
          · rw [update_of_ne b]
        · rfl
      · rfl
    have b : (update d i d' l).pool m = (d l).pool m := by
      rcases eq_or_ne l i with rfl | b
      · rw [update_self, hd m fun b => e (by rw [b])]
      · rw [update_of_ne b]
    rw [a, b]; exact ⟨fun c => hg _ _ ((h l hl m).1 c), (h l hl m).2⟩
theorem fee_le (p : Public Γ.X) {i n} {d : Desk Γ} {x L j code} (e : d.step p i n x = .inr (L, j, code)) (h : ∀ list, x ≠ .inr (.coins list)) :
    fee v.rates L x ≤ (v.price Γ.row.active).of (.step i n x) := by
  rcases step_inr e with ⟨rfl, a, -⟩ | ⟨y, z, rfl, -, -⟩
  · exact begun_le L a
  · cases y <;> simp only [fee, Rates.paid, Fees.rates, Price.of, Fees.price] <;> first | omega | exact (h _ rfl).elim
theorem w_stepping (s : Small Γ) (p : Public Γ.X) {i : Party Γ} (hi : i ∉ C) (n : ℕ) (x) (u : Named Γ) (b : Book Γ)
    (hb : x.isLeft → ¬ b.begun i n) (t : Tied C u.1 b.desk b.begun) :
    let u' := (naming (.step i n x) u).2
    worst v.of (stepping C p i n x b) (fun r => pot v (held v C u'.1) u'.2 r.2) ≤
      ((v.price Γ.row.active).of (.step i n x) : ℕ) + pot v (held v C u.1) u'.2 b := by
  intro u'
  have tie (d' : Desk Γ) (hd hn) := tied_step t i n x d' (g' := fun l m => b.begun l m ∨ x.isLeft ∧ (l, m) = (i, n))
    (fun _ _ => .inl) (fun _ h => .inr ⟨h, rfl⟩) hd hn
  unfold stepping
  show worst v.of ((match (b.desk i).step p i n x with | .inl d' => _ | .inr (L, j, code) => _ : Keeping Γ _) b) _ ≤ _
  rcases e : (b.desk i).step p i n x with d' | ⟨L, j, code⟩
  · refine le_trans (le_of_eq ?_) le_add_self
    show held v C u'.1 (update b.desk i d') _ + _ + _ = held v C u.1 b.desk b.begun + _ + _
    rw [held, held, if_pos t, if_pos (tie d' (fun _ _ => by rw [step_inl e]) fun _ r hr => .inl ⟨r, step_inl e ▸ hr, rfl⟩),
      desks_same _ _ _ _ (step_inl e)]
  let E (d : Party Γ → Desk Γ) (g : Party Γ → ℕ → Prop) : ℝ≥0∞ := if d = b.desk ∧ g = b.begun then beside v.rates b.desk i n else ⊤
  refine (worst_bind ..).le.trans (le_trans (worst_mono (ψ := fun r => ((v.rates L).stage L r.1.2 : ℕ) + pot v E u'.2 r.2) _ ?_)
    (le_trans (b := ((v.price Γ.row.active).of (.step i n x) + running v.rates ((b.desk i).pool n) : ℕ) + pot v E u'.2 b) ?_ ?_))
  · rintro ⟨r, b'⟩
    have : held v C u'.1 (update b'.desk i ((b.desk i).after n L j r.2)) (fun l m => b'.begun l m ∨ x.isLeft ∧ (l, m) = (i, n)) ≤
        ((v.rates L).stage L r.2 : ℕ) + E b'.desk b'.begun := by
      by_cases a : b'.desk = b.desk ∧ b'.begun = b.begun
      · rw [a.1, a.2, held, if_pos (tie _ (fun m hm => update_of_ne hm ..) fun _ r' hr => ?_), desks_after]
        · exact add_le_add le_rfl (if_pos ⟨rfl, rfl⟩).ge
        · obtain rfl : (⟨L, j, r.2⟩ : Run Γ) = r' := by simpa [Desk.after] using hr
          rcases step_inr e with ⟨a, -, -⟩ | ⟨y, z, -, a, -⟩
          · exact .inr ⟨hb (a ▸ rfl), a⟩
          · exact .inl ⟨_, a, rfl⟩
      · simp only [E, if_neg a, add_top, le_top]
    have := add_le_add (add_le_add this (le_refl ((v.g * b'.calls.length : ℕ) : ℝ≥0∞))) (le_refl (v.pool * credit u'.2 b'.table b'.started))
    obtain ⟨o, z⟩ := r
    cases z <;> exact this.trans (le_of_eq (by simp only [pot, add_assoc]))
  · by_cases c : ∃ list, x = .inr (.coins list)
    · obtain ⟨list, rfl⟩ := c
      rcases step_inr e with ⟨a, -⟩ | ⟨y, z, a, a', rfl⟩
      · cases a
      cases a
      refine (w_coins j ?_ _ _ _ (fun _ => rfl) (fun _ => rfl) z b).trans (add_le_add (Nat.cast_le.2 ?_) le_rfl)
      · simp only [u', naming, (t i hi n).2 _ a']; exact Set.mem_insert ..
      · rw [a']; exact Nat.le_add_left ..
    · refine (worst_serve (w := (v.rates L).w x.getRight?) (fun c => ?_) code (fun r => ((v.rates L).stage L r.2 : ℕ)) b).trans
        (add_le_add ((step_ends v.rates s e).mono (add_le_add (fee_le p e fun _ h => c ⟨_, h⟩) le_rfl)).out le_rfl)
      cases c
      exacts [(w_oracle _).out, (w_vault s ..).out]
  · simp only [pot, held, if_pos t, E, and_self, if_true, desks_eq _ b.desk i n]
    exact le_of_eq (by push_cast; ring)
theorem w_move (s : Small Γ) (p : Public Γ.X) (x : Move (scheme Γ)) (b : Book Γ) (u : Named Γ) :
    worst v.of (move C p x b) (fun r => pot v (held v C (naming x u).2.1) (naming x u).2.2 r.2) ≤
      ((v.price Γ.row.active).of x + v.pool * (naming x u).1 : ℕ) + pot v (held v C u.1) u.2 b := by
  refine le_trans (b := ((v.price Γ.row.active).of x : ℕ) + pot v (held v C u.1) (naming x u).2.2 b) ?_ ?_
  swap
  · simp only [pot]
    refine (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right (credit_naming x u _ _) _))).trans (le_of_eq ?_)
    push_cast; ring
  cases x with
  | oracle z => exact (w_oracle z).out b
  | corrupt => exact le_add_self
  | ideal who x =>
    refine Pays.out (c := 0) (x := move C p (.ideal who x)) (Φ := pot v (held v C u.1) u.2) (.ite (fun _ => .map ?_) fun _ => .pure) b
    cases x <;> unfold resource
    · exact .ite (fun _ => w_inner (.read ..)) fun _ => .pure
    · exact .pure
    · exact .free .get fun _ => .elim .pure fun _ => .map (w_inner (.coins ..))
    · exact .free .get fun _ => .ite (fun _ => .map (w_inner (.coins ..))) fun _ => .pure
    · exact .modify fun _ => by split <;> exact le_rfl
  | step i n x =>
    by_cases t : Tied C u.1 b.desk b.begun
    swap; · simp only [pot, held, if_neg t, top_add, add_top, le_top]
    show worst v.of ((if i ∉ C ∧ (x.isLeft → ¬ b.begun i n) then _ else _ : Keeping Γ _) b) _ ≤ _
    split
    · rename_i h
      exact (worst_bind ..).le.trans (w_stepping s p h.1 n x u b h.2 t)
    · rename_i h
      refine le_trans (le_of_eq ?_) le_add_self
      have := tied_step t i n x (b.desk i) (fun _ _ => id) (fun a c => by_contra fun d => h ⟨a, fun _ => d⟩) (fun _ _ => rfl)
        fun _ r hr => .inl ⟨r, hr, rfl⟩
      rw [update_eq_self] at this
      show held v C _ b.desk b.begun + _ + _ = held v C u.1 b.desk b.begun + _ + _
      rw [held, held, if_pos t, if_pos this]
/-- **The weight of all calls of the outer layer.** -/
theorem wire_weighs (v : Fees) (s : Small Γ) (C : Finset (Party Γ)) (h : Handed Γ) {A : Adversary (scheme Γ) α} {N : Budget}
    (hA : N.Holds A) (o key) : Costs v.of (wire C h A o key) ((v.price Γ.row.active).total N + v.pool * N.a) := by
  refine .intro (le_trans ?_ (le_of_eq (add_zero _)))
  have := serve_tallies (Φ := fun b (u : Named Γ) => pot v (held v C u.1) u.2 b) (w_move (v := v) (C := C) s ⟨key, h.more o⟩) _
    ((costs_iff ..).1 (Price.costs _ hA _)) (hA (⟨key, h.more o⟩, fun i => if i ∈ C then
      some ⟨⟨key, h.more o⟩, h.part o i, ⟨fun _ => none, fun _ => none⟩, fun _ => ⟨fun _ _ => none, 0⟩⟩ else none)).2.2.2.2.1 {}
  have t : Tied C (fun _ _ => none) (fun _ => ⟨fun _ => none, fun _ => none⟩) fun _ _ => False :=
    fun _ _ _ => ⟨fun h => h rfl, fun _ h => nomatch h⟩
  simpa [pot, held, t, desks_start, credit, wire] using this

theorem _root_.Pingo.Game.wireCounts : WireCounts := fun Γ C h A N hr hA o key => by
  have k (v : Fees) {w : Bytes ⊕ Inner Γ → ℕ} {n : ℕ} (e : ∀ x, w x ≤ 1 * v.of x)
      (l : (v.price Γ.row.active).total N + v.pool * N.a ≤ n) : Weighs w (wired C h A o key) n :=
    (costs_iff ..).1 (.cmap (.mono (.scale (wire_weighs v (small hr) C h hA o key) e) (by omega)))
  refine ⟨(calls_iff ..).2 (k ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ?_ ?_), (calls_iff ..).2 (k ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩ ?_ ?_),
    (calls_iff ..).2 (k ⟨0, 0, 0, 0, 0, 0, 1, 0, 0⟩ ?_ ?_), (calls_iff ..).2 (k ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩ ?_ ?_),
    k ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩ ?_ ?_⟩
  any_goals (simp only [Price.total, Fees.price, Fees.o, Budget.calls, mul_comm N.n Γ.row.active, mul_one]; omega)
  all_goals
    rintro (y | y)
    · simp [guesses]
    · cases y <;> simp [guesses, Fees.of]
end Pingo.Game.Cost
