import Pingo.Game.Wire.Cost
import Pingo.Lasting.Proof.Lines

/-! # Pingo: what the public steps cost

Each call of an oracle or of the vault has a rate. Each stage of a pool and each state of a block has a potential, which pays for
the steps that can still follow, and a message pays a constant. -/
noncomputable section
namespace Pingo.Game.Cost
open Classical Finset Function
open Common Common.Threshold
open Coin (Score)
variable {Γ : Family} {α : Type}

/-- The sizes of a row. -/
structure Small (Γ : Family) : Prop where (T : Γ.row.T ≤ 17) (active : Γ.row.active ≤ 17) (N : Γ.row.N ≤ 25)
theorem small (h : Lasting.OnLine Γ.row) : Small Γ :=
  let ⟨_, _, _, a, _, b, c⟩ := h.small; ⟨a, b.trans a, c⟩

/-- The rates. The potential pays for all but `named`, `prove` and `respond`, which the message pays. -/
structure Rates where (o fresh start named kappa leaf point note commit cells gate reply score answer prove respond : ℕ)
/-- The roots in a list of step 4. -/
def rootsOf (m : Place Γ → Roots Γ) : List Dig := (List.finRange _).flatMap fun p => (List.finRange _).filterMap (m p).root
def noted : Option (In Γ) → ℕ | some (.toss m) => (rootsOf m).length | _ => 0
namespace Rates
variable (V : Rates)
/-- The weight of a call in a step on the message `y`. -/
def w (y : Option (In Γ)) : Ora Γ ⊕ Act Γ → ℕ
  | .inl _ => V.o | .inr .fresh => V.fresh | .inr (.start _) => V.start + V.named | .inr (.result _) => 0
  | .inr (.kappa ..) => V.kappa | .inr (.leaf ..) => V.leaf | .inr (.point _) => V.point + V.note * noted y
  | .inr (.commit ..) => V.commit | .inr (.cells ..) => V.cells | .inr (.gate ..) => V.gate | .inr (.reply ..) => V.reply
  | .inr (.score ..) => V.score | .inr (.prove ..) => V.prove | .inr (.answer ..) => V.answer + V.respond
def last : ℕ := 495 * V.o + V.answer
def scored (S : ℕ) : ℕ := V.o + 2 * S * V.o + V.last
def bound (S : ℕ) : ℕ := 17 * V.o + S * (146 * V.o + V.score) + V.scored S
def committed (S : ℕ) : ℕ := 2 * V.o + V.reply + V.bound S
def rooted (S : ℕ) : ℕ := V.commit + S * (V.o + V.cells) + V.committed S
def idle : ℕ := V.o + 17 * V.gate + V.last
/-- The potential of a block with `S` attempts. -/
def block (S : ℕ) : Block Γ → ℕ
  | .idle => V.idle | .approved _ | .proved .. => V.last | .rooted _ => V.rooted S | .committed .. => V.committed S
  | .bound .. => V.bound S | .scored .. => V.scored S | .used => 0
def top (S : ℕ) : ℕ := V.o + 17 * V.gate + V.rooted S
def tossed (B S : ℕ) : ℕ := V.o + B * V.top S
def listed (B S : ℕ) : ℕ := V.o + V.point + V.note * (17 * B) + V.tossed B S
def started (a B S : ℕ) : ℕ := a * V.kappa + B * (S * V.leaf + 2 * S * V.o) + V.listed B S
def begun (a B S : ℕ) : ℕ := V.o + V.start + V.started a B S
/-- The potential of a pool. -/
def stage (L : Layout Γ) : Stage Γ → ℕ
  | .named _ => V.begun Γ.row.active L.blocks L.size | .started _ => V.started Γ.row.active L.blocks L.size
  | .rooted .. => V.listed L.blocks L.size | .tossed .. => V.tossed L.blocks L.size
  | .ready x .. => ∑ b, if b < L.blocks then V.block L.size (x.block b) else 0
  | .ended => 0
/-- What a message pays. -/
def paid : In Γ → ℕ
  | .coins _ => V.named | .reveal .. => 2 * V.o | .prove .. => V.prove | .answer .. => V.respond | _ => 0
theorem block_le (S : ℕ) (z : Block Γ) : V.block S z ≤ V.top S := by
  cases z <;> simp only [block, top, rooted, committed, bound, scored, idle] <;> omega
end Rates

section Pieces
variable {Q : Type} {R : Q → Type} {w : Q → ℕ} {o : ℕ} {node : ℕ → Dig → Dig → Prog Q R Dig} (hn : ∀ p x y, Costs w (node p x y) o)
include hn
theorem costs_tree (leaf : ℕ → Dig) (d p : ℕ) : Costs w (tree node leaf d p) ((2 ^ d - 1) * o) := by
  induction d generalizing p with
  | zero => exact Ends.zero
  | succ d ih =>
    refine ((ih _).bind fun _ => (ih _).bind fun _ => hn ..).mono (le_of_eq ?_)
    obtain ⟨k, e⟩ : ∃ k, 2 ^ d = k + 1 := ⟨2 ^ d - 1, by have := Nat.one_le_two_pow (n := d); omega⟩
    rw [pow_succ, e, show (k + 1) * 2 - 1 = k + k + 1 by omega, Nat.add_sub_cancel]; ring
theorem costs_path (leaf : ℕ → Dig) (n d p : ℕ) : Costs w (path node leaf n d p) ((2 ^ (d + n) - 2 ^ d) * o) := by
  induction n generalizing d p with
  | zero => exact Ends.zero
  | succ n ih =>
    refine ((costs_tree hn leaf d _).bind fun _ => (ih _ _).bind (b := 0) fun _ => Ends.zero).mono ?_
    rw [add_zero, ← add_mul, show d + (n + 1) = d + 1 + n by ring]
    refine Nat.mul_le_mul_right _ ?_
    have := Nat.pow_le_pow_right two_pos (Nat.le_add_right (d + 1) n)
    rw [pow_succ] at *; omega
theorem costs_climb (l : List Dig) (p : ℕ) (x : Dig) : Costs w (climb node p x l) (l.length * o) := by
  induction l generalizing p x with
  | nil => exact Ends.zero
  | cons y l ih =>
    have : Costs w (climb node p x (y :: l)) (o + l.length * o) := by
      unfold climb; exact Ends.ite (fun _ => (hn ..).bind fun _ => ih ..) fun _ => (hn ..).bind fun _ => ih ..
    exact this.mono (by rw [List.length_cons, Nat.succ_mul, add_comm])
end Pieces
theorem depth_le (L : Layout Γ) : L.depth ≤ 16 := (Nat.clog_le_iff_le_pow one_lt_two).2 L.size.2.le
theorem pow_depth (L : Layout Γ) : 2 ^ L.depth - 1 ≤ 2 * L.size.val := by
  unfold Layout.depth
  rcases Nat.lt_or_ge 1 L.size.val with h | h
  · have := Nat.pow_pred_clog_lt_self one_lt_two h
    have e : Nat.clog 2 L.size.val = (Nat.clog 2 L.size.val).pred + 1 := (Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)).symm
    rw [e, pow_succ]; omega
  · rw [Nat.clog_of_right_le_one h]; omega
theorem steer_calls (ρ : JointTest.Rules) (k : KeyOnly.Public) (mu : Bytes) (x : Pad 10) :
    (steer ρ k mu x).Calls (fun _ => true) 128 := by
  unfold steer JointTest.challenges
  exact .bind_le (a := 64 * 1) (b := 64 * 1 + 0) (.each fun _ => .call_one _)
    (fun _ => .bind (.each fun _ => .map (.call_one _)) fun _ => .pure _ _) le_rfl
theorem levels_calls {S : Folding.Shape} (r l : ℕ) (h : S.Digest) (v : Fin r → F × F) :
    (Folding.levels (S := S) r l h v).Calls (fun _ => true) r := by
  induction r generalizing l h with
  | zero => trivial
  | succ r ih => exact (Prog.Calls.call_one _).bind_le (fun _ => (ih ..).bind (b := 0) fun _ => trivial) (by omega)
theorem coins_calls (π : Folding.Proof Γ.shape F) : (Folding.coins π).Calls (fun _ => true) 11 :=
  (Prog.Calls.call_one _).bind_le (fun _ => (levels_calls ..).bind fun _ => (Prog.Calls.call_one _).bind (b := 0) fun _ => trivial) le_rfl
/-- A place is active in at most `T'` turns. -/
theorem turns_le (L : Layout Γ) (j : Place Γ) (c : ℕ) :
    ∑ n : Place Γ, (if L.Uses n ∧ Γ.Active n j then c else 0) ≤ Γ.row.active * c := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ((card_le_card (t := univ.biUnion fun a : Slot Γ => {n : Place Γ | n.val < Γ.turns ∧ Γ.seat j n a = j})
    fun n hn => ?_).trans ((card_biUnion_le_card_mul _ _ 1 fun a _ => card_le_one.2 fun n hn n' hn' => ?_).trans (by simp)))
  · obtain ⟨⟨u, -⟩, a, e⟩ := (mem_filter.1 hn).2
    exact mem_biUnion.2 ⟨a, mem_univ _, mem_filter.2 ⟨mem_univ _, u, e⟩⟩
  · obtain ⟨u, e⟩ := (mem_filter.1 hn).2; obtain ⟨u', e'⟩ := (mem_filter.1 hn').2
    have := congrArg Fin.val (e.trans e'.symm)
    simp only [Family.seat, Nat.mod_eq_of_lt u, Nat.mod_eq_of_lt u'] at this
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' _ this) n.2 n'.2)
theorem roots_le (s : Small Γ) (L : Layout Γ) (m : Place Γ → Roots Γ) (h : ∀ p, (m p).Shaped L p) :
    (rootsOf m).length ≤ 17 * L.blocks := by
  have (p : Place Γ) : ((List.finRange _).filterMap (m p).root).length ≤ L.blocks := by
    rw [List.length_filterMap_eq_countP, ← mul_one L.blocks.val, ← sum_below, Fin.sum_univ_def]
    generalize List.finRange (2 ^ 16) = l
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.countP_cons, List.map_cons, List.sum_cons, add_comm]
      refine add_le_add ?_ ih
      split
      · rw [if_pos (((h p).2 b).1 ‹_›).1]
      · exact Nat.zero_le _
  rw [rootsOf, List.length_flatMap, ← Fin.sum_univ_def]
  exact (sum_le_card_nsmul _ _ _ fun p _ => this p).trans (by simpa using Nat.mul_le_mul_right _ s.T)

section Steps
variable (s : Small Γ) (V : Rates) (y : Option (In Γ)) (key : KeyOnly.Public) (L : Layout Γ) (j : Place Γ)
theorem c_hash (z : Other Γ) : Costs (V.w y) (hash z) V.o := .call _ le_rfl
theorem c_dig (p : Point Γ) : Costs (V.w y) (dig p) V.o := .call _ le_rfl
theorem c_act (x : Act Γ) : Costs (V.w y) (act x) (V.w y (.inr x)) := .call _ le_rfl
theorem c_fips {p : P α} {a : ℕ} (h : p.Calls (fun _ => true) a) : Costs (V.w y) (fips p) (a * V.o) :=
  Ends.via (w := fun _ => V.o) (fun _ => c_hash V y _) (.all h fun _ => le_rfl)
theorem c_ora {p : Prog (Ora Γ) Ora.Ans α} {a : ℕ} (h : p.Calls (fun _ => true) a) :
    Costs (V.w y) (onOracles p : Acts Γ α) (a * V.o) := by
  unfold onOracles
  exact Ends.via (R := Ora.Ans) (R' := Two Ora.Ans Act.Ans) (w := fun _ => V.o)
    (fun z => .call (R := Two Ora.Ans Act.Ans) (.inl z) le_rfl) (.all h fun _ => le_rfl)
theorem c_node (pid b i) (p : ℕ) (x z : Dig) : Costs (V.w y) (nodeOf pid b i p x z) V.o := c_dig ..
theorem c_digest (pk : PK) (m : Bytes) : Costs (V.w y) (fips (digest call pk m)) (2 * V.o) :=
  c_fips V y (Prog.Calls.digest (k := 1) (fun _ => .call_one _) pk m)
theorem c_roots (pid g : Dig) (d : Coins) :
    Ends (V.w y) (fun r => V.stage L r.2) (roots L j pid g d) (V.started Γ.row.active L.blocks L.size) := by
  unfold roots
  refine .mono (.bind (.mono (.every_sum (a := fun n => if L.Uses n ∧ Γ.Active n j then V.kappa else 0) fun n => ?_) (turns_le L j _))
    fun κ => .bind (.below (a := L.size * V.leaf + 2 * L.size * V.o) fun b => ?_) (b := V.listed L.blocks L.size) fun z => .pure ?_) ?_
  · split
    · exact .cmap (c_act ..)
    · exact .zero
  · exact .ite (fun _ => .bind (.below fun k => c_act ..) fun x => .mono (.bind (costs_tree (c_node V y _ _ _) ..) (b := 0)
      fun _ => .zero) (Nat.mul_le_mul_right _ (pow_depth L))) fun _ => .zero
  · split
    · exact le_rfl
    · exact Nat.zero_le _
  · simp only [Rates.started]; omega
include s
theorem c_pooling (y : In Γ) (z : Stage Γ) :
    Ends (V.w (some y)) (fun r => V.stage L r.2) (pooling L j y z) (V.paid y + V.stage L z) := by
  unfold pooling; split
  · refine .ite (fun _ => .mono (.bind (c_dig ..) fun _ => .bind (a := V.start + V.named) (c_act ..) (b := V.started Γ.row.active L.blocks L.size)
      fun _ => .pure le_rfl) ?_) fun _ => .pure (Nat.zero_le _)
    simp only [Rates.stage, Rates.paid, Rates.w, Rates.begun]; omega
  · refine .mono (.bind (a := 0) (c_act ..) fun _ => .elim (.pure (Nat.zero_le _)) fun _ => c_roots ..) ?_
    simp only [Rates.stage, Rates.paid, Rates.w]; omega
  · refine .ite (fun h => .mono (.bind (c_dig ..) fun _ => .bind (a := V.point + V.note * noted _) (c_act ..) (b := V.tossed L.blocks L.size)
      fun _ => .pure le_rfl) ?_) fun _ => .pure (Nat.zero_le _)
    have := Nat.mul_le_mul_left V.note (roots_le s L _ h.2)
    simp only [Rates.stage, Rates.paid, Rates.w, Rates.listed, noted]; omega
  · refine .ite (fun h => .mono (.bind (c_dig ..) (b := L.blocks * V.top L.size) fun _ => .pure ?_) ?_) fun _ => .pure (Nat.zero_le _)
    · rw [← sum_below]
      exact sum_le_sum fun b _ => by split <;> [exact V.block_le ..; exact le_rfl]
    · simp only [Rates.stage, Rates.paid, Rates.tossed]; omega
  · exact .pure (Nat.zero_le _)
variable (x : Pool Γ) (m : Place Γ → Roots Γ) (tr : Dig) (b : Serial)
theorem slots : Fintype.card (Slot Γ) ≤ 17 := by simpa using s.active
theorem c_reveal (mu cm sum) (z : Block Γ) :
    Ends (V.w y) (fun r => V.block L.size r.2) (reveal L j x tr b mu cm sum z) (V.block L.size z) := by
  unfold reveal; split
  · refine .mono (.bind (c_dig ..) fun _ => .bind (.every (a := V.gate) (slots s) fun _ => .ite (fun _ => .cmap (c_act ..)) fun _ => .zero)
      (b := V.last) fun _ => .pure le_rfl) ?_
    simp only [Rates.block, Rates.idle]; omega
  · refine .ite (fun _ => .mono (.bind (c_dig ..) fun _ => .bind (c_dig ..) fun _ => .bind (a := V.reply) (c_act ..) (b := V.bound L.size)
      fun _ => .pure le_rfl) ?_) fun _ => .pure (Nat.zero_le _)
    simp only [Rates.block, Rates.w, Rates.committed]; omega
  · exact .pure (Nat.zero_le _)
theorem c_score (sd z ct mu cm sum) :
    Ends (V.w y) (fun r => V.block L.size r.2) (score key L j x tr b sd z ct mu cm sum) (V.bound L.size) := by
  unfold score
  refine .mono (.bind (.every (slots s) fun _ => c_dig ..) (b := L.size * (146 * V.o + V.score) + V.scored L.size) fun _ =>
    .ite (fun _ => .bind (.below fun k => ?_) fun _ => .pure le_rfl) fun _ => .pure (Nat.zero_le _)) ?_
  · exact .mono (.bind (.every (slots s) fun _ => c_hash ..) fun _ => .bind (c_fips V y (steer_calls ..)) fun _ => .bind (c_hash ..)
      (b := V.score) fun _ => .elim .zero fun _ => .cmap (c_act ..)) (by omega)
  · simp only [Rates.bound]; omega
theorem c_answer (k pick o π ct) : Costs (V.w y) (answer L j x m tr b k pick o π ct) (V.respond + V.last) := by
  unfold answer
  refine .ite (fun _ => .mono (.bind (c_hash ..) fun _ => .bind (.every (a := 29 * V.o) (slots s) fun p => ?_)
    (b := 1 * V.o + (V.answer + V.respond)) fun _ => .ite (fun _ => .bind (c_ora V y (.call_one _)) fun _ => .cmap (c_act ..))
      fun _ => .zero) ?_) fun _ => .zero
  · unfold checked
    refine .mono (.bind (c_dig ..) fun _ => .bind (costs_climb (c_node V y _ _ _) ..) fun _ => .bind (c_hash ..) fun _ =>
      .bind (c_ora V y (coins_calls _)) (b := 0) fun _ => .zero) ?_
    have := Nat.mul_le_mul_right V.o ((List.length_take_le L.depth (π p).path).trans (depth_le L))
    omega
  · simp only [Rates.last]; omega
theorem c_blocking (ok) (y : In Γ) (z : Block Γ) :
    Ends (V.w (some y)) (fun r => V.block L.size r.2) (blocking key L j x m tr b ok y z) (V.paid y + V.block L.size z) := by
  unfold blocking; split
  · unfold commit
    refine .mono (.bind (a := V.commit) (c_act ..) fun _ => .bind (.below fun _ => .bind (c_hash ..) (b := V.cells) fun _ => c_act V _ (.cells ..)) (b := V.committed L.size)
      fun _ => .pure le_rfl) ?_
    simp only [Rates.block, Rates.paid, Rates.w, Rates.rooted]; omega
  · exact .elim (.pure (Nat.zero_le _)) fun _ => .ite (fun _ => .bind (c_digest ..) fun _ => c_reveal s ..) fun _ => .pure (Nat.zero_le _)
  · exact .mono (c_score s ..) (Nat.le_add_left ..)
  · unfold proving
    refine .elim (.pure (Nat.zero_le _)) fun _ => .ite (fun _ => .mono (.bind (c_hash ..) fun _ => .bind (a := V.prove) (c_act ..)
      (b := (2 ^ (0 + L.depth) - 2 ^ 0) * V.o + V.last) fun _ => .elim (.pure (Nat.zero_le _)) fun _ =>
        .bind (costs_path (c_node V _ _ _ _) ..) fun _ => .pure le_rfl) ?_) fun _ => .pure (Nat.zero_le _)
    have := Nat.mul_le_mul_right V.o (pow_depth L)
    simp only [Rates.block, Rates.paid, Rates.w, Rates.scored, zero_add, pow_zero]; omega
  · exact .map (c_answer s ..)
  · exact .ite (fun _ => .map (c_answer s ..)) fun _ => .pure (Nat.zero_le _)
  · exact .pure (Nat.zero_le _)
/-- **A message to a pool.** -/
theorem c_step (ok) (y : In Γ) (z : Stage Γ) :
    Ends (V.w (some y)) (fun r => V.stage L r.2) (z.step key ok L j y) (V.paid y + V.stage L z) := by
  unfold Stage.step; split
  · exact c_pooling s ..
  · rename_i b x m tr _
    refine .ite (fun h => .map (.mono (.weaken (c_blocking s V key L j x m tr b ok y _)
      (b := ∑ b' ∈ univ.erase b, if b' < L.blocks then V.block L.size (x.block b') else 0) fun r => ?_) ?_))
      fun _ => .pure (Nat.le_add_left ..)
    · simp only [Rates.stage]
      rw [← sum_erase_add _ _ (mem_univ b), update_self, if_pos h]
      exact add_le_add (sum_le_sum fun b' hb => by rw [update_of_ne (ne_of_mem_erase hb)]) le_rfl
    · simp only [Rates.stage]
      rw [← sum_erase_add univ _ (mem_univ b), if_pos h]; omega
  · exact .pure (Nat.le_add_left ..)
end Steps
end Pingo.Game.Cost
