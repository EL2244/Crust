import Graupel.Seeded.Witness.Scheme
import Graupel.Seeded.Proof.Check
/-! # The premises of the claims on one transcript and on one hidden piece can be met, and controls that fail without them -/
noncomputable section
namespace Graupel.Seeded.Witness
open Common Classical Finset Matrix Polynomial Scheme

/-- The steps before the one numbered `r`. -/
def before (r : ℕ) : Set (Fin 5) := {k | (k : ℕ) < r}
theorem before_succ (s : Fin 5) : before (s + 1) ⊆ insert s (before s) := fun k hk => by
  have hk : (k : ℕ) < s + 1 := hk
  show k = s ∨ (k : ℕ) < s
  omega

/-- A whole attempt. The parties in `C` are corrupt and silent. The coin, the statistic and the verdict open through a
coordinator, the commitment in the checked form, and the response by slices. Every party takes the true values, the response if the verdict accepts. -/
theorem attempt_run {N e f P' hN hf hP h} (m : (attempt N e f P' hN hf hP h).Messages)
    (hm : ∀ (s : Fin 5) B t t', (∀ k : Fin 5, k < s → t' k = t k) → m s B t' = m s B t)
    (forms : (z : (attempt N e f P' hN hf hP h).Claim) → Forms _ z) (C H R : List (Fin N))
    (hH : #H.toFinset = e + f + 1) (hR : #R.toFinset + f = N) :
    ∃ t G run, Reads m ∧ IsTrue m t ∧ Sound G t ∧ Run m G named run ∧ corrupted run = C.toFinset ∧
      ∀ s j, (s = (4 : Fin 5) → Accepted P' (t (3 : Fin 5) (0 : Fin 1))) → Event.act j (.take s 1 (t s)) ∈ run := by
  obtain ⟨hex, t, ht⟩ := attempt_reads m hm
  let G : (z : (attempt N e f P' hN hf hP h).Claim) → Option (Forms _ z) :=
    fun z => if z.value = t z.s then some (forms z) else none
  have ready : ∀ s : Fin 5, s ≠ 4 → (attempt N e f P' hN hf hP h).ready s (before s) t :=
    fun _ hs => ⟨fun _ hk => hk, fun h => absurd h hs⟩
  have r : Reached m t G C.toFinset (before 0) := (Reached.start C).mono fun k hk => absurd hk (Nat.not_lt_zero _)
  have r0 := (r.plain ht hH (ready 0 (by decide))).mono (before_succ 0)
  have r1 := (r0.checked ht hH (hs := .inl rfl) (ready 1 (by decide)) (if_pos rfl)).mono (before_succ 1)
  have r2 := (r1.plain ht hH (ready 2 (by decide))).mono (before_succ 2)
  have r3 := (r2.plain ht hH (ready 3 (by decide))).mono (before_succ 3)
  have hG : Sound G t := fun z F hF _ => by
    by_contra hne
    simp [G, hne] at hF
  by_cases hv : Accepted P' (t (3 : Fin 5) (0 : Fin 1))
  · obtain ⟨run, h1, h2, h3⟩ := (r3.sliced ht hH hR (s := (4 : Fin 5)) ⟨fun _ hk => hk, fun _ => hv⟩).mono (before_succ 4)
    exact ⟨t, G, run, hex, ht, hG, h1, h2, fun s j _ => h3 j s (show Fin 5 from s).2⟩
  · obtain ⟨run, h1, h2, h3⟩ := r3
    have low : ∀ s : Fin 5, s ≠ 4 → s ∈ before 4 := fun s hs => show (s : ℕ) < 4 by omega
    exact ⟨t, G, run, hex, ht, hG, h1, h2, fun s j hs => h3 j s (low s fun h => hv (hs h))⟩

/-- Four parties, one corruption, four pieces and the guard 251. -/
abbrev four : Scheme 4 1 1 := attempt 4 1 1 251 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Ten parties, three corruptions, 120 pieces and the guard 7,451. -/
abbrev ten : Scheme 10 3 3 := attempt 10 3 3 7451 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Seven honest parties of ten open all five values beside three corrupt ones, for any messages that read earlier steps and
send 0 for the verdict. -/
theorem ten_run (m : ten.Messages) (hm : ∀ (s : Fin 5) B t t', (∀ k : Fin 5, k < s → t' k = t k) → m s B t' = m s B t)
    (hv : ∀ B t, m (3 : Fin 5) B t = 0) :
    ∃ t G run, Reads m ∧ IsTrue m t ∧ Sound G t ∧ Run m G named run ∧ #(corrupted run) = 3 ∧
      ∀ s j, Event.act j (.take s 1 (t s)) ∈ run := by
  obtain ⟨t, G, run, h1, h2, h3, h4, h5, h6⟩ :=
    attempt_run m hm (fun _ => 0) [7, 8, 9] [0, 1, 2, 3, 4, 5, 6] [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  refine ⟨t, G, run, h1, h2, h3, h4, by rw [h5]; decide, fun s j => h6 s j fun _ => ?_⟩
  have : t (3 : Fin 5) = 0 := (h2 _).trans (sum_eq_zero fun B _ => hv B t)
  rw [this]
  show (ZMod.val 0 + 7451 / 2) / 7451 % 769 = 0
  rw [ZMod.val_zero]

/-- The piece of the set that holds party 0 alone has the messages `c`, and all other messages are 0. -/
def lone (c : four.Values) : four.Messages := fun s B _ => if B = {0} then c s else 0
/-- The first step, which opens the coin. -/
def coin : four.Step := (0 : Fin 5)
/-- The second step, which opens the commitment. -/
def commit : four.Step := (1 : Fin 5)
/-- The whole vector of the coin. -/
abbrev whole : four.Map coin (four.length coin) := 1
theorem lone_reads (c) : Reads (lone c) := fun _ _ _ _ _ _ _ => rfl
theorem zero_mem : ({0} : Finset (Fin 4)) ∈ four.sets := mem_insert_of_mem (by simp [mem_powersetCard])
theorem lone_true (c) : IsTrue (lone c) c := fun s => by
  simp only [lone]
  rw [sum_ite_eq' _ ({0} : Finset (Fin 4)), if_pos zero_mem]
theorem lone_point (c s i t) : point (lone c) s i t = -((i : ℕ) • c s) := by
  rw [point_eq, sum_eq_single_of_mem {0} zero_mem fun B _ hB => by simp [lone, hB]]
  funext a
  simp [lone, g, place]
theorem ready_zero (t : four.Values) : four.ready coin ∅ t :=
  ⟨fun k hk => absurd hk (Fin.not_lt_zero k), fun h => absurd (show (0 : Fin 5) = 4 from h) (by decide)⟩
theorem computes_coin (c past i) : Computes (lone c) past i coin whole (-((i : ℕ) • c coin)) :=
  ⟨∅, 0, ready_zero _, fun _ h => h.elim, by rw [lone_point, one_mulVec]⟩
theorem computes_zero (c past) : Computes (lone c) past 0 coin whole 0 := by simpa using computes_coin c past 0
theorem coin_ne : (0 : four.Vec coin) ≠ 1 := fun h => by
  have : Fact (1 < (four.modulus coin : ℕ)) := ⟨show 1 < q by norm_num [q]⟩
  exact zero_ne_one (congrFun h (0 : Fin 17))
theorem zero_false : ¬ (Event.act 0 (.take coin whole 0) : four.Event).True (lone 1) 1 := fun h =>
  coin_ne (h.trans (one_mulVec _))
theorem valueAt_zero {M n : ℕ} (x : ZMod M) : valueAt (0 : Fin n → (ZMod M)[X]) x = 0 := funext fun _ => eval_zero

/-- Control for the claims on one transcript: if tags do not name sender and receiver, the coordinator returns a party's own tags, and the party takes
its own point as the value. Nobody is corrupt. -/
theorem reflection : ∃ run, Run (lone 1) (fun _ => none) (fun _ _ x => (0, 0, x)) run ∧ corrupted run = ∅ ∧
    ∃ x ∈ run, ¬ x.True (lone 1) 1 := by
  have r := (Run.start (G := fun _ => none) (covers := fun _ _ x => (0, 0, x))).send (computes_zero 1 [])
  have r' := r.decode (j := 0) (F := whole) 0 {0, 1, 2} (by simp) (by decide) fun i _ => by
    rw [valueAt_zero, valueAt_zero]
    split_ifs
    · exact computes_zero 1 _
    · exact .inr ⟨0, i, _, Sym2.eq_swap, rfl, List.mem_cons_self⟩
  rw [valueAt_zero] at r'
  exact ⟨_, r', by ext i; simp [mem_corrupted], _, List.mem_cons_self, zero_false⟩

/-- Control for the claims on one transcript: with `f + 1` corruptions a party takes a false value. -/
theorem too_many : ∃ run, Run (lone 1) (fun _ => none) named run ∧ #(corrupted run) = 2 ∧
    ∃ x ∈ run, ¬ x.True (lone 1) 1 := by
  have r := ((Run.start (m := lone 1) (G := fun _ => none) (covers := named)).corrupt 1).corrupt 2
  have r' := r.decode (j := 0) (F := whole) 0 {0, 1, 2} (by simp) (by decide) fun i hi => by
    rw [valueAt_zero, valueAt_zero]
    split_ifs with h
    · exact computes_zero 1 _
    · refine .inl ?_
      obtain rfl | rfl : i = 1 ∨ i = 2 := by revert h hi; revert i; decide
      all_goals simp
  rw [valueAt_zero] at r'
  refine ⟨_, r', ?_, _, List.mem_cons_self, zero_false⟩
  rw [show corrupted _ = {1, 2} by ext i; simp [mem_corrupted, or_comm]]
  decide

/-- Four parties with the guard `P'`. -/
abbrev guarded (P' : ℕ) (hP : P'.Prime) (h : 4 < P') : Scheme 4 1 1 := attempt 4 1 1 P' (by norm_num) (by norm_num) hP h
/-- Each piece sends 29, and the public part is -2. -/
def edge {P' hP h} : (guarded P' hP h).Messages := fun _ B _ _ => if B = ∅ then (-2 : ℤ) else (29 : ℤ)
theorem sum_sets {α : Type} [AddCommMonoid α] {P' hP h} (x y : α) :
    ∑ B ∈ (guarded P' hP h).sets, (if B = ∅ then x else y) = x + 4 • y := by
  have h0 : (∅ : Finset (Fin 4)) ∉ powersetCard 1 univ := by simp [mem_powersetCard]
  show ∑ B ∈ insert ∅ (powersetCard 1 univ), _ = _
  rw [sum_insert h0, if_pos rfl, sum_congr rfl fun B hB => if_neg (ne_of_mem_of_not_mem hB h0), sum_const]
  simp
/-- These messages open a verdict 0 with four draws at 28.5 from their centres, for any guard. -/
theorem edge_draws {P' hP h} (t) : Draws (edge (P' := P') (hP := hP) (h := h)) t (3 : Fin 5) (0 : Fin 1) 769 (2 ^ (-118 : ℝ)) 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((guarded P' hP h).modulus (3 : Fin 5) : ℕ) := ⟨_, rfl⟩
  have hM0 : M ≠ 0 := by rw [hM]; exact_mod_cast PNat.ne_zero _
  refine ⟨fun B => if B = ∅ then -2 / M else 0.5 / M, fun _ => 0.5, fun B => if B = ∅ then -2 else 29, 0, 0,
    by rw [abs_zero]; positivity, ?_, ?_, fun B _ => ⟨?_, fun hB => ?_⟩⟩
  · rw [sum_sets]; simp; field_simp; norm_num
  · beta_reduce
    rw [← hM, if_pos rfl, if_pos rfl, mul_div_cancel₀ _ hM0, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, round_intCast]
  · simp only [edge]; split_ifs <;> rfl
  · beta_reduce
    rw [← hM, if_neg hB, if_neg hB, mul_div_cancel₀ _ hM0]; norm_num [abs_le]
/-- The premises of `Decodes` but the one on the guard are met, and all parties take the sum 114. -/
theorem edge_run (P' hP h) : ∃ t G run, Reads (edge (P' := P') (hP := hP) (h := h)) ∧ IsTrue edge t ∧ Sound G t ∧
    Run edge G named run ∧ #(corrupted run) = 1 ∧ Draws edge t (3 : Fin 5) (0 : Fin 1) 769 (2 ^ (-118 : ℝ)) 0 ∧
    ∀ j, Event.act j (.take (S := guarded P' hP h) (3 : Fin 5) (n := (guarded P' hP h).length (3 : Fin 5)) 1
      fun _ => (114 : ℤ)) ∈ run := by
  obtain ⟨t, G, run, h1, h2, h3, h4, h5, h6⟩ := attempt_run (edge (P' := P') (hP := hP) (h := h)) (fun _ _ _ _ _ => rfl)
    (fun _ => 0) [3] [0, 1, 2] [0, 1, 2] (by decide) (by decide)
  refine ⟨t, G, run, h1, h2, h3, h4, by rw [h5]; decide, edge_draws t, fun j => ?_⟩
  have : t (3 : Fin 5) = fun _ => ((114 : ℤ) : ZMod _) := funext fun a => by
    refine (congrFun (h2 (3 : Fin 5)) a).trans ((Finset.sum_apply a _ _).trans ?_)
    have := congrArg (Int.cast (R := ZMod ((guarded P' hP h).modulus (3 : Fin 5)))) (sum_sets (P' := P') (hP := hP) (h := h) (-2 : ℤ) 29)
    rw [Int.cast_sum] at this
    exact this
  exact this ▸ h6 (3 : Fin 5) j fun h => absurd h (by decide)
/-- Four parties with the guard 227, which is below `62 K + 2 = 250`. -/
abbrev narrow : Scheme 4 1 1 := guarded 227 (by norm_num) (by norm_num)
/-- Control for the claims on one transcript: under the guard 227 a party takes a verdict 0 that decodes to 1. -/
theorem small_guard : ∃ (m : narrow.Messages) (t : _) (G : _) (run : _), Reads m ∧ IsTrue m t ∧ Sound G t ∧ Run m G named run ∧
    #(corrupted run) = 1 ∧ Draws m t (3 : Fin 5) (0 : Fin 1) 769 (2 ^ (-118 : ℝ)) 0 ∧
    ∃ y, Event.act 0 (.take (S := narrow) (3 : Fin 5) (n := narrow.length (3 : Fin 5)) 1 y) ∈ run ∧
      ((y (0 : Fin 1)).val + 227 / 2) / 227 = 1 := by
  obtain ⟨t, G, run, h1, h2, h3, h4, h5, h6, h7⟩ := edge_run 227 (by norm_num) (by norm_num)
  exact ⟨_, t, G, run, h1, h2, h3, h4, h5, h6, _, h7 0,
    show (((114 : ℤ) : ZMod (227 * 769)).val + 227 / 2) / 227 = 1 by decide +kernel⟩

/-- The claim that the commitment is the true value plus `δ`. -/
def shifted (t : four.Values) (δ : four.Vec commit) : four.Claim := ⟨commit, t commit + δ, .inl rfl⟩
/-- If the forms vanish on `δ`, honest parties take the false claim. -/
theorem false_claim {m : four.Messages} {t} (ht : IsTrue m t) {δ} (hδ : δ ≠ 0) (F : four.Forms (shifted t δ)) :
    ∃ run, ∀ G, G (shifted t δ) = some F → F *ᵥ δ = 0 →
      Run m G named run ∧ corrupted run = ∅ ∧ ∃ x ∈ run, ¬ x.True m t := by
  refine ⟨_, fun G hG hF => ⟨run_check ht (run_open ht Run.start (ready_zero t) (fun _ _ h => h.elim) (H := [0, 1, 2])
    (by decide) whole) (shifted t δ) (D := before 1)
    ⟨fun _ hk => hk, fun h => absurd (show (1 : Fin 5) = 4 from h) (by decide)⟩ (fun i k hk => ?_) (H := [0, 1, 2]) (by decide) hG ?_,
    by ext i; simp [mem_corrupted, takes, sends], .act 0 (.take commit (n := four.length commit) 1 (t _ + δ)),
    List.mem_append_left _ (List.mem_map.2 ⟨0, List.mem_finRange 0, rfl⟩), fun h => ?_⟩⟩
  · obtain rfl : k = coin := Fin.ext (Nat.lt_one_iff.1 hk)
    exact List.mem_append_left _ (mem_takes_one i _)
  · exact (mulVec_add F (t commit) δ).trans (by rw [hF, add_zero]; rfl)
  · have h : t commit + δ = 1 *ᵥ t commit := h
    rw [one_mulVec, add_eq_left] at h
    exact hδ h

theorem exists_kernel (F : four.Map commit (if (four.modulus commit : ℕ) = q then 12 else 19)) : ∃ δ ≠ 0, F *ᵥ δ = 0 := by
  obtain ⟨a, b, hab, h⟩ : ∃ a b : four.Vec commit, a ≠ b ∧ F *ᵥ a = F *ᵥ b := by
    refine Fintype.exists_ne_map_eq_of_card_lt _ ?_
    simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  exact ⟨a - b, sub_ne_zero.2 hab, (mulVec_sub F a b).trans (sub_eq_zero.2 h)⟩

/-- Control for the claims on one transcript: if the forms do not depend on the claim, a false commitment passes, whatever the forms and the
messages are. Nobody is corrupt. -/
theorem fixed_forms (m : four.Messages) (t : four.Values) (ht : IsTrue m t)
    (F : (s : four.Step) → four.Map s (if (four.modulus s : ℕ) = q then 12 else 19)) :
    ∃ run, Run m (fun z => some (F z.s)) named run ∧ corrupted run = ∅ ∧ ∃ x ∈ run, ¬ x.True m t := by
  obtain ⟨δ, h0, h⟩ := exists_kernel (F commit)
  obtain ⟨run, hrun⟩ := false_claim ht h0 (F commit)
  exact ⟨run, hrun _ rfl h⟩

/-- Control for the claims on one transcript: if the messages may be picked after the forms for the claim 0 are drawn, this claim is false and passes,
whatever the forms are. Nobody is corrupt. -/
theorem late_messages (G : (z : four.Claim) → Option (four.Forms z)) (F) (hG : G ⟨commit, 0, .inl rfl⟩ = some F) :
    ∃ m t run, Reads m ∧ IsTrue m t ∧ Run m G named run ∧ corrupted run = ∅ ∧ ∃ x ∈ run, ¬ x.True m t := by
  obtain ⟨δ, h0, h⟩ := exists_kernel F
  let t : four.Values := Function.update 0 commit (-δ)
  obtain ⟨run, hrun⟩ := false_claim (lone_true t) h0 F
  have move : ∀ c : four.Vec commit, c = 0 → G ⟨commit, c, .inl rfl⟩ = some F := fun c hc => by subst hc; exact hG
  exact ⟨_, t, run, lone_reads t, lone_true t, hrun G (move _ (by simp [t])) h⟩

theorem one_call {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (k : V z → α) {P : V z → Prop}
    {E : Set (α × Tab V)} (h : ∀ v T, T z = some v → P v → (k v, T) ∈ E) : mean (ν z) (fun v => ind (P v)) ≤
      (lawWith (ro ν) (.ask z fun v => .ret (k v)) fun _ => none).toOuterMeasure E := by
  refine le_of_le_of_eq ?_ (mean_ind _ (· ∈ E))
  simp only [lawWith, ro_none ν (z := z) (T := fun _ => none) rfl, mean_bind, mean_map, mean_pure]
  exact mean_ind_mono _ fun v _ hv => h v _ (Function.update_self ..) hv

/-- The game of `CheckedForm` can be won: one query on a false commitment wins with chance `p_w^-19`, which is above `2^-266`. -/
theorem one_query : ∃ A : Prog four.Query (fun x => four.Forms x.1) (four.Messages × four.Values × List four.Event),
    A.Calls (fun _ => true) 1 ∧ ((16381 ^ 19 : ℕ) : ENNReal)⁻¹ ≤
      (lawWith (Env.random fun x : four.Query => unif (four.Forms x.1)).answer A fun _ => none).toOuterMeasure
        {((m, t, run), table) | Reads m ∧ IsTrue m t ∧ Run m (fun z => table ⟨z, t z.s⟩) named run ∧ #(corrupted run) ≤ 1 ∧
          ∃ x ∈ run, ¬ x.True m t} := by
  have hδ : (1 : four.Vec commit) ≠ 0 := fun h => by
    have : Fact (1 < (four.modulus commit : ℕ)) := ⟨show 1 < 16381 by norm_num⟩
    exact one_ne_zero (congrFun h (0 : Fin 1536))
  choose run hrun using false_claim (lone_true 0) hδ
  let x : four.Query := ⟨shifted 0 1, (0 : four.Values) commit⟩
  refine ⟨.ask x fun F => .ret (lone 0, 0, run F), ⟨le_rfl, fun _ => trivial⟩, ?_⟩
  have h := mean_forms (r := if (four.modulus commit : ℕ) = q then 12 else 19)
    (show (four.modulus commit : ℕ).Prime by show Nat.Prime 16381; norm_num) hδ
  rw [show (four.modulus commit : ℕ) ^ (if (four.modulus commit : ℕ) = q then 12 else 19) = 16381 ^ 19 by
    rw [if_neg (show ¬ (four.modulus commit : ℕ) = q from by show ¬ 16381 = q; norm_num [q])]; rfl] at h
  refine h.symm.trans_le (one_call (fun x : four.Query => unif (four.Forms x.1)) x
    (fun F => (lone 0, (0 : four.Values), run F)) fun F T hT hF => ?_)
  obtain ⟨h1, h2, h3⟩ := hrun F (fun z => T ⟨z, (0 : four.Values) z.s⟩) hT hF
  exact ⟨lone_reads 0, lone_true 0, h1, by simp [h2], h3⟩

/-- A tag that names sender, receiver, step and vector, but no kind of message. -/
def oneKind {N e f} {S : Scheme N e f} (a r : Fin N) : S.Act → Fin N × Fin N × S.Act
  | .send s _ y => (a, r, .send s 0 y)
  | .take s _ y => (a, r, .send s 0 y)
/-- A commitment other than 0 whose slice for party 0 is 0. -/
def flat : Fin 1536 → ZMod 16381 := Pi.single 0 (-1) + Pi.single 1 1
theorem flat_slice : (reedSolomon 4 1536 (0 : Fin 10) : Matrix _ _ (ZMod 16381)) *ᵥ flat = 0 := by
  funext a
  rw [flat, mulVec_add, mulVec_single, mulVec_single]
  simp [reedSolomon, place]
theorem flat_ne : flat ≠ 0 := fun h => by
  have := congrFun h 1
  simp only [flat, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (show (1 : Fin 1536) ≠ 0 by decide), zero_add] at this
  exact absurd this (by decide)
/-- Control for the claims on one transcript: if slices of points and slices of the sum are of one kind, the network replays to party 0 the slices of
points that were sent to it, and the party takes a false commitment. There are ten parties, and nobody is corrupt. -/
theorem merged_kinds : ∃ (m : ten.Messages) (t : _) (run : _), Reads m ∧ IsTrue m t ∧ Run m (fun _ => none) oneKind run ∧
    corrupted run = ∅ ∧ ∃ x ∈ run, ¬ x.True m t := by
  obtain ⟨s₀, h₀⟩ : ∃ s : ten.Step, s = (0 : Fin 5) := ⟨_, rfl⟩
  let s₁ : ten.Step := (1 : Fin 5)
  let B₀ : Finset (Fin 10) := {0, 1, 2}
  let c : ten.Values := Function.update (fun _ => 0) s₁ flat
  let m : ten.Messages := fun s B _ => if B = B₀ then c s else 0
  have hB : B₀ ∈ ten.sets := mem_insert_of_mem (mem_powersetCard.2 ⟨subset_univ _, by decide⟩)
  have hc : c s₁ = flat := Function.update_self ..
  have ht : IsTrue m c := fun s => by simp only [m]; rw [sum_ite_eq' _ B₀, if_pos hB]
  have hs : ∀ i, ten.slice s₁ 0 *ᵥ point m s₁ i c = 0 := fun i => by
    rw [point_eq, sum_eq_single_of_mem B₀ hB fun B _ hB => by simp [m, hB], mulVec_smul]
    rw [show m s₁ B₀ c = c s₁ from if_pos rfl, show ten.slice s₁ 0 *ᵥ c s₁ = 0 by rw [hc]; exact flat_slice, smul_zero]
  have r0 := run_open (G := fun _ => none) (covers := oneKind) ht Run.start (s := s₀) (D := ∅)
    (by subst h₀; exact ⟨fun k hk => absurd hk (Fin.not_lt_zero k), fun h => absurd h (by decide)⟩) (fun _ _ h => h.elim) (H := [0, 1, 2, 3, 4, 5, 6])
    (by decide) (n := ten.length s₀) 1
  have r1 := run_sends r0 (s := s₁) (D := before 1) ⟨fun _ hk => hk, fun h => absurd h (by decide)⟩ (fun i k hk => by
    obtain rfl : k = s₀ := h₀ ▸ Fin.ext (Nat.lt_one_iff.1 hk)
    exact List.mem_append_left _ (mem_takes_one i _)) (List.finRange 10) (ten.slice s₁ 0)
  have r2 := r1.gather (j := 0) (s := s₁) 0 {1, 2, 3, 4, 5, 6, 7} (by decide) fun i _ =>
    .inr ⟨i, 0, _, rfl, ?_, List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)⟩
  · refine ⟨m, c, _, fun _ _ _ _ _ _ _ => rfl, ht, r2, by ext i; simp [mem_corrupted, takes, sends], _, List.mem_cons_self,
      fun h => flat_ne ?_⟩
    have h : 0 = 1 *ᵥ c s₁ := h
    rw [one_mulVec, hc] at h
    exact h.symm
  · simp only [oneKind, hs, mulVec_zero]

/-- The premises of `HiddenPiece` are met by messages that differ at all steps after the coin. All parties take the coin. Party 0, which
lacks the hidden seed, then sends its point of the commitment and is corrupted. -/
theorem hidden_met (c c' : four.Values) (h : c' coin = c coin) :
    ∃ run, Run (lone c) (fun _ => none) named run ∧ corrupted run = {0} ∧ (∀ x ∈ run, x.True (lone c) c) ∧ (∀ j, .act j (.take coin whole (c coin)) ∈ run) ∧
      .act 0 (.send commit (n := four.length commit) 1 0) ∈ run ∧ (∀ s B, B ≠ {0} → lone c' s B = lone c s B) ∧
      ∀ s, Opened {0} run s → lone c' s {0} c' = lone c s {0} c := by
  have r0 := run_open (lone_true c) (Run.start (G := fun _ => none) (covers := named)) (ready_zero c) (fun _ _ h => h.elim) (H := [1, 2, 3])
    (by decide) whole
  have r1 := r0.send (i := 0) (s := commit) (n := four.length commit) (F := 1) (y := 0)
    ⟨before 1, c, ⟨fun _ hk => hk, fun h => absurd (show (1 : Fin 5) = 4 from h) (by decide)⟩, fun k hk => by
      obtain rfl : k = coin := Fin.ext (Nat.lt_one_iff.1 hk)
      exact List.mem_append_left _ (mem_takes_one 0 _), by rw [lone_point]; simp⟩
  refine ⟨_, r1.corrupt 0, by ext i; simp [mem_corrupted, takes, sends], oneTranscript _ _ _ _ _ _ _ _ (lone_reads c)
    (lone_true c) (fun _ _ h => absurd h (by simp)) (r1.corrupt 0)
    (card_le_one.2 fun a ha b hb => by simp [mem_corrupted, takes, sends] at ha hb; rw [ha, hb]), fun j => by simp [mem_takes_one], by simp,
    fun s B hB => by funext t; simp [lone, hB], ?_⟩
  rintro s ⟨i, hi, n, F, y, hx⟩
  simp only [List.mem_cons, List.mem_append, takes, sends, List.mem_map, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx | ⟨j, -, hx⟩ | ⟨j, -, hx⟩ <;> cases hx
  · exact absurd (mem_singleton_self _) hi
  · simp [lone, h]

/-- Control for the claims on one hidden piece: a point of a party outside the hidden set depends on the hidden message. -/
theorem opened_shows : ∃ run, Run (lone 0) (fun _ => none) named run ∧ corrupted run = ∅ ∧
    ¬ Run (lone 1) (fun _ => none) named run := by
  have hc : corrupted [(.act 1 (.send coin whole 0) : four.Event)] = ∅ := by ext i; simp [mem_corrupted]
  refine ⟨[.act 1 (.send coin whole 0)], Run.start.send (by simpa using computes_coin 0 [] 1), hc, fun h => ?_⟩
  have := oneTranscript _ _ _ _ _ _ _ _ (lone_reads 1) (lone_true 1) (fun _ _ h => absurd h (by simp)) h (by simp [hc]) _
    List.mem_cons_self
  have h : (0 : four.Vec coin) = whole *ᵥ point (lone 1) coin 1 1 := this
  rw [one_mulVec, lone_point] at h
  exact coin_ne.symm (by simpa using h)

/-- Control for the claims on one hidden piece: if a corrupt party lies outside the set, a value is taken that no honest party outside it has opened. -/
theorem outside_corrupt : ∃ past, Run (lone 0) (fun _ => none) named (.act 2 (.take coin whole 0) :: past) ∧
    corrupted past = {1} ∧ ¬ Opened {0} past coin := by
  have r := ((Run.start (G := fun _ => none) (covers := named)).corrupt 1).send (computes_zero 0 _)
  have r' := r.decode (j := 2) (F := whole) 0 {0, 1, 2} (by simp) (by decide) fun i hi => by
    rw [valueAt_zero, valueAt_zero]
    split_ifs with h
    · simpa using computes_coin 0 _ 2
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by revert h hi; revert i; decide
      · exact .inr ⟨0, 2, _, rfl, rfl, List.mem_cons_self⟩
      · exact .inl (by simp)
  rw [valueAt_zero] at r'
  refine ⟨_, r', by ext i; simp [mem_corrupted], ?_⟩
  rintro ⟨i, hi, n, F, y, hx⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx <;> cases hx
  exact hi (mem_singleton_self _)

/-- Four parties with degree 1 and `f = 0`. -/
abbrev noFault : Scheme 4 1 0 := attempt 4 1 0 251 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Control for the claims on one hidden piece: at `f = 0` a party outside the set takes a value from its own point, which it has not sent, and the point of
a party in the set. -/
theorem own_point : ∃ (past : List noFault.Event) (s : noFault.Step),
    Run (fun _ _ _ => 0) (fun _ => none) named (.act 1 (.take s (n := noFault.length s) 1 0) :: past) ∧ corrupted past = ∅ ∧ ¬ Opened {0} past s := by
  have hc : ∀ past i, Computes (S := noFault) (fun _ _ _ => 0) past i (0 : Fin 5) (n := noFault.length (0 : Fin 5)) 1 0 :=
    fun _ _ => ⟨∅, 0, ⟨fun k hk => absurd hk (Fin.not_lt_zero k), fun h => absurd h (by decide)⟩, fun _ h => h.elim,
      by simp [point]⟩
  have r := (Run.start (G := fun _ => none) (covers := named)).send (hc [] 0)
  have r' := r.decode (j := 1) (s := (0 : Fin 5)) (n := noFault.length (0 : Fin 5)) (F := 1) 0 {0, 1} (by simp) (by decide)
    fun i hi => by
      rw [valueAt_zero, valueAt_zero]
      split_ifs with h
      · exact hc _ 1
      · obtain rfl : i = 0 := by revert h hi; revert i; decide
        exact .inr ⟨0, 1, _, rfl, rfl, List.mem_cons_self⟩
  rw [valueAt_zero] at r'
  refine ⟨_, _, r', by ext i; simp [mem_corrupted], ?_⟩
  rintro ⟨i, hi, n, F, y, hx⟩
  cases List.mem_singleton.1 hx
  exact hi (mem_singleton_self _)
end Graupel.Seeded.Witness
