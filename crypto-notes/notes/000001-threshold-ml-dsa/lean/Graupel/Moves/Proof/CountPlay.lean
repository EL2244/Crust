import Graupel.Moves.Proof.CountOrder
import Graupel.Moves.Proof.CountStep
import Graupel.Adaptive.Keys.Proof.Staged
import Graupel.Adaptive.Whole.Proof.SignCount
/-! # Across resharing under adaptive corruption: the players' calls to the stores -/
noncomputable section
namespace Graupel.Reshare.Moves.Count
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Proof
open Graupel.Proof.Whole (sided costs_call costs_map costs_then costs_add costs_le costs_ite costs_via costs_serve costs_drawn)
open Graupel.Falls (Spent spent_of costs_of_two)
open Graupel.Adaptive.After (spent_map staged rate)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} {ι Q α β : Type} {R : Q → Type} {a b : ℕ}

/-! ## What is set aside for corruptions -/
/-- The sum of the prices f of all machines that are not corrupted. -/
def due [Fintype ι] (f : ι → ℕ) (bad : ι → Prop) : ℕ := ∑ i, if bad i then 0 else f i
theorem due_fall [Fintype ι] (f : ι → ℕ) {bad : ι → Prop} {i : ι} (h : ¬ bad i) : f i + due f (fun j => j = i ∨ bad j) ≤ due f bad := by
  unfold due
  rw [show f i = ∑ j, if j = i then f j else 0 by simp, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = i
  · subst e; simp [h]
  · simp [e]
theorem due_grow [Fintype ι] {f' : ι → ℕ} (f δ : ι → ℕ) {bad bad' : ι → Prop} (e : bad' = bad) (h : ∀ i, f' i ≤ f i + δ i) :
    due f' bad' ≤ due f bad + ∑ i, δ i := by
  subst e; unfold due; rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by have := h i; split_ifs <;> omega
theorem length_update [DecidableEq ι] (f : ι → List α) (i : ι) (y : α) (j) : (update f i (y :: f i) j).length = (f j).length + if j = i then 1 else 0 := by
  by_cases e : j = i
  · subst e; simp
  · simp [e]
/-- The amount n pays for the calls of p and for the amount Φ that is set aside in its last state. -/
def Within (w : Q → ℕ) (p : Prog Q R (α × ι)) (Φ : ι → ℕ) (n : ℕ) : Prop := ∀ k m, n + k ≤ m → Spent w p m fun r m => Φ r.2 + k ≤ m
theorem within_of {w : Q → ℕ} {p : Prog Q R (α × ι)} {Φ : ι → ℕ} {c n : ℕ} (h : Whole.Costs w p c) (l : Leaves (fun r => c + Φ r.2 ≤ n) p)
    (le : c ≤ n) : Within w p Φ n := fun _ _ u => spent_of h l (by omega) fun _ _ _ _ => by omega
theorem leaves_of (p : Prog Q R α) {P : α → Prop} (h : ∀ a, P a) : Leaves P p := bind_pure p ▸ leaves_bind (leaves_true p) fun a _ => h a
theorem costs_staged {I I' Q' α' C D Z σ τ : Type} {R' : Q' → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
    {host : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {last : α → σ → Prog (Q' ⊕ Z) (Two R' V) α'} {lost}
    {first : I' → Prog (Q' ⊕ Z) (Two R' V) (I × τ)} {early : (x : Q) → τ → Prog (Q' ⊕ Z) (Two R' V) (R x × τ)}
    {choose : C → τ → Prog (Q' ⊕ Z) (Two R' V) (IdealKeygen.Bodies × τ)} {move : D → τ → Prog (Q' ⊕ Z) (Two R' V) (Bool × σ)} {w : Q → ℕ} {w' : Q' → ℕ} {g K : ℕ}
    (Ψ : τ → ℕ) (Φ : σ → ℕ) (h0 : ∀ i, Within (sided w' 0) (first i) Ψ a) (h1 : ∀ x s, Within (sided w' 0) (host x s) Φ (Φ s + w x))
    (h2 : ∀ x t, Within (sided w' 0) (early x t) Ψ (Ψ t + w x)) (h3 : ∀ c t, Within (sided w' 0) (choose c t) Ψ (Ψ t + g))
    (h4 : ∀ d t, Within (sided w' 0) (move d t) Φ (Ψ t + g)) (h5 : ∀ y s, Whole.Costs (sided w' 0) (last y s) 0)
    {A : I → Prog _ (Adaptive.After.Staged R D C) α}  (hA : ∀ i, Whole.Costs (rate w g) (A i) K) (i) :
    Whole.Costs w' ((staged ν host last lost first early choose move).run A i) (a + K) := by
  refine Falls.costs_run _ (fun k s m => Sum.elim (Ψ ·.2) (Φ ·.2) s + k ≤ m) (b := 0) (fun _ _ _ _ _ _ => by omega) ?_ ?_ hA i
    (spent_map (h0 i (0 + K) _ (by omega)) fun _ _ => id)
  · rintro ((x | d) | c) k (⟨_ | _, t⟩ | s) m u <;> simp only [Sum.elim_inl, Sum.elim_inr, rate] at u
    exacts [spent_map (h2 x t k m (by omega)) fun _ _ => id, spent_map (h2 x t k m (by omega)) fun _ _ => id,
      spent_map (h1 x s.2 k m (by omega)) fun _ _ => id, show Ψ t + k ≤ m by omega, spent_map (h4 d t k m (by omega)) fun _ _ => id,
      show Φ s.2 + k ≤ m by omega, spent_map (h3 c t k m (by omega)) fun _ _ => id, show Ψ t + k ≤ m by omega, show Φ s.2 + k ≤ m by omega]
  · rintro y (_ | ⟨_ | _, s⟩) m -
    exacts [trivial, trivial, (h5 y s).mono (Nat.zero_le _)]
variable {F : Prims E L kem.CT}
theorem corrupt_step (w : Log (scheme F)) (i r x o n) : (w.add (.step i r x o n)).Corrupt = w.Corrupt := funext fun _ => by simp [Log.Corrupt, Log.add]
theorem corrupt_fall (w : Log (scheme F)) (i) : (w.add (.corrupt i)).Corrupt = fun j => j = i ∨ w.Corrupt j :=
  funext fun _ => by simp [Log.Corrupt, Log.add]
theorem costs_none (p : Prog Q R α) : Whole.Costs (fun _ => 0) p 0 := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b _ => ih b
  | ask _ _ ih => exact ⟨le_rfl, ih⟩
theorem costs_of_many [Fintype ι] {o : ι → Q → Bool} (f : ι → ℕ) {p : Prog Q R α} {n : ι → ℕ} (h : ∀ r, Law.Calls (o r) p (n r)) :
    Whole.Costs (fun x => ∑ r, f r * (o r x).toNat) p (∑ r, f r * n r) := by
  induction p generalizing n with
  | ret => trivial
  | draw _ _ ih => exact fun b hb => ih b fun r => h r b hb
  | ask x _ ih =>
    refine ⟨sum_le_sum fun r _ => Nat.mul_le_mul_left _ (h r).1, fun y => (ih y fun r => (h r).2 y).mono (Nat.le_sub_of_add_le ?_)⟩
    rw [← sum_add_distrib]
    exact sum_le_sum fun r _ => by rw [← Nat.mul_add, Nat.sub_add_cancel (h r).1]
theorem costs_side {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {w : Q → ℕ} (p : Prog Z V α) (f : (z : Z) → Prog (Q ⊕ Z') (Two R V') (V z))
    (h : ∀ z, Whole.Costs (sided w 0) (f z) 0) : Whole.Costs (sided w 0) (p.via f) 0 := costs_via h (costs_none p)

/-! ## Calls of the PRF and other calls -/
variable (F) (S : Source) (test : Test E) (pass : Keys → Bool) (fin : Bytes × Sig → Players F → Prog Oracles Oracles.Ans β) (lost : β)
/-- A call of the PRF weighs a, and another call b. -/
def fare (a b : ℕ) (x : Door L kem) : ℕ := if x.asks then a else b
theorem costs_oracles (z : Query kem.CT) : Whole.Costs (sided (fare a b) 0) (oracles (L := L) z) a := by
  rcases z with z | z; exacts [costs_call _ (Nat.zero_le _), costs_call _ le_rfl]
theorem costs_serving {w : Door L kem → ℕ} {v : Ask E L kem.CT → ℕ} (join : ∀ d m s ek r me k rid pad,
    w (.join d m) + w (.key s ek (.point r me k rid pad)) ≤ v (.key (.point r me k rid pad))) (key : ∀ s ek x, w (.key s ek x) ≤ v (.key x))
    (h s ek mark x l) : Whole.Costs (sided w 0) (serving F h s ek mark x l) (v x) := by
  rcases x with z | x | x
  · exact costs_map (costs_call _ (Nat.zero_le _))
  · trivial
  · refine costs_map (costs_ite (fun _ => ?_) trivial)
    cases x <;> first | exact costs_call _ (key ..) | exact costs_le (costs_call _ le_rfl) (fun _ => costs_call _ le_rfl) (join ..)
variable {F S} {A : Adversary F S} {q M : ℕ} {n : L.Place → ℕ} (h : Bounded F A q M n)
include h
theorem costs_players (i) :
    Whole.Costs (fare a b) ((players F S test pass fin lost).run A i) (a * q + (27000 * a + 17000 * b) * M) := by
  let Φ (g : Players F) := due (fun s => 27000 * a * (g.past s).length) g.log.Corrupt
  refine (costs_staged (a := 0) (w := fun x => if x.isOracle then a else 27000 * a + 17000 * b) (g := 27000 * a + 17000 * b) (fun _ => 0) Φ
    (fun _ => within_of (costs_map (costs_side _ _ fun _ => costs_call _ le_rfl)) (leaves_map _ fun _ => le_rfl) le_rfl) ?_ ?_
    (fun _ _ => within_of (c := 0) (costs_map (Whole.costs_sample _)) (leaves_map _ fun _ => Nat.zero_le _) (Nat.zero_le _))
    (fun _ _ => within_of (c := b) (costs_map (costs_call _ le_rfl)) (leaves_map _ fun _ => by simp [Φ, due]; omega) (by omega))
    (fun _ _ => costs_side _ _ fun _ => costs_call _ le_rfl)
    (fun i => (costs_of_two (h i).1 (h i).2.1).weaken (by rintro ((_ | _) | _) <;> exact le_rfl) le_rfl) i).mono (zero_add _).le
  · rintro (z | ⟨i, run, x⟩ | i | _) g
    · exact within_of (costs_map (costs_oracles z)) (leaves_map _ fun _ => (add_comm ..).le) (Nat.le_add_left ..)
    all_goals show Within _ _ _ (_ + (27000 * a + 17000 * b)); simp only [playing]
    · split_ifs
      swap; · exact within_of (c := 0) trivial (show 0 + Φ g ≤ _ by omega) (Nat.zero_le _)
      refine within_of (c := 17000 * b) (costs_drawn fun s => costs_le (m := 0) (costs_serve (w := toll 0 b (2 * b) fun _ => 2 * b)
        (costs_serving F (fun _ _ _ _ _ _ _ _ _ => (two_mul b).ge) (fun _ _ x => by cases x <;> simp [fare, Door.asks, toll] <;> omega) _ _ _ _)
        (tolled_all ..) _) (fun _ => trivial) (by omega))
        (leaves_bind (leaves_true _) fun s _ => leaves_bind (leaves_true _) fun y _ => ?_) (by omega)
      refine (Nat.add_le_add_left (due_grow (fun s => 27000 * a * (g.past s).length) (fun s => 27000 * a * if s = i then 1 else 0) (corrupt_step ..)
        fun j => (congrArg (27000 * a * ·) (length_update g.past i _ j)).trans_le (Nat.mul_add ..).le) _).trans ?_
      simp only [Φ, ← mul_sum, sum_ite_eq', mem_univ, if_true]; omega
    · split_ifs with c
      · exact within_of (c := 0) trivial (show 0 + Φ g ≤ _ by omega) (Nat.zero_le _)
      have := due_fall (fun s => 27000 * a * (g.past s).length) c
      exact within_of (costs_add (costs_call (n := b) _ le_rfl) fun _ => costs_map (costs_via costs_oracles (costs_history F _ _)))
        (leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => by simp only [Φ, corrupt_fall]; omega) (by simp only [Φ]; omega)
    · exact within_of (c := 0) trivial (show 0 + Φ g ≤ _ by omega) (Nat.zero_le _)
  · intro x g
    have : Whole.Costs (sided (fare a b) 0) (waiting F x g) (if x.isOracle then a else 27000 * a + 17000 * b) := by
      rcases x with z | _ | i | _
      exacts [costs_map (costs_oracles z), trivial,
        costs_ite (fun _ => costs_map (costs_call _ (show b ≤ 27000 * a + 17000 * b by omega))) trivial, trivial]
    exact within_of this (leaves_of _ fun _ => (add_comm ..).le) (Nat.le_add_left ..)

/-! ## Capsules -/
theorem sends_players {u : Seat L → ℕ} {f : L.Place → ℕ} (cap : Capped u f) (c : Door L kem → Bool)
    (key : ∀ s ek x, (c (.key s ek x)).toNat ≤ toll (E := E) 0 0 0 u (.key x)) (rest : ∀ x, ¬ (x matches .key ..) → c x = false) (i) :
    Law.Calls c ((players F S test pass fin lost).run A i) (∑ r, f r * n r) := by
  let w : Move (scheme F) → ℕ | .step _ _ x => ∑ r ∈ told x, f r | _ => 0
  have ora (z : Query kem.CT) : Whole.Costs (sided (c · |>.toNat) 0) (oracles (L := L) z) 0 := by
    rcases z with z | z; exacts [costs_call _ le_rfl, costs_call _ (by simp [rest])]
  have one (x : Door L kem) (u : ¬ (x matches .key ..)) : Whole.Costs (sided (c · |>.toNat) 0) (door x) 0 := costs_call _ (by simp [rest x u])
  refine ((Falls.Signer.costs_run (e := 0) (n := ∑ r, f r * n r) (Adaptive.After.pays_staged (w := w) (k := 0) (a := 0) (b := 0)
    (fun _ => costs_map (costs_side _ _ fun _ => costs_call _ le_rfl)) ?_ ?_ (fun _ _ => costs_map (Whole.costs_sample _))
    (fun _ _ => costs_map (one (.pick _) nofun)) fun _ _ => costs_side _ _ fun _ => costs_call _ le_rfl)
    (fun i => (costs_of_many f (h i).2.2).weaken ?_ le_rfl) i).mono (by omega)).calls fun _ => le_rfl
  · rintro (z | ⟨i, run, x⟩ | i | _) g
    · exact costs_map (ora z)
    · exact costs_ite (fun _ => costs_drawn fun s => costs_add (m := 0) (costs_serve (costs_serving F
        (fun _ _ _ _ _ _ _ _ _ => by rw [rest (.join ..) nofun]; exact (zero_add _).trans_le (key ..)) key _ _ _ _)
        ((tolled_step _ run x s fun q me e ok => (cap q me ok).trans_eq
          ((sum_pair ok.2.2.ne).symm.trans (congrArg (∑ r ∈ ·, f r) (told_start e).symm))).mono (zero_add _).le) _) fun _ => trivial) trivial
    · exact costs_ite (fun _ => costs_add (n := 0) (m := 0) (one (.fall ..) nofun) fun _ => costs_map (costs_side _ _ ora)) trivial
    · trivial
  · rintro (z | _ | i | _) g
    exacts [costs_map (ora z), trivial, costs_ite (fun _ => costs_map (one (.fall ..) nofun)) trivial, trivial]
  · rintro (((_ | ⟨_, _, x⟩ | _ | _) | _) | _)
    any_goals exact Nat.zero_le _
    exact (sum_le_sum (g := fun r => f r * (decide (r ∈ told x)).toNat) fun r m => by simp [m]).trans (sum_le_sum_of_subset (subset_univ _))
theorem counted_players : Counted ((players F S test pass fin lost).run A) (q + 2 ^ 16 * M) (2 ^ 16 * M) n := fun i =>
  ⟨Law.calls_mono ((costs_players test pass fin lost h (a := 1) (b := 0) i).calls fun x => by unfold fare; cases x.asks <;> rfl) (by omega),
    Law.calls_mono ((costs_players test pass fin lost h (a := 0) (b := 1) i).calls fun x => by unfold fare; cases x.asks <;> rfl) (by omega),
    Law.calls_mono (sends_players test pass fin lost h (capped_all 1) _ (fun _ _ x => by cases x <;> rfl)
      (fun x u => by cases x <;> first | rfl | exact (u rfl).elim) i) (by rw [← mul_sum]; omega),
    fun s => Law.calls_mono (sends_players test pass fin lost h (capped_one s) _
      (fun _ _ x => by cases x <;> simp [Door.toward, toll]; split_ifs <;> simp [*])
      (fun x u => by cases x <;> first | rfl | exact (u rfl).elim) i) (by split_ifs with m <;> simp [m])⟩
end Count
theorem played : Played := fun S _ _ _ F A _ _ _ _ b _ =>
  ⟨Count.orderly_players F S _ _ _ _ A, Count.counted_players _ _ _ _ b, fun _ _ => Count.kemTerms_players F S _ _ _ _ A ..⟩
end Graupel.Reshare.Moves
