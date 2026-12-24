import Rime.Proof.OpenForm.CountMove
import Rime.Proof.OpenForm.Plan
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open Shared.Games.Lifted (leaves_any leaves_map leaves_fixed)
open scoped ENNReal
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} {ℓ : Line} {W : World ℓ.n}

def one (p : Prop) : ℝ≥0∞ := if p then 1 else 0
theorem one_le (p : Prop) : one p ≤ 1 := by unfold one; split <;> simp
def Rare (p : Prog Z V α) (E : α → Prop) (ε : ℝ≥0∞) : Prop := ∀ g, avg (fixed g p) (fun a => one (E a)) ≤ ε
theorem rare_never {p : Prog Z V α} {E : α → Prop} (h : Leaves (¬ E ·) p) (ε) : Rare p E ε := fun _ =>
  avg_le fun a m => by simp [one, leaves_fixed _ h a m]
theorem rare_after (p : Prog Z V α) {f : α → Prog Z V β} {E ε} (h : ∀ a, Rare (f a) E ε) : Rare (p >>= f) E ε := fun g => by
  rw [avg_fix_bind]; exact avg_le fun a _ => h a g
theorem rare_before {p : Prog Z V α} {f : α → Prog Z V β} {E E' ε} (h : Rare p E ε) (h' : ∀ a, ¬ E a → Leaves (¬ E' ·) (f a)) :
    Rare (p >>= f) E' ε := fun g => by
  rw [avg_fix_bind]
  refine (avg_mono fun a _ => ?_).trans (h g)
  by_cases c : E a
  · exact avg_le fun b _ => (one_le _).trans (by simp [one, c])
  · exact rare_never (h' a c) _ g
theorem rare_via {p : Prog Z V α} {h : (z : Z) → Prog Z' V' (V z)} {E ε} (hp : Rare p E ε)
    (e : ∀ g z, ∃ v, fixed g (h z) = .pure v) : Rare (p.via h) E ε := fun g => by
  rw [fix_via g fun z => (e g z).choose_spec]; exact hp _
theorem card_seed : (Fintype.card Seed : ℝ≥0∞) = 2 ^ 384 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem rare_unif [Fintype α] [Nonempty α] (L : List α) :
    Rare (sample (unif α) : Prog Z V α) (· ∈ L) (L.length / Fintype.card α) := fun g => by
  show avg ((unif α).bind .pure) _ ≤ _
  rw [PMF.bind_pure, avg, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, one, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul, mul_comm]
  refine mul_le_mul_right (Nat.cast_le.2 ((card_le_card fun x hx => ?_).trans (List.toFinset_card_le L))) _
  simpa using hx
theorem rare_seed (L : List Seed) : Rare (sample (unif Seed) : Prog Z V Seed) (· ∈ L) (L.length / 2 ^ 384) :=
  card_seed ▸ rare_unif L
theorem leaves_imp {P P' : α → Prop} {p : Prog Z V α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
variable (g : Group (setting ℓ W)) (a : Share (setting ℓ W))
theorem rare_offer (L : List Seed) : Rare (offer g a) (·.1 ∈ L) (L.length / 2 ^ 384) :=
  rare_before (rare_seed L) fun _ h => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => h
def Again {γ : Type} (L : List Seed) (y : γ × Open.Link ℓ W × List (Note (setting ℓ W))) : Prop :=
  y.2.2.any (· matches .offer) ∧ ∃ o ∈ y.2.1.offer, o.1 ∈ L
theorem rare_signer (L : List Seed) (room : Room) (x : Req ℓ W) (s : Open.Link ℓ W) :
    Rare (Open.step g a room x s) (Again L) (L.length / 2 ^ 384) := by
  cases x with
  | offer =>
    rw [Open.step]; split
    · exact rare_before (rare_offer g a L) fun o h ⟨_, _, e, m⟩ => h (by cases e; exact m)
    · exact rare_never (by simp [Leaves, Again, pure]) _
  | commit u salt S =>
    rw [Open.step]; split
    · split
      · refine rare_after _ fun _ => ?_
        split
        · exact rare_before (rare_offer g a L) fun o h ⟨_, _, e, m⟩ => h (by cases e; exact m)
        · exact rare_never (by simp [Leaves, Again, pure]) _
      · exact rare_never (by simp [Leaves, Again, pure]) _
    · exact rare_never (by simp [Leaves, Again, pure]) _
  | reveal u pick cms sealed ctx M =>
    refine rare_never ?_ _
    rw [Open.step]; split
    · split
      · refine leaves_any _ fun _ => ?_
        dsimp only; split
        · refine leaves_any _ fun _ => leaves_any _ fun _ => ?_
          split
          · refine leaves_any _ fun rnd => ?_
            show ¬ Again L _
            cases W.identity.sign _ _ _ rnd <;> simp [Again]
          · simp [Leaves, Again, pure]
        · simp [Leaves, Again, pure]
      · simp [Leaves, Again, pure]
    · simp [Leaves, Again, pure]
  | sign u sd sig =>
    refine rare_never ?_ _
    rw [Open.step]; split
    · split
      · refine leaves_any _ fun _ => ?_
        split
        · exact leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => by
            simp [Leaves, Again, pure]
        · simp [Leaves, Again, pure]
      · simp [Leaves, Again, pure]
    · simp [Leaves, Again, pure]
def draws (s : State ℓ W) : ℕ := weight 0 0 1 s
theorem le_draws {s : State ℓ W} {n : ℕ} {l : Wire ℓ W} (h : s.links[n]? = some l) : l.drawn.length ≤ draws s :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨l, List.mem_of_getElem? h, by simp⟩)
theorem Moves.once {s s' : State ℓ W} (h : Moves False s s') (c : ¬ Twice s) : ¬ Twice s' := by
  rintro ⟨l, m, d⟩
  rcases h with h | ⟨l₀, -, h2, h⟩ | ⟨n, l₀, l', h1, h, -, h3 | ⟨⟨⟩, -⟩⟩
  · exact c ⟨l, h ▸ m, d⟩
  · rw [h, List.mem_append, List.mem_singleton] at m
    rcases m with m | rfl
    exacts [c ⟨l, m, d⟩, d (h2 ▸ List.nodup_nil)]
  · rcases List.mem_or_eq_of_mem_set (h ▸ m) with m | rfl
    exacts [c ⟨l, m, d⟩, c ⟨l₀, List.mem_of_getElem? h1, h3 ▸ d⟩]
theorem rare_message (x : Call ℓ W) (s : State ℓ W) (c : ¬ Twice s) :
    Rare (answer none id x s) (Twice ·.2) (draws s / 2 ^ 384) := by
  by_cases k : x.isCarry
  · cases x <;> simp only [Call.isCarry, Bool.false_eq_true] at k
    rw [answer]; split
    · next l hl =>
      split
      · intro τ
        refine le_trans (rare_before (E := Again l.drawn) (rare_via (rare_via (rare_signer _ _ _ _ _ _) ?_) ?_) ?_ τ)
          (ENNReal.div_le_div_right (Nat.cast_le.2 (le_draws hl)) _)
        · rintro τ (_ | _ | _ | _) <;> exact ⟨_, rfl⟩
        · exact fun _ _ => ⟨_, rfl⟩
        · refine fun y h => leaves_any _ fun e => ?_
          rintro ⟨l', m, d⟩
          rcases List.mem_or_eq_of_mem_set m with m | rfl
          · exact c ⟨l', m, d⟩
          · have old : l.drawn.Nodup := by_contra fun d' => c ⟨l, List.mem_of_getElem? hl, d'⟩
            refine d ?_
            dsimp only; split
            · next t =>
              cases e : y.2.1.offer with
              | none => exact old
              | some o => exact List.nodup_cons.2 ⟨fun m => h ⟨t, o, e, m⟩, old⟩
            · exact old
      · exact rare_never (p := pure (none, s)) (E := (Twice ·.2)) c _
    · exact rare_never (p := pure (none, s)) (E := (Twice ·.2)) c _
  · have := moves none id x s
    rw [eq_false k] at this
    exact rare_never (leaves_imp this fun y h => Moves.once h c) _
def ahead (s : State ℓ W) (m : ℕ) : ℝ≥0∞ := one (Twice s) + (2 * draws s * m + m ^ 2 : ℕ) / 2 ^ 385
theorem ahead_step (τ) (x : Call ℓ W) (s : State ℓ W) (m : ℕ) :
    avg (fixed τ (answer none id x s)) (fun y => ahead y.2 m) ≤ ahead s (m + 1) := by
  have h1 : avg (fixed τ (answer none id x s)) (fun y => one (Twice y.2)) ≤ one (Twice s) + draws s / 2 ^ 384 := by
    by_cases c : Twice s
    · exact (avg_le fun _ _ => (one_le _).trans (by simp [one, c])).trans le_self_add
    · exact (rare_message x s c τ).trans le_add_self
  have h2 : avg (fixed τ (answer none id x s)) (fun y => ((2 * draws y.2 * m + m ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 385) ≤
      (2 * (draws s + 1) * m + m ^ 2 : ℕ) / 2 ^ 385 := avg_le fun y hy => by
    have : draws y.2 ≤ draws s + 1 := (leaves_fixed _ (moves none id x s) y hy).weight 0 0 1
    exact ENNReal.div_le_div_right (Nat.cast_le.2 (by gcongr)) _
  unfold ahead
  rw [avg_add]
  refine (add_le_add h1 h2).trans ?_
  rw [add_assoc, show (draws s : ℝ≥0∞) / 2 ^ 384 = (2 * draws s : ℕ) / 2 ^ 385 by
    rw [pow_succ' (2 : ℝ≥0∞) 384, Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_div_mul_left _ _ two_ne_zero (by simp)],
    ← ENNReal.add_div, ← Nat.cast_add]
  exact add_le_add_right (ENNReal.div_le_div_right (Nat.cast_le.2 (by nlinarith)) _) _
theorem twice_le (τ) (p : Prog (Call ℓ W) Call.Reply α) (m : ℕ) (h : Law.Calls (!Call.isOra ·) p m) (s : State ℓ W) :
    avg (fixed τ (p.serve (answer none id) s)) (fun r => one (Twice r.2)) ≤ ahead s m := by
  induction p generalizing s m with
  | ret a => exact (avg_pure _ _).trans_le le_self_add
  | draw q k ih => exact (avg_bind q _ _).trans_le (avg_le fun b hb => ih b m (h b hb) s)
  | ask x k ih =>
    refine (avg_fix_bind τ (answer none id x s) _ _).trans_le ?_
    by_cases o : x.isOra
    · cases x <;> simp only [Call.isOra, Bool.false_eq_true] at o
      refine avg_le fun r hr => ?_
      have e : r.2 = s := leaves_fixed (P := fun y => y.2 = s) _ (leaves_map _ fun _ => rfl) r hr
      rw [e]; exact ih r.1 m (h.2 r.1) s
    · obtain ⟨h1, h2⟩ := h
      simp only [o, Bool.not_false, Bool.toNat_true] at h1 h2
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact (avg_mono fun r _ => ih r.1 m (h2 r.1) r.2).trans (ahead_step τ x s m)
theorem true_eq_avg (p : PMF Bool) : p true = avg p fun b => one b := by
  simp [avg, one, tsum_fintype]
theorem run_eq (τ) (E : State ℓ W → N ℓ W Bool) (A : Attacker ℓ W) : fixed τ (run E A) true =
    avg (fixed τ ((A ()).serve (answer none id) .empty)) fun r => fixed τ (E r.2) true := by
  simp only [true_eq_avg]; exact avg_fix_bind τ ((A ()).serve (answer none id) .empty) _ _
theorem repeats : Repeats := fun ℓ W τ A m h => by
  rw [run_eq]
  refine (le_of_eq (congrArg _ (funext fun r => ?_))).trans ((twice_le τ (A ()) m (h ()) .empty).trans (le_of_eq ?_))
  · rw [true_eq_avg]; exact (avg_pure _ _).trans (by simp)
  · simp [ahead, one, Twice, State.empty, draws, weight]
end Rime.OpenForm.Blame
