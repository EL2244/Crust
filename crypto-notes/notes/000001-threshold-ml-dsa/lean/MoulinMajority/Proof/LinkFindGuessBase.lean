import MoulinMajority.Proof.ByteGauss
import MoulinMajority.Proof.LinkGuessBase
import MoulinMajority.Proof.LinkMachBase
open Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Tell
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss MoulinMajority.Linking.Guess
open Moulin.Engine (nth)
open scoped ENNReal
variable {Q α β γ Z σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

theorem guess (τ : Bytes) : avg (unif Stream) (fun u => indB (decide (u.read 0 192 = τ))) ≤ 1 / 2 ^ 1536 := by
  let e : Fin 192 → Fin (2 ^ 25) := fun i => ⟨i, i.2.trans (by norm_num)⟩
  have m := Byte.marginal (β := Fin 256) (inst := inferInstanceAs (Fintype Stream)) (inst' := inferInstance) e
    fun a b h => Fin.ext (congrArg Fin.val h :)
  let w : Fin 192 → Fin 256 := fun i => τ.getD i 0
  calc _ ≤ avg (unif Stream) ((fun v => indB (decide (v = w))) ∘ fun u i => u (e i)) := avg_le_avg fun u _ => by
        by_cases h : u.read 0 192 = τ
        · have : (fun i => u (e i)) = w := funext fun i => by
            simp [w, ← h, Stream.read, nth, e, List.getD, i.2.trans (show 192 < 33554432 by norm_num)]
          simp [indB, this, h]
        · simp [indB, h]
    _ = avg (unif (Fin 192 → Fin 256)) fun v => indB (decide (v = w)) := by rw [← avg_map, m]
    _ = unif (Fin 192 → Fin 256) w := by unfold avg; rw [tsum_eq_single w fun v h => by simp [indB, h]]; simp [indB]
    _ ≤ _ := by
      rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div, Nat.cast_pow,
        show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

variable (ν) in
def Lz (p : Prog Z V α) (T : Tab V) (J : α → Tab V → Prop) : Prop := ∀ r ∈ (lazyT ν p T).support, J r.1 r.2
theorem Lz.bind {p : Prog Z V α} {f : α → Prog Z V β} {T J J'} (h : Lz ν p T J) (u : ∀ a T', J a T' → Lz ν (f a) T' J') :
    Lz ν (p >>= f) T J' := fun r m => by
  rw [lazyT_bind, PMF.mem_support_bind_iff] at m
  obtain ⟨a, m, m'⟩ := m; exact u _ _ (h a m) r m'
theorem Lz.pure {a : α} {T} {J : α → Tab V → Prop} (h : J a T) : Lz ν (Pure.pure a) T J := fun r m => by
  rw [lazyT_pure, PMF.mem_support_pure_iff] at m; subst m; exact h
theorem Lz.map {p : Prog Z V α} {f : α → β} {T} {J : β → Tab V → Prop} (h : Lz ν p T fun a => J (f a)) : Lz ν (f <$> p) T J :=
  h.bind fun _ _ u => .pure u
theorem Lz.mono {p : Prog Z V α} {T J J'} (h : Lz ν p T J) (u : ∀ a T', J a T' → J' a T') : Lz ν p T J' := fun r m => u _ _ (h r m)
theorem Lz.leaves {p : Prog Z V α} {P} (h : Leaves P p) (T) : Lz ν p T fun a _ => P a := by
  induction p generalizing T with
  | ret x => exact .pure h
  | draw q k ih =>
    intro r m; rw [lazyT_draw, PMF.mem_support_bind_iff] at m
    obtain ⟨b, -, m⟩ := m; exact ih b (h b) T r m
  | ask z k ih =>
    intro r m
    cases e : T z with
    | some v => rw [lazyT_ask_some k e] at m; exact ih v (h v) T r m
    | none =>
      rw [lazyT_ask_none k e, PMF.mem_support_bind_iff] at m
      obtain ⟨v, -, m⟩ := m; exact ih v (h v) _ r m
theorem Lz.serve {h : (x : Q) → σ → Prog Z V (R x × σ)} {ok : Q → Prop} {J : σ → Tab V → Prop}
    (step : ∀ x s T, ok x → J s T → Lz ν (h x s) T fun r => J r.2) {p : Prog Q R α} (u : Mch.Only ok p) :
    ∀ s T, J s T → Lz ν (p.serve h s) T fun r => J r.2 := by
  induction p with
  | ret a => exact fun s T j => .pure j
  | draw q k ih =>
    intro s T j r m
    change r ∈ (lazyT ν (.draw q fun b => (k b).serve h s) T).support at m
    rw [lazyT_draw, PMF.mem_support_bind_iff] at m
    obtain ⟨b, -, m⟩ := m; exact ih b (u b) s T j r m
  | ask x k ih => exact fun s T j => (step x s T u.1 j).bind fun r T' j' => ih r.1 (u.2 r.1) r.2 T' j'

variable {E : Type} (one : E → Prog Z V Bool)
def anyOf : List E → Prog Z V Bool | [] => pure false | e :: L => one e >>= fun b => if b then pure true else anyOf L
variable (ν) in
def total (L : List E) (T : Tab V) : ℝ≥0∞ := (L.map fun e => lazy ν (one e) T true).sum
theorem total_after (p : Prog Z V α) (L : List E) (T : Tab V) : avg (lazyT ν p T) (fun r => total ν one L r.2) = total ν one L T := by
  induction L with
  | nil => exact avg_const ..
  | cons e L ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [avg_sum, ih, ← lazy_then p (fun _ => one e), extra]
theorem anyOf_le (L : List E) (T : Tab V) : lazy ν (anyOf one L) T true ≤ total ν one L T := by
  induction L generalizing T with
  | nil => simp [anyOf, lazy_pure, total]
  | cons e L ih =>
    rw [anyOf, lazy_then]
    calc _ ≤ avg (lazyT ν (one e) T) fun r => indB r.1 + total ν one L r.2 := avg_le_avg fun r _ => by
          rcases r with ⟨_ | _, T'⟩
          · simpa [indB] using ih T'
          · simp [indB, lazy_pure]
      _ = _ := by
        rw [avg_sum, total_after, total, total, List.map_cons, List.sum_cons, lazy_eq_map, map_true]
theorem total_append (A B : List E) (T : Tab V) : total ν one (A ++ B) T = total ν one A T + total ν one B T := by simp [total]
theorem logged_le {h : (x : Q) → σ × List E → Prog Z V (R x × σ × List E)} {J : σ → Tab V → Prop} {o : Q → Bool} {δ : ℝ≥0∞}
    (step : ∀ x s T, J s.1 T → Lz ν (h x s) T fun r T' => J r.2.1 T' ∧ total ν one r.2.2 T' ≤ total ν one s.2 T' + (o x).toNat * δ)
    (p : Prog Q R α) : ∀ (n : ℕ) s T, Law.Calls o p n → J s.1 T →
      lazy ν (p.serve h s >>= fun r => anyOf one r.2.2) T true ≤ total ν one s.2 T + n * δ := by
  induction p with
  | ret a => exact fun n s T _ _ => (anyOf_le one s.2 T).trans le_self_add
  | draw q k ih =>
    intro n s T c j
    exact (lazy_drawn q _ T).trans_le ((avg_le_avg fun b hb => ih b n s T (c b hb) j).trans (avg_const ..).le)
  | ask x k ih =>
    intro n s T c j
    have e : (n : ℝ≥0∞) * δ = (o x).toNat * δ + (n - (o x).toNat : ℕ) * δ := by
      rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' c.1]
    refine (congrArg (fun u => lazy ν u T true) (Law.bind_assoc (h x s) _ _)).trans_le ((lazy_then (h x s) _ T).trans_le ?_)
    refine (avg_le_avg (F' := fun r => total ν one s.2 r.2 + n * δ) fun r m => ?_).trans (by rw [avg_plus, total_after])
    obtain ⟨j', t⟩ := step x s T j r m
    refine (ih r.1.1 _ r.1.2 r.2 (c.2 _) j').trans ?_
    rw [e, ← add_assoc]; exact add_le_add t le_rfl
end MoulinMajority.Linking.Tell
