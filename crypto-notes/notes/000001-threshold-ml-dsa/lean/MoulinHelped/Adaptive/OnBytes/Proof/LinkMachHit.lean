-- Counterpart under static corruption: `MoulinHelped.Proof.LinkMachHit`.
import Common.Hops.Proof.HiddenBase
import Common.Hops.Proof.SolveBirth
import MoulinHelped.Adaptive.OnBytes.Proof.LinkMachBase
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Mch
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {Q α β σ : Type} {R : Q → Type} (k : Kit G)

theorem val_le_count {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (o : Q → Bool) (Ψ : σ → ℕ → ℝ≥0∞)
    (last : ∀ a s n, fin a s ≤ Ψ s n) (step : ∀ x s n, avg (h x s) (fun r => Ψ r.2 n) ≤ Ψ s (n + (!o x).toNat))
    (p : Prog Q R α) : ∀ s n, Law.Calls (!o ·) p n → val h fin p s ≤ Ψ s n := by
  induction p with
  | ret a => intro s n _; rw [val_ret]; exact last a s n
  | draw q f ih => intro s n u; rw [val_draw]; exact (avg_le_avg fun b m => ih b s n (u b m)).trans (avg_const q _).le
  | ask x f ih =>
    intro s n u; rw [val_ask]
    exact (avg_le_avg fun r _ => ih r.1 r.2 _ (u.2 r.1)).trans ((step x s _).trans_eq (by rw [Nat.sub_add_cancel u.1]))
theorem integer_inj : ∀ {a b : Bytes}, a.length = b.length → integer a = integer b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, l, e => by
    have e' : x.val + 256 * integer a = y.val + 256 * integer b := e
    have := x.2; have := y.2
    rw [Fin.ext (show x.val = y.val by omega), integer_inj (Nat.succ.inj l) (show integer a = integer b by omega)]
def each512 : ℝ≥0∞ := .ofReal (1 / 2 ^ 512)
theorem bytes_mass (m n : ℕ) : ((unif (Fin m → Fin 256)).map fun v => integer (List.ofFn v)) n ≤ ((256 : ℝ≥0∞) ^ m)⁻¹ := by
  rw [PMF.map_apply]
  by_cases u : ∃ v : Fin m → Fin 256, n = integer (List.ofFn v)
  · obtain ⟨v, rfl⟩ := u
    refine (tsum_eq_single v fun w e => if_neg fun c => e (List.ofFn_injective (integer_inj (by simp) c)).symm).trans_le ?_
    rw [if_pos rfl, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · exact ((tsum_congr fun v => if_neg (not_exists.1 u v)).trans tsum_zero).trans_le zero_le
theorem nonce_mass (n : ℕ) : ((unif (Fin 64 → Fin 256)).map fun v => integer (List.ofFn v)) n ≤ each512 := by
  refine (bytes_mass 64 n).trans_eq ?_
  rw [each512, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    show (512 : ℕ) = 8 * 64 from rfl, pow_mul, show (2 : ℝ≥0∞) ^ 8 = 256 by norm_num]
def owing (L : ℕ) : ℕ → ℝ≥0∞ | 0 => 0 | m + 1 => L * each512 + owing (L + 256) m
theorem owing_mono {L L' : ℕ} (h : L ≤ L') (m : ℕ) : owing L m ≤ owing L' m := by
  induction m generalizing L L' with
  | zero => exact le_rfl
  | succ m ih => exact add_le_add (mul_le_mul_left (Nat.cast_le.2 h) _) (ih (by omega))
theorem owing_le (L m : ℕ) : owing L m ≤ ((m * L + 128 * m ^ 2 : ℕ) : ℝ≥0∞) * each512 := by
  induction m generalizing L with
  | zero => exact zero_le
  | succ m ih =>
    refine (add_le_add le_rfl (ih _)).trans ?_
    rw [← add_mul, ← Nat.cast_add]
    exact mul_le_mul_left (Nat.cast_le.2 (by nlinarith)) _
def owed (σ : Mach G) (m : ℕ) : ℝ≥0∞ := if σ.2.hit then 1 else owing σ.2.seen.length m
theorem note_seen (μ : Watch G) (z s) (x : Vault G) (y) : (μ.note z s x y).seen.length ≤ μ.seen.length + 256 * (!Vault.isOra x).toNat ∧
    ((∀ ok, x ≠ .sec .nonce ok) → (μ.note z s x y).hit = μ.hit) := by
  rcases x with z | _ | _ | _ | _ | ⟨l, r, p⟩ | l | _ | ⟨x, free⟩ | _ <;> try exact ⟨Nat.le_add_right .., fun _ => rfl⟩
  · simp only [Watch.note]
    rcases l.runBelow with e | e
    · simp only [Sum.elim_inl]; split_ifs
      · exact ⟨by rw [List.length_append, add_comm]; exact Nat.add_le_add_left (List.length_take_le ..) _, fun _ => rfl⟩
      all_goals exact ⟨Nat.le_add_right .., fun _ => rfl⟩
    · exact ⟨Nat.le_add_right .., fun _ => rfl⟩
  · cases x <;> try exact ⟨Nat.le_add_right .., fun _ => rfl⟩
    exact ⟨Nat.add_le_add_left (by decide : 1 ≤ 256 * 1) _, fun n => (n _ rfl).elim⟩
theorem hit_keeps (μ : Watch G) (z s) (x : Vault G) (y) (h : μ.hit) : (μ.note z s x y).hit := by
  by_cases c : ∃ ok, x = .sec .nonce ok
  · obtain ⟨ok, rfl⟩ := c
    simp only [Watch.note, h, Bool.true_or]
  · rw [(note_seen μ z s x y).2 fun ok e => c ⟨ok, e⟩]; exact h
theorem owed_step (g) (x : Vault G) (σ : Mach G) (n : ℕ) :
    avg (fixed g (hostM k x σ)) (fun r => owed r.2 n) ≤ owed σ (n + (!Vault.isOra x).toNat) := by
  rw [hostM, fixed_map, avg_map]
  by_cases h : σ.2.hit
  · refine (avg_le_avg fun r _ => ?_).trans (avg_const _ _).le
    simp only [Function.comp, owed, h, hit_keeps _ _ _ _ _ h, if_true, le_refl]
  by_cases c : ∃ ok, x = .sec .nonce ok
  · obtain ⟨ok, rfl⟩ := c
    have e : fixed g ((Vault.answer false (.sec .nonce ok)).serve (low k) σ.1) =
        (unif (Fin 64 → Fin 256)).map fun v => (List.ofFn v, σ.1.1, σ.1.2.1.note 64 (.inr (List.ofFn v)), σ.1.2.2) := PMF.bind_pure_comp ..
    rw [e, avg_map]
    have := Made.avg_mem _ nonce_mass σ.2.seen
    refine le_trans (b := avg _ fun v => (if integer (List.ofFn v) ∈ σ.2.seen then 1 else 0) + owing (σ.2.seen.length + 256) n)
      (avg_le_avg fun v _ => ?_) ?_
    · by_cases m : integer (List.ofFn v) ∈ σ.2.seen
      · simp only [Function.comp, owed, Watch.note, m, decide_true, Bool.or_true, if_true]
        exact le_self_add
      · simp only [Function.comp, owed, Watch.note, m, h, decide_false, Bool.or_false, if_false, zero_add, List.length_cons]
        exact owing_mono (by omega) n
    · rw [Key.avg_add, avg_const, owed, if_neg h]
      exact add_le_add ((avg_map _ (fun v : Fin 64 → Fin 256 => integer (List.ofFn v)) fun x => if x ∈ σ.2.seen then 1 else 0).symm.trans_le
        (by unfold avg; convert this)) le_rfl
  · refine (avg_le_avg fun r _ => ?_).trans (avg_const _ _).le
    obtain ⟨u1, u2⟩ := note_seen σ.2 σ.1.1 σ.1.2.1 x r.1
    simp only [Function.comp, owed, u2 fun ok e => c ⟨ok, e⟩, if_neg h]
    revert u1; cases Vault.isOra x
    exacts [fun u1 => (owing_mono u1 n).trans le_add_self, fun u1 => owing_mono u1 n]
end MoulinHelped.Adaptive.OnBytes.Linking.Mch
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Classical Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Adaptive.OnBytes.Linking.Mch
theorem hit : Hit := fun G k α last _ B N sends => by
  rw [mach_eq, chance_on]
  have := lazy_le (laws Ora.law Cell.law) (play (firstM k) (hostM k)
      (fun a σ => (fun _ => @decide (σ.2.hit = true) (propDecidable _)) <$> onOra (last a σ.1.1)) B) (pure false) (pure false) 1 (owing 0 N) fun g => by
    refine le_trans ?_ le_add_self
    rw [play, fixed_bind, bind_true]
    have first : At g (fun y => owed y.2 N = owing 0 N) (firstM k) := at_map (at_any fun _ => rfl)
    refine (avg_le_avg fun y m => ?_).trans (avg_const _ _).le
    refine (fixed_run g (hostM k) (fun a σ => (fun _ => @decide (σ.2.hit = true) (propDecidable _)) <$> onOra (last a σ.1.1))
      ..).trans_le <| (val_le_count Vault.isOra owed (fun a σ n => ?_) (owed_step k g) _ _ _ (sends y.1)).trans_eq (first y m)
    by_cases h : σ.2.hit
    · rw [owed, if_pos h]; exact PMF.coe_le_one ..
    · rw [(PMF.apply_eq_zero_iff _ _).2 fun m => by
        simpa using at_map (g := g) (U := (· = false)) (at_any fun _ => by simp [h]) true m]
      exact zero_le
  simp only [lazy_pure, PMF.pure_apply, Bool.true_eq_false, if_false, mul_zero, zero_add] at this
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (this.trans ((owing_le 0 N).trans ?_))
  rw [each512, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 from pow_succ' ..]
  refine ENNReal.ofReal_le_ofReal ?_
  have p : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 512 = t at *
  rw [mul_one_div, ← div_div]
  refine div_le_div_of_nonneg_right ?_ p.le
  push_cast; nlinarith [sq_nonneg (N : ℝ)]
end MoulinHelped.Adaptive.OnBytes.Linking
