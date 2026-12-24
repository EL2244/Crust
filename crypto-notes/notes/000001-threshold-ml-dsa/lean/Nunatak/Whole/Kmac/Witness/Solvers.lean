import Nunatak.Whole.Kmac.Proof.Under
/-! # Controls at the two solvers of key generation

An adversary of key generation starts one run, makes five deliveries, and tests the first value that the honest dealer deals to the
corrupt second signer. For a function in place of KMAC that is weak on the stream of the dealt values, the term under the pair keys
is close to 1. For a function that is weak on the stream of the pair key, the term under the shared secret is close to 1. So both
terms under one key see a weak function through the game of key generation. The controls are for one corrupt party in one role,
and for an adversary of key generation, not for a forger of the whole. -/
noncomputable section
namespace Nunatak.Whole.Kmac.Witness
open Classical Function Common Common.Channels Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Hybrids
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : FieldQ} {κ : Keygen.Kem} {L : ℕ}

/-! ## The adversary -/
/-- The answer shows party 2 a message with dealt values, and the first of them is 0 or 1. -/
def Small (o : Option (Party → Option (Keygen.Shown G κ))) : Prop :=
  ∃ hd x lv, o.bind (· 2) = some (.msg (.body hd (.dealt x lv))) ∧ (x 0 = 0 ∨ x 0 = 1)
/-- **The adversary**, for party 2 corrupt. It starts a run in which party 0 deals and party 2 is the second signer, takes both honest
parties through rounds 0 and 1 and the dealer through round 2, and tests the first value that the dealer sends to party 2. -/
def probe {Y : Type} : KeyProg G κ Y Prop := do
  askKey (.start (.refl _))
  let _ ← askKey (.deliver 0 0 (some hello₂) true)
  let _ ← askKey (.deliver 0 1 (some hello₂) true)
  let _ ← askKey (.deliver 0 0 (some hello₂) true)
  let _ ← askKey (.deliver 0 1 (some hello₂) true)
  Small <$> askKey (.deliver 0 0 (some cts₂) true)
/-- It starts one run. -/
theorem probe_starts {Y : Type} : (probe (G := G) (κ := κ) (Y := Y)).Calls (fun x => x matches .inr (.start _)) 1 :=
  ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
/-- It makes five deliveries. -/
theorem probe_delivers {Y : Type} : (probe (G := G) (κ := κ) (Y := Y)).Calls (fun x => x matches .inr (.deliver ..)) 5 :=
  ⟨Nat.zero_le _, fun _ => ⟨Nat.le_add_left 1 4, fun _ => ⟨Nat.le_add_left 1 3, fun _ => ⟨Nat.le_add_left 1 2, fun _ => ⟨Nat.le_add_left 1 1,
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
section Game
variable {Y X : Type} {RX : X → Type} [Fintype Y] [Nonempty Y] (F : Str32 → Name → Y × KRec G) (A : Rho → Mat)
  (mode : ℕ → Mode G κ Y X RX)
theorem host_first {r : Keygen.Run G κ Y} {i : Party} {n : ℕ} {bad} (h : Broadcasts 2 (mode 0) r i n bad) (hn : n ≤ 1) (hi : i ≠ 2) :
    ∃ o, Keygen.host F 2 A mode (.inr (.deliver 0 i (some bad) true)) [r] = pure (o, [stepped 2 (mode 0) r i bad]) := by
  have := h.1
  simp only [Keygen.host, List.getElem?_cons_zero]
  rw [if_neg (by simp [hi, PState.done, h.2.1]; omega), runStep_first F 2 A _ r i _ _ (by omega)]
  exact ⟨_, rfl⟩
/-- The adversary answers by the first value that completes that of a record under the honest pair's key. -/
theorem probe_under (hm : (mode 0).kem = .uniform) {good : (x : Keygen.Call G κ ⊕ X) → Two Keygen.Call.Reply RX x → Prop}
    {Ψ : Str32 → Prop} {Φ : KRec G → Prop}
    (hD : ∀ r ss s T, Under good (fun b => Ψ b.1) (Keygen.answer F 2 (mode 0) r 0 (.derive 2 ss s) T))
    (hS : ∀ r k s T, Ψ k → Under good (fun b => Φ b.1) (Keygen.answer F 2 (mode 0) r 0 (.seed 2 k s) T)) :
    Under good (fun b => ∃ v, Φ v ∧ ∃ e : Fq, (e = 0 ∨ e = 1) ∧ (b ↔ e - v.dealt 0 = 0 ∨ e - v.dealt 0 = 1))
      (playWith F 2 A mode probe) := by
  have step {α : Type} (x : Keygen.Ask G κ Y) (f : x.Reply → KeyProg G κ Y α) (s) :
      (askKey x >>= f).serve (Keygen.host F 2 A mode) s =
        Keygen.host F 2 A mode (.inr x) s >>= fun r => (f r.1).serve (Keygen.host F 2 A mode) r.2 := rfl
  refine .map _ fun fresh coins key => ?_
  obtain ⟨b₀, b₁, b₂, b₃, h₂, live, me, ro, ok⟩ := four (mode 0) fresh coins key
  show Under good _ ((askKey _ >>= _).serve (Keygen.host F 2 A mode) [begun fresh coins key])
  obtain ⟨_, e₀⟩ := host_first F A mode b₀ (by omega) (by decide)
  obtain ⟨_, e₁⟩ := host_first F A mode b₁ (by omega) (by decide)
  obtain ⟨_, e₂⟩ := host_first F A mode b₂ (by omega) (by decide)
  obtain ⟨_, e₃⟩ := host_first F A mode b₃ (by omega) (by decide)
  rw [step, e₀, pure_bind, step, e₁, pure_bind, step, e₂, pure_bind, step, e₃, pure_bind]
  clear b₀ b₁ b₂ b₃ e₀ e₁ e₂ e₃
  dsimp only
  generalize stepped 2 (mode 0) (stepped 2 (mode 0) (stepped 2 (mode 0) _ 1 hello₂) 0 hello₂) 1 hello₂ = r at *
  rw [serve_map, askKey, serve_call]
  simp only [Keygen.host, List.getElem?_cons_zero]
  rw [if_neg (by simp [PState.done, live, h₂])]
  refine .map _ ((dealer_step F 2 A (mode 0) r 0 _ _ hm (by decide) h₂ me (by rw [PState.role, ro, me]; rfl) (by rw [ro]; rfl) ok
    (hD r) (hS r)).bind ?_)
  rintro ⟨_, r'⟩ ⟨-, out, sid, k, so, -, ⟨xA, xB, v, lv, g, hv, -, -, e⟩, rfl⟩
  rw [ro] at e
  have e' : showAll 2 out 2 = some (.msg (.body (none, none) (.dealt (dealtTwo xA xB v.dealt) lv))) := by
    rw [showAll, show out 2 = _ from e]; rfl
  refine ⟨v, hv, if digitAt xA 0 + digitAt xB 0 = ((1 : ℕ) : ZMod 3) then 1 else 0, by split <;> simp, ?_⟩
  simp only [Small, Option.map_some, Option.bind_some, e']
  exact ⟨fun ⟨_, _, _, a, b⟩ => by cases a; exact b, fun b => ⟨_, _, _, rfl, b⟩⟩
end Game

/-! ## The rare classes -/
theorem point_mass {V B : Type} [Fintype V] [Nonempty V] [Fintype B] [AddCommGroup B] (f : V → B) (shift : B → V → V)
    (h : ∀ a v, f (shift a v) = f v + a) (inv : ∀ a v, shift (-a) (shift a v) = v) (b : B) :
    mean (unif V) (fun v => ind (f v = b)) = (Fintype.card B : ℝ≥0∞)⁻¹ := by
  have same (a : B) : mean (unif V) (fun v => ind (f v = a)) = mean (unif V) fun v => ind (f v = b) := by
    rw [← mean_unif_equiv (⟨shift (b - a), shift (-(b - a)), inv _, fun v => by simpa using inv (-(b - a)) v⟩ : V ≃ V)
      fun v => ind (f v = b)]
    exact mean_congr _ fun v _ => ind_congr (by simp only [Equiv.coe_fn_mk, h]; constructor <;> intro e <;> grind)
  have sum : ∑ a, mean (unif V) (fun v => ind (f v = a)) = 1 := by
    rw [← mean_sum, mean_congr _ (g' := fun _ => 1) fun v _ => by simp [ind], mean_const]
  simp only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at sum)
variable {Y : Type} [Fintype Y] [Nonempty Y]
/-- The first dealt value of a uniform record is -1, 0 or 1 with chance `3 / q`. -/
theorem dealt_rare : mean (unif (Y × KRec G)) (fun v => ind (v.2.dealt 0 ∈ ({-1, 0, 1} : Finset Fq))) ≤ .ofReal (3 / 8380417) := by
  have one (b : Fq) := point_mass (fun v : Y × KRec G => v.2.dealt 0) (fun a v => (v.1, { v.2 with dealt := fun p => v.2.dealt p + a }))
    (fun _ _ => rfl) (fun a v => by simp) b
  refine ((mean_ind_mono _ fun v _ h => ⟨_, h, rfl⟩).trans
    (mean_ind_exists_le {-1, 0, 1} _ fun b (v : Y × KRec G) => v.2.dealt 0 = b)).trans ?_
  simp only [one, Finset.sum_const, nsmul_eq_mul, ZMod.card]
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, div_eq_mul_inv]
  gcongr
  · exact_mod_cast Finset.card_le_three
  · norm_num [q]
/-- The pair key of a uniform record is zero with chance `2^-256`. -/
theorem pair_rare : mean (unif (Y × KRec G)) (fun v => ind (v.2.pair = 0)) ≤ .ofReal (1 / 2 ^ 256) := by
  rw [point_mass (fun v : Y × KRec G => v.2.pair) (fun a v => (v.1, { v.2 with pair := v.2.pair + a })) (fun _ _ => rfl)
    (fun a v => by simp), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, one_div, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-! ## The controls -/
/-- The first value of the stream of the dealt values under a key and a name. -/
def firstDealt (K : PairKey → Bytes × ℕ → Fin 256) (k : PairKey) (s : Str64) : Fq := Labels.residue (fun i => K k (input s .dealt 0, i)) 0
/-- The function is weak on the stream of the dealt values: their first value is zero under each key and name. -/
def WeakDealt (K : PairKey → Bytes × ℕ → Fin 256) : Prop := ∀ k s, firstDealt K k s = 0
/-- The function is weak on the stream of the pair key, which is zero under each key and name, and the first dealt value tells the key
zero from all others. -/
def WeakPair (K : PairKey → Bytes × ℕ → Fin 256) : Prop := (∀ k s i, i < 32 → K k (input s .pair 0, i) = 0) ∧
  (∀ s, firstDealt K 0 s = 0) ∧ ∀ k ≠ 0, ∀ s, firstDealt K k s ∉ ({-1, 0, 1} : Finset Fq)
theorem small_of {e x : Fq} (he : e = 0 ∨ e = 1) (h : e - x = 0 ∨ e - x = 1) : x ∈ ({-1, 0, 1} : Finset Fq) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases he with rfl | rfl <;> rcases h with h | h
  exacts [.inr (.inl (by linear_combination -h)), .inl (by linear_combination -h), .inr (.inr (by linear_combination -h)),
    .inr (.inl (by linear_combination -h))]
theorem WeakPair.zero {K : PairKey → Bytes × ℕ → Fin 256} (h : WeakPair K) (ι : (Fin 11 → Fq) ≃ G.E) (k s) : (design ι K k s).pair = 0 :=
  funext fun j => by
    simp only [design, recordOf, Labels.bitsAt]
    rw [h.1 k s _ (by omega)]
    simp [Nunatak.Adder.bit]
/-- **Both premises are met**: the first by the function that gives zero everywhere, and the second by the function that gives 2 on the
streams of the dealt values under each key other than zero, and zero elsewhere. -/
theorem weak_met : WeakDealt (fun _ _ => 0) ∧ WeakPair fun k x => if k ≠ 0 ∧ ∃ s, x.1 = input s .dealt 0 then 2 else 0 := by
  have zero : Labels.residue (fun _ => 0) 0 = 0 := by simp [Labels.residue, Labels.low23]
  refine ⟨fun _ _ => zero, fun k s i _ => if_neg ?_, fun s => by simpa [firstDealt] using zero, fun k hk s => ?_⟩
  · rintro ⟨_, s', e⟩
    exact absurd (key_text_inj _ _ (frame_inj (n := 0) (n' := 0) (key_text_length .pair) (key_text_length .dealt) (by omega) (by omega)
      e).2.1) (by decide)
  · have : firstDealt (fun k x => if k ≠ 0 ∧ ∃ s, x.1 = input s .dealt 0 then 2 else 0) k s = (131586 : ℕ) := by
      simp only [firstDealt, if_pos (show k ≠ 0 ∧ ∃ s', input s .dealt 0 = input s' .dealt 0 from ⟨hk, s, rfl⟩)]
      rfl
    rw [this]
    decide +kernel
variable (ι : (Fin 11 → Fq) ≃ G.E) (K : PairKey → Bytes × ℕ → Fin 256) (expandA : Rho → Mat)
theorem near_one {a x : ℝ} {n : ℕ} (h : 1 - (500 * (20 * 1) : ℕ) * a ≤ x + 20 * (n : ℕ) / 2 ^ 307) (hn : n = 1)
    (ha : a ≤ 3 / 8380417) : 99 / 100 ≤ x := by
  subst hn
  have : (20 : ℝ) * (1 : ℕ) / 2 ^ 307 ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc (20 : ℝ) * (1 : ℕ) * 1000 ≤ 2 ^ 15 := by norm_num
      _ ≤ 1 * 2 ^ 307 := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  push_cast at h this ⊢
  linarith
/-- **The term under the pair keys sees a weak function.** For a function that is weak on the stream of the dealt values, the one-key
term of the solver under the pair keys is at least 99/100 for the adversary `probe`, which starts one run. -/
theorem pair_caught (hK : WeakDealt K) : let prf := joint L K (design ι K)
    99 / 100 ≤ oneKey K 2 (toKmac ι · (toPrfPair (κ := κ) prf 2 expandA probe)) := by
  intro prf
  have game (Φ : KRec G → Prop) : Under (atRuns fun v : Raw L × KRec G => Φ v.2) _ (toPrfPair (κ := κ) prf 2 expandA probe) :=
    Under.solver (probe_under prf expandA _ (Ψ := fun _ => True) (Φ := Φ) rfl (fun _ _ _ _ => .all (fun _ => trivial) _)
      fun r k s T _ => by
        simp only [Keygen.answer, if_true, valsRec]
        exact .map _ (.map _ ((Under.call _).mono fun v h => h rfl))) fun _ => rfl
  have t := tells prf (Φ := fun v => v.2.dealt 0 = 0) (fun k s => hK k s) (by norm_num) dealt_rare
    ((game fun v => v.dealt 0 = 0).mono fun b ⟨v, hv, e, he, h⟩ => h.2 (by rwa [hv, sub_zero]))
    ((game fun v => v.dealt 0 ∉ ({-1, 0, 1} : Finset Fq)).mono fun b ⟨v, hv, e, he, h⟩ hb => hv (small_of he (h.1 hb)))
    (pair_runs prf 2 expandA probe_starts)
  exact near_one ((t.trans (le_abs_self _)).trans (perRun G κ L ι K 2 expandA probe 1 probe_starts).2) rfl le_rfl
/-- **The term under the shared secret sees a weak function.** For a function that is weak on the stream of the pair key, the one-key
term of the solver under the shared secret is at least 99/100 for the same adversary. -/
theorem shared_caught (hK : WeakPair K) : let prf := joint L K (design ι K)
    99 / 100 ≤ oneKey K 1 (toKmac ι · (toPrfShared (κ := κ) prf 2 expandA probe)) := by
  intro prf
  have game (Ψ : Str32 → Prop) : Under (atRuns fun v : Raw L × KRec G => Ψ v.2.pair) _ (toPrfShared (κ := κ) prf 2 expandA probe) :=
    Under.solver (probe_under prf expandA _ (Ψ := Ψ) (Φ := fun v => ∃ k s, Ψ k ∧ v.dealt 0 = firstDealt K k s) rfl
      (fun r ss s T => by
        simp only [Keygen.answer, if_true, pairRec]
        exact .map _ (.map _ ((Under.call _).mono fun v h => h rfl)))
      fun r k s T hk => by
        simp only [Keygen.answer, if_true, valsRec]
        exact ⟨k, s, hk, rfl⟩) fun _ => rfl
  have t := tells prf (Φ := fun v => v.2.pair = 0) (fun k s => hK.zero ι k s) (by positivity) pair_rare
    ((game (· = 0)).mono fun b ⟨v, ⟨k, s, hk, hv⟩, e, he, h⟩ => h.2 (by rwa [hv, hk, hK.2.1, sub_zero]))
    ((game (· ≠ 0)).mono fun b ⟨v, ⟨k, s, hk, hv⟩, e, he, h⟩ hb => hK.2.2 k hk s (hv ▸ small_of he (h.1 hb)))
    (shared_runs prf 2 expandA probe_starts)
  refine near_one ((t.trans (le_abs_self _)).trans (perRun G κ L ι K 2 expandA probe 1 probe_starts).1) rfl ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  calc (1 : ℝ) * 8380417 ≤ 3 * 2 ^ 23 := by norm_num
    _ ≤ 3 * 2 ^ 256 := by gcongr <;> norm_num
end Nunatak.Whole.Kmac.Witness
