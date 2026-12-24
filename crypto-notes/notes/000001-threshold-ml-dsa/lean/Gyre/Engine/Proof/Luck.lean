import Gyre.Engine.Proof.LuckLog
import Gyre.Engine.Proof.Deal
import Gyre.Engine.Proof.Sound
import Gyre.Engine.Proof.Field
import Common.OracleGames.Proof.RuleTop
/-! # The chance of luck, from the rule Search -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Luck
open scoped ENNReal
variable {p : Setup} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- Few challenges are bad at each transcript. -/
def CoinFew : Prop := ∀ (p : Setup) (Γ : Suite) H E (ω : Coins p) sid D h V, #(badCoin Γ H E ω sid D h V) ≤ 16 ^ 6
/-- The bad values at an input of the hash. -/
def rare (ω : Coins p) : HashIn p → Set (Ext Fq)
  | (sid, .inl (_, some v)) => badDeal sid.2 v
  | (sid, .inr (.dealt D h :: V)) => badCoin Γ H E ω sid D h V
  | _ => ∅
theorem luck_nonneg (p : Setup) : 0 ≤ luck p := by unfold luck; positivity
theorem rare_le (few : CoinFew) (hp : p.Ok) (ω : Coins p) (x : HashIn p) :
    (unif (Ext Fq)).toOuterMeasure (rare Γ H E ω x) ≤ .ofReal (luck p) := by
  have c : (rare Γ H E ω x).ncard ≤ (min (p.T + p.f) p.N).choose (p.f + 2) * p.rows + 16 ^ 6 := by
    unfold rare; split
    · exact ((dealSound p hp).1 _ _).trans (Nat.le_add_right _ _)
    · rw [Set.ncard_coe_finset]; exact (few p Γ H E ω _ _ _ _).trans (Nat.le_add_left _ _)
    · simp
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, card_ext, luck, ENNReal.ofReal_div_of_pos (by norm_num [q]),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, Nat.cast_pow]
  gcongr
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast c)
theorem lucky_logged (ω : Coins p) (s : State p × Unit) (l : Log (HashIn p) (Ext Fq)) (hs : Logged s l)
    (h : Lucky Γ H E ω s.1) : ∃ y ∈ l, y.2 ∈ rare Γ H E ω y.1 := by
  obtain ⟨x, hx, M, hM, D, g, V, e, h⟩ := h
  obtain ⟨h₁, h₂⟩ := (hs x hx).2 M hM
  rcases h with ⟨i, k, hk, v, hv, b, -⟩ | ⟨V₀, r, c, b, -⟩
  · refine ⟨_, h₁ D g V e i k hk (by simp [Option.mem_def.1 hv]), ?_⟩
    rw [Option.mem_def.1 hv]; exact b
  · exact ⟨_, h₂ (.dealt D g :: V₀) r (by rw [e]; exact (List.prefix_cons_inj _).2 c), b⟩
theorem own_of {Q G α σ : Type} {R : Q → Type} {RG : G → Type} {o d : Q → Bool} {c : G → Bool} {N : ℕ}
    {W : (x : Q) → σ → Prog G RG (R x × σ)} (hW : ∀ x s, o x = false → (W x s).Calls c (N * (d x).toNat)) (𝒜 : Prog Q R α)
    (s : σ) (a n : ℕ) (ha : Law.Calls d 𝒜 a) (hn : N * a ≤ n) : Law.Own o c W 𝒜 s n := by
  induction 𝒜 generalizing s a n with
  | ret _ => trivial
  | draw q k ih => exact fun b hb => ih b s a n (ha b hb) hn
  | ask x k ih =>
    unfold Law.Own
    obtain ⟨c₁, c₂⟩ := ha
    split
    · exact fun r => ih r s _ n (c₂ r) (le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hn)
    · rename_i hx
      refine (spends_two (d := N * (a - (d x).toNat)) (Law.calls_iff.1 (calls_none _)) (hW x s (by simpa using hx)).law
        (fun _ h => .inr h) (by rw [zero_add, ← Nat.mul_add, Nat.add_sub_cancel' c₁]; exact hn)).imp fun r m ⟨_, _, l⟩ => ?_
      exact ih r.1 r.2 _ m (c₂ _) (by omega)
theorem relay_fits (ω : Coins p) (s₀ : State p × Unit) {α : Type} (𝒜 : Prog (Move p) (fun _ => List Fq) α) (a : ℕ)
    (ha : Law.Calls drives 𝒜 a) {b c : Search.Call (PadIn p) (HashIn p) → Bool} (hb : ∀ x, b (.ask x) = true)
    (hc : ∀ z, c (.other z) = false) : (relay isHash (host Γ H E ω) s₀).Fits isHash b c 𝒜 1 (p.N * a) := by
  refine fits_of_own _ (fun x s hx => ?_) (own_of (d := drives) (fun x s hx => ?_) 𝒜 _ a _ ha le_rfl)
  · obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
    exact ⟨.ask (.inl (.ask x)) fun r => .ret (List.ofFn r), ⟨hb x, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  · show ((host Γ H E ω x s).via (carry (isHash x))).Calls _ _
    rw [hx, ← one_mul (p.N * _)]
    refine Prog.Calls.via (o := toHash) ?_ (host_calls Γ H E ω x s hx)
    rintro (e | y | z)
    exacts [e.elim, ⟨Bool.toNat_le _, fun _ => trivial⟩, ⟨(congrArg Bool.toNat (hc z)).le, fun _ => trivial⟩]
/-- On any coins, luck is no likelier than the rule Search allows. -/
theorem luck_at (few : CoinFew) (hp : p.Ok) (𝒜 : Adversary p) {a : ℕ} {e : ℝ} (ha : Law.Calls drives 𝒜 a)
    (rule : Search.Resists isHash 𝒜 1 (p.N * a) (luck p) e) (ω : Coins p) :
    Env.closed.law ((fun y => Lucky Γ H E ω y.2.1) <$> real Γ H E 𝒜 ω) True ≤ .ofReal e :=
  (bad_le Ask.law isHash (host Γ H E ω) _ (rare Γ H E ω) (Inv := Logged) (bad := fun s => Lucky Γ H E ω s.1)
    (host_logged Γ H E ω) (lucky_logged Γ H E ω) (fun _ h => by cases h) 𝒜).trans
  (rule Unit _ _ _ _ (target Ask.law (rare Γ H E ω)) (fun _ => .ofReal (luck p)) (fun _ => relay isHash (host Γ H E ω) _)
    (fun _ x => ⟨trivial, rare_le Γ H E few hp ω x⟩) (by simp [target]) fun _ => relay_fits Γ H E ω _ 𝒜 a ha (fun _ => rfl) fun _ => rfl)
/-- The same over the coins. -/
theorem luckRule (few : CoinFew) (hp : p.Ok) (𝒜 : Adversary p) {a : ℕ} {e : ℝ} (he : 0 ≤ e) (ha : Law.Calls drives 𝒜 a)
    (rule : Search.Resists isHash 𝒜 1 (p.N * a) (luck p) e) : luckChance Γ H E 𝒜 ≤ e := by
  refine Env.pr_le_ofReal _ he ?_
  rw [Env.law_sample_seq, ← mean_ind_true, mean_bind]
  exact mean_le _ fun ω _ => (mean_ind_true _).trans_le (luck_at Γ H E few hp 𝒜 ha rule ω)
theorem luckBound_of (few : CoinFew) : LuckBound := fun p Γ H E 𝒜 qG a ω hp hb => by
  have rule := (counted.2.1 _ _ _ isHash 𝒜 qG 1 (p.N * a) (luck p) hb.1.law).2.2.1
  refine Env.pr_le_ofReal _ (mul_nonneg (by positivity) (luck_nonneg p)) ?_
  simpa using luck_at Γ H E few hp 𝒜 hb.2.law rule ω
theorem coinFew : CoinFew := fun _ Γ H E ω sid D h V => badCoin_card Γ H E ω sid D h V
theorem luckBound : LuckBound := luckBound_of coinFew
end Gyre.Engine
