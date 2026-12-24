import LargeFew.Proof.Wire.Halt
import LargeFew.Proof.Wire.Ends.Real
import LargeFew.Proof.Wire.Counts
import MoulinCores.Proof.Join.Figures

/-! # The steps on messages, joined under each fixed function in place of the hash -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (bits)
open MoulinCores.Join
open scoped ENNReal
set_option exponentiation.threshold 600
variable {p : Profile} {R : Rings p} {σ τ ρ α : Type}

theorem halt_fair {X : Type} {Y : X → Type} {P : ρ → X → Prop} {ok : (x : X) → Y x → Prop} {after} (h : (x : X) → σ → OnCells R (Y x × σ))
    (strict : ∀ B x s, P B x → Leaves (fun r => ok x r.1) (h x s)) (s : σ) {D : Prog X Y Prop} {B : ρ} (fair : Fair P ok after D B) :
    win h s (halt ok D) = win h s D := by
  rw [win_eq, win_eq]
  generalize ((s, fun _ => none) : σ × Tab (Table.Val (R := R))) = u
  induction D generalizing u B with
  | ret a => rfl
  | draw l k ih => simp only [halt, lawWith, mean_bind]; exact mean_congr _ fun b hb => ih b (fair b hb) u
  | ask x k ih =>
    simp only [halt, lawWith, mean_bind]
    refine mean_congr _ fun r hr => ?_
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have := lawWith_leaves (strict B x u.1 fair.1) u.2 y hy
    rw [if_pos this]; exact ih _ (fair.2 _ this) _
theorem leaves_any {X : Type} {Y : X → Type} {P : α → Prop} (c : Prog X Y α) (h : ∀ a, P a) : Leaves P c := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_seq {X β : Type} {Y : X → Type} {P : α → Prop} {P' : β → Prop} {c : Prog X Y α} {f : α → Prog X Y β} (h : Leaves P c)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_mapped {X β : Type} {Y : X → Type} {P : β → Prop} (c : Prog X Y α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> c) :=
  leaves_seq (P := fun _ => True) (leaves_any c fun _ => trivial) fun a _ => h a
variable {C C' : Finset p.Helper} {Cs : Finset p.Signer}
theorem toss_strict (B : Toss.Rec p) (x : Toss.Post R) (M : Coins p) (h : B.Allows C Cs x) : Leaves (fun r => Toss.Strict Cs x r.1) (Toss.lean C Cs x M) := by
  cases x with
  | take | test => rw [Toss.lean, Ends.onCells_map]; exact leaves_mapped _ fun _ z => z.2
  | list j l last =>
    rw [Ends.lean_list]
    refine leaves_seq (P := fun o => ∀ b ∈ o, last ∧ b ∈ l.signers \ Cs) ?_ fun o z => leaves_seq (P := fun _ => True) (leaves_any _ fun _ => trivial) fun e _ =>
      leaves_seq (P := fun _ => True) (leaves_any _ fun _ => trivial) fun S _ => z
    split_ifs with c
    · rw [Coins.barred, bind_pure_comp, Ends.onCells_map]
      refine leaves_mapped _ fun d b hb => ⟨c, ?_⟩
      rcases Option.or_eq_some_iff.1 hb with e | ⟨-, e⟩
      · exact (mem_filter.1 (mem_of_min e)).1
      · split_ifs at e; cases e; exact h.1
    · exact nofun
  | _ => exact leaves_any _ fun _ => trivial
theorem sum_strict (x : Sum.Post R) (M : Sums R) : Leaves (fun r => Sum.Strict x r.1) (Sum.lean C Cs x M) := by
  cases x with
  | «show» => rw [Sum.lean, Ends.onCells_map]; exact leaves_mapped _ fun _ z => z.2
  | _ => exact leaves_any _ fun _ => trivial
theorem win_toToss (a : TossBoard R σ) (b : SumBoard R τ) (other : ∀ z s, a (.other z) s = (·, s) <$> call (R := Table.Val) z) (s t) (E : Caller R Prop) :
    win a s (toToss b t E) = win (both a b) (s, t) E := by
  have via {β : Type} (c : OnCells R β) (s : σ) : (c.via fun z => call (R := Toss.Post.Reply) (.other z)).serve a s = (·, s) <$> c := by
    rw [serve_via]; simp only [serve_call, other]; rw [serve_still, via_self]
  have e : (toToss b t E).serve a s = (fun r => (r.1, r.2.1)) <$> E.serve (both a b) (s, t) := by
    unfold toToss
    induction E using Prog.induction_do generalizing s t with
    | hp y => rfl
    | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
    | hc x k ih =>
      rcases x with x | x
      · simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, both, ih]
      · simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, both, ih, via]
  rw [win, win, e, mean_lawWith_map]
theorem win_toSum (a : TossBoard R σ) (b : SumBoard R τ) (other : ∀ z t, b (.other z) t = (·, t) <$> call (R := Table.Val) z) (s t) (E : Caller R Prop) :
    win b t (toSum a s E) = win (both a b) (s, t) E := by
  have via {β : Type} (c : OnCells R β) (t : τ) : (c.via fun z => call (R := Sum.Post.Reply) (.other z)).serve b t = (·, t) <$> c := by
    rw [serve_via]; simp only [serve_call, other]; rw [serve_still, via_self]
  have e : (toSum a s E).serve b t = (fun r => (r.1, r.2.2)) <$> E.serve (both a b) (s, t) := by
    unfold toSum
    induction E using Prog.induction_do generalizing s t with
    | hp y => rfl
    | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
    | hc x k ih =>
      rcases x with x | x
      · simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, both, ih, via]
      · simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, both, ih]
  rw [win, win, e, mean_lawWith_map]

theorem layer_ge (g u k : ℕ) : let n : ℝ≥0∞ := g + (p.most + p.T + 1) * u
    (u / 2 ^ 256 + n / 2 ^ 256 + 4 * n ^ 2 / 2 ^ 512) + ((g + u) / 2 ^ 256 + (R.s + 2) * k * g / 2 ^ (R.w * (R.s + 1)) + 3 * k / Fintype.card R.K) ≤
      .ofReal (layer R g u k) := by
  have cast (a b : ℕ) (hb : 0 < b) : (a : ℝ≥0∞) / b = .ofReal (a / b) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  let n := g + (p.most + p.T + 1) * u
  have e₁ := cast u (2 ^ 256) (by positivity); have e₂ := cast n (2 ^ 256) (by positivity); have e₃ := cast (4 * n ^ 2) (2 ^ 512) (by positivity)
  have e₄ := cast (g + u) (2 ^ 256) (by positivity); have e₅ := cast ((R.s + 2) * k * g) (2 ^ (R.w * (R.s + 1))) (by positivity)
  have e₆ := cast (3 * k) (Fintype.card R.K) Fintype.card_pos
  simp only [n] at e₂ e₃
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at e₁ e₂ e₃ e₄ e₅ e₆
  intro n'
  simp only [n']
  rw [e₁, e₂, e₃, e₄, e₅, e₆]
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [layer, bits_ofNat, bits_ofNat, bits_ofNat]
  have a : (u : ℝ) ≤ (p.most + p.T + 1) * u := le_mul_of_one_le_left (by positivity) (by have := Nat.cast_nonneg (α := ℝ) p.most; have := Nat.cast_nonneg (α := ℝ) p.T; linarith)
  have b : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have c : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have d : ((R.s : ℝ) + 2) * k * g / 2 ^ (R.w * (R.s + 1)) ≤ (R.s + 2) * k * (g + (p.most + p.T + 1) * u) / 2 ^ (R.w * (R.s + 1)) := by gcongr; linarith
  generalize ((p.most : ℝ) + p.T + 1) * u = v at a d ⊢
  linarith

theorem translates_of (coins : StepCoins) (fresh : StepFresh) (locks : StepLocks) (toss : PartToss) (sum : PartSum) (kits : PartKits) : Translates :=
  fun p R C C' Cs Q A h g' m u k₀ F calls => by
  set k := min k₀ (16 * Q)
  have pos : 0 ≤ layer R g' u k := by
    have := bits_pos 256; have := bits_pos 512; have := bits_pos 253
    unfold layer; positivity
  have z := Whole.lift (fun _ : Bytes => unif Out) (game C C' Cs Q A) (LargeFew.game C Cs Q (translate C Cs A)) (pure False) (pure False) 1
    (.ofReal (layer R g' u k)) fun g => by
    obtain ⟨t₁, t₂⟩ := toss p R C C' Cs Q A g h g' m u k₀ F calls
    obtain ⟨-, s₂⟩ := sum p R C C' Cs Q A g h g' m u k₀ F calls
    have s₁ := kits p R C C' Cs Q A g h g' m u k₀ F calls
    have a := coins p R C Cs _ g' u (fair_halt t₁) ⟨calls_halt t₂.1, calls_halt t₂.2⟩
    have b := (fresh p R C C' Cs _ k F (fair_halt s₁)).trans (locks p R C C' Cs _ g' u k F (fair_halt s₁) ⟨calls_halt s₂.1, calls_halt s₂.2⟩)
    rw [halt_fair _ toss_strict _ t₁, win_toToss _ _ (fun _ _ => rfl), ← win_toSum _ _ (fun _ _ => rfl)] at a
    rw [halt_fair _ (fun _ x M _ => sum_strict x M) _ s₁, win_toSum _ _ (fun _ _ => rfl)] at b
    rw [one_mul]
    refine (Ends.partReal p R C C' Cs Q A g F).trans ((win_toToss _ _ (fun _ _ => rfl) ..).ge.trans ((le_halt ..).trans (a.trans ?_)))
    refine (add_le_add_left ((le_halt ..).trans b) _).trans ?_
    rw [add_assoc]
    exact add_le_add ((Ends.partRelay p R C C' Cs Q A g F).trans (le_self_add.trans le_self_add)) ((add_comm ..).trans_le (layer_ge g' u k))
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, one_mul] at z
  simp only [← law_eq_lazy] at z
  exact toReal_le_add_ofReal (PMF.apply_ne_top _ _) pos z

theorem Fine.bounded (F : Fine R C Cs C') : Bounded C Cs := ⟨F.ok, (card_le_card F.sub).trans F.card.le, F.few⟩
theorem unforgeableOnMessages (t : Translates) (a : Unforgeable) (b : InNumbers) : UnforgeableOnMessages := fun p R C C' Cs Q A h g m u k x F hQ calls => by
  have c := translatorCalls p R C Cs _ A h g m u k calls
  have := t p R C C' Cs Q A h g m u k F calls
  have := a p C Cs Q _ h _ F.bounded hQ c
  have := b p C Cs Q _ h _ x F.bounded hQ c
  constructor <;> linarith

theorem latticesOnMessages (t : Translates) (a : ForgerCalls) (b : ToLattices) : LatticesOnMessages := fun p R C C' Cs Q A h g m u k x F hQ calls => by
  have c := translatorCalls p R C Cs _ A h g m u k calls
  have := t p R C C' Cs Q A h g m u k F calls
  have := b p C Cs Q _ h _ x F.bounded hQ c
  exact ⟨fun pk => a p C Cs Q _ h _ pk c, by linarith⟩
theorem bits_ge {c x : ℝ} {a n : ℕ} (hc : 0 ≤ c) (e : x = n - a / 10) (h : c ^ 10 ≤ 2 ^ a) : c / 2 ^ n ≤ bits x := by
  rw [show bits x = 2 ^ (a / 10 : ℝ) / 2 ^ n by rw [bits, ← Real.rpow_natCast, ← Real.rpow_sub two_pos, e, neg_sub]]
  gcongr
  rw [← Real.rpow_le_rpow_iff (z := (10 : ℕ)) hc (by positivity) (by norm_num), ← Real.rpow_mul zero_le_two, Real.rpow_natCast]
  rwa [show (a / 10 : ℝ) * (10 : ℕ) = a by push_cast; ring, Real.rpow_natCast]
theorem layerNumbers : LayerNumbers := by
  intro p R Q h g m u k w s hK hT hκ hb hh hg hm hu
  have c {a b : ℕ} (z : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast z
  have hK := c hK; have hT := c hT; have hκ := c hκ; have hb := c hb; have hh := c hh; have hg := c hg; have hm := c hm; have hu := c hu
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hK hT hκ hb hh hg hm hu
  have one {e : ℕ} (hk : k ≤ 2 ^ e) : layer R g u k ≤ (2 : ℝ) ^ 100 * (1 / 2 ^ 256) + 4 * (2 ^ 128 + (2 ^ 10 + 256 + 1) * 2 ^ 100) ^ 2 * (1 / 2 ^ 512) +
      (2 ^ 128 + (2 ^ 10 + 256 + 1) * 2 ^ 100) * (1 / 2 ^ 253) +
      (((40 : ℕ) + 2) * 2 ^ e * (2 ^ 128 + (2 ^ 10 + 256 + 1) * 2 ^ 100) / 2 ^ (8 * (40 + 1)) + 3 * 2 ^ e / 2 ^ 256) := by
    have hk := c hk
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hk
    rw [layer, w, s, bits_ofNat, bits_ofNat, bits_ofNat]
    gcongr
  refine ⟨fun hk => (one hk).trans (le_trans (by norm_num) (bits_ge (c := 1.25) (a := 4) (n := 125) (by norm_num) (by norm_num) (by norm_num))),
    fun hk => (one hk).trans (le_trans (by norm_num) (bits_ge (c := 1.7) (a := 8) (n := 125) (by norm_num) (by norm_num) (by norm_num))), ?_⟩
  rw [floor, bits_ofNat, bits_ofNat, bits_ofNat, bits_ofNat, bits_ofNat 165]
  have e : (passes R m u : ℝ) ≤ 2 ^ 128 + (2 ^ 10 * 128 + 32) * 2 ^ 100 := by unfold passes; push_cast; gcongr
  have z : (0 : ℝ) ≤ (passes R m u : ℝ) := Nat.cast_nonneg _
  generalize (passes R m u : ℝ) = n at e z
  have : 2 * (Q : ℝ) * (1 / 2 ^ 166) = Q * (1 / 2 ^ 165) := by ring
  rw [this]
  refine add_le_add_left (le_trans ?_ (bits_ge (c := 1.05) (a := 1) (n := 127) (by norm_num) (by norm_num) (by norm_num))) _
  calc _ ≤ (1 : ℝ) / 2 ^ 215 + (2 ^ 128 + 2 ^ 18 * (2 ^ 128 + (2 ^ 10 * 128 + 32) * 2 ^ 100 + 1)) * (2 ^ 128 + (2 ^ 10 * 128 + 32) * 2 ^ 100 + 1) * (1 / 2 ^ 489) +
        (2 ^ 128 + (2 ^ 10 * 128 + 32) * 2 ^ 100) * (1 / 2 ^ 255) := by gcongr
    _ ≤ _ := by norm_num

end LargeFew.Wire
