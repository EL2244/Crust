import SeedEngine.Keyed.Proof.Oracle
import SeedEngine.Keyed.Proof.Queries
import SeedEngine.Keyed.Proof.Long
import SeedEngine.Keyed.Proof.Values
import SeedEngine.Main
import SeedEngine.Proof.Game.MendFew
/-! The join with the theorem on uniform values. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setting} [G.Chosen] {X : G.Profile} {K : G.Keying} {S : Finset G.Sets} {α : Type}

theorem calls_dress (F : K.Fn) (g : K.Streams) {o o' : G.Call → Bool} (h : ∀ k, o' (.fix k) = false)
    (h' : ∀ c, o' c → o c) {A : K.Holder α} {n : ℕ} (hn : A.Calls (KCall.mark o) n) : (A.via (dress S F g)).Calls o' n := by
  have := Prog.Calls.via (o' := o') (g := dress S F g) (k := 1) (fun c => ?_) hn
  · rwa [one_mul] at this
  · rcases c with c | k | ⟨a, x⟩
    · by_cases hc : IsFix c
      · obtain ⟨t, rfl⟩ := hc; trivial
      · rw [dress_step F g hc, one_mul]
        refine (Prog.Calls.call c).mono ?_
        have := h' c
        simp only [KCall.mark]
        cases _ : o' c <;> cases _ : o c <;> simp_all
    · exact Prog.Calls.call_zero (h _) _
    · trivial

theorem few_via {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {f : (c : Q) → R c → Option β} {f' : (c : Q') → R' c → Option β}
    {g : (c : Q) → Prog Q' R' (R c)} (hg : ∀ c, (∃ a, g c = pure a) ∨ ∃ c', ∃ e : R' c' → R c, g c = e <$> call c' ∧ ∀ r, f' c' r = f c (e r))
    {m : ℕ} {A : Prog Q R α} {B : Finset β} (h : Few f m A B) : Few f' m (A.via g) B := by
  induction A generalizing B with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    show Few f' m (g c >>= fun r => (k r).via g) B
    rcases hg c with ⟨a, e⟩ | ⟨c', e, e₁, e₂⟩
    · rw [e, pure_bind]; exact (ih a (h a)).mono subset_union_left le_rfl
    · rw [e₁]; exact fun r => e₂ r ▸ ih _ (h (e r))

theorem few_dress (F : K.Fn) (g : K.Streams) {A : K.Holder α} {n : ℕ} (h : Few KCall.taken n A ∅) :
    Few Call.taken n (A.via (dress S F g)) ∅ := by
  refine few_via (fun c => ?_) h
  rcases c with c | k | ⟨a, x⟩
  · by_cases hc : IsFix c
    · obtain ⟨t, rfl⟩ := hc; exact .inl ⟨_, rfl⟩
    · exact .inr ⟨c, id, (dress_step F g hc).trans (id_map _).symm, fun _ => rfl⟩
  · exact .inr ⟨.fix _, id, rfl, fun _ => rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem bound_dress (F : K.Fn) (g : K.Streams) {A : K.Holder α} {N : Counts} (hN : N.Keeps A) :
    N.Bound (A.via (dress S F g)) :=
  ⟨calls_dress F g (fun _ => rfl) (fun c => by cases c <;> simp) hN.1,
    calls_dress F g (fun _ => rfl) (fun c => by cases c <;> simp) hN.2.1,
    calls_dress F g (fun _ => rfl) (fun c => by cases c <;> simp) hN.2.2.1,
    calls_dress F g (fun _ => rfl) (fun c => by cases c <;> simp) hN.2.2.2.1,
    few_dress F g hN.2.2.2.2⟩

theorem calls_left (F : K.Fn) {o : G.Call → Bool} {A : K.Caller α} {n : ℕ} (hn : A.Calls (KCall.markLeft o) n) :
    (A.via (answering fun y : K.Key × K.Label => F y.1 y.2)).Calls (KCall.mark o) n := by
  have := Prog.Calls.via (o' := KCall.mark o) (g := answering fun y : K.Key × K.Label => F y.1 y.2) (k := 1) (fun c => ?_) hn
  · rwa [one_mul] at this
  · rcases c with c | y
    · rw [one_mul]; exact Prog.Calls.call c
    · trivial

theorem keeps_left (F : K.Fn) {A : K.Caller α} {N : Counts} (hN : N.KeepsLeft A) :
    N.Keeps (A.via (answering fun y : K.Key × K.Label => F y.1 y.2)) :=
  ⟨calls_left F hN.1, calls_left F hN.2.1, calls_left F hN.2.2.1, calls_left F hN.2.2.2.1, few_via (fun
    | .inl c => .inr ⟨c, id, (id_map _).symm, fun _ => rfl⟩
    | .inr _ => .inl ⟨_, rfl⟩) hN.2.2.2.2⟩

/-- From uniform hidden streams to a world that is close to the engine on uniform values. -/
theorem drawn_near (hX : X.Shaped) {δ : ℝ} {apart : ℕ} (hK : K.Reads X δ apart) (F : K.Fn) (hS : G.plus ∈ S)
    {W : Env G.Call (Call.Ans G)} {N : Counts} {e : ℝ}
    (hW : ∀ B : Prog G.Call (Call.Ans G) α, N.Bound B → statDist ((real X).law B) (W.law B) ≤ e) {A : K.Holder α} {m : ℕ}
    (hN : N.Keeps A) (hm : A.Calls (KCall.mark Call.reads) m) :
    statDist (unkeyed X S F A) (streamed S F W A) ≤ e + G.readCost N m δ apart := by
  refine (statDist_triangle _ (streamed S F (real X) A) _).trans ?_
  rw [add_comm e]
  exact add_le_add (toValues G X hX K δ apart hK F S hS α A N m hN hm)
    (statDist_bind_right _ fun g _ => hW _ (bound_dress F g hN))

theorem oracle_near (hX : X.Shaped) {δ : ℝ} {apart : ℕ} (hK : K.Reads X δ apart) (hS : G.plus ∈ S)
    {W : Env G.Call (Call.Ans G)} {N : Counts} {e : ℝ}
    (hW : ∀ B : Prog G.Call (Call.Ans G) α, N.Bound B → statDist ((real X).law B) (W.law B) ≤ e) {A : K.Caller α} {m n : ℕ}
    (hN : N.KeepsLeft A) (hm : A.Calls (KCall.markLeft Call.reads) m) (hn : A.Calls Sum.isRight n) :
    statDist (atRandom (keyed X S) A) (atRandom (streamed S · W) A) ≤
      e + G.readCost N m δ apart + n / Fintype.card K.Key := by
  refine (statDist_triangle _ (atRandom (unkeyed X S) A) _).trans ?_
  rw [add_comm _ ((n : ℝ) / _)]
  exact add_le_add (toStreamsOracle G X K S α A n hn)
    (statDist_bind_right _ fun F _ => drawn_near hX hK F hS hW (keeps_left F hN) (calls_left F hm))

theorem realizesPartly : RealizesPartly := by
  intro G _ ok X M hX k link hk hk' hl K δ apart hK F S hS T hT A N m hN hm
  have a := (toStreams G X K F S A).2 T hT
  have b := (abs_apply_sub_le _ _ True).trans (drawn_near (shaped_of_ok hX) hK F hS
    (fun B hB => SeedEngine.realizes G ok X M hX k link hk hk' hl Prop B N hB) hN hm)
  refine (abs_sub_le _ (unkeyed X S F A True).toReal _).trans ?_
  rw [a, add_comm]
  exact add_le_add b le_rfl

theorem realizes : Realizes := by
  intro G _ ok X M hX k link hk hk' hl K δ apart hK F S hS A N m hN hm
  rw [keyed_partly]
  exact realizesPartly G ok X M hX k link hk hk' hl K δ apart hK F S hS ∅ (empty_subset _) A N m hN hm

theorem realizesOracle : RealizesOracle := by
  intro G _ ok X M hX k link hk hk' hl K δ apart hK S hS α A N m n hN hm hn
  exact oracle_near (shaped_of_ok hX) hK hS
    (fun B hB => SeedEngine.realizes G ok X M hX k link hk hk' hl α B N hB) hN hm hn

theorem oracleAtSize : OracleAtSize := by
  intro G _ ok X M hX l s r K hk δ hK S hS α A N m hN cap hm hδ hn
  refine (oracle_near (shaped_of_ok hX) hK hS
    (fun B hB => (SeedEngine.atSize G ok X M hX l s r α B N hB cap).le) hN hm hn).trans_lt ?_
  have c' : (N.calls G : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.1
  have d : (N.calls G : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
  rw [readCost, s.digest, hk, Nat.cast_one, one_mul, Nat.cast_pow 2 512, Nat.cast_pow 2 256, Nat.cast_pow 2 128, Nat.cast_ofNat]
  refine lt_of_le_of_lt (add_le_add (add_le_add le_rfl (add_le_add hδ d)) le_rfl) ?_
  norm_num

theorem sum_hidden_seeds (f : G.KeyName → ℝ) (h : ∀ b, f (.inr b) = 0) : ∑ a ∈ hiddenKeys S, f a = ∑ U ∈ S, f (.inl U) := by
  rw [hiddenKeys, sum_filter, Fintype.sum_sum_type]
  simp only [h, ite_self, sum_const_zero, add_zero]
  exact (sum_subset (subset_univ S) fun x _ hx => if_neg hx).symm.trans (sum_congr rfl fun x hx => if_pos hx)

theorem longTerms : LongTerms := by
  intro G _ X K Y₀ _ _ F₀ gen S A n₀ hn hg F
  let n (a : G.KeyName) : ℕ := if a.isLeft then n₀ else 0
  have d (a : G.KeyName) : Distinct K.Seeded (n a) (solver X S F ∅ a A) ∅ := by
    rcases a with U | b
    · exact (queries G X K F S ∅ _ A).2.2.2 n₀ hn
    · refine (longCalls _ _ _ _ Y₀ gen K.Seeded _ 0 0).2.2.2.2 ((queries G X K F S ∅ (.inr b) A).1.of_le ?_)
      rintro (z | l) h
      · exact h
      · obtain ⟨m, U, rfl⟩ : K.Seeded l := by simpa using h
        simp [Keying.keyOf, Use.key]
  rw [terms, sdiff_empty, sum_congr rfl fun a _ => longStreams _ _ _ _ _ Y₀ G.oracle F₀ gen K.Seeded _ _ hg (d a),
    sum_add_distrib, sum_hidden_seeds (fun a => ∑ m ∈ range (n a), prg gen G.oracle (toLabel gen K.Seeded m (solver X S F ∅ a A)))
      fun b => rfl]
  rfl

end SeedEngine.Keyed.Proof
