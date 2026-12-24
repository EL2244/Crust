import Refine.MoulinUnaided.Proof.Engine.Bridge
/-! # src/engine/params.rs and src/engine/recent.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.params
set_option maxRecDepth 4000
set_option exponentiation.threshold 400
/-- The chain has n weights and the extra weight last. -/
def ChainIs (c : Chain) (n last : ℕ) : Prop := c.draws.val = n ∧ big c.extra = last ∧ 1 ≤ n ∧ n ≤ 51 ∧ last < 2 ^ 142
/-- The largest size of a value of the chain. -/
def top (n last : ℕ) : ℕ := 155 * (Moulin.Sampler.weights n last).sum
def IntervalIs (v : Interval) (h m : ℕ) : Prop := big v.size = h ∧ big v.margin = m
theorem weight_facts : ∀ k < 51, Moulin.Sampler.w k ≤ Moulin.Sampler.w (k + 1) ∧ Moulin.Sampler.w (k + 1) < 2 ^ 140 := by
  decide +kernel
theorem weights_spec : engine.sample.WEIGHTS ⦃ a => ∀ i < 51, big a.val[i]! = Moulin.Sampler.w (i + 1) ⦄ := by
  unfold engine.sample.WEIGHTS engine.sample.weights engine.sample.weights_loop
  refine loop.spec_decr_nat (fun s : _ × Usize => 51 - s.2.val)
    (fun s : Array ring.int192.I192 51#usize × Usize => 1 ≤ s.2.val ∧ s.2.val ≤ 51 ∧
      ∀ i < s.2.val, big s.1.val[i]! = Moulin.Sampler.w (i + 1)) _ _ _ ?_ ⟨by decide, by decide, fun i hi => ?_⟩
  · rintro ⟨a, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold engine.sample.weights_loop.body
    split
    · have hi : i.val < 51 := by scalar_tac
      step; step
      refine spec_bind (mul_u64_spec _ _) fun x hx => ?_
      refine spec_bind (Pₘ := fun y => big y = Moulin.Sampler.w (i.val - 1)) ?_ fun y hy => spec_bind (big_sub _ _) fun z hz => ?_
      · split
        · have : i.val = 1 := by scalar_tac
          simp only [spec_ok, big_one, this]; rfl
        · have : i.val ≠ 1 := by scalar_tac
          step; step
          rw [show i.val - 1 = i5.val + 1 by omega, ← h3 _ (by omega), getElem!_pos _ _ (by simp; omega)]; simp only [*]
      step; step
      have e2 : big i2 = Moulin.Sampler.w i := by
        rw [show i.val = i1.val + 1 by omega, ← h3 _ (by omega), getElem!_pos _ _ (by simp; omega), i2_post]
      obtain ⟨n, hn⟩ : ∃ n, i.val = n + 1 := ⟨i.val - 1, by omega⟩
      have f1 := weight_facts n (by omega)
      have ez : big z = Moulin.Sampler.w (i.val + 1) := by
        rw [hz, hx, hy, e2, hn, Nat.add_sub_cancel, Moulin.Sampler.w]
        clear * - f1; simp only [UScalar.ofNatCore_val_eq]
        rw [wrap_eq (x := _ * _) (by rw [abs_lt]; omega), wrap_eq (by rw [abs_lt]; omega)]; omega
      refine ⟨h1.trans (by omega), by omega, fun j hj => ?_, by omega⟩
      rw [a_post]; by_cases e : j = i.val
      · subst e; simpa [hi] using ez
      · rw [← h3 j (by omega)]
        simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
    · have : i.val = 51 := by scalar_tac
      exact (spec_ok _).2 fun j hj => h3 j (by omega)
  · have : i = 0 := Nat.lt_one_iff.1 hi
    subst this; rw [getElem!_pos _ _ (by simp)]
    have : (Array.repeat 51#usize ring.int192.I192.ONE).val[0]'(by simp) = ring.int192.I192.ONE := by simp
    exact (congrArg big this).trans big_one
theorem chain_plain (n : Usize) (h : 1 ≤ n.val ∧ n.val ≤ 51) : engine.sample.Chain.plain n ⦃ c => ChainIs c n 0 ⦄ :=
  (spec_ok _).2 ⟨rfl, big_zero, h.1, h.2, by norm_num⟩
theorem chain_times (n : Usize) (k : U64) (h : 1 ≤ n.val ∧ n.val ≤ 51) {last : ℕ} (e : Moulin.Sampler.w n * k.val = last)
    (lt : last < 2 ^ 142) : engine.sample.Chain.times n k ⦃ c => ChainIs c n last ⦄ := by
  unfold engine.sample.Chain.times
  refine spec_bind weights_spec fun a ha => ?_
  step; step
  refine spec_bind (mul_u64_spec _ _) fun x hx => (spec_ok _).2 ⟨rfl, ?_, h.1, h.2, lt⟩
  have := ha i (by omega)
  rw [getElem!_pos _ _ (by simp; omega), ← i1_post, show i.val + 1 = n.val by omega] at this
  rw [hx, this, ← Nat.cast_mul, e, wrap_eq (by rw [abs_lt]; omega)]
theorem times_spec (x : U64) (k : U32) (h : k.val < 160 ∧ x.val < 2 ^ 13) : times x k ⦃ r => big r = x.val * 2 ^ k.val ⦄ := by
  unfold times
  refine spec_bind (pow2_spec _ (by omega)) fun p hp => spec_mono (mul_u64_spec _ _) fun r hr => ?_
  have : (2 : ℤ) ^ k.val ≤ 2 ^ 160 := pow_le_pow_right₀ (by norm_num) h.1.le
  have : (0 : ℤ) < 2 ^ k.val := by positivity
  rw [hr, hp, wrap_eq (by rw [abs_lt]; constructor <;> nlinarith [h.2]), mul_comm]
theorem chains : NOISE ⦃ c => ChainIs c 16 9062201101803 ⦄ ∧ PRODUCT_MASK ⦃ c => ChainIs c 45 0 ⦄ ∧
    OPENING_TAIL ⦃ c => ChainIs c 51 0 ⦄ ∧ KEY ⦃ c => ChainIs c 13 28143753123 ⦄ ∧
    KEY_MASK ⦃ c => ChainIs c 15 881438214802 ⦄ ∧ MASK ⦃ c => ChainIs c 3 0 ⦄ ∧
    PROJECTION_MASKS ⦃ a => ChainIs a.val[0] 21 182778553957199204 ∧ ChainIs a.val[1] 5 5778 ∧ ChainIs a.val[2] 6 0 ⦄ := by
  unfold NOISE PRODUCT_MASK OPENING_TAIL KEY KEY_MASK MASK PROJECTION_MASKS
  exact ⟨chain_times _ _ (by decide) (by decide +kernel) (by decide), chain_plain _ (by decide), chain_plain _ (by decide),
    chain_times _ _ (by decide) (by decide +kernel) (by decide), chain_times _ _ (by decide) (by decide +kernel) (by decide),
    chain_plain _ (by decide), spec_bind (chain_times _ _ (by decide) (by decide +kernel) (by decide)) fun _ a =>
      spec_bind (chain_times _ _ (by decide) (by decide +kernel) (by decide)) fun _ b =>
        spec_bind (chain_plain _ (by decide)) fun _ c => (spec_ok _).2 ⟨a, b, c⟩⟩
theorem tops : top 16 9062201101803 + 2 ^ 49 < 2 ^ 52 ∧ top 45 0 < 2 ^ 130 ∧ top 51 0 < 2 ^ 147 ∧ top 13 28143753123 < 2 ^ 43 ∧
    top 15 881438214802 < 2 ^ 48 ∧ top 3 0 = 7440 ∧ top 21 182778553957199204 < 2 ^ 66 ∧ top 5 5778 < 2 ^ 21 ∧
    top 6 0 < 2 ^ 22 ∧ top 13 0 < 2 ^ 41 := by decide +kernel
theorem intervals : OPENING_INTERVAL ⦃ v => IntervalIs v (9 * 2 ^ 152) (15 * 2 ^ 134) ⦄ ∧
    KEY_INTERVAL ⦃ v => IntervalIs v (3 * 2 ^ 47) (17 * 2 ^ 15) ⦄ := by
  unfold OPENING_INTERVAL KEY_INTERVAL
  exact ⟨spec_bind (times_spec _ _ (by decide)) fun _ a => spec_bind (times_spec _ _ (by decide)) fun _ b => (spec_ok _).2 ⟨a, b⟩,
    spec_bind (times_spec _ _ (by decide)) fun _ a => spec_bind (times_spec _ _ (by decide)) fun _ b => (spec_ok _).2 ⟨a, b⟩⟩
theorem bounds : UPSILON ⦃ x => big x = Γ ⦄ ∧ THETA ⦃ x => big x = Θ ⦄ ∧ KEY_STEP_BOUND ⦃ x => big x = 27 * 2 ^ 38 ⦄ ∧
    RESPONSE_BOUND ⦃ x => big x = 4600 ⦄ ∧ KEY_RESPONSE_BOUND ⦃ x => big x = 27 * 2 ^ 45 ⦄ ∧
    OPENING_BOUND ⦃ x => big x = 19 * 2 ^ 151 ⦄ ∧
    SQUARES_BOUNDS ⦃ a => ∀ i : Fin 3, big a.val[i.val]! = ![17 * 2 ^ 127, 5 * 2 ^ 39, 3 * 2 ^ 42] i ⦄ := by
  unfold UPSILON THETA KEY_STEP_BOUND RESPONSE_BOUND KEY_RESPONSE_BOUND OPENING_BOUND SQUARES_BOUNDS
  refine ⟨times_spec _ _ (by decide), spec_mono (times_spec _ _ (by decide)) fun _ h => h.trans (by decide +kernel),
    times_spec _ _ (by decide), times_spec _ _ (by decide), times_spec _ _ (by decide), times_spec _ _ (by decide), spec_bind (times_spec _ _ (by decide)) fun _ a =>
      spec_bind (times_spec _ _ (by decide)) fun _ b => spec_bind (times_spec _ _ (by decide)) fun _ c => (spec_ok _).2 fun i => ?_⟩
  fin_cases i
  exacts [a, b, c]
theorem eq_ok {x : Result Usize} {n : Usize} (h : x ⦃ r => r.val = n.val ⦄) : x = ok n := by
  obtain ⟨r, e, h⟩ := spec_imp_exists h; rw [e, UScalar.eq_of_val_eq h]
theorem counts : ESCROWED = ok 32#usize ∧ LINKS = ok 12#usize ∧ CLAIMS = ok 36#usize ∧ YM = ok 6#usize ∧ LOW = ok 42#usize := by
  have l : LINKS = ok 12#usize := eq_ok (by unfold LINKS LINKS_EACH; step*)
  have c : CLAIMS = ok 36#usize := eq_ok (by unfold CLAIMS LANES DIGITS; rw [l]; step*)
  have y : YM = ok 6#usize := eq_ok (by unfold YM ROWS ring.BASE; step*)
  exact ⟨eq_ok (by unfold ESCROWED ring.N ring.ESCROW; step*), l, c, y, eq_ok (by unfold LOW; rw [y, c]; step*)⟩
theorem claim_modulus_spec (c : Usize) (h : c.val < 36) : claim_modulus c = ok (modOf c) := by
  unfold claim_modulus modOf LINKS_EACH LINK_MODULI
  rw [counts.2.1, bind_tc_ok]
  split
  · have : c.val < 12 := by scalar_tac
    obtain ⟨i, e, hi⟩ := spec_imp_exists (show c / 4#usize ⦃ r => r.val = c.val / 4 ⦄ by step*)
    rw [e, bind_tc_ok]
    have : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize := by scalar_tac
    rcases this with rfl | rfl | rfl <;> simp only [UScalar.ofNatCore_val_eq] at hi <;> split_ifs <;> first | omega | rfl
  · have : ¬ c.val < 12 := by scalar_tac
    split_ifs <;> first | omega | rfl
theorem product_bits_spec (n : Usize) (h : 0 < n.val ∧ n.val ≤ 128) : product_bits n ⦃ b => b.val = bt n ∧ 44 ≤ bt n ∧ bt n ≤ 51 ⦄ := by
  have big := usize_big
  have s : Nat.size (15 * n.val) = Nat.log 2 (15 * n.val) + 1 :=
    size_eq (Nat.pow_log_le_self 2 (by omega)) (Nat.lt_pow_succ_log_self one_lt_two _)
  have lo : 3 < Nat.size (15 * n.val) := Nat.lt_size.2 (by omega)
  have hi : Nat.size (15 * n.val) ≤ 11 := Nat.size_le.2 (by omega)
  unfold product_bits bt
  step; step
  rw [i_post, Nat.log2_eq_log_two] at i1_post
  step*
/-- The positions hold the numbers held. -/
def RecentIs (r : engine.recent.Recent) (held : List ℕ) (time : ℕ) : Prop :=
  nats r.held.val = held ∧ r.used.val.length = held.length ∧ held.length ≤ 7 ∧ r.time.val = time ∧ ∀ u ∈ r.used.val, u.val ≤ time
theorem recent_new : engine.recent.Recent.new ⦃ r => RecentIs r [] 0 ⦄ := (spec_ok _).2 ⟨rfl, rfl, by decide, rfl, by simp⟩
/-- The position that the call before gave stays, which the last clause says. -/
theorem position_spec {r held time} (h : RecentIs r held time) (ht : time < 2 ^ 31) (k : Usize) :
    engine.recent.Recent.position r k ⦃ o => ∃ held', RecentIs o.2 held' (time + 1) ∧ held'[o.1.1.val]? = some k.val ∧
      (o.2.used.val[o.1.1.val]!).val = time + 1 ∧ (∀ s < held'.length, s ≠ o.1.1.val → (o.2.used.val[s]!).val ≤ time) ∧
      (if o.1.2 then held' = held ++ [k.val] ∧ o.1.1.val = held.length ∨ held' = held.set o.1.1 k ∧ o.1.1.val < held.length
        else held' = held) ∧
      ∀ s < held.length, (r.used.val[s]!).val = time → (∀ s' < held.length, s' ≠ s → (r.used.val[s']!).val < time) →
        held'[s]? = held[s]? ⦄ := by
  obtain ⟨rfl, h2, h3, h4, h5⟩ := h
  have big := usize_big
  have len : (nats r.held.val).length = r.held.val.length := by simp [nats]
  rw [len] at h2 h3
  unfold engine.recent.Recent.position engine.recent.Recent.position_loop
  refine spec_bind (Pₘ := fun o : Usize × Usize => (o.1.val = r.held.val.length ∨ r.held.val[o.1.val]? = some k) ∧
      (o.2.val < r.held.val.length ∨ o.2.val = 0) ∧ ∀ s < r.held.val.length, (r.used.val[o.2.val]!).val ≤ (r.used.val[s]!).val) ?_ ?_
  · refine range_loop _ r.held.val.length (fun n (o : Usize × Usize) => (o.1.val = r.held.val.length ∨ r.held.val[o.1.val]? = some k) ∧
      (o.2.val < r.held.val.length ∨ o.2.val = 0) ∧ ∀ s < n, (r.used.val[o.2.val]!).val ≤ (r.used.val[s]!).val) _ _ _ (by simp) (by simp)
      ⟨.inl (by simp), .inr rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨f, o⟩ hi e ⟨a, b, c⟩
      dsimp only at a b c
      unfold engine.recent.Recent.position_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨x, hx⟩
      refine spec_bind (Pₘ := fun f : Usize => f.val = r.held.val.length ∨ r.held.val[f.val]? = some k) ?_ fun f hf => ?_
      · split
        · exact (spec_ok _).2 (.inr (by rw [List.getElem?_eq_getElem hi, ← hx, ‹x = k›]))
        · exact (spec_ok _).2 a
      step as ⟨y, hy⟩; step as ⟨z, hz⟩
      rw [← getElem!_pos r.used.val _ (by omega)] at hy hz
      split
      · have : y.val < z.val := by scalar_tac
        refine (spec_ok _).2 ⟨_, rfl, hf, .inl hi, fun s hs => ?_⟩
        by_cases e : s = i.val
        · rw [e]
        · have := c s (by omega); dsimp only; rw [← hy]; rw [← hz] at this; omega
      · have : ¬ y.val < z.val := by scalar_tac
        refine (spec_ok _).2 ⟨_, rfl, hf, b, fun s hs => ?_⟩
        by_cases e : s = i.val
        · dsimp only; rw [e, ← hy, ← hz]; omega
        · exact c s (by omega)
    · rintro it ⟨f, o⟩ e hI
      unfold engine.recent.Recent.position_loop.body
      simp only [e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, hI⟩
  rintro ⟨f, o⟩ ⟨a, b, c⟩
  dsimp only at a b c ⊢
  have le (s) (hs : s < r.held.val.length) : (r.used.val[s]!).val ≤ time := by
    rw [getElem!_pos _ _ (by omega)]; exact h5 _ (List.getElem_mem _)
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec Usize × alloc.vec.Vec Usize × Usize × Bool =>
      x.2.1.val.length = x.1.val.length ∧ x.1.val.length ≤ 7 ∧ x.1.val[x.2.2.1.val]? = some k ∧
      (∀ s < x.1.val.length, (x.2.1.val[s]!).val ≤ time) ∧
      (if x.2.2.2 then x.1.val = r.held.val ++ [k] ∧ x.2.2.1.val = r.held.val.length ∨
          x.1.val = r.held.val.set x.2.2.1 k ∧ x.2.2.1 = o ∧ r.held.val.length = 7 else x.1 = r.held)) ?_ ?_
  · split
    · have e : f.val = r.held.val.length := by scalar_tac
      unfold engine.recent.KEPT
      split
      · have : f.val < 7 := by scalar_tac
        step*
        refine ⟨by simp [*], by simp [*]; omega, by simp [*], fun s hs => ?_, by simp [*]⟩
        by_cases hs' : s < r.held.val.length
        · have := le s hs'; simp [*, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (h2 ▸ hs')]
        · have : s = r.used.val.length := by simp [*] at hs; omega
          simp [*]
      · have : f.val = 7 := by scalar_tac
        step as ⟨x, hx, hb⟩
        obtain ⟨y, back⟩ := x
        dsimp only at hb; subst hb
        step*
        refine ⟨by simp [*], by simp [*], by simp [show o.val < r.held.val.length by omega], fun s hs => le s (by simpa [*] using hs), by simp [*]; omega⟩
    · have e : f.val ≠ r.held.val.length := by scalar_tac
      exact (spec_ok _).2 ⟨h2, h3, a.resolve_left e, le, by simp⟩
  rintro ⟨v, u, p, fresh⟩ ⟨g1, g2, g3, g4, g5⟩
  dsimp only at g1 g2 g3 g4 g5 ⊢
  have pl : p.val < v.val.length := (List.getElem?_eq_some_iff.1 g3).1
  step; step
  refine ⟨nats v.val, ⟨rfl, by simp [*, nats], by simpa [nats], by simp [*], fun w hw => ?_⟩, by simp [nats, g3],
    by simp [*], fun s hs ne => ?_, ?_, fun s hs e lt => ?_⟩
  · simp only [*, alloc.vec.Vec.set_val_eq] at hw
    rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hw
      have := g4 s (g1 ▸ hs); rw [getElem!_pos u.val s hs] at this; omega
    · omega
  · have := g4 s (by simpa [nats] using hs)
    have ne' : p.val ≠ s := fun e => ne e.symm
    simp only [*, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne ne'] at this ⊢
    exact this
  · cases fresh
    · simp_all
    · rcases g5 with ⟨e, e'⟩ | ⟨e, rfl, e'⟩
      · simp [nats, e, e']
      · simp only [if_true]; exact .inr ⟨by simp [nats, e], by rw [len]; omega⟩
  · rw [len] at hs lt
    cases fresh
    · simp_all
    · rcases g5 with ⟨e, e'⟩ | ⟨e₁, rfl, e'⟩
      · simp [nats, e, List.getElem?_append_left, hs]
      · have ne : p.val ≠ s := by
          rintro rfl
          have := c (if p.val = 0 then 1 else 0) (by split <;> omega)
          have := lt (if p.val = 0 then 1 else 0) (by split <;> omega) (by split <;> omega)
          omega
        simp [nats, e₁, List.getElem?_set_ne ne]
end Refine.MoulinUnaided.Engine
