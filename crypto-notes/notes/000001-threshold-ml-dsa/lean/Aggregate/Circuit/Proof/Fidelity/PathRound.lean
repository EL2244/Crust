import Aggregate.Circuit.Proof.Fidelity.GadgetTab
import Aggregate.Circuit.Statement.Fidelity.PathMeaning

open Finset

namespace Aggregate.Iop.Fidelity.Paths

open Aggregate.Iop.Fidelity.Transcript

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {σ : ℕ → K}

theorem SpecT.mono {α : Type} {p : T R α} {Φ Ψ : Mach K → α → Mach K → Prop} (hp : SpecT X σ p Φ)
    (h : ∀ m a m', σ (stmt 0) = 1 → Φ m a m' → Ψ m a m') : SpecT X σ p Ψ :=
  fun t => (hp t).mono fun _ h1 hr => h _ _ _ h1 hr

theorem specT_pure {α : Type} (a : α) :
    SpecT X σ (pure a : T R α) fun m b m' => b = a ∧ m' = m :=
  fun _ => Spec.pure fun _ => ⟨rfl, rfl⟩

theorem specT_bind {α β : Type} {p : T R α} {f : α → T R β} {Φ : Mach K → α → Mach K → Prop}
    {Ψ : α → Mach K → β → Mach K → Prop} (hp : SpecT X σ p Φ) (hf : ∀ a, SpecT X σ (f a) (Ψ a)) :
    SpecT X σ (p >>= f) fun m b m' => ∃ a m₁, Φ m a m₁ ∧ Ψ a m₁ b m' := by
  intro t
  show Spec X σ (StateT.bind p f t) _
  unfold StateT.bind
  refine (hp t).bind fun x => ?_
  obtain ⟨a, t₁⟩ := x
  exact (hf a t₁).mono fun _ _ h hΦ => ⟨a, _, hΦ, h⟩

theorem specT_lift {α : Type} {p : M R α} {Φ : α → Prop} (hp : Spec X σ p Φ) :
    SpecT X σ (lift p) fun m a m' => Φ a ∧ m' = m :=
  fun _ => hp.bind fun _ => Spec.pure fun _ h => ⟨h, rfl⟩

theorem specT_turns {ι α : Type} (f : α → ι → T R α) (I : List ι → Mach K → α → Prop) (L : List ι)
    (h : ∀ done i rest b, L = done ++ i :: rest →
      SpecT X σ (f b i) fun m c m' => I done m b → I (done ++ [i]) m' c)
    (l done : List ι) (a : α) (e : L = done ++ l) :
    SpecT X σ (turnsT f l a) fun m r m' => I done m a → I L m' r := by
  induction l generalizing done a with
  | nil =>
    exact SpecT.mono (specT_pure a) fun m r m' _ hr hI => by
      rw [hr.1, hr.2, e, List.append_nil]; exact hI
  | cons i l ih =>
    exact SpecT.mono (specT_bind (h done i l a e) fun b => ih (done ++ [i]) b (by simp [e]))
      fun m r m' _ ⟨b, m₁, h₁, h₂⟩ hI => h₂ (h₁ hI)

theorem spec_turnsT {ι α : Type} (f : α → ι → T R α) (I : List ι → Mach K → α → Prop) (l : List ι)
    (a : α) (h : ∀ done i rest b, l = done ++ i :: rest →
      SpecT X σ (f b i) fun m c m' => I done m b → I (done ++ [i]) m' c) :
    SpecT X σ (turnsT f l a) fun m r m' => I [] m a → I l m' r :=
  specT_turns f I l h l [] a rfl

theorem spec_eachFoldT {ι α : Type} (f : α → ι → T R α) (I : List ι → Mach K → α → Prop) (l : List ι)
    (a : α) (h : ∀ done i rest b, l = done ++ i :: rest →
      SpecT X σ (f b i) fun m c m' => I done m b → I (done ++ [i]) m' c) :
    SpecT X σ (eachFoldT X.O l a f) fun m r m' => I [] m a → I l m' r := by
  have hf : ∀ done i rest b, l = done ++ i :: rest →
      SpecT X σ ((fun a i => do lift (flush X.O); f a i : α → ι → T R α) b i)
        fun m c m' => I done m b → I (done ++ [i]) m' c := fun done i rest b e =>
    SpecT.mono (specT_bind (specT_lift spec_flush) fun _ => h done i rest b e)
      fun m c m' _ ⟨_, m₁, ⟨_, e₁⟩, h₂⟩ hI => h₂ (e₁ ▸ hI)
  exact SpecT.mono (specT_bind (spec_turnsT _ I l a hf) fun r =>
    specT_bind (specT_lift (spec_flush (X := X) (σ := σ))) fun _ => specT_pure r)
    fun m r m' _ ⟨r₁, m₁, h₁, _, m₂, ⟨_, e₂⟩, e₃⟩ hI => by
      rw [e₃.1, e₃.2, e₂]; exact h₁ hI

def One (X : Model K R) (m : Mach K) (h : R) (m' : Mach K) (h' y : R) : Prop :=
  ∃ c0 c2 e, c0.length = 4 ∧ c2.length = 4 ∧
    ((m.element X c0).element X c2).squeeze X 4 = some (e, m') ∧ y = elem X e ∧
    h' = elem X c0 + elem X e * (h + elem X c2 + elem X e * elem X c2)

theorem rounds_snoc : ∀ (k : ℕ) (m₀ : Mach K) (h₀ : R) (m : Mach K) (h : R) (ys : List R)
    (m' : Mach K) (h' y : R), Rounds X k m₀ h₀ m h ys → One X m h m' h' y →
    Rounds X (k + 1) m₀ h₀ m' h' (y :: ys)
  | 0, m₀, h₀, m, h, ys, m', h', y, hr, ⟨c0, c2, e, l0, l2, hs, hy, hh⟩ => by
    obtain ⟨rfl, rfl, rfl⟩ := hr
    exact ⟨c0, c2, e, m', [], l0, l2, hs, by simp [hy], rfl, hh, rfl⟩
  | k + 1, m₀, h₀, m, h, ys, m', h', y, hr, ho => by
    obtain ⟨c0, c2, e, m₁, rest, l0, l2, hs, hys, hk⟩ := hr
    exact ⟨c0, c2, e, m₁, y :: rest, l0, l2, hs, by simp [hys], rounds_snoc k _ _ _ _ _ _ _ _ hk ho⟩

theorem spec_readRound (hS : Steps X σ) : SpecT X σ (readRound X.O) fun m r m' =>
    ∃ m₁ m₂, ReadE X σ m r.1 m₁ ∧ ReadE X σ m₁ r.2.1 m₂ ∧ ChalE X σ m₂ r.2.2 m' :=
  SpecT.mono (specT_bind hS.readE fun a => specT_bind hS.readE fun b => specT_bind hS.chal fun c =>
    specT_pure (a, b, c)) fun _ _ _ _ ⟨_, m₁, h₁, _, m₂, h₂, _, m₃, h₃, e, e'⟩ => by
      subst e e'; exact ⟨m₁, m₂, h₁, h₂, h₃⟩

theorem one_of (m m₁ m₂ m' : Mach K) (c0 c2 r : Lc R) (h : R) (h₁ : ReadE X σ m c0 m₁)
    (h₂ : ReadE X σ m₁ c2 m₂) (h₃ : ChalE X σ m₂ r m') :
    One X m h m' (ev σ c0 + ev σ r * (h + ev σ c2 + ev σ r * ev σ c2)) (ev σ r) := by
  obtain ⟨e0, l0, v0, rfl⟩ := h₁
  obtain ⟨e2, l2, v2, rfl⟩ := h₂
  obtain ⟨e, hs, v⟩ := h₃
  exact ⟨e0, e2, e, l0, l2, hs, v, by rw [v0, v2, v]⟩

theorem spec_round (hS : Steps X σ) (t : Lc R) : SpecT X σ (round X.O t) fun m r m' =>
    Rounds X 1 m (ev σ t) m' (ev σ r.1) [ev σ r.2] :=
  SpecT.mono (specT_bind (spec_readRound hS) fun x =>
    specT_bind (specT_lift (spec_nextClaim t x.1 x.2.1 x.2.2)) fun c => specT_pure (c, x.2.2))
    fun m r m' _ ⟨x, m₁, ⟨ma, mb, h₁, h₂, h₃⟩, c, m₂, ⟨hc, e₁⟩, e, e'⟩ => by
      subst e e' e₁
      have ho := one_of _ _ _ _ _ _ _ (ev σ t) h₁ h₂ h₃
      rw [← hc] at ho
      exact rounds_snoc 0 m _ m _ [] _ _ _ ⟨rfl, rfl, rfl⟩ ho

theorem spec_plainStep (hS : Steps X σ) (x : Lc R × List (Lc R)) : SpecT X σ (plainStep X.O x)
    fun m r m' => ∃ y, r.2 = y :: x.2 ∧ One X m (ev σ x.1) m' (ev σ r.1) (ev σ y) :=
  SpecT.mono (specT_bind (spec_readRound hS) fun y => specT_bind (specT_lift (spec_mul y.2.2 y.2.1)) fun a =>
    specT_bind (specT_lift (spec_mul y.2.2 (add X.O (add X.O a y.2.1) x.1))) fun b =>
    specT_pure (add X.O b y.1, y.2.2 :: x.2))
    fun m r m' _ ⟨y, m₁, ⟨ma, mb, h₁, h₂, h₃⟩, a, m₂, ⟨ha, e₁⟩, b, m₃, ⟨hb, e₂⟩, e, e'⟩ => by
      subst e e' e₁ e₂
      refine ⟨y.2.2, rfl, ?_⟩
      have ho := one_of _ _ _ _ _ _ _ (ev σ x.1) h₁ h₂ h₃
      convert ho using 2
      rw [ev_add, hb, ev_add, ev_add, ha]
      ring

theorem spec_plain (hS : Steps X σ) (t : Lc R) (n : ℕ) : SpecT X σ (plain X.O t n) fun m r m' =>
    Rounds X n m (ev σ t) m' (ev σ r.1) (r.2.map (ev σ)) := by
  intro t₀
  have := spec_eachFoldT (X := X) (σ := σ) (fun x _ => plainStep X.O x)
    (fun done m x => Rounds X done.length (view X σ t₀) (ev σ t) m (ev σ x.1) (x.2.map (ev σ)))
    (List.range n) (t, []) fun done i rest b _ => SpecT.mono (spec_plainStep hS b)
      fun m c m' _ ⟨y, hc, ho⟩ hI => by
        have hr := rounds_snoc _ _ _ _ _ _ _ _ _ hI ho
        simpa [hc] using hr
  exact (this t₀).mono fun r _ h => by simpa using h ⟨rfl, rfl, rfl⟩

theorem sum_range_mul (m : ℕ) (f : ℕ → R) : ∀ n,
    ∑ J ∈ range (n * m), f J = ∑ j ∈ range n, ∑ c ∈ range m, f (j * m + c)
  | 0 => by simp
  | n + 1 => by rw [Nat.succ_mul, sum_range_add, sum_range_mul m f n, sum_range_succ]

theorem evs_chunk (g : List (Lc R)) {b i c : ℕ} (hc : c < 2 ^ b) :
    evs σ ((g.drop (i * 2 ^ b)).take (2 ^ b)) c = evs σ g (i * 2 ^ b + c) := by
  rw [evs_take hc, evs_drop]

theorem spec_foldFour (a b p : Lc R) (x : ℕ → Lc R) :
    Spec X σ (foldFour X.O a b p x) fun o => ev σ o = ev σ (x 0) +
      ev σ a * (ev σ (x 0) + ev σ (x 1)) + ev σ b * (ev σ (x 0) + ev σ (x 2)) +
      ev σ p * (ev σ (x 0) + ev σ (x 1) + ev σ (x 2) + ev σ (x 3)) :=
  spec_hintE.bind fun o => (spec_assertGroup _ _ _).bind fun _ => Spec.pure fun _ h _ => by
    obtain ⟨-, h⟩ := h
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, sum_range_succ, sum_range_zero,
      zero_add, evs_zero, evs_succ, ev_add] at h
    linear_combination -h - ev σ (x 0) * X.two

theorem eqv_four (p : ℕ → R) (k : ℕ) {i : ℕ} (hi : i < 2 ^ k) :
    eqv (k + 2) p i = eqv k p i * ((1 + p k) * (1 + p (k + 1))) ∧
    eqv (k + 2) p (i + 1 * 2 ^ k) = eqv k p i * (p k * (1 + p (k + 1))) ∧
    eqv (k + 2) p (i + 2 * 2 ^ k) = eqv k p i * ((1 + p k) * p (k + 1)) ∧
    eqv (k + 2) p (i + 3 * 2 ^ k) = eqv k p i * (p k * p (k + 1)) := by
  have h1 : i < 2 ^ (k + 1) := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : 2 ^ k + i < 2 ^ (k + 1) := by rw [pow_succ]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eqv_low p h1, eqv_low p hi]; ring
  · rw [show i + 1 * 2 ^ k = 2 ^ k + i by ring, eqv_low p h2, eqv_high p hi]; ring
  · rw [show i + 2 * 2 ^ k = 2 ^ (k + 1) + i by rw [pow_succ]; ring, eqv_high p h1, eqv_low p hi]; ring
  · rw [show i + 3 * 2 ^ k = 2 ^ (k + 1) + (2 ^ k + i) by rw [pow_succ]; ring, eqv_high p h2,
      eqv_high p hi]; ring

theorem sum_four (k : ℕ) (G : ℕ → R) : ∑ j ∈ range (2 ^ (k + 2)), G j =
    ∑ i ∈ range (2 ^ k), (G i + G (i + 1 * 2 ^ k) + G (i + 2 * 2 ^ k) + G (i + 3 * 2 ^ k)) := by
  have : 2 ^ (k + 2) = 2 ^ k + 2 ^ k + 2 ^ k + 2 ^ k := by rw [pow_add]; ring
  rw [this, sum_range_add, sum_range_add, sum_range_add, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show 2 ^ k + i = i + 1 * 2 ^ k by ring, show 2 ^ k + 2 ^ k + i = i + 2 * 2 ^ k by ring,
    show 2 ^ k + 2 ^ k + 2 ^ k + i = i + 3 * 2 ^ k by ring]

theorem spec_foldDown (r : ℕ → Lc R) : ∀ (k : ℕ) (v : List (Lc R)),
    Spec X σ (foldDown X.O r k v) fun c =>
      ev σ c = ∑ i ∈ range (2 ^ k), eqv k (fun j => ev σ (r j)) i * evs σ v i
  | 0, v => by
    rw [foldDown]
    exact Spec.pure fun _ => by simp [eqv, evs]
  | 1, v => by
    rw [foldDown]
    exact (spec_mulAdd _ _ _).mono fun _ _ h => by
      rw [h, ev_add]
      simp [eqv, evs, sum_range_succ]
      ring
  | k + 2, v => by
    rw [foldDown]
    refine (spec_mul (r k) (r (k + 1))).bind fun p => ?_
    refine (spec_each_tab (2 ^ k) _ _ fun i _ =>
      spec_foldFour (r k) (r (k + 1)) p fun c => v.getD (i + c * 2 ^ k) []).bind fun w => ?_
    refine (spec_foldDown r k w).mono fun c _ h hw hp => ?_
    rw [h, sum_four]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨e0, e1, e2, e3⟩ := eqv_four (fun j => ev σ (r j)) k (mem_range.1 hi)
    rw [hw.2 i (mem_range.1 hi), e0, e1, e2, e3, hp]
    simp only [evs, zero_mul, add_zero]
    ring

theorem spec_foldListWith (g r lo : List (Lc R)) : Spec X σ (foldListWith X.O g r lo) fun c =>
    g.length = 2 ^ r.length ∧ lo.length = 2 ^ min r.length 4 ∧
    ((∀ i < lo.length, evs σ lo i = eqv (min r.length 4) (evs σ r) i) →
      ev σ c = ∑ j ∈ range (2 ^ r.length), eqv r.length (evs σ r) j * evs σ g j) := by
  unfold foldListWith
  have hb : min r.length 4 ≤ r.length := min_le_left _ _
  generalize min r.length 4 = b at hb ⊢
  refine (spec_need _).bind fun _ => ?_
  refine (spec_each_tab (2 ^ (r.length - b)) _ _ fun i _ =>
    (spec_dot ((g.drop (i * 2 ^ b)).take (2 ^ b)) lo).mono fun _ _ h => h.2).bind fun v => ?_
  refine (spec_foldDown _ _ v).mono fun c _ h hv hn => ?_
  obtain ⟨hg, hl⟩ : g.length = 2 ^ r.length ∧ lo.length = 2 ^ b := by simpa using hn
  refine ⟨hg, hl, fun hlo => ?_⟩
  have hpow : 2 ^ r.length = 2 ^ (r.length - b) * 2 ^ b := by rw [← pow_add, Nat.sub_add_cancel hb]
  rw [h, hpow, sum_range_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have hlen : ((g.drop (i * 2 ^ b)).take (2 ^ b)).length = 2 ^ b := by
    have : (i + 1) * 2 ^ b ≤ 2 ^ (r.length - b) * 2 ^ b := Nat.mul_le_mul_right _ hi
    rw [List.length_take, List.length_drop, hg, hpow]
    rw [Nat.succ_mul] at this
    omega
  rw [hv.2 i hi]
  beta_reduce
  rw [hlen, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  have e := eqv_halves (σ := σ) r hb (i * 2 ^ b + c)
  rw [Nat.mul_add_mod_of_lt hc, show (i * 2 ^ b + c) / 2 ^ b = i by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add],
    List.length_take, min_eq_left hb, List.length_drop,
    eqv_congr (fun j hj => evs_take (r := r) hj), eqv_congr (fun j _ => evs_drop r b j)] at e
  rw [evs_chunk g hc, hlo c (hl ▸ hc), ← e]
  unfold evs
  ring

theorem spec_foldList (g r : List (Lc R)) : Spec X σ (foldList X.O g r) fun c =>
    g.length = 2 ^ r.length ∧
    ev σ c = ∑ j ∈ range (2 ^ r.length), eqv r.length (evs σ r) j * evs σ g j :=
  (spec_eqFirst _ _).bind fun lo => (spec_foldListWith g r lo).mono fun _ _ h ht =>
    ⟨h.1, h.2.2 fun i hi => by
      rw [ht.2.2 i (ht.2.1 ▸ hi), List.length_take, min_comm]
      exact eqv_congr (fun j hj => evs_take (lt_of_lt_of_le hj (min_le_right _ _))) i⟩

theorem round_claims (hS : Steps X σ) : RoundClaims X σ :=
  ⟨fun _ _ f I l a h => ⟨spec_turnsT f I l a h, spec_eachFoldT f I l a h⟩, spec_readRound hS,
    spec_round hS, spec_plain hS, spec_foldList, spec_foldListWith⟩

end Aggregate.Iop.Fidelity.Paths
