import GyreHelped.Engine.Proof.Luck.Late
import GyreHelped.Engine.Proof.Luck.FactsArmed
import GyreHelped.Engine.Proof.Luck.MassSign
import GyreHelped.Engine.Proof.Luck.MassKey
import GyreHelped.Engine.Proof.Luck.Early
import GyreHelped.Engine.Proof.Check.Sound
import GyreHelped.Engine.Proof.Check.Combination
import GyreHelped.Engine.Proof.Key.Form
/-! # The bound on luck

Luck is a coin, drawn into the table, at an armed input, among that input's bad values (`luckyArmed`). Either the coin was drawn
after it was armed, and the potential bounds that by `Q_b ε_s + R_k ε_k` (`late_bound`), or the adversary called the hash at
that input before it was armed, which has chance at most `Q_c/q^16` (`EarlyBound`). An honest helper's read before the input was
armed leaves it never armed (`doomed`). Since `ε_s ≤ ε` and `ε_k ≤ 2ε` once `ℓ d ≤ 3124`, the sum is at most
`luck p Q_c Q_b R_k`. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Function Common
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField}

section Final
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)

/-- A state of a run keeps an invariant that each answer keeps. -/
theorem lawWith_support_inv {Q σ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {I : σ → Prop}
    (hi : ∀ x s, I s → ∀ r ∈ (h x s).support, I r.2) (q : Prog Q R α) {s : σ} (hs : I s) :
    ∀ r ∈ (lawWith h q s).support, I r.2 := by
  induction q generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact hs
  | draw l k ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b hs r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih y.1 (hi x s hs y hy) r hb

/-- Every input that an honest helper read before it was armed stays unarmed. -/
def InvD (st : GSt p L) : Prop :=
  ∀ x ∈ st.2.2.2, ∃ (st₀ : State p L × Tab p L) (mv : Move p L), Runs H expandA sl ω st₀ ∧
    tossed expandA sl ω st₀.1 mv = some x ∧ ¬ ArmedIn expandA sl ω st₀.1 x ∧
    Relation.ReflTransGen (Step H expandA sl ω) st₀ (st.1, st.2.1)

theorem invD_step {st : GSt p L} (hI : Inv H expandA sl ω st) (hD : InvD H expandA sl ω st) {mv : Move p L}
    {r : mv.Reply × GSt p L} (hr : r ∈ (hostGG H expandA sl ω mv st).support) : InvD H expandA sl ω r.2 := by
  obtain ⟨hh, -, hGh⟩ := hostGG_support H expandA sl ω hr
  have hst : Step H expandA sl ω (st.1, st.2.1) (r.2.1, r.2.2.1) := ⟨mv, r.1, hh⟩
  intro x hx
  rw [hGh] at hx
  rcases ghostToss_new expandA sl ω hx with h | ⟨ht, ha⟩
  · obtain ⟨st₀, mv₀, h1, h2, h3, h4⟩ := hD x h
    exact ⟨st₀, mv₀, h1, h2, h3, h4.tail hst⟩
  · exact ⟨(st.1, st.2.1), mv, hI.1, ht, ha, .single hst⟩

/-- At the end of a run: luck is late luck, or an early call of the adversary. -/
theorem lucky_split (hp : p.Ok) {st : GSt p L} (hI : Inv H expandA sl ω st) (hD : InvD H expandA sl ω st)
    (hl : Lucky expandA sl ω st.1) :
    LateHit expandA sl ω st ∨ ∃ x ∈ st.2.2.1, ArmedIn expandA sl ω st.1 x := by
  obtain ⟨x, v, ha, hv, hb⟩ := luckyArmed p L sl H expandA ω (st.1, st.2.1) hp hI.1 hl
  by_cases h1 : x ∈ st.2.2.1
  · exact .inr ⟨x, h1, ha⟩
  by_cases h2 : x ∈ st.2.2.2
  · obtain ⟨st₀, mv, h₀, ht, hna, hl'⟩ := hD x h2
    exact absurd ha (doomed p L sl H expandA ω st₀ mv x hp h₀ ht hna _ hl')
  have hv' : st.2.1 (.coin x) = some v := hv
  exact .inl ⟨x, v, ⟨ha, by rw [hv']; simp, h1, h2⟩, hv', hb⟩

theorem hostGG_host (mv : Move p L) (st : GSt p L) :
    (hostGG H expandA sl ω mv st).map (fun r => (r.1, (r.2.1, r.2.2.1))) = host H expandA sl ω mv (st.1, st.2.1) := by
  unfold hostGG; rw [PMF.map_comp]; exact PMF.map_id _
theorem hostGG_hostG (mv : Move p L) (st : GSt p L) :
    (hostGG H expandA sl ω mv st).map (fun r => (r.1, (r.2.1, r.2.2.1, r.2.2.2.1))) =
      hostG H expandA sl ω mv (st.1, st.2.1, st.2.2.1) := by
  unfold hostGG hostG; rw [PMF.map_comp]; cases mv <;> rfl

/-- **Luck in one table.** For the table `ω`, the chance of luck is at most the late part plus the early calls. -/
theorem lucky_table (hp : p.Ok) {𝒜 : Adversary p L} {Qc QG Qb Rk : ℕ} (hb : Bounded 𝒜 Qc QG Qb Rk) :
    mean (lawWith (host H expandA sl ω) 𝒜 (State.empty, fun _ => none)) (fun r => ind (Lucky expandA sl ω r.2.1)) ≤
      Qb * epsS + Rk * epsK p sl + mean (lawWith (hostG H expandA sl ω) 𝒜 (State.empty, fun _ => none, ∅))
        (fun r => ind (∃ x ∈ r.2.2.2, ArmedIn expandA sl ω r.2.1 x)) := by
  have e1 := lawWith_abs (fun st : GSt p L => (st.1, st.2.1)) (fun mv st => hostGG_host H expandA sl ω mv st) 𝒜
    (gst₀ (p := p) (L := L))
  have e2 := lawWith_abs (fun st : GSt p L => (st.1, st.2.1, st.2.2.1)) (fun mv st => hostGG_hostG H expandA sl ω mv st) 𝒜
    (gst₀ (p := p) (L := L))
  have hinv : ∀ r ∈ (lawWith (hostGG H expandA sl ω) 𝒜 gst₀).support,
      Inv H expandA sl ω r.2 ∧ InvD H expandA sl ω r.2 :=
    lawWith_support_inv (I := fun st => Inv H expandA sl ω st ∧ InvD H expandA sl ω st)
      (fun mv st hI r hr => ⟨inv_step H expandA sl ω armedStays hp hI.1 hr, invD_step H expandA sl ω hI.1 hI.2 hr⟩) 𝒜
      ⟨inv_start H expandA sl ω, fun _ h => h.elim⟩
  calc _ = mean (lawWith (hostGG H expandA sl ω) 𝒜 gst₀) (fun r => ind (Lucky expandA sl ω r.2.1)) := by
        rw [show (State.empty, fun _ => none) = (fun st : GSt p L => (st.1, st.2.1)) gst₀ from rfl, ← e1, mean_map]
    _ ≤ mean (lawWith (hostGG H expandA sl ω) 𝒜 gst₀)
          (fun r => ind (LateHit expandA sl ω r.2) + ind (∃ x ∈ r.2.2.2.1, ArmedIn expandA sl ω r.2.1 x)) := by
        refine mean_mono _ fun r hr => ?_
        by_cases hl : Lucky expandA sl ω r.2.1
        · rw [ind_of hl]
          rcases lucky_split H expandA sl ω hp (hinv r hr).1 (hinv r hr).2 hl with h | h
          · rw [ind_of h]; exact le_self_add
          · rw [ind_of h]; exact le_add_self
        · rw [ind_of_not hl]; exact zero_le
    _ = mean (lawWith (hostGG H expandA sl ω) 𝒜 gst₀) (fun r => ind (LateHit expandA sl ω r.2)) +
          mean (lawWith (hostGG H expandA sl ω) 𝒜 gst₀) (fun r => ind (∃ x ∈ r.2.2.2.1, ArmedIn expandA sl ω r.2.1 x)) :=
        mean_add _ _ _
    _ ≤ _ := by
        refine add_le_add (late_bound H expandA sl ω reaches armedStays signMass keyMass Check.sound
          Check.combination Key.formSound hp hb) (le_of_eq ?_)
        rw [show (State.empty, (fun _ => none : Tab p L), (∅ : Set (CoinIn p))) =
          (fun st : GSt p L => (st.1, st.2.1, st.2.2.1)) gst₀ from rfl, ← e2, mean_map]
end Final

/-! ## The figures -/

theorem ofReal_frac (a : ℕ) : ENNReal.ofReal ((a : ℝ) / (q : ℝ) ^ 16) = (a : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16 := by
  have hq : (0 : ℝ) < (q : ℝ) ^ 16 := by positivity
  rw [ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]

theorem ofReal_eps (p : Setup) : ENNReal.ofReal p.eps = ((2 ^ 24 + 256 + 3124 * p.N : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16 := by
  rw [← ofReal_frac]; unfold Setup.eps; push_cast; norm_num

theorem ofReal_luck (p : Setup) (Qc Qb Rk : ℕ) :
    ENNReal.ofReal (luck p Qc Qb Rk) = (Qb + 2 * Rk) * ENNReal.ofReal p.eps + Qc / (q : ℝ≥0∞) ^ 16 := by
  have he : 0 ≤ p.eps := by unfold Setup.eps; positivity
  unfold luck
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_frac]
  congr 1; congr 1
  rw [show ((Qb : ℝ) + 2 * Rk) = ((Qb + 2 * Rk : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]; push_cast; ring

theorem marks_le (p : Setup) (sl : Key.Slots L) (hl : L.ℓ * sl.d ≤ 3124) (Qb Rk : ℕ) :
    (Qb : ℝ≥0∞) * epsS + Rk * epsK p sl ≤ (Qb + 2 * Rk) * ENNReal.ofReal p.eps := by
  rw [ofReal_eps]
  unfold epsS epsK
  have h1 : ((2 ^ 24 + 256 : ℝ≥0∞)) ≤ ((2 ^ 24 + 256 + 3124 * p.N : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : 2 ^ 24 + 256 ≤ 2 ^ 24 + 256 + 3124 * p.N)
  have h2 : (2 * (2 ^ 24 + 256) + p.N * L.ℓ * sl.d : ℝ≥0∞) ≤ 2 * ((2 ^ 24 + 256 + 3124 * p.N : ℕ) : ℝ≥0∞) := by
    have : p.N * L.ℓ * sl.d ≤ 3124 * p.N * 2 := by
      calc p.N * L.ℓ * sl.d = p.N * (L.ℓ * sl.d) := by ring
        _ ≤ p.N * 3124 := Nat.mul_le_mul_left _ hl
        _ ≤ 3124 * p.N * 2 := by omega
    exact_mod_cast (by omega : 2 * (2 ^ 24 + 256) + p.N * L.ℓ * sl.d ≤ 2 * (2 ^ 24 + 256 + 3124 * p.N))
  calc (Qb : ℝ≥0∞) * ((2 ^ 24 + 256) / (q : ℝ≥0∞) ^ 16) + Rk * ((2 * (2 ^ 24 + 256) + p.N * L.ℓ * sl.d) / (q : ℝ≥0∞) ^ 16)
      ≤ Qb * (((2 ^ 24 + 256 + 3124 * p.N : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16) +
        Rk * (2 * ((2 ^ 24 + 256 + 3124 * p.N : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16) := by
        gcongr
    _ = (Qb + 2 * Rk) * (((2 ^ 24 + 256 + 3124 * p.N : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 16) := by
        rw [mul_div_assoc]; ring

/-- **The bound on luck**, from the bound on early calls. -/
theorem luckBound_of (hE : EarlyBound) : LuckBound := by
  intro p L sl H expandA 𝒜 Qc QG Qb Rk hp hl hb
  have e := pr_play H expandA sl (fun s ω => Lucky expandA sl ω s) 𝒜
  simp only at e
  have hluck : 0 ≤ luck p Qc Qb Rk := by unfold luck Setup.eps; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hluck, e]
  calc _ ≤ mean (unif (Table p L)) (fun ω => mean (lawWith (hostG H expandA sl ω) 𝒜 (State.empty, fun _ => none, ∅))
          (fun r => ind (∃ x ∈ r.2.2.2, ArmedIn expandA sl ω r.2.1 x)) + (Qb * epsS + Rk * epsK p sl)) :=
        mean_mono _ fun ω _ => by rw [add_comm]; exact lucky_table H expandA sl ω hp hb
    _ = mean (unif (Table p L)) (fun ω => mean (lawWith (hostG H expandA sl ω) 𝒜 (State.empty, fun _ => none, ∅))
          (fun r => ind (∃ x ∈ r.2.2.2, ArmedIn expandA sl ω r.2.1 x))) + (Qb * epsS + Rk * epsK p sl) :=
        mean_add_const _ _ _
    _ ≤ Qc / (q : ℝ≥0∞) ^ 16 + (Qb + 2 * Rk) * ENNReal.ofReal p.eps :=
        add_le_add (hE p L sl H expandA 𝒜 Qc QG Qb Rk hp hb) (marks_le p sl hl Qb Rk)
    _ = ENNReal.ofReal (luck p Qc Qb Rk) := by rw [ofReal_luck, add_comm]

/-- **The bound on luck**, from the shift that hides a coin before it opens. -/
theorem luckBound (hC : CoinHidden) : LuckBound := luckBound_of (earlyBound_of hC)
end GyreHelped.Engine.Luck
