import GyreHelped.Engine.Proof.Luck.EarlySeen
import GyreHelped.Engine.Proof.Luck.EarlyWeights
/-! # Calls of the coin hash before a coin is armed

`EarlyBound` from `CoinHidden`. The table is a hidden value that the host reads, so the run is followed with weights on the
tables (`weights_le`). A call at a coin input is *open* while some honest helper has not made the echo before the opening in that
input. As long as no honest helper has gone past a view `W`, the weights are kept by the bijections of `CoinHidden` for `W`. So in
the move that completes the echo, each open call that names it is armed on at most a share `q^-16` of the weight
(`weights_rare`), and after that move whether it is armed no longer changes. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Finset Function Common Polynomial
open scoped ENNReal

variable {p : Setup} {L : Layer.LockField}

/-- Every honest helper has made the echo before the opening in the coin input. -/
def Echoed (s : State p L) : CoinIn p → Prop
  | (.inl (rid, H), t) => ∃ W ps, (∀ b, b ∉ p.Ch → (b, Said.echo rid W) ∈ s.said) ∧
      H = Input.hashed W ++ [.echoed, .listed ps] ++ tail t
  | (.inr (r, H), t) => ∃ W ps, (∀ b, b ∉ p.Ch → (b, Said.keyEcho r W) ∈ s.said) ∧
      H = Input.hashed W ++ [.echoed, .listed ps] ++ tail t

variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s s' : State p L}
theorem Echoed.mono (e : Extends s s') {x : CoinIn p} (h : Echoed s x) : Echoed s' x := by
  rcases x with ⟨⟨rid, V⟩ | ⟨r, V⟩, t⟩ <;> obtain ⟨W, ps, h1, h2⟩ := h <;>
    exact ⟨W, ps, fun b hb => e.said.subset (h1 b hb), h2⟩
theorem armed_echoed (hp : p.Ok) (h : Reached H E sl ω s) {x : CoinIn p} (hA : ArmedIn E sl ω s x) : Echoed s x := by
  rcases x with ⟨⟨rid, V⟩ | ⟨r, V⟩, t⟩
  · exact Seen.ArmedFor.echoedFor (signSeen_ok hp h rid) hA
  · exact Seen.ArmedFor.echoedFor (keySeen_ok hp h r) hA
theorem armed_back (hp : p.Ok) (h : Reached H E sl ω s) (h' : Reached H E sl ω s') (e : Extends s s') {x : CoinIn p}
    (hE : Echoed s x) (hA : ArmedIn E sl ω s' x) : ArmedIn E sl ω s x := by
  rcases x with ⟨⟨rid, V⟩ | ⟨r, V⟩, t⟩
  · exact Seen.ArmedFor.back (signSeen_ok hp h rid) (signSeen_ok hp h' rid) (signSeen_grown h e rid) hE hA
  · exact Seen.ArmedFor.back (keySeen_ok hp h r) (keySeen_ok hp h' r) (keySeen_grown h e r) hE hA
theorem host_next {mv : Move p L} {st : State p L × Tab p L} {y : mv.Reply × (State p L × Tab p L)}
    (h : host H E sl ω mv st y ≠ 0) : Next H E sl ω st.1 y.2.1 := by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 h)
  exact ⟨mv, r.1.1, fun hl => lawWith_leaves hl _ r hr rfl⟩
theorem opensCoin_of_map {κ : ℕ} {α : Type} {b : Fin p.M} {f : List (Input κ) → Plan κ Fq α} {W : List (Input κ)}
    {ps : List Fq[X]} (h1 : ∃ t k, (f (W ++ [.echoed, .listed ps])).map id (fun _ => ()) = .coin t k)
    (h2 : ∃ v k, (f (W ++ [.echoed])).map id (fun _ => ()) = .list v k ∧ Batch.Through b v ps) : OpensCoin b f W ps := by
  obtain ⟨t, k, hk⟩ := h1
  obtain ⟨k₀, hk₀, -⟩ := Plan.map_eq_coin hk
  obtain ⟨v, k', hk', ht⟩ := h2
  obtain ⟨k₁, hk₁⟩ := list_of_map_unit hk'
  exact ⟨⟨t, k₀, hk₀⟩, v, k₁, hk₁, fun i hi => (ht.2 i hi).2⟩

section Hidden
variable (H E sl) (θ : Rid p → List (Input p.κ) → Ext Fq → Table p L ≃ Table p L)
  (θ' : Run p → List (Input 1) → Ext Fq → Table p L ≃ Table p L)
/-- The bijections of `CoinHidden`, chosen for each batch and view. -/
structure Hides : Prop where
  sign : ∀ rid W Δ ω s mv, Reached H E sl ω s → Reached H E sl (θ rid W Δ ω) s → s.Before rid W →
    answer (Q := Empty) (R := fun _ => Unit) H E sl (θ rid W Δ ω) mv s = answer H E sl ω mv s
  signOne : ∀ rid W ω s ps, (∀ Δ, Reached H E sl (θ rid W Δ ω) s) → (∀ b, b ∉ p.Ch → (b, Said.echo rid W) ∈ s.said) →
    {Δ | ∀ b y, b ∉ p.Ch → s.member rid b = some y → OpensCoin b (y.signAt E (θ rid W Δ ω)) W ps}.Subsingleton
  key : ∀ r W Δ ω s mv, Reached H E sl ω s → Reached H E sl (θ' r W Δ ω) s → s.KeyBefore r W →
    answer (Q := Empty) (R := fun _ => Unit) H E sl (θ' r W Δ ω) mv s = answer H E sl ω mv s
  keyOne : ∀ r W ω s ps, (∀ Δ, Reached H E sl (θ' r W Δ ω) s) → (∀ b, b ∉ p.Ch → (b, Said.keyEcho r W) ∈ s.said) →
    {Δ | ∀ b y, b ∉ p.Ch → s.keyProc (.inl b) r = some y → OpensCoin b (y.keyAt E sl (θ' r W Δ ω)) W ps}.Subsingleton
/-- The weights: on reached states alone, and kept by the bijections of each view that no honest helper has gone past. -/
structure Kept (s : State p L) (μ : Table p L → ℝ≥0∞) : Prop where
  reached : ∀ ω, μ ω ≠ 0 → Reached H E sl ω s
  sign : ∀ rid W, s.Before rid W → ∀ Δ ω, μ (θ rid W Δ ω) = μ ω
  key : ∀ r W, s.KeyBefore r W → ∀ Δ ω, μ (θ' r W Δ ω) = μ ω

variable {H E sl θ θ'} {μ : Table p L → ℝ≥0∞} {mv : Move p L} {st : State p L × Tab p L} {y : mv.Reply × (State p L × Tab p L)}
theorem Kept.sign_step (hθ : Hides H E sl θ θ') (h : Kept H E sl θ θ' st.1 μ) {rid : Rid p} {W : List (Input p.κ)}
    (hW : st.1.Before rid W) (Δ : Ext Fq) (ω : Table p L) :
    μ (θ rid W Δ ω) * host H E sl (θ rid W Δ ω) mv st y = μ ω * host H E sl ω mv st y := by
  rw [h.sign rid W hW]
  by_cases h0 : μ ω = 0
  · simp [h0]
  · unfold host
    rw [hθ.sign rid W Δ ω _ mv (h.reached ω h0) (h.reached _ (by rwa [h.sign rid W hW])) hW]
theorem Kept.key_step (hθ : Hides H E sl θ θ') (h : Kept H E sl θ θ' st.1 μ) {r : Run p} {W : List (Input 1)}
    (hW : st.1.KeyBefore r W) (Δ : Ext Fq) (ω : Table p L) :
    μ (θ' r W Δ ω) * host H E sl (θ' r W Δ ω) mv st y = μ ω * host H E sl ω mv st y := by
  rw [h.key r W hW]
  by_cases h0 : μ ω = 0
  · simp [h0]
  · unfold host
    rw [hθ.key r W Δ ω _ mv (h.reached ω h0) (h.reached _ (by rwa [h.key r W hW])) hW]
theorem Kept.next (h : Kept H E sl θ θ' st.1 μ) {ω : Table p L} (h0 : μ ω * host H E sl ω mv st y ≠ 0) :
    Reached H E sl ω st.1 ∧ Reached H E sl ω y.2.1 ∧ Extends st.1 y.2.1 :=
  have n := host_next (right_ne_zero_of_mul h0)
  ⟨h.reached ω (left_ne_zero_of_mul h0), (h.reached ω (left_ne_zero_of_mul h0)).tail n, n.extends⟩
theorem Kept.step (hθ : Hides H E sl θ θ') (h : Kept H E sl θ θ' st.1 μ) :
    Kept H E sl θ θ' y.2.1 fun ω => μ ω * host H E sl ω mv st y := by
  by_cases hz : ∀ ω, μ ω * host H E sl ω mv st y = 0
  · exact ⟨fun ω h0 => absurd (hz ω) h0, fun _ _ _ _ _ => by rw [hz, hz], fun _ _ _ _ _ => by rw [hz, hz]⟩
  obtain ⟨ω₀, h0⟩ := not_forall.1 hz
  have e := (h.next h0).2.2
  refine ⟨fun ω h0 => (h.next h0).2.1, fun rid W hW => h.sign_step hθ fun a x ha hx => ?_,
    fun r W hW => h.key_step hθ fun a x ha hx => ?_⟩
  · obtain ⟨x', hx', g, -⟩ := e.member hx
    exact g.view.trans (hW a x' ha hx')
  · obtain ⟨x', hx', g⟩ := e.keyProc hx
    exact g.view.trans (hW a x' ha hx')

/-- **In the move that completes its echo, a coin input is armed on at most a share `q^-16` of the weight.** -/
theorem Kept.rare (hp : p.Ok) (hθ : Hides H E sl θ θ') (h : Kept H E sl θ θ' st.1 μ) {x : CoinIn p} (hn : ¬ Echoed st.1 x)
    (hE : Echoed y.2.1 x) : ∑' ω, μ ω * host H E sl ω mv st y * ind (ArmedIn E sl ω y.2.1 x) ≤
      ((q : ℝ≥0∞) ^ 16)⁻¹ * ∑' ω, μ ω * host H E sl ω mv st y := by
  by_cases hz : ∀ ω, μ ω * host H E sl ω mv st y = 0
  · simp [hz]
  obtain ⟨ω₀, h0⟩ := not_forall.1 hz
  obtain ⟨r₀, r₀', e⟩ := h.next h0
  have hc : (Fintype.card (Ext Fq) : ℝ≥0∞) = (q : ℝ≥0∞) ^ 16 := by simp [ZMod.card]
  rw [← hc]
  rcases x with ⟨⟨rid, V⟩ | ⟨r, V⟩, t⟩ <;> obtain ⟨W, ps, hW, hV⟩ := hE
  · have hB : st.1.Before rid W := fun a x ha hx => (signSeen_mem (E := E) (ω := ω₀) hx).2 ▸
      (signSeen_ok hp r₀ rid).before (signSeen_ok hp r₀' rid) (signSeen_grown r₀ e rid) (fun h' => hn ⟨W, ps, h', hV⟩) hW ha
        (signSeen_mem hx).1
    refine weights_rare (θ rid W) (h.sign_step hθ hB) fun ω hω => ?_
    have hr (Δ : Ext Fq) := (h.next (mv := mv) (y := y) (ω := θ rid W Δ ω) (by rwa [h.sign_step hθ hB])).2.1
    refine (hθ.signOne rid W ω _ ps hr hW).anti fun Δ hA b z hb hz => ?_
    obtain ⟨U, hC, -⟩ := Seen.ArmedFor.canon (signSeen_ok hp (hr Δ) rid) hA hW hV
    exact opensCoin_of_map (hC.coin (signSeen_ok hp (hr Δ) rid) hb (signSeen_mem hz).1) (hC.2.2 b hb _ (signSeen_mem hz).1).1
  · have hB : st.1.KeyBefore r W := fun a x ha hx => (keySeen_mem (E := E) (sl := sl) (ω := ω₀) hx).2 ▸
      (keySeen_ok hp r₀ r).before (keySeen_ok hp r₀' r) (keySeen_grown r₀ e r) (fun h' => hn ⟨W, ps, h', hV⟩) hW ha
        (keySeen_mem hx).1
    refine weights_rare (θ' r W) (h.key_step hθ hB) fun ω hω => ?_
    have hr (Δ : Ext Fq) := (h.next (mv := mv) (y := y) (ω := θ' r W Δ ω) (by rwa [h.key_step hθ hB])).2.1
    refine (hθ.keyOne r W ω _ ps hr hW).anti fun Δ hA b z hb hz => ?_
    obtain ⟨U, hC, -⟩ := Seen.ArmedFor.canon (keySeen_ok hp (hr Δ) r) hA hW hV
    exact opensCoin_of_map (hC.coin (keySeen_ok hp (hr Δ) r) hb (keySeen_mem hz).1) (hC.2.2 b hb _ (keySeen_mem hz).1).1
end Hidden

section Bound
variable (E sl)
/-- A call of the coin hash. -/
def earlyIsCoin : Move p L → Bool | .coin _ => true | _ => false
/-- The record of `hostG` after a move. -/
def record (ω : Table p L) (mv : Move p L) (st : State p L × Tab p L) (G : Set (CoinIn p)) : Set (CoinIn p) :=
  match mv with
  | .coin x => if ArmedIn E sl ω st.1 x then G else insert x G
  | _ => G
/-- The calls that were open when made. -/
def opened (mv : Move p L) (st : State p L × Tab p L) (P : Finset (CoinIn p)) : Finset (CoinIn p) :=
  match mv with
  | .coin x => if Echoed st.1 x then P else insert x P
  | _ => P
/-- The potential: a call that was open when made is armed, and `q^-16` for each that is still open. -/
def earlyPot (ω : Table p L) (st : State p L × Tab p L) (P : Finset (CoinIn p)) : ℝ≥0∞ :=
  ind (∃ x ∈ P, ArmedIn E sl ω st.1 x) + #(P.filter fun x => ¬ Echoed st.1 x) * ((q : ℝ≥0∞) ^ 16)⁻¹

variable {E sl} {mv : Move p L} {st : State p L × Tab p L} {P : Finset (CoinIn p)}
theorem subset_opened : P ⊆ opened mv st P := by
  unfold opened
  split
  · split_ifs
    exacts [Subset.rfl, subset_insert _ _]
  · exact Subset.rfl
theorem mem_opened {x : CoinIn p} (h : x ∈ opened mv st P) : x ∈ P ∨ ¬ Echoed st.1 x := by
  unfold opened at h
  split at h
  · split_ifs at h with hE
    · exact Or.inl h
    · rcases mem_insert.1 h with rfl | h
      exacts [Or.inr hE, Or.inl h]
  · exact Or.inl h
theorem card_opened (A : CoinIn p → Prop) [DecidablePred A] :
    #((opened mv st P).filter A) ≤ #(P.filter A) + (earlyIsCoin mv).toNat := by
  cases mv <;> simp only [opened, earlyIsCoin, Bool.toNat_true, Bool.toNat_false, add_zero, le_refl]
  split_ifs
  · exact Nat.le_succ _
  · rw [filter_insert]
    split_ifs
    exacts [card_insert_le _ _, Nat.le_succ _]
theorem mem_record {G : Set (CoinIn p)} {x : CoinIn p} (h : x ∈ record E sl ω mv st G) :
    x ∈ G ∨ ¬ ArmedIn E sl ω st.1 x ∧ (x ∈ opened mv st P ∨ Echoed st.1 x) := by
  cases mv <;> simp only [record] at h <;> try exact Or.inl h
  split_ifs at h with hA
  · exact Or.inl h
  · rcases h with rfl | h
    · refine Or.inr ⟨hA, ?_⟩
      simp only [opened]
      split_ifs with hE
      exacts [Or.inr hE, Or.inl (mem_insert_self _ _)]
    · exact Or.inl h

theorem earlyPot_step (hp : p.Ok) {θ θ'} (hθ : Hides H E sl θ θ') {μ : Table p L → ℝ≥0∞} (h : Kept H E sl θ θ' st.1 μ)
    (y : mv.Reply × (State p L × Tab p L)) :
    ∑' ω, μ ω * host H E sl ω mv st y * earlyPot E sl ω y.2 (opened mv st P) ≤
      ∑' ω, μ ω * host H E sl ω mv st y * (earlyPot E sl ω st P + (earlyIsCoin mv).toNat * ((q : ℝ≥0∞) ^ 16)⁻¹) := by
  by_cases hz : ∀ ω, μ ω * host H E sl ω mv st y = 0
  · simp [hz]
  obtain ⟨ω₀, h0⟩ := not_forall.1 hz
  have e := (h.next h0).2.2
  set ε := ((q : ℝ≥0∞) ^ 16)⁻¹
  set P' := opened mv st P
  set N := P'.filter fun x => ¬ Echoed st.1 x ∧ Echoed y.2.1 x
  set m' := #(P'.filter fun x => ¬ Echoed y.2.1 x)
  have hcount : #N + m' ≤ #(P.filter fun x => ¬ Echoed st.1 x) + (earlyIsCoin mv).toNat := by
    refine le_trans ?_ (card_opened (st := st) _)
    rw [← card_union_of_disjoint (disjoint_filter.2 fun x _ h1 h2 => h2 h1.2)]
    refine card_le_card fun x hx => ?_
    rcases mem_union.1 hx with hx | hx <;> rw [mem_filter] at hx ⊢
    exacts [⟨hx.1, hx.2.1⟩, ⟨hx.1, fun hE => hx.2 (hE.mono e)⟩]
  calc ∑' ω, μ ω * host H E sl ω mv st y * earlyPot E sl ω y.2 P'
      ≤ ∑' ω, μ ω * host H E sl ω mv st y *
          (ind (∃ x ∈ P, ArmedIn E sl ω st.1 x) + ∑ x ∈ N, ind (ArmedIn E sl ω y.2.1 x) + m' * ε) := by
        refine ENNReal.tsum_le_tsum fun ω => ?_
        by_cases hω : μ ω * host H E sl ω mv st y = 0
        · simp [hω]
        obtain ⟨r, r', -⟩ := h.next hω
        refine mul_le_mul_right (add_le_add_left ?_ _) _
        refine (ind_mono ?_).trans ((ind_or_le _ _).trans (add_le_add_right (ind_exists_mem_le N _) _))
        rintro ⟨x, hx, hA⟩
        by_cases hE : Echoed st.1 x
        · exact Or.inl ⟨x, (mem_opened hx).resolve_right (not_not.2 hE), armed_back hp r r' e hE hA⟩
        · exact Or.inr ⟨x, mem_filter.2 ⟨hx, hE, armed_echoed hp r' hA⟩, hA⟩
    _ = ∑' ω, μ ω * host H E sl ω mv st y * ind (∃ x ∈ P, ArmedIn E sl ω st.1 x) +
          ∑ x ∈ N, ∑' ω, μ ω * host H E sl ω mv st y * ind (ArmedIn E sl ω y.2.1 x) +
          m' * ε * ∑' ω, μ ω * host H E sl ω mv st y := by
        simp only [mul_add, ENNReal.tsum_add, Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ENNReal.tsum_mul_right, mul_comm (m' * ε)]
    _ ≤ ∑' ω, μ ω * host H E sl ω mv st y * ind (∃ x ∈ P, ArmedIn E sl ω st.1 x) +
          (#N + m' : ℕ) * ε * ∑' ω, μ ω * host H E sl ω mv st y := by
        rw [add_assoc, Nat.cast_add, add_mul, add_mul]
        refine add_le_add_right (add_le_add_left ?_ _) _
        refine (Finset.sum_le_card_nsmul _ _ _ fun x hx => h.rare hp hθ (mem_filter.1 hx).2.1 (mem_filter.1 hx).2.2).trans ?_
        rw [nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
        simp only [earlyPot, add_assoc, mul_add _ (ind _), ENNReal.tsum_add]
        refine add_le_add_right ?_ _
        rw [ENNReal.tsum_mul_right, mul_comm (∑' ω, μ ω * host H E sl ω mv st y), ← add_mul, ← Nat.cast_add]
        gcongr

/-- **Early calls**, from the bijections that hide a coin before it opens. -/
theorem earlyBound_of (hC : CoinHidden) : EarlyBound := by
  intro p L sl H E 𝒜 Qc QG Qb Rk hp hB
  obtain ⟨h1, h2⟩ := hC p L sl H E hp
  choose θ hθ₁ hθ₂ using h1
  choose θ' hθ₃ hθ₄ using h2
  have hθ : Hides H E sl θ θ' := ⟨hθ₁, hθ₂, hθ₃, hθ₄⟩
  have hcalls : 𝒜.Calls earlyIsCoin Qc := by
    have e : (earlyIsCoin : Move p L → Bool) = fun mv => mv matches .coin _ := funext fun mv => by cases mv <;> rfl
    rw [e]; exact hB.1
  have hmk : ∀ ω mv (st : State p L × Tab p L) G, hostG H E sl ω mv (st.1, st.2, G) =
      (host H E sl ω mv st).map fun r => (r.1, (r.2.1, r.2.2, record E sl ω mv st G)) := fun ω mv st G => by
    cases mv <;> rfl
  have hu (ω ω' : Table p L) : unif (Table p L) ω = unif (Table p L) ω' :=
    (PMF.uniformOfFintype_apply _).trans (PMF.uniformOfFintype_apply _).symm
  have hinv : ∀ (st : State p L × Tab p L) (P : Finset (CoinIn p)) (G : Table p L → Set (CoinIn p)) (μ : Table p L → ℝ≥0∞)
      (mv : Move p L) (y : mv.Reply × (State p L × Tab p L)), (Kept H E sl θ θ' st.1 μ ∧
      ∀ ω, μ ω ≠ 0 → ∀ x ∈ G ω, x ∈ P ∨ Echoed st.1 x ∧ ¬ ArmedIn E sl ω st.1 x) →
      Kept H E sl θ θ' y.2.1 (fun ω => μ ω * host H E sl ω mv st y) ∧ ∀ ω, μ ω * host H E sl ω mv st y ≠ 0 →
        ∀ x ∈ record E sl ω mv st (G ω), x ∈ opened mv st P ∨ Echoed y.2.1 x ∧ ¬ ArmedIn E sl ω y.2.1 x := by
    refine fun st P G μ mv y hi => ⟨hi.1.step hθ, fun ω hω x hx => ?_⟩
    obtain ⟨r, r', e⟩ := hi.1.next hω
    have back : Echoed st.1 x → ¬ ArmedIn E sl ω st.1 x → Echoed y.2.1 x ∧ ¬ ArmedIn E sl ω y.2.1 x :=
      fun hE hA => ⟨hE.mono e, fun hA' => hA (armed_back hp r r' e hE hA')⟩
    rcases mem_record (P := P) hx with hx | ⟨hA, hx | hE⟩
    · exact (hi.2 ω (left_ne_zero_of_mul hω) x hx).imp (fun h => subset_opened h) fun h => back h.1 h.2
    · exact Or.inl hx
    · exact Or.inr (back hE hA)
  have key := weights_le (h := host H E sl) (hG := hostG H E sl) (mk := fun st G => (st.1, st.2, G)) (g := record E sl)
    hmk (u := opened) (Inv := fun st P G μ => Kept H E sl θ θ' st.1 μ ∧
      ∀ ω, μ ω ≠ 0 → ∀ x ∈ G ω, x ∈ P ∨ Echoed st.1 x ∧ ¬ ArmedIn E sl ω st.1 x)
    (φ := earlyPot E sl) (F := fun ω r => ind (∃ x ∈ r.2.2, ArmedIn E sl ω r.1 x)) (ε := ((q : ℝ≥0∞) ^ 16)⁻¹)
    (fun st P G μ hi ω hω => le_add_right (ind_mono fun ⟨x, hx, hA⟩ =>
      ⟨x, (hi.2 ω hω x hx).resolve_right fun h => h.2 hA, hA⟩))
    hinv (fun st P G μ mv y hi => earlyPot_step hp hθ hi.1 y) hcalls
    (s := (State.empty, fun _ => none)) (P := ∅) (G := fun _ => ∅) (μ := unif (Table p L))
    ⟨⟨fun _ _ => Relation.ReflTransGen.refl, fun _ _ _ _ _ => hu _ _, fun _ _ _ _ _ => hu _ _⟩, fun _ _ _ hx => hx.elim⟩
  refine key.trans (le_of_eq ?_)
  simp only [earlyPot, Finset.notMem_empty, false_and, exists_false, ind_false, filter_empty, card_empty, Nat.cast_zero, zero_mul,
    zero_add]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, div_eq_mul_inv]
end Bound
end GyreHelped.Engine.Luck
