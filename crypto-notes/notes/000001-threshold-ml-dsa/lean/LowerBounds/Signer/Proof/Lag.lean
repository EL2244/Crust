import LowerBounds.Signer.Proof.Second
/-! # Part (a): one delay -/
noncomputable section
namespace LowerBounds.Signer.Lag.Proof
open Classical Finset Function MeasureTheory

theorem settles₂ {P Pay : Type} [Fintype P] {E : Past P} {R : Simplex P} {Δ : ℕ} {hΔ : 0 < Δ} {C X K : Finset P} {g : P}
    (hK : #K = R.f) : Settles R Δ (second (Pay := Pay) E Δ hΔ R.T C X K g) := by
  refine ⟨hK.le, E.t + R.T + 4 * Δ + (range E.t ×ˢ univ ×ˢ univ).sup fun x => E.net x.1 x.2.1 x.2.2, fun s a d => ?_⟩
  simp only [second]
  split_ifs with h
  · have := le_sup (f := fun x : ℕ × P × P => E.net x.1 x.2.1 x.2.2) (b := (s, a, d))
      (show _ ∈ range E.t ×ˢ univ ×ˢ univ by simpa)
    simp only at this
    omega
  all_goals omega

theorem twoRuns : TwoRuns := by
  intro P Pay _ E R D Δ hΔ C X K g ω a ⟨hN, hf, hT, hC, hX, hd, h1⟩ ⟨hgC, hgK, hK, cK, h2⟩ hE
  have h : Basic E R D Δ C X ω a := ⟨hN, hT, by omega, hC, hX, hd, h1, fun h => h2 (mem_union_left _ h), hE⟩
  have cW : 2 * R.f + 1 ≤ #(X \ K)ᶜ := by
    have e1 := card_sdiff_add_card_inter X K
    have e2 : #K ≤ #(X ∩ K) + 1 := (card_le_card fun q hq => (mem_insert.1 (hK hq)).elim
      (fun h => h ▸ mem_insert_self _ _) fun h => mem_insert_of_mem (mem_inter.2 ⟨h, hq⟩)).trans (card_insert_le g _)
    rw [card_compl]; omega
  have fin := final₂ (hΔ := hΔ) h hgK (fun h => h2 (mem_union_right _ h))
    (W := (X \ K)ᶜ) (fun q => by simp [imp_iff_not_or]) cW
  have low : ∀ c : Block Pay, c.Below a → c.view < E.v :=
    fun c => below_extends cK.le ((h.entry₂ (hΔ := hΔ) (K := K) (g := g)).ext g (Nat.lt_succ_self _))
  have n1 : ¬ (block E R D E.calm ω a).Below (rival E R D Δ hΔ C X K g ω a) := fun h => h.elim
    (fun e => absurd (congrArg Block.view e) (Nat.succ_ne_self _).symm) fun e => absurd (low _ e) (lt_irrefl _)
  have n2 : ¬ (rival E R D Δ hΔ C X K g ω a).Below (block E R D E.calm ω a) := fun h => h.elim
    (fun e => absurd (congrArg Block.view e) (Nat.succ_ne_self _)) fun e => absurd (low _ e) (Nat.not_succ_lt_self)
  refine ⟨final₁ h, fun t ht => (safety P Pay R D _ ω hN cK.le _ _ _ _ ht fin).elim n1 n2, ⟨_, fin, n1, n2⟩,
    fun t ht => follows h hgC (t + 1) ht, settles₂ cK, fun s q d hs => ?_⟩
  simp only [second]
  split_ifs <;> omega

theorem exists_second {P : Type} {E : Past P} {R : Simplex P} {C X : Finset P} (hf : 1 ≤ R.f) (hX : #X = R.f + 1)
    (hd : Disjoint C X) (h2 : R.lead (E.v + 1) ∈ C) {g : P} (hg : g ∉ C) : ∃ K, Second E R C X K g := by
  obtain ⟨K, h1, h3, h4⟩ := exists_subsuperset_card_eq (s := {g}) (t := insert g X) (n := R.f) (by simp) (by simpa)
    (le_trans (by omega) (card_le_card (subset_insert g X)))
  refine ⟨K, hg, h1 (mem_singleton_self g), h3, h4, fun h => ?_⟩
  rcases mem_union.1 h with h | h
  · exact disjoint_left.1 hd h2 h
  · rcases mem_insert.1 (h3 h) with h | h
    · exact hg (h ▸ h2)
    · exact disjoint_left.1 hd h2 h

theorem weaker : Weaker := fun P Pay _ R D A ω hN hA h g hg t b hb _ _ hu =>
  let ⟨_, hv⟩ := h g hg t b hb
  safety P Pay R D A ω hN hA _ _ _ _ hv hu

/-- If `g` signs early in run 1, the signer leaves the chain in run 2. -/
theorem off_chain {P Pay : Type} [Fintype P] {E : Past P} {R : Simplex P} {D : Design P Pay} {Δ : ℕ} {hΔ : 0 < Δ}
    {C X K : Finset P} {g : P} {ω : P → D.S} {a : Block Pay} (hS : Setting E R Δ C X) (hK : Second E R C X K g)
    (hE : Enters E R D E.calm ω a) {t : ℕ} (ht : t < E.t + 4 * Δ)
    (hs : D.holds (state R D (first E Δ hΔ C X) ω t g).2 (block E R D E.calm ω a)) :
    ¬ OnChain R D (second E Δ hΔ R.T C X K g) ω := fun h => by
  obtain ⟨_, _, ⟨b', e1, e2, e3⟩, e4, _⟩ := twoRuns P Pay E R D Δ hΔ C X K g ω a hS hK hE
  exact (h g hK.2.1 t _ (by rw [e4 t ht]; exact hs) _ _ e1).elim e2 e3

theorem oneDelay : OneDelay := by
  intro P Pay _ E R D Δ hΔ C X ω a hS h2 hE h ⟨g, hg, t, ht, hs⟩
  obtain ⟨hN, hf, hT, hC, hX, hd, h1⟩ := id hS
  obtain ⟨K, hK⟩ := exists_second (by omega) hX hd h2 hg
  exact off_chain hS hK hE ht hs (h K g hK)

theorem guess : Guess := by
  intro P Pay _ E R D Δ hΔ C X Ω _ μ w hS h2
  obtain ⟨hN, hf, hT, hC, hX, hd, h1⟩ := id hS
  choose! K hK using fun g (hg : g ∉ C) => exists_second (by omega) hX hd h2 hg
  have cc : #Cᶜ = 2 * R.f + 1 := by rw [card_compl]; omega
  obtain ⟨g, hg, hmax⟩ := exists_max_image Cᶜ
    (fun g => μ {ω | ¬ OnChain R D (second E Δ hΔ R.T C X (K g) g) (w ω)}) (card_pos.1 (by omega))
  refine ⟨K g, g, hK g (mem_compl.1 hg), settles₂ (hK g (mem_compl.1 hg)).2.2.2.1, ?_⟩
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_biUnion_finset_le Cᶜ _).trans
    ((sum_le_card_nsmul _ _ _ hmax).trans (by rw [cc, nsmul_eq_mul]; norm_num)))
  obtain ⟨a, hE, h, hh, t, ht, hs⟩ := hω
  exact Set.mem_biUnion (mem_coe.2 (mem_compl.2 hh)) (off_chain hS (hK h hh) hE ht hs)

theorem notQuick : NotQuick := by
  intro P Pay _ R D Δ hΔ ω Due k a hN hf hT E hE hd h hq
  obtain ⟨C, h1, _, hC⟩ := exists_subsuperset_card_eq (s := {R.lead E.v, R.lead (E.v + 1)}) (t := univ) (n := R.f)
    (subset_univ _) (card_le_two.trans hf) (by rw [card_univ]; omega)
  obtain ⟨X, h2, hX⟩ := exists_subset_card_eq (s := Cᶜ) (n := R.f + 1) (by rw [card_compl]; omega)
  have hd' : Disjoint C X := disjoint_right.2 fun a ha => mem_compl.1 (h2 ha)
  have hS : Setting E R Δ C X := ⟨hN, hf, hT, hC, hX, hd', h1 (by simp)⟩
  have hb : Basic E R D Δ C X ω a :=
    ⟨hN, hT, by omega, hC, hX, hd', h1 (by simp), disjoint_left.1 hd' (h1 (by simp)), hE⟩
  obtain ⟨g, hg, t, ht, hs⟩ := hq (first E Δ hΔ C X) hC.le (fun _ _ _ => ite_self _) (E.t + 3 * Δ) _ hd
    ((final₁ hb _).2 le_rfl)
  exact oneDelay P Pay E R D Δ hΔ C X ω a hS (h1 (by simp)) hE (fun K g => h C X K g hS) ⟨g, hg, t, by omega, hs⟩

theorem steady : Steady := by
  intro P Pay _ R D Δ hΔ k M tell ω hN hT
  induction k with
  | zero =>
    refine ⟨.genesis, rfl, fun p => ?_, fun c hc _ => Nat.lt_succ_iff.1 hc⟩
    refine ⟨?_, Nat.le_zero.1 (since_le p 0), extends_one _⟩
    have none : ∀ s, ¬ R.Quorum (nd R D ((Lag.steady P Δ hΔ 0).play M tell) ω 1 p).seen s := fun s h => by
      obtain ⟨q, hq⟩ := Quorum.exists h
      obtain ⟨u, x, h1, _⟩ := seen_from hq
      have : u + Δ < 1 := h1
      omega
    rw [seen_succ] at none
    change (nd R D _ ω (0 + 1) p).view = 1
    rw [nd_succ, sx, step_view, enter_none (fun _ _ => none _) (none _)]
    rfl
  | succ k ih =>
    obtain ⟨a, _, hE⟩ := ih
    have key := (run₁ (A := (Lag.steady P Δ hΔ k).play M tell) (Δ := Δ) (C := ∅) (X := univ) hN ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ h => False.elim h, by omega, hE⟩
      ⟨hΔ, hT, by rw [empty_union, card_univ]; omega, disjoint_empty_left _, fun p hp => absurd (mem_univ p) hp,
        fun p => by simp [Link], fun u q p t _ _ _ => by simp [Link, Past.play, Lag.steady], fun _ _ _ _ _ _ => rfl⟩
      rfl (2 * Δ * k + 2 * Δ + 1) (by simp [Lag.steady]) (by simp only [Lag.steady]; omega)).1
    refine ⟨block (Lag.steady P Δ hΔ k) R D ((Lag.steady P Δ hΔ k).play M tell) ω a, rfl,
      fun p => ⟨(key p).view.trans ?_, (key p).since.trans ?_, Nat.lt_succ_self _,
        .inr ⟨univ, by rw [card_univ]; omega, fun q _ => ((key p).seen (q, .notarize _) le_rfl).2 ?_⟩,
        fun w h1 h2 => absurd h1 (not_lt.2 (Nat.lt_succ_iff.1 h2))⟩, fun c hc _ => Nat.lt_succ_iff.1 hc⟩
    · simp [node₁, Lag.steady]
    · simp [node₁, Lag.steady, Nat.mul_succ]
    · simp [node₁, Lag.steady, Link]

end LowerBounds.Signer.Lag.Proof
