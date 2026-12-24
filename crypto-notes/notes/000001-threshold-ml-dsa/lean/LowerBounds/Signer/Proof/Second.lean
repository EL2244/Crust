import LowerBounds.Signer.Proof.First
import LowerBounds.Signer.Proof.Late
/-! # Run 2 from the third delay on -/
noncomputable section
namespace LowerBounds.Signer.Lag.Proof
open Classical Finset Function

variable {P Pay : Type} (E : Past P) (R : Simplex P) (D : Design P Pay) (Δ : ℕ) (hΔ : 0 < Δ) (C X K : Finset P) (g : P)
  (ω : P → D.S) (a : Block Pay)

/-- The block of view `v + 1` in run 2. -/
def rival : Block Pay := .mk (E.v + 1) a (D.pay (R.lead (E.v + 1))
  (st R D (second E Δ hΔ R.T C X K g) ω (E.t + R.T + Δ) (R.lead (E.v + 1))).2 (E.v + 1) a)

variable {E R D Δ hΔ C X K g ω a} {W : Finset P}

/-- The packets that arrive outside `K` from the third delay on left in the past, or at the timeout or later. -/
theorem arrives (hg : g ∈ K) {p : P} (hp : p ∉ K) {t u : ℕ} {q : P} (hu : E.t ≤ u)
    (ht : E.t + 3 * Δ ≤ t) (ht' : t < E.t + R.T + 5 * Δ) : (second (Pay := Pay) E Δ hΔ R.T C X K g).net u q p = t ↔
      u + Δ = t ∧ E.t + R.T ≤ u ∧ (q ∉ X ∨ q ∈ K) := by
  rw [net₂ hu ht']
  refine and_congr_right fun hu => or_iff_right fun h => ?_
  rcases h.1 with h | ⟨_, rfl⟩
  · omega
  · exact hp hg

theorem votes_bad (hT : 3 * Δ ≤ R.T) {u : ℕ} (hu : E.t + R.T ≤ u) {q : P} (hq : q ∈ K) (p : P) (e) :
    e ∈ (pk R D (second E Δ hΔ R.T C X K g) ω u q p).1.votes ↔ e.1 = q ∧ (u = E.t + R.T ∧ e.2 = .nullify E.v ∨
      u = E.t + R.T + 2 * Δ ∧ ∃ x c, (x, c) ∈ (nd R D (second E Δ hΔ R.T C X K g) ω (u + 1) q).props ∧
        c.view = E.v + 1 ∧ (e.2 = .notarize c ∨ e.2 = .finalize c)) := by
  rw [pk_votes]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h, _⟩)
    · have : u < E.t + 3 * Δ := h hq
      omega
    · exact h
  · exact fun h => .inr ⟨hq, h, .inl (h.1 ▸ hq)⟩

theorem votes_good {u : ℕ} {q : P} (hq : q ∉ K) (p : P) (e) :
    e ∈ (pk R D (second E Δ hΔ R.T C X K g) ω u q p).1.votes ↔
      e ∈ (sx R D (second E Δ hΔ R.T C X K g) ω u q).2.votes := by
  rw [pk_votes]
  exact ⟨fun h => h.elim (·.2) fun h => absurd h.1 hq, fun h => .inl ⟨fun h' => absurd h' hq, h⟩⟩

variable [Fintype P]

theorem run₂ (h : Basic E R D Δ C X ω a) (hg : g ∈ K) (hl : R.lead (E.v + 1) ∉ K) (hW : ∀ q, q ∈ W ↔ q ∉ X ∨ q ∈ K)
    (cW : 2 * R.f + 1 ≤ #W) (t : ℕ) (ht : E.t + 3 * Δ ≤ t) (ht' : t ≤ E.t + R.T + 3 * Δ) :
    (∀ p ∉ X, p ∉ K → Shows E.v (nd R D (second E Δ hΔ R.T C X K g) ω t p)
      (node₂ E R Δ C X W (block E R D E.calm ω a) (rival E R D Δ hΔ C X K g ω a) t p)) ∧
    ∀ s < t, E.t + 3 * Δ ≤ s → ∀ p ∉ X, p ∉ K → Posts E.v (sx R D (second E Δ hΔ R.T C X K g) ω s p).2
      (post₂ E R Δ W (rival E R D Δ hΔ C X K g ω a) s p) := by
  have hT := h.T
  have hf := h.f
  have en := h.entry₂ (hΔ := hΔ) (K := K) (g := g)
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨fun p hp _ => ?_, fun s h1 h2 => by omega⟩
    rw [← node₂_start hΔ hT hp]
    exact (h.run₁' _ (by omega) le_rfl).1 p
  | succ t ht ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have key := fun p (hp : p ∉ X) (hK : p ∉ K) => step₂ (p := p) (t := t)
      (pay := D.pay p (st R D (second E Δ hΔ R.T C X K g) ω t p).2)
      (props := inProps R D (second E Δ hΔ R.T C X K g) ω t p) (votes := inVotes R D (second E Δ hΔ R.T C X K g) ω t p)
      hΔ hT (by rw [h.cC]; omega) (by rw [h.cX]; omega) cW rfl rfl (by omega) (by omega) hp (by rintro rfl rfl; rfl)
      (ih1 p hp hK)
      (fun ⟨q, c⟩ he => by
        rw [en.mem_inProps he]
        constructor
        · rintro ⟨u, hu, _, h0, h4, h5⟩
          obtain ⟨h1, h2, h3⟩ := (arrives hg hK hu ht (by omega)).1 h0
          have hq : q ∉ K := fun hq => by have : u < E.t + 3 * Δ := h4 hq; omega
          obtain ⟨rfl, rfl, rfl⟩ := ((ih2 u (by omega) (by omega) q (h3.resolve_right hq) hq).props _ he).1 h5
          exact ⟨by omega, rfl⟩
        · rintro ⟨rfl, h3⟩
          cases h3
          exact ⟨E.t + R.T + Δ, by omega, fun _ => trivial,
            (arrives hg hK (by omega) ht (by omega)).2 ⟨by omega, by omega, .inl h.two⟩, fun h => absurd h hl,
            ((ih2 _ (by omega) (by omega) _ h.two hl).props _ he).2 ⟨rfl, rfl, rfl⟩⟩)
      (fun ⟨q, s⟩ he => by
        rw [en.mem_inVotes he]
        constructor
        · rintro ⟨u, x, hu, _, h0, h4⟩
          obtain ⟨h1, h2, h3⟩ := (arrives hg hK hu ht (by omega)).1 h0
          by_cases hx : x ∈ K
          · obtain ⟨rfl, ⟨rfl, h5⟩ | ⟨rfl, _⟩⟩ := (votes_bad hT h2 hx _ _).1 h4
            · exact ⟨.inl h1.symm, (hW _).2 h3, h5⟩
            · omega
          · rw [votes_good hx, (ih2 u (by omega) (by omega) x (h3.resolve_right hx) hx).votes _ he] at h4
            rcases h4 with ⟨rfl, h5⟩ | ⟨rfl, h5⟩ | ⟨rfl, _⟩
            · cases h5; exact ⟨.inl h1.symm, (hW _).2 h3, rfl⟩
            · exact ⟨.inr (by omega), h5⟩
            · omega
        · rintro ⟨rfl | rfl, h1, rfl⟩
          · refine ⟨E.t + R.T, q, by omega, fun _ => trivial,
              (arrives hg hK (by omega) ht (by omega)).2 ⟨rfl, le_rfl, (hW _).1 h1⟩, ?_⟩
            by_cases hq : q ∈ K
            · exact (votes_bad hT le_rfl hq _ _).2 ⟨rfl, .inl ⟨rfl, rfl⟩⟩
            · rw [votes_good hq, (ih2 _ (by omega) (by omega) q (((hW _).1 h1).resolve_right hq) hq).votes _ he]
              exact .inl ⟨rfl, rfl⟩
          · refine ⟨E.t + R.T + Δ, R.lead (E.v + 1), by omega, fun _ => trivial,
              (arrives hg hK (by omega) ht (by omega)).2 ⟨by omega, by omega, .inl h.two⟩, ?_⟩
            rw [votes_good hl, (ih2 _ (by omega) (by omega) _ h.two hl).votes _ he]
            exact .inr (.inl ⟨rfl, h1, rfl⟩))
      (by rw [← seen_succ]; exact en.ext p (by omega)) (by rw [← seen_succ]; exact fun c => en.high h.N)
    refine ⟨fun p hp hK => by rw [nd_succ]; exact (key p hp hK).1, fun s hs h3 p hp hK => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · exact ih2 s hs h3 p hp hK
    · exact (key p hp hK).2

/-- After tick `t₀ + T + 2Δ` each party has one proposal of view `v + 1`. -/
theorem rival_props (h : Basic E R D Δ C X ω a) (hg : g ∈ K) (hl : R.lead (E.v + 1) ∉ K)
    (hW : ∀ q, q ∈ W ↔ q ∉ X ∨ q ∈ K) (cW : 2 * R.f + 1 ≤ #W) (p : P) (c : Block Pay) :
    (∃ q, (q, c) ∈ (nd R D (second E Δ hΔ R.T C X K g) ω (E.t + R.T + 2 * Δ + 1) p).props ∧ c.view = E.v + 1) ↔
      c = rival E R D Δ hΔ C X K g ω a := by
  have hT := h.T
  have en := h.entry₂ (hΔ := hΔ) (K := K) (g := g)
  have late := (run₂ (hΔ := hΔ) h hg hl hW cW (E.t + R.T + 3 * Δ) (by omega) le_rfl).2
  constructor
  · rintro ⟨q, hq, hv⟩
    have hv' : E.v ≤ c.view := by omega
    obtain ⟨v, h1, hq⟩ := (props_iff _ _ _ _ _ _ _).1 hq
    obtain ⟨u, hu, _, h2, h3, hq⟩ := (en.mem_inProps hv').1 hq
    obtain ⟨h4, h5 | ⟨h5, h6⟩⟩ := (net₂ hu (by omega)).1 h2
    · obtain ⟨_, _, rfl⟩ := (((h.run₁' _ (by omega) le_rfl).2 u (by omega) hu q).props c hv').1 hq
      exact absurd hv (Nat.succ_ne_self _).symm
    · have hK : q ∉ K := fun hq => by have : u < E.t + 3 * Δ := h3 hq; omega
      exact (((late u (by omega) (by omega) q (h6.resolve_right hK) hK).props c hv').1 hq).2.2
  · rintro rfl
    exact ⟨R.lead (E.v + 1), (props_iff _ _ _ _ _ _ _).2 ⟨E.t + R.T + 2 * Δ, by omega,
      (en.mem_inProps (Nat.le_succ _)).2 ⟨E.t + R.T + Δ, by omega, fun _ => trivial,
        (net₂ (by omega) (by omega)).2 ⟨by omega, .inr ⟨by omega, .inl h.two⟩⟩, fun h => absurd h hl,
        ((late _ (by omega) (by omega) _ h.two hl).props _ (Nat.le_succ _)).2 ⟨rfl, rfl, rfl⟩⟩⟩, rfl⟩

theorem final₂ (h : Basic E R D Δ C X ω a) (hg : g ∈ K) (hl : R.lead (E.v + 1) ∉ K) (hW : ∀ q, q ∈ W ↔ q ∉ X ∨ q ∈ K)
    (cW : 2 * R.f + 1 ≤ #W) :
    Final R D (second E Δ hΔ R.T C X K g) ω (E.t + R.T + 4 * Δ) (rival E R D Δ hΔ C X K g ω a) := by
  have hT := h.T
  have en := h.entry₂ (hΔ := hΔ) (K := K) (g := g)
  obtain ⟨now, late⟩ := run₂ (hΔ := hΔ) h hg hl hW cW (E.t + R.T + 3 * Δ) (by omega) le_rfl
  have bad : ∀ x ∈ K, ∀ p q s, (q, s) ∈ (pk R D (second E Δ hΔ R.T C X K g) ω (E.t + R.T + 2 * Δ) x p).1.votes ↔
      q = x ∧ (s = .notarize (rival E R D Δ hΔ C X K g ω a) ∨ s = .finalize (rival E R D Δ hΔ C X K g ω a)) := by
    intro x hx p q s
    rw [votes_bad hT (by omega) hx]
    refine and_congr_right fun _ => ⟨?_, fun h' => ?_⟩
    · rintro (⟨h', _⟩ | ⟨_, q', c, h1, h2, h3⟩)
      · omega
      · rwa [← (rival_props h hg hl hW cW x c).1 ⟨q', h1, h2⟩]
    · obtain ⟨q', h1, h2⟩ := (rival_props (hΔ := hΔ) h hg hl hW cW x _).2 rfl
      exact .inr ⟨rfl, q', _, h1, h2, h'⟩
  rw [final_iff]
  refine ⟨rival E R D Δ hΔ C X K g ω a, Or.inl rfl, R.lead (E.v + 1), hl, W, cW,
    fun q hq => (seen_iff _ _ _ _ _ _ _).2 ?_⟩
  by_cases hK : q ∈ K
  · exact ⟨E.t + R.T + 3 * Δ, by omega, (mem_inVotes _ _ _ _).2 ⟨E.t + R.T + 2 * Δ, q, fun _ => trivial,
      (net₂ (by omega) (by omega)).2 ⟨by omega, .inr ⟨by omega, .inr hK⟩⟩, (bad q hK _ _ _).2 ⟨rfl, .inr rfl⟩⟩⟩
  have hX := ((hW _).1 hq).resolve_right hK
  refine ⟨E.t + R.T + 4 * Δ, by omega, (mem_inVotes _ _ _ _).2 ⟨E.t + R.T + 3 * Δ, q, fun _ => trivial,
    (net₂ (by omega) (by omega)).2 ⟨by omega, .inr ⟨by omega, .inl hX⟩⟩, (votes_good hK _ _).2 ?_⟩⟩
  refine step₃ hΔ cW rfl rfl (now q hX hK) (fun x hx => ?_) fun x c hv hc => ?_
  · refine (mem_inVotes _ _ _ _).2 ⟨E.t + R.T + 2 * Δ, x, fun _ => trivial,
      (net₂ (by omega) (by omega)).2 ⟨by omega, .inr ⟨by omega, (hW _).1 hx⟩⟩, ?_⟩
    by_cases h' : x ∈ K
    · exact (bad x h' _ _ _).2 ⟨rfl, .inl rfl⟩
    · rw [votes_good h', (late _ (by omega) (by omega) x (((hW _).1 hx).resolve_right h') h').votes _ (Nat.le_succ _)]
      exact .inr (.inr ⟨rfl, rfl⟩)
  · have hv' : E.v ≤ (x, Vote.notarize c).2.view := (Nat.le_succ _).trans hv.ge
    obtain ⟨u, y, hu, _, h1, h2⟩ := (en.mem_inVotes hv').1 hc
    obtain ⟨h3, _, h4⟩ := (arrives hg hK hu (by omega) (by omega)).1 h1
    obtain rfl : u = E.t + R.T + 2 * Δ := by omega
    by_cases h' : y ∈ K
    · rcases ((bad y h' _ _ _).1 h2).2 with h5 | h5 <;> cases h5
      rfl
    · rw [votes_good h', (late _ (by omega) (by omega) y (h4.resolve_right h') h').votes _ hv'] at h2
      rcases h2 with ⟨_, h5⟩ | ⟨_, _, h5⟩ | ⟨_, h5⟩ <;> cases h5
      rfl

end LowerBounds.Signer.Lag.Proof
