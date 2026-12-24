import Gyre.Party.Proof.SeedGuessRun
/-! # Guess: reads under a session seed that is not yet shown -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} {a : ℕ} {u v : Right p}

abbrev Entry := Label × Input × Set ℕ
/-- Process `n` has dealt at the address of the read, and had not disclosed at the time of the read. -/
def Aims (u : Right p) (y : Entry) (n : ℕ) : Prop := n ∉ y.2.2 ∧ ∃ x ∈ u.st.procs[n]?, ¬ Waits x.member ∧
  (y.2.1.1.take 100).drop 32 = x.member.batch.sid ++ word x.party
def Meets (u : Right p) (y : Entry) (c : Ix p a → Seed32) (n : ℕ) : Prop := (y.2.1.1.take 100).take 32 = List.ofFn (seedAt c (u.dealt n))
def term (u : Right p) (c : Ix p a → Seed32) (y : Entry) : ℝ≥0∞ :=
  if ∃ n ∈ u.shown, Aims u y n then ind (∃ n ∈ u.shown, Aims u y n ∧ Meets u y c n) else μ₁
theorem word_eq {i j : ℕ} (hi : i ≤ 128) (hj : j ≤ 128) (h : word i = word j) : i = j := by
  have := congrArg (fun l => (l.headD 0).val) h
  simp [word, List.range_succ, byte, Fin.ofNat] at this; omega
theorem aims_one {m} (h : Steady a m u) (c : ¬ u.st.Clash) {y n n'} (a1 : Aims u y n) (a2 : Aims u y n') : n = n' := by
  obtain ⟨-, x, hx, w, e⟩ := a1; obtain ⟨-, x', hx', w', e'⟩ := a2
  obtain ⟨k1, -, k3⟩ := h.kept n x hx; obtain ⟨k1', -, k3'⟩ := h.kept n' x' hx'
  obtain ⟨s, t⟩ := List.append_inj (e.symm.trans e') (by rw [(k1.dealt (waits_not.1 w)).2.2, (k1'.dealt (waits_not.1 w')).2.2])
  by_contra d
  exact c ⟨n, n', d, x, hx, x', hx', word_eq k3 k3' t, waits_not.1 w, waits_not.1 w', s⟩
theorem Grows.aims (h : Grows u v) {y n} (c : Aims u y n) : Aims v y n := by
  obtain ⟨a1, x, hx, w, e⟩ := c; obtain ⟨x', b1, b2, -⟩ := h n x hx w
  exact ⟨a1, x', b1, (b2.2.1 w).1, by rw [(b2.2.1 w).2, b2.1]; exact e⟩
theorem Grows.clash (h : Grows u v) (c : u.st.Clash) : v.st.Clash := by
  obtain ⟨n, n', d, x, hx, x', hx', e, w, w', s⟩ := c
  obtain ⟨y, b1, b2, -⟩ := h n x hx (waits_not.2 w); obtain ⟨y', c1, c2, -⟩ := h n' x' hx' (waits_not.2 w')
  exact ⟨n, n', d, y, b1, y', c1, by rw [b2.1, c2.1, e], waits_not.1 (b2.2.1 (waits_not.2 w)).1, waits_not.1 (c2.2.1 (waits_not.2 w')).1,
    by rw [(b2.2.1 (waits_not.2 w)).2, (c2.2.1 (waits_not.2 w')).2, s]⟩
theorem Grows.refl (u : Right p) : Grows u u := fun _ y hy _ => ⟨y, hy, ⟨rfl, fun w => ⟨w, rfl⟩, id⟩, rfl⟩
/-- From the state `u` to a later state `v`: the guess of an entry at its one target. `W` keeps what `u` has read and passes
other session seeds on. -/
theorem peek_le {m m'} (hu : Steady a m u) (hv : Steady a m' v) (gr : Grows u v) (nc : ¬ v.st.Clash) (c₀ : Ix p a → Seed32)
    (W : (Ix p a → Seed32) → Ix p a → Seed32) (w1 : ∀ b, ∀ i ∈ Read u, W b i = c₀ i)
    (w2 : ∀ b k, (k, .inr .session) ∉ Read u → W b (k, .inr .session) = b (k, .inr .session)) (y : Entry) (P : ℕ → Prop) :
    mean (unif _) (fun b => ind (∃ n, P n ∧ Aims v y n ∧ Meets v y (W b) n)) ≤ term u c₀ y := by
  unfold term; split <;> rename_i t
  · obtain ⟨n₀, s₀, t₀⟩ := t
    refine mean_le _ fun b _ => ind_mono fun ⟨n, _, h1, h2⟩ => ⟨n₀, s₀, t₀, ?_⟩
    obtain rfl := aims_one hv nc h1 (gr.aims t₀)
    unfold Meets at *; rw [h2, (gr.shown s₀).2, seed_eq hu (w1 b) s₀]
  by_cases e : ∃ n, Aims v y n
  swap
  · exact mean_le _ fun b _ => (ind_neg fun ⟨n, _, h, _⟩ => e ⟨n, h⟩).le.trans zero_le
  obtain ⟨n, hn⟩ := e
  obtain ⟨n1, x, hx, wx, ad⟩ := id hn
  have lt : v.dealt n < a := by have := hv.past n x hx wx; have := hv.room; omega
  have free : ((⟨_, lt⟩ : Fin a), (.inr .session : Bool ⊕ Slot p.N)) ∉ Read u := by
    rintro (⟨-, j, e, hj⟩ | ⟨-, n', s', e⟩)
    · cases e; exact hj trivial
    · obtain ⟨x', hx', sx⟩ := id s'
      obtain ⟨x'', b1, b2, b3⟩ := gr n' x' hx' sx.dealt
      obtain rfl := hv.apart n' n x'' x b1 hx (b2.2.1 sx.dealt).1 wx (b3.trans e)
      rw [b1] at hx; cases hx
      exact t ⟨n', s', n1, x', hx', sx.dealt, by rw [ad, (b2.2.1 sx.dealt).2, b2.1]⟩
  refine coord_le (i := (⟨_, lt⟩, .inr .session)) fun b => (mean_ind_mono (E' := fun z => (y.2.1.1.take 100).take 32 = List.ofFn z) _ ?_).trans
    (one32 _ fun _ _ h h' => List.ofFn_injective (h.symm.trans h'))
  rintro z - ⟨n', -, h1, h2⟩
  obtain rfl := aims_one hv nc h1 hn
  unfold Meets seedAt at h2; rwa [timed_at _ lt, w2 _ _ free, update_self] at h2
theorem peek_aims {c : Ix p a → Seed32} (h : Peek (toEarly c) u) : ∃ y ∈ u.log, ∃ n, True ∧ Aims u y n ∧ Meets u y c n := by
  obtain ⟨y, hy, -, n, hn, x, hx, w, e⟩ := h
  refine ⟨y, hy, n, trivial, ⟨hn, x, hx, w, ?_⟩, ?_⟩
  · rw [e, List.append_assoc, List.drop_left' (by simp)]
  · unfold Meets; rw [e, List.append_assoc, List.take_left' (by simp)]; rfl
theorem term_le {m m'} (hu : Steady a m u) (hv : Steady a m' v) (gr : Grows u v) (nc : ¬ v.st.Clash) (c₀ : Ix p a → Seed32)
    (W : (Ix p a → Seed32) → Ix p a → Seed32) (w1 : ∀ b, ∀ i ∈ Read u, W b i = c₀ i)
    (w2 : ∀ b k, (k, .inr .session) ∉ Read u → W b (k, .inr .session) = b (k, .inr .session)) (y : Entry) :
    mean (unif _) (fun b => term v (W b) y) ≤ term u c₀ y := by
  by_cases t : ∃ n ∈ v.shown, Aims v y n
  · simp only [term, if_pos t]; exact peek_le hu hv gr nc c₀ W w1 w2 y _
  · simp only [term, if_neg t, mean_const]
    rw [if_neg fun ⟨n, h1, h2⟩ => t ⟨n, (gr.shown h1).1, gr.aims h2⟩]
theorem mean_list_sum {β γ : Type} (l : PMF γ) (L : List β) (f : γ → β → ℝ≥0∞) (μ : β → ℝ≥0∞) (h : ∀ y, mean l (f · y) ≤ μ y) :
    mean l (fun c => (L.map (f c)).sum) ≤ (L.map μ).sum := by
  induction L with
  | nil => simp
  | cons y L ih => simp only [List.map_cons, List.sum_cons, mean_add]; exact add_le_add (h y) ih
end Gyre.Party.Seeds
