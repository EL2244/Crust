import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CountsGains
import MoulinMajority.Adaptive.Main
/-! # From the steps of the proof to the claims -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions (types Room)
open Moulin.Proof
set_option exponentiation.threshold 6000
variable {G : Setup} {V : Type} {D : Form G V}

theorem near_next {a b c x x' e e' : ℝ} (h : Near a b x e) (h' : Near b c x' e') (e0 : 0 ≤ e) (x0 : 0 ≤ x') (c0 : 0 ≤ c + e') :
    Near a c (x + x') (e + e') := by
  have s := Real.sqrt_nonneg (c + e'); have s' : √(c + e') ≤ √(c + (e + e')) := Real.sqrt_le_sqrt (by linarith)
  have q := Real.sq_sqrt c0; have q' := Real.sq_sqrt (show 0 ≤ c + (e + e') by linarith)
  have hb : b ≤ (√(c + e') + x') ^ 2 := (Real.sqrt_le_iff.1 h').2
  have : √(b + e) ≤ √(c + (e + e')) + x' := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  unfold Near at *; linarith
theorem near_up {a b b' x x' e e' : ℝ} (h : Near a b x e) (hx : x ≤ x') (he : b + e ≤ b' + e') : Near a b' x' e' :=
  h.trans (add_le_add (Real.sqrt_le_sqrt he) hx)
theorem near_le {a b e : ℝ} (h : a ≤ b + e) : Near a b 0 e := (Real.sqrt_le_sqrt h).trans (le_add_of_nonneg_right le_rfl)
theorem near_by (h : AllSteps) (hG : G.Fit) {α p fin ver n₀ M₀ S₀ M A} {pick : Pick D α Win} {v : Gains} (room : Room D.driver n₀ M₀ S₀ M) (mono : Mono v)
    (c0 : ∀ c, 0 ≤ v.collide 1 c (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M)
    (opens : p ≤ (keyed G).chance ((worldBy D fin).run ((replayer D α).run A)))
    (books : (shut G).chance ((worldBy D fin).run ((replayer D α).run A)) ≤ (lazily G ver false).chance ((booksBy D pick).run ((replayer D α).run A))) :
    Near p ((gameFalls ver).chance ((bothBy D pick).run A)) (rootTerm v G (n₀ + own G M) M) (addedTerm v G (n₀ + own G M) M) := by
  obtain ⟨hv', hM'⟩ := replayer_passes (α := α) hG hM
  replace hv' := hv' v hv
  have mono' := mono.under (inside G M)
  have g := world_gains' (fin := fin) hG hv' hM'; have t := world_tame (fin := fin) hG hM'
  have μ0 : (0 : ℝ) ≤ secrets G M / 2 ^ 512 := by positivity
  have ν0 : (0 : ℝ) ≤ 1 / 2 ^ 384 := by positivity
  have l : own G M ≤ n₀ + own G M := Nat.le_add_left ..
  obtain ⟨a₁, a₂, a₃, a₄⟩ := mono.hide _ _ _ _ l μ0 le_rfl
  obtain ⟨b₁, b₂, b₃, b₄⟩ := mono.hide _ _ _ _ l ν0 le_rfl
  obtain ⟨c₁, c₂, c₃, c₄⟩ := mono.fresh _ _ M _ l ν0
  have d₁ := mono.collide _ _ (1 / 2 ^ 512) l (by positivity)
  have s₂ := h.toTables G _ _ M mono' g t
  have s₃ := h.toLogged G _ _ M mono' g t
  have s₅ := h.toShut G _ _ M mono' g t
  have s₆ := h.toNames G _ ver _ _ M (mono'.under _) (books_gains (pick := pick) hG room.2.1 hv' hM') (books_blind hG hM')
  simp only [Gains.under, id, one_mul, zero_add, Nat.add_assoc, ← own_halves] at s₂ s₃ s₅ s₆
  have p₁ : (0 : ℝ) ≤ secrets G M ^ 2 / 2 ^ 513 := by positivity
  have p₂ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
  have e₃ : (3 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 3 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have e₂ : (2 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 2 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have e₆ : (6 : ℝ) * secrets G M ^ 2 / 2 ^ 513 = 6 * (secrets G M ^ 2 / 2 ^ 513) := mul_div_assoc ..
  have z {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (B) : 0 ≤ Γ.chance B := chance_nonneg ..
  have c0 := c0 (own G M)
  have u₁ := near_next s₂ (near_le (s₃.trans (add_le_add (h.toGuarded G V α D fin _) le_rfl))) (by linarith) le_rfl (add_nonneg (z ..) c0)
  have u₂ := near_next u₁ s₅ (by linarith) (by linarith) (add_nonneg (z ..) (by linarith))
  have u₃ := near_next (near_up u₂ le_rfl (add_le_add books le_rfl)) s₆ (by linarith) (by linarith) (add_nonneg (z ..) (by linarith))
  rw [composes]
  refine (Real.sqrt_le_sqrt opens).trans (near_up u₃ ?_ (add_le_add (h.toGame G V α _ D ver pick _ hG) ?_))
  · unfold rootTerm; linarith
  · unfold addedTerm; linarith
theorem near_forgery (h : AllSteps) (hG : G.Fit) {n₀ M₀ S₀ M A} {v : Gains} (room : Room D.driver n₀ M₀ S₀ M) (mono : Mono v)
    (c0 : ∀ c, 0 ≤ v.collide 1 c (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Near (forgery D A) ((gameFalls (stock false false)).chance ((unlayer D).run A)) (rootTerm v G (n₀ + own G M) M) (addedTerm v G (n₀ + own G M) M) :=
  near_by (pick := forged D) h hG room mono c0 hv hM ((h.opens G V D).1 A) ((h.toBooks G V D n₀ M₀ S₀ M hG room).1 _ (replayer_passes hG hM).2)
theorem near_exposure (h : AllSteps) (hG : G.Fit) {n₀ M₀ S₀ M A} {v : Gains} (room : Room D.driver n₀ M₀ S₀ M) (mono : Mono v)
    (c0 : ∀ c, 0 ≤ v.collide 1 c (1 / 2 ^ 512)) (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    Near (exposure D A) ((gameFalls (stock true false)).chance ((exposing D).run A)) (rootTerm v G (n₀ + own G M) M) (addedTerm v G (n₀ + own G M) M) :=
  near_by (pick := naming D) h hG room mono c0 hv hM ((h.opens G V D).2 A) ((h.toBooks G V D n₀ M₀ S₀ M hG room).2 _ (replayer_passes hG hM).2)
theorem counted_holds : Counted := fun _ _ D => ⟨counts_by (forged D), counts_by (naming D)⟩
theorem collide_counted (n c : ℕ) {μ : ℝ} (h : 0 ≤ μ) : 0 ≤ (Gains.counted n).collide 1 c μ := by
  have : (0 : ℝ) ≤ ((n + c : ℕ) : ℝ) * ((n + c : ℕ) - 1) := by
    rcases Nat.eq_zero_or_pos (n + c) with e | e
    · simp [e]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (Nat.one_le_cast.2 e))
  simp only [Gains.counted]; push_cast at this ⊢; rw [one_mul]; positivity
theorem collide_quantum (n d k c : ℕ) {μ : ℝ} (h : 0 ≤ μ) : 0 ≤ (Gains.quantum n d k).collide 1 c μ := by simp only [Gains.quantum]; positivity
theorem search_le (n d k : ℕ) {c c' : ℕ} {μ : ℝ} (h : 0 ≤ μ) (l : c ≤ c') : max 0 ((Gains.quantum n d k).search 1 c μ) ≤ (Gains.quantum n d k).search 1 c' μ := by
  have : (c : ℝ) ≤ c' := Nat.cast_le.2 l
  simp only [Gains.quantum]
  refine max_le (sq_nonneg _) ?_
  gcongr
theorem added_nonneg (G : Setup) (n c M : ℕ) : 0 ≤ addedTerm (.counted n) G c M := by
  have a₁ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ secrets G M / 2 ^ 512 by positivity) le_rfl).2.2.2
  have a₂ := ((mono_counted n).hide _ _ _ _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 384 by positivity) le_rfl).2.2.2
  have a₃ := ((mono_counted n).fresh _ _ M _ (le_refl c) (show (0 : ℝ) ≤ 1 / 2 ^ 384 by positivity)).2.2.2
  have a₄ := collide_counted n c (show (0 : ℝ) ≤ 1 / 2 ^ 512 by positivity)
  have a₅ : (0 : ℝ) ≤ 6 * secrets G M ^ 2 / 2 ^ 513 := by positivity
  have a₆ : (0 : ℝ) ≤ M * G.n / 2 ^ 256 := by positivity
  unfold addedTerm; linarith
theorem add_of_near {p x : ℝ} {n c M : ℕ} (u : Near p x (rootTerm (.counted n) G c M) (addedTerm (.counted n) G c M)) (x0 : 0 ≤ x) :
    p ≤ x + addedTerm (.counted n) G c M := by
  rw [show rootTerm (.counted n) G c M = 0 by simp only [rootTerm, Gains.counted, mul_zero, add_zero], Near, add_zero] at u
  exact (Real.sqrt_le_sqrt_iff (add_nonneg x0 (added_nonneg ..))).1 u
theorem wins_by {α n₀ M₀ S₀ n d k M} {A : Threshold.Adversary (layered D) α} (pick : Pick D α Win) (all : Bool) (f : Fits D n₀ M₀ S₀ (n + d + k) M)
    (hv : (Gains.quantum n d k).Bounds Threshold.Move.isOracle A) (m : Common.Sends Threshold.Move.isOracle A M) :
    let N := moves M₀ M + 2; let v := Gains.quantum n d k; let c := n₀ + own G M
    (gameFalls (stock all false)).chance ((bothBy D pick).run A) ≤ lossFalls G (advantage G all ((bothBy D pick).run A) · + v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) +
      v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) := by
  intro N v c
  obtain ⟨room, hs, hn⟩ := f
  have hS := ((counts_by pick).2.2 _ _ _ _ A hs.1 room m).2.1
  have hv' : (v.under (max · 1) c).Bounds Act.isOra _ := both_gains pick hs.1 room m hv
  replace hn : n + d + k + c ≤ 2 ^ 258 := by omega
  clear_value c
  refine (wins_of simulation profilesFalls clashesFalls hs _ _ hv' hS
    (e := v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩) all).trans (le_of_eq ?_)
  · simp only [Gains.under, max_self, one_mul]
    exact search_le n d k (by positivity) (by omega)
  · simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := MoulinMajority.KeyOnly.fresh_small (n := 1 * n + (j + c + 1 * k)) (by omega) hs.2.2.2.1
    simp only [Gains.under, max_self, one_mul c, v]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self]; exact le_rfl
  · simp only [Gains.under, max_self, one_mul, N, Nat.add_comm c]
/-! ## The gains of a quantum adversary behind a relay that adds one private call to each call and makes m calls of its own -/
abbrev relayed (n d k m : ℕ) : Gains := (Gains.quantum n d k).under (· + 1) m
theorem mono_relayed (n d k m : ℕ) : Mono (relayed n d k m) := by
  refine ⟨fun c c' μ μ' l a b => ?_, fun c c' j μ l a => ?_, fun c c' μ l a => ?_⟩ <;> simp only [relayed, Gains.under, Gains.quantum] <;>
    have l' : (c : ℝ) ≤ c' := Nat.cast_le.2 l
  · exact ⟨by gcongr, by push_cast; gcongr, by positivity, by positivity⟩
  · exact ⟨by push_cast; gcongr, by push_cast; gcongr, by positivity, by positivity⟩
  · push_cast; gcongr
theorem collide_relayed (n d k m c : ℕ) {μ : ℝ} (h : 0 ≤ μ) : 0 ≤ (relayed n d k m).collide 1 c μ := by
  simp only [relayed, Gains.under, Gains.quantum]; positivity
theorem search_relayed (n d k m : ℕ) {c c' : ℕ} {μ : ℝ} (h : 0 ≤ μ) (l : c ≤ c') :
    max 0 ((relayed n d k m).search 1 c μ) ≤ (relayed n d k m).search 1 c' μ := by
  have : (c : ℝ) ≤ c' := Nat.cast_le.2 l
  simp only [relayed, Gains.under, Gains.quantum]
  refine max_le (sq_nonneg _) ?_
  push_cast; gcongr
theorem wins_relayed {α n₀ M₀ S₀ n d k m M} {A : Threshold.Adversary (layered D) α} (pick : Pick D α Win) (all : Bool) (f : Fits D n₀ M₀ S₀ (2 * (n + d + k) + m) M)
    (hv : (relayed n d k m).Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    let N := moves M₀ M + 2; let v := relayed n d k m; let c := n₀ + own G M
    (gameFalls (stock all false)).chance ((bothBy D pick).run A) ≤ lossFalls G (advantage G all ((bothBy D pick).run A) · + v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) +
      v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) := by
  intro N v c
  obtain ⟨room, hs, hn⟩ := f
  have hS := ((counts_by pick).2.2 _ _ _ _ A hs.1 room hM).2.1
  have hv' : (v.under (max · 1) c).Bounds Act.isOra _ := both_gains pick hs.1 room hM hv
  replace hn : 2 * (n + d + k) + m + c ≤ 2 ^ 258 := by omega
  clear_value c
  refine (wins_of simulation profilesFalls clashesFalls hs _ _ hv' hS
    (e := v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) (fun j hj => ?_) (fun j hj => ⟨?_, ?_, ?_⟩) all).trans (le_of_eq ?_)
  · show max 0 (v.search (max 1 1) (j + 1 * c) _) ≤ _
    rw [max_self 1]
    exact search_relayed n d k m (by positivity) (by omega)
  · simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; unfold Moulin.Proof.Chain.eCell; positivity
  · have := MoulinMajority.KeyOnly.fresh_small (n := (1 + 1) * n + (j + 1 * c + 1 * m + (1 + 1) * k)) (by omega) hs.2.2.2.1
    simp only [Gains.under, max_self, v]; simp only [Gains.quantum]; exact_mod_cast this
  · simp only [Gains.under, max_self, v]; exact le_rfl
  · simp only [Gains.under, max_self, one_mul, N, Nat.add_comm c]
theorem under_of (h : AllSteps) : UnforgeableUnder := fun G V D n₀ M₀ S₀ n d k m M A f hv hM => by
  intro N v c
  refine near_up (near_forgery h f.2.1.1 f.1 (mono_relayed n d k m) (fun _ => collide_relayed _ _ _ _ _ (by positivity)) hv hM) le_rfl (add_le_add ?_ le_rfl)
  have := wins_relayed (forged D) false f hv hM
  simp only [advantage_false] at this
  exact this
theorem classical_of (h : AllSteps) : Unforgeable := fun G V D n₀ M₀ S₀ n M A ⟨room, s, c⟩ a m => by
  intro _
  have k := (counted_holds G V D).1.2.2 _ _ _ _ A s.1 room m
  exact (add_of_near (near_forgery h s.1 room (mono_counted n) (fun _ => collide_counted _ _ (by positivity)) ((tools.meets _ _ _ _ _).1 A n a) m)
    (chance_nonneg ..)).trans (add_le_add (Adaptive.unforgeable G _ _ _ ⟨s, c, k.2.2 n a, k.2.1⟩) le_rfl)
theorem quantum_from (h : AllSteps) : UnforgeableQuantum := fun G V D n₀ M₀ S₀ n d k M A f caps m => by
  intro N v c
  have hv := (tools.meets _ _ _ _ Threshold.Move.isOracle).2 A n d k caps
  refine near_up (near_forgery h f.2.1.1 f.1 (mono_quantum n d k) (fun _ => collide_quantum _ _ _ _ (by positivity)) hv m) le_rfl (add_le_add ?_ le_rfl)
  have := wins_by (forged D) false f hv m
  simp only [advantage_false] at this
  exact this
end MoulinMajority.Adaptive.Sealed.OnBytes
