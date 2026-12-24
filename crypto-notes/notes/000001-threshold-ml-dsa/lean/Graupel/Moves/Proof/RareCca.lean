import Graupel.Moves.Proof.RareCcaForm
import Graupel.Moves.Proof.RareCcaSync
/-! # A guess at the secret of a hidden capsule breaks IND-CCA security -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare.Cca
open Classical Finset Common Common.Hop MeasureTheory
open Function hiding eval
open scoped ENNReal
section
variable {C Z σ τ α β : Type} {R : C → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} [∀ z, Countable (V z)]
  {h : (x : C) → σ → Prog Z V (R x × σ)} {h' : β → (x : C) → τ → Prog Z V (R x × τ)}
/-- A run with the value at z drawn anew, beside runs after a first draw. -/
theorem redrawn (n : ∀ x s, NoDraw (h x s)) (n' : ∀ u x t, NoDraw (h' u x t)) (z : Z) (q : PMF β) (p : Prog C R α) (s φ) (t : τ) (φ' : β → τ → ℝ≥0∞) :
    let X g := mean (ν z) fun y => walk (ev (update g z y) h) φ p s; let Y g := mean q fun u => walk (ev g (h' u)) (φ' u) p t
    ((∀ g, X g ≤ Y g) → run ν h p s φ ≤ mean q fun u => run ν (h' u) p t (φ' u)) ∧
      ((∀ g, Y g ≤ X g) → mean q (fun u => run ν (h' u) p t (φ' u)) ≤ run ν h p s φ) := by
  intro X Y
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have c (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  have m := measurable_fixed (p.serve h s) fun r => φ r.2
  have u (y) : Measurable fun g : (z : Z) → V z => avg (fixed (update g z y) (p.serve h s)) fun r => φ r.2 :=
    m.comp (measurable_update'.comp (measurable_id.prodMk measurable_const))
  have a : run ν h p s φ = ∫⁻ g, X g ∂whole ν := by
    change avg _ _ = _
    rw [lazy_eq_integral, lintegral_redraw ν z (fun _ g => avg (fixed (cover (fun _ => none) g) _) _) fun _ => m]
    simp only [c, ← lintegral_const_mul _ (u _)]
    rw [← lintegral_tsum fun y => ((u y).const_mul _).aemeasurable]
    simp only [Hop.avg_eq_mean, fixed_walk n]; rfl
  have b : mean q (fun u => run ν (h' u) p t (φ' u)) = ∫⁻ g, Y g ∂whole ν := by
    have := lazy_eq_integral ν (.draw q fun u => (fun r => (u, r.2)) <$> p.serve (h' u) t) (fun r => φ' r.1 r.2) fun _ => none
    simp only [Hop.avg_eq_mean, c, lazy, fixed, mean_bind, lazy_map, Hop.fixed_map, mean_map] at this
    exact this.trans (congrArg _ (funext fun g => congrArg _ (funext fun u => fixed_walk (n' u) g p t)))
  rw [a, b]
  exact ⟨fun e => lintegral_mono e, fun e => lintegral_mono e⟩
omit [∀ z, Countable (V z)] in
theorem run_sum {ι : Type} (S : Finset ι) (ψ : ι → σ → ℝ≥0∞) (p : Prog C R α) (s) : ∑ i ∈ S, run ν h p s (ψ i) = run ν h p s fun s => ∑ i ∈ S, ψ i s :=
  (mean_sum ..).symm
end
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (g : Table L kem) {κ : Pairs L kem} {s : Seat L} {q m n : ℕ} {N : L.Place → ℕ}
  {d : kem.DK} {u k : Key} {j : Source L kem} {f : Early L → Key} {p : Prog (Door L kem) Door.Reply Bool} (a : Tame (.first L q m N) p)

theorem Sync.start : Sync κ (q + 128 * m) n s d u k j (.first L q m N) (start κ f, []) (false, rekey (junk s κ d) (start κ f)) :=
  ⟨rfl, .start .., ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => .inl ⟨rfl, rfl⟩, .nil⟩, ⟨notMem_empty _, notMem_empty _⟩,
    notMem_empty _, by simp [Twice, rekey, Rare.start, Vault.first], .inl ⟨Nat.zero_le _, nofun⟩⟩
theorem Sync.took {Q ρ z t x} (c : Sync κ Q n s d u k j ρ z t) (i : slot s n z.1.log ≠ none) (i' : .asked k x ∈ z.1.log)
    (o : sentIn x = some (kem.encaps (publics κ s) u).1) : Took s n ((kem.encaps (publics κ s) u).1, k) j t :=
  have b := (c.stage.resolve_left fun p => i (slot_none p.1)).2.1
  ⟨⟨toward_eq .. ▸ slot_lt b, x, (like_asked c.near.log).2 i', o⟩, b⟩
include a
/-- A find in the game is a win of the reduction with the capsule's own key. -/
theorem found_le : walk (step F (update g j.cell u)) (fun z => ind (∃ y, Found s n y j z.2)) p (start κ f, []) ≤
    walk (probed F s n (κ s.1 s.2).2 (kem.encaps (publics κ s) u) g) (fun t => ind (Took s n (kem.encaps (publics κ s) u) j t)) p
      (false, rekey (junk s κ d) (start κ f)) := by
  refine (walk_inv (ψ := fun z => ind (Found s n (kem.encaps (publics κ s) u) j z.2))
    (fun ρ z => Sane κ (q + 128 * m) ρ z ∧ Valued κ (update g j.cell u) s n z.1) (fun ρ z i => ind_mono fun ⟨y, o⟩ => by
      have := i.2 y j (o.beside i.1).1
      rw [update_self] at this; exact this ▸ o)
    (fun ρ x z o i => ⟨i.1.step F _ o, i.2.step i.1.keys⟩) a ⟨.start .., nofun⟩).trans ?_
  refine walk_sim (Sync κ (q + 128 * m) n s d u (kem.encaps (publics κ s) u).2 j) (fun ρ z t c => ind_mono fun o => ?_)
    (fun ρ x z t o c => (c.step o).imp id fun ⟨b, b'⟩ => ?_) a .start
  · obtain ⟨i, x, i', o⟩ := o.beside c.sane; exact c.took (by simp [i]) i' o
  by_cases i : Found s n (kem.encaps (publics κ s) u) j (step F (update g j.cell u) x z).2.2
  · have : slot s n z.1.log ≠ none ∧ ∃ y, .asked (kem.encaps (publics κ s) u).2 y ∈ news F (update g j.cell u) .own x z.1 ++ z.1.log ∧
        sentIn y = some (kem.encaps (publics κ s) u).1 := (found_step c.sane i).elim
      (fun i => let ⟨i, y, i', o⟩ := i.beside c.sane; ⟨by simp [i], y, List.mem_append_right _ i', o⟩) fun i => ⟨by simp [i.2.2.1], i.2.2.2⟩
    obtain ⟨i, y, i', o⟩ := this
    obtain ⟨e, b'⟩ := b'.resolve_right fun b' => i b'.1
    exact .won (fun _ => ind_le_one _) _ (fun _ w => (ind_pos w).ge) (fun _ _ => Took.step)
      (c.took i ((List.mem_append.1 i').resolve_left (b'.resolve_left i _ _)) o).step
  · exact .dead (fun ρ z => Sane κ (q + 128 * m) ρ z ∧ Spoilt s n _ j z ∧ ¬ Found s n _ j z.2) (fun _ _ i => ind_neg i.2.2)
      (fun _ _ _ o i => ⟨i.1.step F _ o, (i.2.1.step i.1 o).1, mt (i.2.1.step i.1 o).2 i.2.2⟩) ⟨c.sane.step F _ o, b, i⟩
/-- A win of the reduction with the key k is a read at k beside the capsule of the slot in the game. -/
theorem took_le : walk (probed F s n (κ s.1 s.2).2 ((kem.encaps (publics κ s) u).1, k) g)
      (fun t => ind (Took s n ((kem.encaps (publics κ s) u).1, k) j t)) p (false, rekey (junk s κ d) (start κ f)) ≤
    walk (step F (update g j.cell u)) (fun z => ind (Beside s n j k z.1.log)) p (start κ f, []) := by
  have beside {ρ z t} (c : Sync κ (q + 128 * m) n s d u k j ρ z t) (o : Took s n ((kem.encaps (publics κ s) u).1, k) j t) : Beside s n j k z.1.log :=
    let ⟨⟨i, x, i', o⟩, _⟩ := o
    ⟨_, (c.stage.resolve_left fun p => not_lt.2 p.1 (c.near.toward s ▸ i)).1, x, (like_asked c.near.log).1 i', o⟩
  have grow (x z) (o : Beside s n j k z.1.log) : Beside s n j k (step F (update g j.cell u) x z).2.1.log :=
    let ⟨y, i, x', i', o⟩ := o; ⟨y, turn_log F .. ▸ slot_append i _, x', log_turn i', o⟩
  refine walk_sim (fun ρ t z => Sync κ (q + 128 * m) n s d u k j ρ z t) (fun ρ t z c => ind_mono (beside c))
    (fun ρ x t z o c => (c.step o).imp (.imp_left .symm) fun ⟨_, b⟩ => ?_) a .start
  rcases b with ⟨e, -⟩ | ⟨-, b⟩
  · by_cases i : Took s n ((kem.encaps (publics κ s) u).1, k) j t
    · exact .won (fun _ => ind_le_one _) _ (fun _ w => (ind_pos w).ge) grow (grow x z (beside c i))
    · refine .dead (fun _ t => t.1 ∧ ¬ Took s n _ j t) (fun _ _ i => ind_neg i.2) (fun _ x t _ i => ?_) (e ▸ ⟨rfl, i⟩)
      rcases probed_cases (F := F) (x := x) (t := t) with z | ⟨z, -⟩
      exacts [z ▸ ⟨rfl, i.2⟩, absurd i.1 z]
  · exact .dead (fun _ => Lost s n _ j) (fun _ _ i => ind_neg fun o => i.1 o.2) (fun _ _ _ _ => Lost.step) b
/-- A win of the reduction has a source. -/
theorem accepts_le (dk y D) : walk (probed F s n dk y g) (fun t => ind (Accepts s n y t.2)) p (false, rekey D (start κ f)) ≤
    walk (probed F s n dk y g) (fun t => ∑' j, ind (Took s n y j t)) p (false, rekey D (start κ f)) := by
  refine walk_inv (fun ρ t => (¬ t.1 → (∀ b, b ∈ t.2.fallen ↔ b ∈ ρ.C) ∧ s ∉ t.2.fallen) ∧ (n < t.2.toward s → ∃ j, slot s n t.2.log = some (y, j)))
    (fun ρ t i => ?_) (fun ρ x t o i => ?_) a ⟨fun _ => ⟨by simp [rekey, start, Vault.first, Room.first], notMem_empty _⟩, nofun⟩
  · by_cases o : Accepts s n y t.2
    · obtain ⟨j, z⟩ := i.2 o.1
      exact (ind_le_one _).trans ((ind_pos ⟨o, z⟩).ge.trans (ENNReal.le_tsum (f := fun j => ind (Took s n y j t)) j))
    · exact (ind_neg o).trans_le zero_le
  rcases probed_cases (F := F) (x := x) (t := t) with z | ⟨b, c, c', z⟩ <;> rw [z]
  · exact ⟨fun o => absurd rfl o, i.2⟩
  obtain ⟨b, b'⟩ := i.1 b
  refine ⟨fun _ => ⟨fun e => turn_fallen.trans ?_, fun e => (turn_fallen.1 e).elim b' fun ⟨_, e⟩ => c (e ▸ .inl rfl)⟩, fun e => ?_⟩
  · cases x <;> simp [Room.next, b, or_comm, eq_comm]
  by_cases e' : n < t.2.toward s
  · exact (i.2 e').imp fun j z => turn_log F .. ▸ slot_append z _
  rw [toward_turn] at e
  rcases news_aims (F := F) (g := g) (w := swapped s n dk y) (v := t.2) (x := x) s with z | ⟨b'', ek, r, me, fresh, k, tid, rfl⟩
  · omega
  rw [news_send, List.countP_cons_of_pos (by simp [aims]), trace, marks_aims] at e
  obtain ⟨h, z, -⟩ := coin_label t.2 b'' me
  have w : capsule g (swapped s n dk y) t.2 b'' ek me fresh k tid s = y := if_pos ⟨rfl, by
    rw [toward_eq]; refine List.countP_append.trans ?_; rw [trace, marks_aims, ← toward_eq]; omega⟩
  exact ⟨⟨h, me, fresh, k, tid⟩, (slot_placed (n := n) (j := ⟨h, me, fresh, k, tid⟩) (mt (b _).1 o.1) b' z (by omega)
    (by rw [w]; exact not_le.1 c')).trans (by rw [w])⟩
omit a
variable {B : Caller L kem} (b : ∀ i, Tame (.first L q m N) (B i))
include b
theorem found_wins : mean (pairsLaw L kem) (fun κ => mean (unif (Early L → Key)) fun f =>
    run Spot.law (booked F) (B (publics κ)) (start κ f, []) fun z => ∑' j, ind (∃ y, Found s n y j z.2)) ≤ wins F s n B true := by
  refine mean_mono _ fun κ _ => le_mean _ fun d _ => mean_mono _ fun f _ => le_mean _ fun _ _ => ?_
  rw [run_tsum]
  refine (ENNReal.tsum_le_tsum fun j => (redrawn (noDraw_booked F) (fun u => noDraw_probe F s n (κ s.1 s.2).2 (kem.encaps (publics κ s) u))
    j.cell (unif Key) _ _ _ (false, rekey (junk s κ d.2) (start κ f)) fun u t => ind (Took s n (kem.encaps (publics κ s) u) j t)).1 fun g =>
      mean_mono _ fun u _ => by simp only [ev_booked, ev_probe]; exact found_le F g (b _)).trans ?_
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [ENNReal.tsum_mul_left, ← run_tsum]
  refine mul_le_mul_right (run_mono (fun t => ?_) _) _
  rcases z : slot s n t.2.log with _ | ⟨y, j⟩
  · simp [Took, z]
  · rw [tsum_eq_single j fun j' i => ind_neg fun o => i (by cases z.symm.trans o.2; rfl)]; exact ind_mono (·.1)
theorem wins_beside : wins F s n B false ≤ mean (pairsLaw L kem) fun κ => mean (unif (Early L → Key)) fun f =>
    run Spot.law (booked F) (B (publics κ)) (start κ f, []) fun z => ∑' j, mean (unif Key) fun k => ind (Beside s n j k z.1.log) := by
  refine mean_mono _ fun κ _ => mean_le _ fun d _ => mean_mono _ fun f _ => ?_
  have sw {γ ι : Type} (P : PMF γ) (a : ι → γ → ℝ≥0∞) : mean P (fun f => ∑' x, a x f) = ∑' x, mean P (a x) := by
    simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
  refine le_trans (mean_mono _ fun k _ => ?_) (le_of_eq (?_ : mean (unif Key) (fun k => ∑' j, run Spot.law (booked F) (B (publics κ))
    (start κ f, []) fun z => ind (Beside s n j k z.1.log)) = _))
  · refine (mean_mono _ fun u _ => (run_le (noDraw_probe F s n _ _) (noDraw_probe F s n _ _) fun g => by
      simp only [ev_probe]; exact accepts_le F g (b _) ..).trans_eq (run_tsum ..)).trans ((sw ..).trans_le (ENNReal.tsum_le_tsum fun j => ?_))
    exact (redrawn (noDraw_booked F) (fun u => noDraw_probe F s n (κ s.1 s.2).2 ((kem.encaps (publics κ s) u).1, k)) j.cell (unif Key) _ _ _ _
      fun u t => ind (Took s n ((kem.encaps (publics κ s) u).1, k) j t)).2 fun g =>
        mean_mono _ fun u _ => by simp only [ev_booked, ev_probe]; exact took_le F g (b _)
  · rw [sw, run_tsum]; exact tsum_congr fun j => mean_comm ..
omit b
/-- **A guess at the secret of a hidden capsule** costs IND-CCA security at each slot, and one uniform key for all slots. -/
theorem _root_.Graupel.Reshare.Moves.Rare.capsules : Capsules := fun E L kem F B _ _ q m N o _ _ c => by
  have b := tame_first o c
  let S := (univ.filter fun s : Seat L => s.2.val < L.n s.1).biUnion fun s => (range (N s.1)).image (s, ·)
  have mem (σ : Seat L × ℕ) : σ ∈ S ↔ σ.1 ∈ univ.filter (fun s : Seat L => s.2.val < L.n s.1) ∧ σ.2 ∈ range (N σ.1.1) := by
    simp only [S, mem_biUnion, mem_image]
    exact ⟨fun ⟨_, a, _, b, e⟩ => e ▸ ⟨a, b⟩, fun ⟨a, b⟩ => ⟨_, a, _, b, rfl⟩⟩
  have top (s n v) : wins F s n B v ≠ ⊤ := mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
    mean_le_one _ fun _ => mean_ind_le_one ..
  have real : ENNReal.ofReal ((hidden F fun _ l => First l CapsuleGuess).chance B) ≤ ∑ σ ∈ S, wins F σ.1 σ.2 B true := by
    refine (hidden_eq ..).trans_le (le_trans ?_ (sum_le_sum fun σ _ => found_wins F b))
    simp only [← mean_sum, run_sum]
    refine mean_mono _ fun κ _ => mean_mono _ fun f _ => run_le (noDraw_booked F) (noDraw_booked F) fun g => ?_
    rw [ev_booked]
    refine walk_inv (fun ρ z => Sane κ (q + 128 * m) ρ z ∧ Framed (Room.first L q m N).cap ρ z.1) (fun ρ z i => ?_)
      (fun ρ x z o i => ⟨i.1.step F g o, i.2.step i.1.fallen o⟩) (b _) ⟨.start .., fun _ => (zero_add _).le, fun _ _ _ _ _ i => by simp [start, Vault.first] at i⟩
    by_cases p : First z.2 CapsuleGuess
    · obtain ⟨s, n, u, y, j, p⟩ := found_of_first i.1 i.2 p
      have : (s, n) ∈ S := by simp only [Room.first] at u; split at u <;> simp_all
      exact (ind_le_one _).trans (((ind_pos ⟨y, p⟩).ge.trans (ENNReal.le_tsum (f := fun j => ind (∃ y, Found s n y j z.2)) j)).trans
        (single_le_sum (f := fun σ : Seat L × ℕ => ∑' j, ind (∃ y, Found σ.1 σ.2 y j z.2)) (fun _ _ => zero_le) this))
    · exact (ind_neg p).trans_le zero_le
  have random : ∑ σ ∈ S, wins F σ.1 σ.2 B false ≤ (q + 128 * m : ℕ) / 2 ^ 256 := by
    refine (sum_le_sum fun σ _ => wins_beside F b).trans ?_
    simp only [← mean_sum, run_sum]
    refine mean_le _ fun κ _ => mean_le _ fun f _ => run_le_const (noDraw_booked F) fun g => ?_
    rw [ev_booked]
    refine walk_bound (Sane κ (q + 128 * m)) (fun ρ z i => (beside_sum S _).trans ?_) (fun ρ x z o i => i.step F g o) (b _) (.start ..)
    have := i.asked
    gcongr; omega
  have r₁ := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.2 fun σ _ => top _ _ _)).1 real
  have r₂ := ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)) random
  rw [ENNReal.toReal_sum fun σ _ => top _ _ _] at r₁ r₂
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at r₂
  refine r₁.trans (le_trans ?_ (add_le_add_right r₂ _))
  rw [slots, ← sum_finset_product' S _ _ mem (f := fun s n => |kem.cca ((toCca F s n).run B)|), ← sum_add_distrib]
  exact sum_le_sum fun σ _ => by rw [cca_eq]; linarith [le_abs_self ((wins F σ.1 σ.2 B true).toReal - (wins F σ.1 σ.2 B false).toReal)]
end Graupel.Reshare.Moves.Rare.Cca
