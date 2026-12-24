import MoulinMajority.Witness.Packed.Gate
import MoulinMajority.Witness.Packed.LoadDone
import MoulinMajority.Witness.Packed.WaveGoAll
import MoulinMajority.Witness.Runs.CorruptLate
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

section
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G)
  (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem metListC (d : Party G → ℕ) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalm g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalf g t S own no D₀ q₀ d n D' s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s'
  | [], D', s, _, _, hs => ⟨[], s, PathN.nil g _, by simpa using hs⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_halfC g t S own no D₀ q₀ d hdi hn hcalm hs hj hjD
    have hp₁ := PathN.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hs'⟩ := metListC d hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', PathN.append g hp₁ hp, ?_⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rw [e]; exact hs'

theorem metRoundsC (d : Party G → ℕ) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalm g t S own q₀ N) (w : World G)
    (b : Bool) : ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalf g t S own no D₀ q₀ d n ∅ s →
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s'
  | 0, n, s, _, hs => ⟨[], s, PathN.nil g _, hs⟩
  | k + 1, n, s, hk, hs => by
    obtain ⟨xs₁, s₁, hp₁, hs₁⟩ := metListC g t S own no D₀ q₀ d hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs
    have hs₁' := LHalf.nextC g t S own no D₀ q₀ (by simpa using hs₁)
    obtain ⟨xs, s', hp, hs'⟩ := metRoundsC d hdi hcalm w b k (n + 1) s₁ (by omega) hs₁'
    exact ⟨_ ++ xs, s', PathN.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega]⟩
end

variable {g : Oracles} {z : Play five} {key : KeyInfo} {T : Table five} {δ : Row → ℕ → Pair}

theorem enterAllK_met (t : Task five) (T : Table five) (δ : Row → ℕ → Pair) (Vw : ℕ → View five) (key : KeyInfo)
    (S : Finset (Party five)) (P : List (SessionId five × (Party five → OutputShares))) (n : ℕ) (κ : Party five → PrepResult five) :
    ∀ (l : List (Party five)) (s : State five), (enterAllK t T δ Vw key S P n κ l s).attemptsSpent = s.attemptsSpent
  | [], _ => rfl
  | _ :: l, _ => (enterAllK_met t T δ Vw key S P n κ l _).trans rfl

theorem loadsDoneMet (hk : KeyFive g five z key) {y₀ y z' : Play five} {x : Move five}
    (ha : AtLock g key z T δ y₀ y z' x) : ∃ (ys : List (Move five)) (s'' : State five),
    Witness.Path Task.plan g z' ys (z'.1, (s'', z'.2.2)) ∧ LoadedAt g z key T δ s'' ∧ s''.attemptsSpent = z.2.1.attemptsSpent := by
  have hdi : Set.InjOn (loadIdx z) (three : Set (Party five)) := fun i _ j _ h => by
    simp only [loadIdx] at h; exact Fin.ext (by omega)
  obtain ⟨xs, s', hp, hs'⟩ := metRoundsC g (ta key) three (loadOwn z key T δ) (loadNo z key T δ) (loadD₀ z key T δ)
    (loadQ z key T δ) (loadIdx z) hdi (loadCalm hk ha) z'.1 z'.2.2 2 0 z'.2.1 le_rfl (loadHalf0 ha)
  have hm : s'.attemptsSpent = z'.2.1.attemptsSpent := PathN.met g hp
  have hz' : z'.2.1.attemptsSpent = z.2.1.attemptsSpent := by rw [ha.state]; exact enterAllK_met _ _ _ _ _ _ _ _ _ _ _
  exact ⟨xs, s', hp.1, ⟨by simpa using hs', fun j hj => loadPool hk ha hj⟩, hm.trans hz'⟩

theorem loadsK_table : LoadsK Chain.table := by
  intro z key T δ y₀ y z' x hk hmet ha
  obtain ⟨ys, s'', hp, hload, hm⟩ := loadsDoneMet hk ha
  obtain ⟨ws, z''', hp', hs⟩ := wave_gated_at [] hk ha hload (gatedK hk ha) (by rw [hm, hmet]; decide)
  exact ⟨ys, ws, (z'.1, (s'', z'.2.2)), z''', hp, rfl, ready_of_loaded hk.2.1 hload _ _ fun j hj => tied_at_lock hk ha hj, hp', hs⟩
end MoulinMajority.Packed.Wit
