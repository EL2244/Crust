import MoulinMajority.Adaptive.Witness.WonPath
import MoulinMajority.Witness.NonzeroKeyBeside.Key
/-! # A key generation on a given key takes at most 36 moves for each honest party, on the static types -/
open Moulin.Engine
noncomputable section
namespace MoulinMajority.Witness.Short.Given
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof _root_.Common MoulinMajority.Witness.More MoulinMajority.Witness.Keyed
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {P : Move G → Prop}

section
variable (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G)
  (q₀ : Party G → PostCommit G (Option ReadyBatch))
theorem lateList (d : Party G → ℕ) (hP : Late g t S own q₀ P d) (hdi : Set.InjOn d S) {N n : ℕ} (hn : n < N) (hcalm : LCalmX g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ S ∧ j ∉ D') → LHalf g t S own no D₀ q₀ d n D' s → OldOrStored g t S own q₀ [] s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ xs.length = l.length ∧ LHalf g t S own no D₀ q₀ d n (D' ∪ l.toFinset) s' ∧ All P xs ∧
      OldOrStored g t S own q₀ [] s'
  | [], D', s, _, _, hs, hf => ⟨[], s, .nil _, rfl, by simpa using hs, nofun, hf⟩
  | j :: l, D', s, hnd, hl, hs, hf => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := late_halfX g t S own no D₀ q₀ d hdi hn hcalm hs hj hjD
    have hf₁ := half_stored g t S own no D₀ q₀ [] d hn hcalm hs hj hjD hfix hf
    have hp₁ := Path.single g (after_mem g w s b _ _ s₁ hfix)
    obtain ⟨xs, s', hp, hx, hs', sh, hf'⟩ := lateList d hP hdi hn hcalm w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁ hf₁
    refine ⟨_ ++ xs, s', Path.append g hp₁ hp, by simp [hx], ?_, (All.one (hP n j)).append sh, hf'⟩
    have e : D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset := by ext i; simp
    rwa [e]
theorem lateRounds (d : Party G → ℕ) (hP : Late g t S own q₀ P d) (hdi : Set.InjOn d S) {N : ℕ} (hcalm : LCalmX g t S own q₀ N)
    (w : World G) (b : Bool) : ∀ (k n : ℕ) (s : State G), n + k ≤ N → LHalf g t S own no D₀ q₀ d n ∅ s → OldOrStored g t S own q₀ [] s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ xs.length = k * #S ∧ LHalf g t S own no D₀ q₀ d (n + k) ∅ s' ∧ All P xs ∧
      OldOrStored g t S own q₀ [] s'
  | 0, n, s, _, hs, hf => ⟨[], s, .nil _, by simp, hs, nofun, hf⟩
  | k + 1, n, s, hk, hs, hf => by
    obtain ⟨xs₁, s₁, hp₁, hx₁, hs₁, sh₁, hf₁⟩ := lateList g t S own no D₀ q₀ d hP hdi (n := n) (by omega) hcalm w b
      (S.sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs hf
    obtain ⟨xs, s', hp, hx, hs', sh, hf'⟩ := lateRounds d hP hdi hcalm w b k (n + 1) s₁ (by omega)
      (LHalf.nextC g t S own no D₀ q₀ (by simpa using hs₁)) hf₁
    exact ⟨_ ++ xs, s', Path.append g hp₁ hp, by rw [List.length_append, hx₁, length_sort, hx]; ring,
      by rwa [show n + (k + 1) = n + 1 + k by omega], sh₁.append sh, hf'⟩
end

/-- The move starts no batch. -/
def NoBatch (x : Move G) : Prop := ∀ j S key K, x ≠ .start j (.batch S key K)
theorem key_long (hG : G.Ok) {ρ : ℕ} (t : Task G) (htm : t = .keygen ρ) (ht : t.Ok) (hne : (hon t).Nonempty)
    (hnb : #(hon t) ≤ G.maxRuns) (hR : 0 < G.maxKeys) (g : Oracles) {s : Pair} (hs : InRange s) (hb' : bits t.row s = (true, true)) :
    ∃ (xs : List (Move G)) (key : KeyInfo) (w : World G) (st : State G) (c : ℕ → Vals), Path Task.plan g Play.init xs (w, (st, false)) ∧
      xs.length ≤ 36 * #(hon t) ∧ All NoBatch xs ∧ key.committee = t.committee ∧ Common.image (g (Ora.a key.rho)) s = key.t ∧
      c 0 = keyAndGram t.row s ∧ (∀ j ∈ hon t, (j, key, curve t.f c (G.point j)) ∈ st.stored) ∧ ∀ x ∈ st.stored, x.2.2 = curve t.f c (G.point x.1) := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  have hF := planned G hG t ht hk
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T₀, a₀, l₀, hT₀⟩ := exists_totalsC shifts hG t ht hn hF δ fun n => if n < t.plan.signs then sgKey s n else 0
  obtain ⟨T, hT, same, -, d, hsg⟩ := exists_seen shifts hG t htm ht hF δ T₀ a₀ (sgKey s) fun n h => by
    rw [hT₀ n (by omega), if_pos (by omega)]
  have hlate (i j) : T i j .online = 0 := (same i j .online nofun nofun).trans (l₀ i j)
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) := bad_congr d (not_bad_of t ht _
    (fun n h => by rw [hT₀ n (by omega), if_pos h]; exact sgKey_ne n) fun c hc => by rw [hT₀ _ (by omega), if_neg (by omega)])
  set r := firstReplies t with hr
  have haud : #(r 2).audited = t.attempts ∧ (r 2).audited ⊆ range (2 * t.attempts) := by rw [htr]; exact ⟨rfl, empty_subset _⟩
  obtain ⟨N, κ, hN, h30, hd, hmin⟩ := first_new planned hG t ht hn T δ r haud hb
    (program_sure_key t ρ htm _ hsg)
  have hcalm := calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1)
    (fun n hn' j hj => hmin n hn' j (mem_sdiff.1 hj).1)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i, hi⟩ := hne
  let own (j : Party G) : OutputShares := (entryAt t T δ r [] n j κ).out + Pi.single .wideMask 0
  have hown : ∀ j, own j = κ.out j (own' t T δ j) + Pi.single .pad (padOver j t.parties (own' t T δ j).streams .online) := fun j => by
    simp only [own, entryAt, own_ge_twoC t T δ r hT hN j, passed_zero (P := []) (by simp), Pi.zero_apply, add_zero,
      Pi.single_zero]
  have hz : KeyKeep t own s := key_out (i := i) hG htm ht (agree_ownOf t T (dithOf t δ))
    (replies_true t (own' t T δ) r fun _ => haud) (hd i (mem_sdiff.1 hi).1) hs hb' hsg
    (sum_eq_zero fun j _ => padOver_late j _ _ fun i => ⟨hlate j i, hlate i j⟩) fun j _ => hown j
  obtain ⟨hnf, key, hhome, hT0, hst, hrep⟩ := key_stored g t (hon t) own (D t T δ r (n + 1)) hG ht hk ⟨i, hi⟩ hs hz
  obtain ⟨c, hc0, hc⟩ := key_shared g t (hon t) own (D t T δ r (n + 1)) hG ht hk hs hz
  have hlc := lcalm_keyX t g _ sdiff_subset (hon_union _) own (D t T δ r (n + 1)) 5
    fun m hm j _ => fly_of_nofail t g _ _ _ hm j (hnf m hm j)
  subst htm
  have hen := enters_listG g ρ T δ r n (fun _ => κ) (fun _ => 0) (fun _ => Witness.wide_zero g)
    ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)) GameState.init.2
  obtain ⟨xs, w, hp₁, hx, sh₁⟩ := early (P := NoBatch) g (.keygen ρ) T δ r hδ (fun _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ => nofun) ht ⟨i, hi⟩ hN
    hcalm (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1) _ (fun j _ => rfl) hnb hR (firstReplies_nonce _) hen
  obtain ⟨zs, st, hp, hz, hst', sh₂, hf⟩ := lateRounds (P := NoBatch) g (.keygen ρ) (hon (.keygen ρ)) own (fun _ => 0) (D (.keygen ρ) T δ r (n + 1))
    (keyQ (.keygen ρ) (D (.keygen ρ) T δ r (n + 1))) (fun j => ((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).idxOf j)
    (fun _ _ _ _ _ _ => nofun) (fun i hi j hj h => (List.idxOf_inj ((mem_sort _).2 hi)).1 h) hlc w false 5 0 _ le_rfl
    (lhalf_zeroG g ρ _ own _ { GameState.init.2 with runs := GameState.init.2.runs ++ (((hon (Task.keygen ρ : Task G)).sort (· ≤ ·)).map fun j =>
      keyRun0 (.keygen ρ) (D (.keygen ρ) T δ r (n + 1)) (own j) j) } (List.nil_append _))
    (fun x hx => absurd hx List.not_mem_nil)
  refine ⟨xs ++ zs, key, w, st, c, Path.append g hp₁ hp, ?_, sh₁.append sh₂, hhome, hT0, hc0, fun j hj => ?_, fun x hx => ?_⟩
  · rw [List.length_append, hx, hz, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨sh, hm⟩ := hst j
    have := hst'.recs j hj 4 (by simp) key _ hm
    rwa [store_share g _ _ _ _ hm, hc j (mem_sdiff.1 hj).1] at this
  · obtain h | ⟨hx1, m, sh, hm, e⟩ := hf x hx
    · exact absurd h List.not_mem_nil
    · rw [e, store_share g _ _ _ _ hm, hc _ (mem_sdiff.1 hx1).1]
end MoulinMajority.Witness.Short.Given
