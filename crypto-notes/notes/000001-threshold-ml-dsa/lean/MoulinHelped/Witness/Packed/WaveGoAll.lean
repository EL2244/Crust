import MoulinHelped.Witness.Packed.LoadRun
import MoulinHelped.Witness.Packed.WaveGoEnds
import MoulinHelped.Witness.Packed.WavePlan
import MoulinHelped.Witness.Runs.RestWave
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {z : Play five} {key : KeyInfo} {T : Table five} {δ : Row → ℕ → Pair}

abbrev loadDone (g : Oracles) (z : Play five) (key : KeyInfo) (T : Table five) (δ : Row → ℕ → Pair) : Transcript five :=
  Dl g (ta key) three (loadOwn z key T δ) (loadD₀ z key T δ) (loadQ z key T δ) 2

theorem loadDone_t (g : Oracles) (hhome : key.committee = 0) : (loadDone g z key T δ).task = ta key := by
  rw [Dl_t]
  exact (Transcript.after_t _).trans (tk_after hhome)

theorem wave_gated_at (m : Bytes) {y₀ y z' : Play five} {x : Move five} {s'' : State five}
    (hk : KeyFive Chain.table five z key) (ha : AtLock Chain.table key z T δ y₀ y z' x)
    (hl : LoadedAt Chain.table z key T δ s'') (hg : GatedK z key T δ) (hmet : s''.attemptsSpent + 3 ≤ five.maxAttempts) :
    ∃ (ws : List (Move five)) (z''' : Play five),
      Witness.Path Task.plan Chain.table (z'.1, (s'', z'.2.2)) ws z''' ∧ SignedAt (tk key) key z''' := by
  set g := Chain.table
  have hhome : key.committee = 0 := hk.2.1
  have hD : (loadDone g z key T δ).task = ta key := loadDone_t g hhome
  choose! d hd using hl.2
  let p : Party five → ReadyBatch := fun j => ⟨key, g (Ora.a key.rho), d j, loadImage g z key T δ⟩
  let rk : Party five → OutputShares := fun j => update (loadOwn z key T δ j) .part (depositShare (loadD₀ z key T δ).task j (p j) (loadOwn z key T δ j))
  let own' : Party five → ℕ × OutputShares := fun j => (loadNo z key T δ j, rk j)
  have hfly : ∀ j ∈ three, ∀ n < 2, ∃ f k, lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) n j = .send f k := by
    intro j hj n hn
    obtain ⟨A, hone⟩ := loadOne hk ha
    obtain ⟨c, k, -, -, h1, -⟩ := hone j hj
    obtain ⟨F, K, hFK, -⟩ := loadQ_fly (z := z) (key := key) (T := T) (δ := δ) j
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact ⟨F, K, by rw [lq_zero, hFK]⟩
    · exact ⟨_, _, h1⟩
  have hload : ∀ j ∈ three, LoadsAt s'' (loadIdx z) own' p (loadDone g z key T δ) j := by
    intro j hj
    have hr := hl.1.runs j hj
    rw [if_neg (notMem_empty j)] at hr
    obtain ⟨hseat, -, hdg⟩ := lrun_seat g (ta key) three (loadOwn z key T δ) (loadNo z key T δ) (loadD₀ z key T δ)
      (loadQ z key T δ) 2 j
    refine ⟨_, hr, hseat, hdg, lrun_ready (hfly j hj) (hd j hj), ?_⟩
    show (settleRun _ (lq g (ta key) three (loadOwn z key T δ) (loadQ z key T δ) 2 j)).result = _
    rw [hd j hj]; rfl
  have himg : ∀ j, ∀ τ ∈ [0], (p j).image τ ≠ none := by
    intro j τ hτ
    obtain rfl := List.mem_singleton.1 hτ
    show loadImage g z key T δ 0 ≠ none
    unfold loadImage
    intro h
    rw [Option.map_eq_none_iff] at h
    exact absurd hg.1 (by rw [h]; simp)
  have hinj : Function.Injective (loadIdx z) := fun i j h => Fin.ext (by simpa [loadIdx] using h)
  obtain ⟨xs, s', hp, -, htg, hwv, -, -, htag, hent, -, hruns⟩ := waves_list g (loadIdx z) hinj own' p
    (loadDone g z key T δ) [0] m ⟨by simp, by simp⟩ himg z'.1 z'.2.2 [s0, s1, s2] s'' (by decide)
    (fun j hj => hload j (by simp [s0, s1, s2] at hj; rcases hj with rfl | rfl | rfl <;> decide))
    (by simpa using hmet)
  obtain ⟨X, C, hX, hC, h0, hhot⟩ := hg.2
  have hf : (loadDone g z key T δ).task.f = 1 := by rw [hD]; exact ta_f hhome
  have hold : (loadDone g z key T δ).task.parties = three := by rw [hD]; rfl
  have hgo : ∀ j ∈ (loadDone g z key T δ).task.parties, WaveGoG g rk p (loadDone g z key T δ) [0] m j := by
    intro j _
    exact wave_fits (loadDone g z key T δ).task (loadDone g z key T δ).task.parties rk p
      (fun j => muAt g (p j) m) m (fun _ => rfl) subset_rfl (by rw [hold]; exact five_point_inj)
      (fun a _ => five_point_le a) (by rw [hf, hold]; exact three_card) (A := g (Ora.a key.rho)) (fun _ => rfl)
      (fun j hj => by rw [hf]; simp only [rk]; rw [update_of_ne (by intro h; cases h)]; exact hX j (by rwa [hold] at hj))
      (fun j hj => by rw [hf]; simp only [rk]; rw [update_of_ne (by intro h; cases h)]; exact hC j (by rwa [hold] at hj))
      h0 hhot (waveQG g p (loadDone g z key T δ) [0] m) (fun _ => rfl) j
  obtain ⟨ys, z''', hp', hsix, htg', hwv', -, -, hw⟩ := wave_endsG g rk (loadNo z key T δ) p
    (loadDone g z key T δ) [0] m hgo (z'.1, (s', z'.2.2)) s''.runs.length
    (fun j hj => by
      rw [hold] at hj
      have hk3 : j.val < [s0, s1, s2].length := by simp [three] at hj; simpa using hj
      obtain ⟨a, h1, h2, h3, h4⟩ := hruns j.val hk3
      have e : [s0, s1, s2][j.val] = j := Option.some.inj ((List.getElem?_eq_getElem hk3).symm.trans (three_list hj))
      rw [e] at h1 h3 h4
      exact ⟨a, h1, h2, h3, h4⟩)
    (fun j hj => htag j (mem_three_list (by rwa [hold] at hj)) hj)
  refine ⟨xs ++ ys, z''', Path.append g hp hp', ⟨_, hwv' _ (hent s0 (by simp)), rfl, ?_, fun j hj => ?_, fun j hj => ?_⟩⟩
  · show (loadDone g z key T δ).task = (tk key).afterCommit
    rw [hD, tk_after hhome]
  · have hkeep : (loadDone g z key T δ).task.signers = three := by
      rw [hD]; show ({j ∈ three | five.point j ∈ ({1, 2, 3} : Finset ℕ)} : Finset (Party five)) = three; decide
    rw [show (waveDg (loadDone g z key T δ) [0] m).task = (loadDone g z key T δ).task from rfl, hkeep] at hj
    exact .inl ⟨_, htg' _ (htag j (mem_three_list (mem_sdiff.1 hj).1) (by rw [hold]; exact (mem_sdiff.1 hj).1)), rfl, rfl⟩
  · rw [tk_holders hhome] at hj
    obtain ⟨a, ha', h1, h2, h3, h4⟩ := hsix j (by rw [hold]; exact (mem_sdiff.1 hj).1)
    refine ⟨a, ha', h1, h2, h3, h4, ((tied_at_lock hk ha (mem_sdiff.1 hj).1).world hw.symm).mono ?_⟩
    exact ((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)

end MoulinHelped.Packed.Wit
