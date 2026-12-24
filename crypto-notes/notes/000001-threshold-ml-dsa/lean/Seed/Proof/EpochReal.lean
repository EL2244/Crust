import Seed.Proof.EpochRealForge
import Seed.Proof.EpochRealSteady
import Seed.Proof.EpochRealFresh
import Seed.Proof.EpochRealTerms
import Seed.Proof.KeysSim
import Seed.Proof.KeysOpen
import Seed.Proof.SigHashes
import Seed.Proof.Timelock
/-! # An epoch from end to end, over the real layers -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim
variable {w : World} {c : Phase.Real.Code w.keys.keys w.Dg} {N B B' L : ℕ} {ε η η' γ : ℝ}

theorem play_same {α} {p q : KeysOpen.Adversary w.keys w.Dg w.Sd w.Cn w.Lb α} (h : p.Same q) (E) :
    KeysOpen.play w.kem p E = KeysOpen.play w.kem q E := by
  simp only [KeysOpen.play, chance, h _]
theorem simulated_same {α} {p q : KeysOpen.Adversary w.keys w.Dg w.Sd w.Cn w.Lb α} (h : p.Same q) (D) :
    KeysOpen.simulated w.kem c p D = KeysOpen.simulated w.kem c q D := by
  have e : ∀ x e, (KeysOpen.down w.kem x c e p).Same (KeysOpen.down w.kem x c e q) := fun _ _ => (h.serve _ _).map _
  refine congrArg (· / _) (sum_congr rfl fun y _ => ?_)
  simp only [Frame.play, chance, e y.1 y.2 _]

theorem calls_eq {Q α : Type} {A : Q → Type} {o o' : Q → Bool} {p : Prog Q A α} {n : ℕ} (h : p.Calls o n)
    (e : ∀ x, o' x = o x) : p.Calls o' n := funext e ▸ h
theorem grown {x y : ℝ} (h : |x| ≤ y) : |x / (1 - Frame.noKey)| ≤ y / (1 - 0.9 / 2 ^ 83) := by
  have : Frame.noKey ≤ 0.9 / 2 ^ 83 := keyLikely
  rw [abs_div, abs_of_pos (show 0 < 1 - Frame.noKey by linarith [show (0.9 : ℝ) / 2 ^ 83 < 1 by norm_num])]
  exact div_le_div₀ ((abs_nonneg _).trans h) h (by norm_num) (by linarith)
variable (w) in
theorem claim : w.Claim := by
  have hO : KeysOpen.Claim w.Lb w.keys w.Dg w.kem := by apply KeysOpen.claim
  have hK : ∀ x : w.Fixed, (sim x).Claim w.Lb := fun _ => by apply Frame.claim
  rintro N B B' L ε η η' γ c hw 𝒜 ⟨q, a, a', g, n, l, m, l', h, v⟩ ⟨hq, ha, ha', hg, hn, hl, hm, hl', hh, hv⟩
  simp only [Option.any_some] at hq ha ha' hg hn hl hm hl' hh hv
  let split := Session.Frame.split (Pr := w.Pr) N B η l
  let split' := Phase.Game.split N B' η' l' a'
  let keys seeds := split' + keysTerm c N q γ 𝒜 a' seeds
  let seed real own := seedTerm c N q γ 𝒜 L a real own
  let hop seeds := keys seeds + 3 * (split + seed true (!seeds)) + seed false (!seeds) + n / Fintype.card w.K +
    m / Fintype.card Zp ^ w.p.a
  let ℬ := toKey c 𝒜
  let k := w.keys.kem
  have hs : 𝒜.Calls asks g := calls_eq hg fun x => by
    rcases x with ((_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> rfl
  have op := fun s => have e := open_calls hw 𝒜 hq s ha' hl'
    hO N B' η' γ c hw.keys hw.spread _ (toOpen s 𝒜) ((3 * N + 1) * q) a' l' (calls_eq e.1 fun x => by cases x <;> rfl)
      (calls_eq e.2.1 fun x => by rcases x with _ | ((_ | _ | _ | _) | _ | _ | _ | _) | _ <;> rfl)
      (calls_eq e.2.2 fun x => by rcases x with _ | (_ | _ | _ | _ | _) | _ <;> rfl)
  have fo : ∀ s, forge s 𝒜 ≤ _ := fun s => sum_le_sum fun π _ => Sig.hashes w.core w.digest (toEuf s π 𝒜)
  have hv' := toKey_calls (c := c) hw hK 𝒜 (· matches .verdict ..) rfl (calls_eq hv fun x => by
    rcases x with _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> rfl)
  have un := fun o => untrue_le (c := c) hw 𝒜 hq ha hl o
  have lo : ∀ s, KeysOpen.play w.kem (toOpen s 𝒜) (fun _ _ σ => KeysOpen.Loose σ) ≤ split + seed true (!s) :=
    fun s => ((play_same (open_same s 𝒜) _).trans_le (loose_le hw _ 𝒜)).trans (un _)
  have near : ∀ s (D : Bool × Bool → Bool → Prop),
      |KeysOpen.play w.kem (toOpen s 𝒜) (fun a d _ => D a d.2.2.1) - xMean c true (!s) 𝒜 D| ≤
        split' + KeysOpen.added w.kem c N ((3 * N + 1) * q) a' γ (toOpen s 𝒜) + 2 * (split + seed true (!s)) :=
    fun s D => by
      have h1 := abs_le.1 ((op s).2.2 D)
      have h2 := abs_le.1 ((drift_close (c := c) hw (!s) 𝒜 D).trans (un _))
      rw [← simulated_same (open_same s 𝒜)] at h2
      exact abs_le.2 ⟨by linarith [lo s], by linarith [lo s]⟩
  have far : ∀ s (D : Bool → Bool → Prop),
      |play s 𝒜 (fun b e _ => D b e.2.2.1) - xMean c false false 𝒜 fun o β => D o.1 β| ≤ hop s := fun s D => by
    have h1 := abs_le.1 ((forge_close hw s 𝒜 D).trans (fo s))
    have h2 := abs_le.1 (near s fun o β => D o.1 β)
    have h3 := abs_le.1 (hidden_close (c := c) hw 𝒜 hq ha hl hn hm (!s) fun o β => D o.1 β)
    have h4 : xMean c false (!s) 𝒜 (fun o β => D o.1 β) = xMean c false false 𝒜 fun o β => D o.1 β := by
      cases s
      · exact own_same 𝒜 _
      · rfl
    rw [h4] at h3
    simp only [hop, keys, keysTerm, seed, split] at h1 h2 h3 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨⟨fun s π => toEuf_calls hw.most hw.one s π ha', fun s => (op s).1.1, fun own => ⟨toKem_rounds hw 𝒜 ha own
    (fun y hy => by
      rcases y with y | _ | _ | _ | _ <;> first | (cases y <;> first | exact ⟨_, _, rfl⟩ | cases hy) | (cases hy)),
    toKem_all hw 𝒜 hq own⟩, signing_calls hw 𝒜 hs, hv'⟩, ?_, ?_, ?_⟩
  · have h1 := abs_le.1 (far true (· = ·))
    have h2 := abs_le.1 (key_close (c := c) hw hK 𝒜 hl' ha')
    have h3 := Timelock.hidden k ℬ h v (toKey_calls hw hK 𝒜 _ rfl (calls_eq hh fun x => by
      rcases x with _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) <;> rfl)) (calls_eq hv' fun x => by cases x <;> rfl)
    have h4 := abs_le.1 (grown h3)
    change _ ≤ hop true + split' + _
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 := abs_le.1 (far true fun b _ => b)
    have h2 := abs_le.1 (far false fun b _ => b)
    change _ ≤ hop true + hop false
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 := forge_root hw true 𝒜
    have h0 := fo true
    have h2 := (op true).2.1
    have h3 := abs_le.1 (near true fun o _ => o.2 = true)
    have h4 := note_le (c := c) hw 𝒜 hq ha
    have h5 : 0 ≤ forge true 𝒜 := (abs_nonneg _).trans (forge_close hw true 𝒜 fun _ _ => True)
    have h6 := lo true
    change _ ≤ 2 * keys true + 3 * split + 4 * seed true false
    simp only [keys, keysTerm, seed, split, Bool.not_true] at h2 h3 h4 h6 ⊢
    linarith
end Seed.EpochReal.World
