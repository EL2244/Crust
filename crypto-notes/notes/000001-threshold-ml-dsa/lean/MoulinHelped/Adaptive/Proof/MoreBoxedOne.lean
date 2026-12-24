import MoulinHelped.Adaptive.Proof.MoreTurn
import MoulinHelped.Adaptive.Static.Proof.Simulation.Lin
/-! # One attempt along the rounds of a session -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {σ e o : OutputShares}

variable {A M : Mat} {lev : ℕ → ℕ} {k m : ℕ} {b : Try} {x : Step} {row : Row} {req : List ℕ × Bytes} {σ' : OutputShares} {Rv : ℕ → Prop} {ta : Task G}

theorem hid_nonce {v : ℕ → Fq} (h1 : 1 ≤ lev k → imageOf A v = 0) (h3 : lev k < 3) : Hidden A lev (Pi.single (.nonce k) (ofQ v)) := by
  refine ⟨fun x a _ => Pi.single_eq_of_ne (a k) _, fun τ => ?_, fun τ => ?_⟩
  · by_cases e : τ = k
    · subst e; rw [Pi.single_eq_same]; exact ⟨fun _ => rfl, h1, fun q => absurd q h3.not_ge⟩
    · rw [Pi.single_eq_of_ne (by simpa using e)]; exact ⟨fun _ => rfl, fun _ => image_zero A, fun _ => rfl⟩
  · rw [Pi.single_eq_of_ne (by simp)]; exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem hid_noise {v : ℕ → Moulin.Fp} (h2 : 2 ≤ lev k → v 0 = 0) (h3 : lev k < 3) : Hidden A lev (Pi.single (.noise k) (ofP v)) := by
  refine ⟨fun x _ a => Pi.single_eq_of_ne (a k) _, fun τ => ?_, fun τ => ?_⟩
  · rw [Pi.single_eq_of_ne (by simp)]; exact ⟨fun _ => rfl, fun _ => image_zero A, fun _ => rfl⟩
  · by_cases e : τ = k
    · subst e; rw [Pi.single_eq_same]; exact ⟨h2, fun q => absurd q h3.not_ge⟩
    · rw [Pi.single_eq_of_ne (by simpa using e)]; exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem in_single {x : Output} {v : Vals} (h : ∀ k, ((room ta Rv x).1 ≤ k → (v k).1 = 0) ∧ ((room ta Rv x).2 ≤ k → (v k).2 = 0)) :
    Within ta Rv (Pi.single x v) := within_iff.2 fun x' k => by
  by_cases e : x' = x
  · subst e; rw [Pi.single_eq_same]; exact h k
  · rw [Pi.single_eq_of_ne e]; exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem in_nonce (ht : ta.attempts ≠ 0) (h : Rv k) (v : Both Fq) : Within ta Rv (Pi.single (.nonce k) (ofQ (flat v))) :=
  in_single fun i => ⟨fun _ => rfl, fun e => by
    have : 2816 ≤ i := by rwa [show room ta Rv (.nonce k) = (2816, 2816) from (if_neg ht).trans (if_pos h)] at e
    show flat v i = 0
    rw [flat, if_neg (by omega), nth, dif_neg (by omega)]⟩
theorem in_noise (ht : ta.attempts ≠ 0) (h : Rv k) (lt : m < 121) (v : Moulin.Fp) : Within ta Rv (Pi.single (.noise k) (ofP (Pi.single m v))) :=
  in_single fun i => ⟨fun e => by
    have : 121 ≤ i := by rwa [show room ta Rv (.noise k) = (121, 0) from (if_neg ht).trans (if_pos h)] at e
    exact Pi.single_eq_of_ne (by omega) _, fun _ => rfl⟩
/-- The level at which the calls before a step are answered. -/
def height : Step → ℕ | .w .. => 0 | .testValue _ => 1 | .accept _ => 2 | _ => 3
/-- The forms of the move of one call. -/
theorem one_cases (P : OutputShares → Prop) (h0 : P 0) (hw : height x = 0 → ∀ w, P (Pi.single (.nonce k) (ofQ (flat (0, w)))))
    (ht : height x = 1 → ∀ v, P (Pi.single (.noise k) (ofP (Pi.single 0 v))))
    (ha : height x = 2 → ∀ z, P (Pi.single (.nonce k) (ofQ (flat (z, -M.app z)))) ∧ ∀ n < 120,
      P (Pi.single (.nonce k) (ofQ (flat (z, -M.app z))) + Pi.single (.noise k) (ofP (Pi.single (1 + n) 1)))) :
    P (one g row M req σ k x b).1 := by
  obtain ⟨r, s, pk, T⟩ := b
  unfold one
  dsimp only
  split
  · split_ifs
    exacts [hw rfl _, h0]
  · rename_i c _ _ _ _
    cases c k
    exacts [h0, ht rfl _]
  · rename_i tv _ _ _ _ _ _
    cases tv k with
    | none => exact h0
    | some v =>
      simp only [Option.elim_some]
      split_ifs
      · rcases e : List.find? _ (List.range 120) with _ | n
        · simpa only [Option.elim_none, add_zero] using (ha rfl _).1
        · exact (ha rfl _).2 n (List.mem_range.1 (List.mem_of_find?_eq_some e))
      · exact h0
      · exact h0
  · exact h0
theorem one_hidden (h : lev k ≤ height x) : Hidden M lev (one g row M req σ k x b).1 := by
  refine one_cases _ .zero (fun e w => hid_nonce (by omega) (by omega)) (fun e v => hid_noise (by omega) (by omega)) fun e z => ?_
  have : Hidden M lev (Pi.single (.nonce k) (ofQ (flat (z, -M.app z)))) :=
    hid_nonce (fun _ => by rw [imageOf, @both_flat ⟨fun _ => False⟩, add_neg_cancel]) (by omega)
  exact ⟨this, fun n _ => this.add (hid_noise (fun _ => Pi.single_eq_of_ne (by omega) _) (by omega))⟩
theorem one_within (ht : ta.attempts ≠ 0) (h : Rv k) : Within ta Rv (one g row M req σ k x b).1 :=
  one_cases _ .zero (fun _ _ => in_nonce ht h _) (fun _ _ => in_noise ht h (by omega) _) fun _ _ =>
    ⟨in_nonce ht h _, fun _ lt => (in_nonce ht h _).add (in_noise ht h (by omega) _)⟩
theorem one_off (made : b.2.2.2.stage = .made) (h : k ∉ req.1 ∨ height x ≠ 0) : one g row M req σ k x b = (0, b) := by
  obtain ⟨r, s, pk, T⟩ := b
  unfold one
  dsimp only at made ⊢
  cases x <;> simp only [made]
  exact if_neg (h.resolve_right fun e => e rfl)
theorem one_congr {M' : Mat} {req' : List ℕ × Bytes} (hσ : height x = 0 → req' = req ∧ σ' (.nonce k) = σ (.nonce k)) (hM : height x = 2 → M' = M) :
    one g row M' req' σ' k x b = one g row M req σ k x b := by
  obtain ⟨r, s, pk, T⟩ := b
  cases x
  case w => obtain ⟨rfl, e⟩ := hσ rfl; unfold one; dsimp only; split <;> simp_all
  case accept => obtain rfl := hM rfl; unfold one; dsimp only; split <;> simp_all
  case testValue => unfold one; dsimp only; split <;> simp_all
  all_goals rfl
theorem one_idle (h : ¬ Names req.1 x k) : one g row M req σ k x b = (0, b) := by
  obtain ⟨r, s, pk, T⟩ := b
  unfold one
  dsimp only
  split <;> simp_all [Names]
theorem height_step (h : C.at d = 3 + m) (le : m ≤ 3) : height (stepOf g C d) = m := by
  unfold stepOf
  rw [h]
  interval_cases m <;> rfl
theorem at_upto (h : m < C.at d - 2) : C.at (d.upto (C.len + 3 + m)) = 3 + m := by
  have : Bad := ⟨fun _ => False⟩
  rw [add_assoc]; exact Crowd.at_upto (by omega)
theorem after_hidden (most : C.at d ≤ 6) {n : ℕ} (h : lev k ≤ n) (le : n ≤ m) (top : m ≤ C.at d - 2) :
    Hidden (mat g C.t) lev ((after g C d σ k b m).1 - (after g C d σ k b n).1) := by
  induction m, le using Nat.le_induction with
  | base => rw [sub_self]; exact .zero
  | succ m le ih =>
    simp only [after]
    rw [add_sub_right_comm]
    exact (ih (by omega)).add (one_hidden (by rw [height_step (at_upto (by omega)) (by omega)]; omega))
theorem after_within (ht : ta.attempts ≠ 0) (h : Rv k) : Within ta Rv (after g C d σ k b m).1 := by
  induction m with
  | zero => exact .zero
  | succ m ih => exact ih.add (one_within ht h)
theorem after_off (made : b.2.2.2.stage = .made) (h : k ∉ C.ts d) : after g C d σ k b m = (0, b) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [after, ih]; rw [one_off made (.inl h), add_zero]
theorem after_secret (h : σ' (.nonce k) = σ (.nonce k)) : after g C d σ' k b m = after g C d σ k b m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [after, ih]; rw [one_congr (fun _ => ⟨rfl, h⟩) fun _ => rfl]
theorem after_pre (p : d.Pre d') (u : C.Under d) (top : m ≤ C.at d - 2) : after g C d' σ k b m = after g C d σ k b m := by
  have : Bad := ⟨fun _ => False⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    have len := u.length
    simp only [after, ih (by omega)]
    rw [← Crowd.rep_pre p (k := 3) (by omega) (by omega), ← p.upto (by omega)]
theorem base_made (h : base C l k = some b) : b.2.2.2.stage = .made := by
  rw [base, tryAt_bare, Option.map_eq_some_iff] at h
  obtain ⟨_, -, rfl⟩ := h; rfl
theorem gain_off (h : k ∉ C.ts d) : gain g C d l σ k = 0 := by
  unfold gain
  rcases e : base C l k with _ | b
  · rfl
  · simp only [Option.elim_some, after_off (base_made e) h]
theorem gain_congr (hb : base C l' k = base C l k) (h : k ∈ C.ts d → σ' (.nonce k) = σ (.nonce k)) : gain g C d l' σ' k = gain g C d l σ k := by
  by_cases e : k ∈ C.ts d
  · simp only [gain, hb, after_secret (h e)]
  · rw [gain_off e, gain_off e]
theorem gain_hidden (most : C.at d ≤ 6) (h : lev k = 0) : Hidden (mat g C.t) lev (gain g C d l σ k) := by
  unfold gain
  rcases base C l k with _ | b
  · exact .zero
  · simpa only [after, sub_zero, Option.elim_some] using after_hidden (g := g) (σ := σ) (b := b) most h.le (Nat.zero_le _) le_rfl
theorem gain_pre (p : d.Pre d') (u : C.Under d) (most : C.at d' ≤ 6) (h : lev k ≤ C.at d - 2) :
    Hidden (mat g C.t) lev (gain g C d' l σ k - gain g C d l σ k) := by
  have : Bad := ⟨fun _ => False⟩
  have := Crowd.at_mono (C := C) p
  unfold gain
  rcases base C l k with _ | b
  · simpa using Hidden.zero
  · simp only [Option.elim_some]
    rw [← after_pre p u le_rfl]
    exact after_hidden most h (by omega) le_rfl
end MoulinHelped.Adaptive.More
