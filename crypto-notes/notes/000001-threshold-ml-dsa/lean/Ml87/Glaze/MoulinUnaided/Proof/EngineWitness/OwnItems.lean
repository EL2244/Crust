import Ml87.Glaze.Moulin.Proof.Engine.SoundGood
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.OwnNum
-- A copy of `MoulinUnaided.Proof.EngineWitness.OwnItems`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Mine
open Classical Finset
open Moulin.Engine.Sound (cong_upload in_pos)
variable {G : Setup} {N : ℕ} {x y x' y' : O} {D : Scene G} {j : Party G} {τ : Tape G} {γ : O}
attribute [local irreducible] cen pos upload onCo strand low Moulin.Engine.fold lift uncell poly

abbrev keys (τ : Tape G) (j : Party G) : Keys := ⟨τ.w .sk, τ.w .uk, fun e => τ.w (.rk j e)⟩
theorem cong_by (h : Cong N x' y') (e : x - y = x' - y') : Cong N x y := by unfold Cong at *; rwa [e]
theorem cen_of_cong (h : Cong N x y) (hy : 2 * size y < N) : cen N x = y := by rw [cen_congr h, cen_self hy]
theorem pos_zero (N : ℕ) : pos N 0 = 0 := ext_co fun i _ => by rw [co_pos_eq, co_zero, Int.zero_emod]
theorem size_mul_small {a b : ℕ} (hx : size x ≤ a) (hy : size y ≤ b) : size (x * y) ≤ 16384 * a * b :=
  (size_mul_le x y).trans (Nat.mul_le_mul ((len1_le x).trans (Nat.mul_le_mul_left _ hx)) hy)
variable (h : τ.Sized j)
include h
theorem part_rk (i : Party G) (e : Fin 6) : (keys τ j).part j (.rk i e) = τ.x.w (.rk i e) := by
  by_cases hi : i = j
  · subst hi; exact if_pos rfl
  · exact (if_neg hi).trans (h.apart i hi e).1.symm
theorem size_phase (k : Fin 176) : size (D.phase τ.x k) ≤ 9 * 2 ^ 48 := by
  have h1 := h.nz k
  have h2 := size_cen (N := π0) (by norm_num) (pos Q (D.s.a k * τ.x.w .sk + τ.x.nz k))
  have h3 := size_sub_le (τ.x.nz k) (cen π0 (pos Q (D.s.a k * τ.x.w .sk + τ.x.nz k)))
  rw [reach_nz] at h1
  simp only [π0] at h2 h3
  unfold Scene.phase
  simp only [π0]
  omega
theorem size_os (r : Fin 1) : size (τ.os r) ≤ 16384 * 48 * 48 :=
  size_mul_small (h.w .sk).2 (h.w .sk).2
theorem size_on (r : Fin 1) : size (τ.on r) ≤ 16384 * 48 * 48 + 16384 * 48 * 48 :=
  (size_add_le _ _).trans (Nat.add_le_add (size_mul_small (h.keys r).2 (h.w .sk).2) (size_mul_small (h.keys r).1 (h.w .uk).2))

omit h in
theorem cong_slot {i : ℕ} {s : Slot G} (hs : D.Has i s) (w : Moulin.Engine.Part G → O) (hsk : w .sk = τ.x.w .sk) (huk : w .uk = τ.x.w .uk)
    (hrk : ∀ i e, w (.rk i e) = τ.x.w (.rk i e)) :
    Cong (match (generalizing := false) s with | .e0 _ | .e1 _ => QK | .e2 .. | .e3 _ => Q0 | _ => Q) (shownSide (τ.sent D j γ) s + D.secret w s) (τ.v D s) := by
  rcases s with (k | _ | _ | r | r | ⟨i, e⟩ | ⟨i, e⟩ | g)
  · have e : τ.sent D j γ (.ct k) = upload (D.s.a k * τ.x.w .sk + τ.x.nz k + 0) := if_pos hs.2
    refine cong_by (cong_upload (D.s.a k * τ.x.w .sk + τ.x.nz k)) ?_
    simp only [shownSide, Scene.secret, Tape.v, Scene.phase, e, hsk, add_zero]; ring
  · exact Sound.cong_of_eq (by simp only [shownSide, Scene.secret, Tape.v, hsk, zero_add])
  · exact Sound.cong_of_eq (by simp only [shownSide, Scene.secret, Tape.v, huk, zero_add])
  · refine cong_by (cong_pos QK (D.s.ka r * τ.x.w .sk + τ.x.e0 r + 0)) ?_
    show pos QK (_ + 0) + -(D.s.ka r * w .sk) - τ.x.e0 r = _
    rw [hsk]; ring
  · refine cong_by (cong_pos QK (Γ • (τ.x.w .sk) - D.s.ka r * τ.x.w .uk + τ.x.e1 r + 0)) ?_
    show pos QK (_ + 0) + -(Γ • (w .sk) - D.s.ka r * w .uk) - τ.x.e1 r = _
    rw [hsk, huk]; ring
  · exact Sound.cong_of_eq (by simp only [shownSide, Scene.secret, Tape.v, hrk, zero_add])
  · refine cong_by (cong_pos Q0 (D.plain τ.x.w (.ua i e) + τ.x.e (.ua i e) + 0)) ?_
    have e' : D.plain w (.ua i e) = D.plain τ.x.w (.ua i e) := by simp only [Scene.plain, hrk]
    show pos Q0 (_ + 0) + -D.plain w (.ua i e) - τ.x.e (.ua i e) = _
    rw [e']; ring
  · refine cong_by (cong_pos Q0 (D.plain τ.x.w (.ub g) + τ.x.e (.ub g) + 0)) ?_
    have e' : D.plain w (.ub g) = D.plain τ.x.w (.ub g) := by simp only [Scene.plain, hrk, hsk, huk]
    show pos Q0 (_ + 0) + -D.plain w (.ub g) - τ.x.e (.ub g) = _
    rw [e']; ring
theorem size_v (s : Slot G) : size (τ.v D s) ≤ match s with | .ph _ => 9 * 2 ^ 48 | _ => 48 := by
  rcases s with (k | _ | _ | r | r | ⟨i, e⟩ | ⟨i, e⟩ | g)
  exacts [size_phase h k, (h.w _).2, (h.w _).2, (h.keys r).1, (h.keys r).2, (h.w _).2, (h.e _).2, (h.e _).2]
theorem small_v (s : Slot G) : 2 * size (τ.v D s) < Q0 := by
  have := size_v (D := D) h s
  have h1 : size (τ.v D s) ≤ 9 * 2 ^ 48 := by
    rcases s with (k | _ | _ | r | r | ⟨i, e⟩ | ⟨i, e⟩ | g) <;> dsimp only at this <;> omega
  simp only [Q0, π0, π1, π2]
  omega
theorem read_eq {i : ℕ} {s : Slot G} (hs : D.Has i s) : read D j (τ.sent D j γ) (keys τ j) s = τ.v D s := by
  refine cen_of_cong (cong_slot hs ((keys τ j).part j) rfl rfl (part_rk h)) ((small_v h s).trans_le ?_)
  have hQ : Q0 ≤ Q := Nat.le_of_dvd (by norm_num) Q0_dvd_Q
  have hK : Q0 ≤ QK := Nat.le_of_dvd (by norm_num) Q0_dvd_QK
  cases s <;> dsimp only
  exacts [hQ, hQ, hQ, hK, hK, hQ, le_rfl, le_rfl]
theorem item1 : Item1 D j (τ.sent D j γ) (keys τ j) := by
  refine ⟨fun p => ?_, fun i s hs => (read_eq h hs).symm ▸ size_v h s⟩
  rcases p with (_ | _ | _ | ⟨i, e⟩ | g | r)
  · exact (h.w .sk).2
  · exact (h.w .uk).2
  · exact Sound.size_zero.trans_le (Nat.zero_le _)
  · exact (part_rk h i e).symm ▸ (h.w _).2
  · exact Sound.size_zero.trans_le (Nat.zero_le _)
  · exact Sound.size_zero.trans_le (Nat.zero_le _)

theorem size_lk (r : Fin 1) : size (τ.w (.lk r)) ≤ 53 * 2 ^ 37 := by
  have h1 := h.ga 0 r; have h2 := size_os h r; have h3 := size_sub_le (τ.ga 0 r) (τ.os r)
  rw [reach_lk] at h1
  show size (τ.ga 0 r - τ.os r) ≤ _
  omega
omit h in
theorem cut_split (k : ℕ) (x : O) : ∃ c, 2 * size c ≤ 2 ^ k ∧ Cong QK (cut k x) (x + c) :=
  ⟨cut k x - pos QK x, size_cut k x, cong_by (cong_pos QK x) (by ring)⟩
theorem gap_eq (r : Fin 1) : ∃ c, 2 * size c ≤ 2 ^ 41 ∧ size (τ.ga 1 r - τ.on r + c) ≤ 53 * 2 ^ 37 ∧
    gap D (τ.sent D j γ) (keys τ j) r = Γ • τ.w (.lk r) + (τ.ga 1 r - τ.on r + c) := by
  obtain ⟨c, hc, e⟩ := cut_split 41 (D.plain τ.w (.ko r) + τ.ga 1 r - τ.on r + τ.pad)
  have hf : size (τ.ga 1 r - τ.on r + c) ≤ 53 * 2 ^ 37 := by
    have h1 := h.ga 1 r; have h2 := size_on h r; have h3 := size_sub_le (τ.ga 1 r) (τ.on r)
    have h4 := size_add_le (τ.ga 1 r - τ.on r) c
    rw [reach_lk] at h1
    omega
  refine ⟨c, hc, hf, cen_of_cong (cong_by e ?_) ?_⟩
  · show cut 41 (D.plain τ.w (.ko r) + τ.ga 1 r - τ.on r + τ.pad) - τ.pad - _ - _ - _ = _
    simp only [Scene.plain]; ring
  · have h1 := size_add_le (Γ • τ.w (.lk r)) (τ.ga 1 r - τ.on r + c)
    have h2 := Nat.mul_le_mul_left (29 * 2 ^ 54) (size_lk h r)
    rw [size_smul, show Γ.natAbs = 29 * 2 ^ 54 by decide] at h1
    simp only [QK, π0, π1, π2]
    omega
theorem lk_eq (r : Fin 1) : lk D (τ.sent D j γ) (keys τ j) r = τ.w (.lk r) := by
  obtain ⟨c, -, hf, e⟩ := gap_eq (D := D) (γ := γ) h r
  rw [lk, e]
  refine rounded_add _ _ ?_
  simp only [Γ]
  omega
theorem item2 : Item2 D (τ.sent D j γ) (keys τ j) := fun r => by
  obtain ⟨c, -, hf, e⟩ := gap_eq (D := D) (γ := γ) h r
  rw [lk_eq h, e, add_sub_cancel_left]
  exact ⟨size_lk h r, hf⟩

theorem item4 : Item4 D (τ.sent D j γ) (keys τ j) := fun l => by
  have key (d : ℕ) (hd : d < 8) : co (cen Q (nth (fun c => τ.sent D j γ (.line (.cl c)) -
      D.Ξ c 0 0 (keys τ j).sk (lk D (τ.sent D j γ) (keys τ j))) (12 + 8 * l + d))) 0 = co (nth τ.x.gm (12 + 8 * l + d)) 0 := by
    have hl : 12 + 8 * l.val + d < 36 := by omega
    have hc : ¬ (⟨_, hl⟩ : Fin 36).val < 12 := by dsimp only; omega
    have hb := (h.ln l).1 d hd
    rw [nth, dif_pos hl] at hb ⊢
    rw [nth, dif_pos hl, funext (lk_eq h)]
    have e : Cong Q (τ.sent D j γ (.line (.cl ⟨_, hl⟩)) - D.Ξ ⟨_, hl⟩ 0 0 (keys τ j).sk fun r => τ.w (.lk r))
        (τ.x.gm ⟨_, hl⟩) := by
      have hm : (Relation.cl (G := G) ⟨_, hl⟩).mod = Q := by
        rw [Relation.mod, if_neg (by omega), if_neg (by omega), if_neg hc]
      refine cong_by (cong_pos Q (D.Ξ ⟨_, hl⟩ (six τ.x.ym) (τ.v D) (τ.w .sk) (fun r => τ.w (.lk r)) + τ.x.gm ⟨_, hl⟩)) ?_
      rw [Tape.sent, hm, Scene.Ξ, Scene.Ξ, if_neg hc, if_neg hc]; ring
    rw [cen_congr e, co_cen]
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
    rw [abs_le] at hb
    simp only [Q, π0, π1, π2, π3, Set.mem_Ioc]
    push_cast
    omega
  refine ⟨fun d hd => (congrArg abs (key d hd)).trans_le ((h.ln l).1 d hd), Eq.trans ?_ (h.ln l).2⟩
  congr 1
  exact sum_congr rfl fun d hd => congrArg _ (key d (mem_range.1 hd))
end MoulinUnaided.Engine.Witness.Mine
