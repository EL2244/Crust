import ShortLived.Witness.Controls
/-! # A nonce that serves twice gives a forgery

The signer here takes one nonce in all its sessions, as a copied signer or a source that repeats would. A forger asks for two
responses, solves one linear system for the first part of the share, and signs a third message with no nonce and no hint. It
wins under each hash function that gives the two sessions different challenges and the third message another digest. -/
noncomputable section
namespace ShortLived.Witness
open Common Classical Finset Function
variable (S : Signer)

/-- The solution `s` of `(c - c') s = z - z'`: five linear systems in 256 unknowns. -/
def solve (c c' : Fin 256 → ℤ) (z z' : Vec 5 ℤ) : Vec 5 ℤ := if h : ∃ s, scale c s - scale c' s = z - z' then h.choose else 0
section Sign
variable {M : Type → Type 1} [Monad M] (hash : Bytes → M Out)
/-- The challenge of a session on `msg` at the point `w`, with its commitment hash. -/
def challengeAt (k : PK) (msg : Bytes) (w : Vec 6 (ZMod 16)) : M (Bytes × (Fin 256 → ℤ)) := do
  challengeOf hash (← digest hash k msg) w
end Sign
def twoOnOne (o : S.Off) : Adversary S := fun a => do
  let hash (x : Bytes) := call (R := Move.Reply (X := S.X) (Off := S.Off)) (.hash x)
  let t ← call (R := Move.Reply) (.key 0 0)
  let x ← call (R := Move.Reply) (.open 0 [0] 0 o)
  let _ ← call (R := Move.Reply) (.open 1 [1] 0 o)
  let z ← call (R := Move.Reply) (.answer 0)
  let z' ← call (R := Move.Reply) (.answer 1)
  let k := PK.of a (t.getD 0); let w := x.elim 0 (S.point o)
  let c ← challengeAt hash k [0] w
  let c' ← challengeAt hash k [1] w
  let e ← challengeAt hash k [] 0
  pure ([], [⟨e.1, modq (scale e.2 (solve c.2 c'.2 (z.getD 0) (z'.getD 0))), fun _ => false⟩])
/-- The game of `ShortLived.game` on the matrix `a` and the share `s`. -/
def gameAt (a : Rho × Mat) (s : Pair) (𝒜 : Adversary S) : Prg Prop := do
  let r ← (𝒜 a).serve (step S a) ⟨s, none, 0, fun _ => none⟩
  winsWith S call a r.1 r.2.t r.2.sessions
def Short (s : Pair) : Prop := size s.1 ≤ 10000 ∧ size s.2 ≤ 1200
/-- The forger makes twelve calls of `H`, each share of a row is short, and the forger wins. -/
def ReuseForges : Prop := (∀ S o a, (twoOnOne S o a).Calls Move.isHash 12) ∧
  (∀ w ∈ rows, (∀ s ∈ w.share.support, Short s) ∧ 2 ≤ w.cap ∧ 4804 ≤ w.B) ∧
  ∀ (S : Signer) (o : S.Off) (H : Bytes → Out) (a : Rho × Mat) (s y : Pair), S.nonce = .pure y → Short s → 2 ≤ S.cap → 4804 ≤ S.B →
    let mu := muAt H (PK.of a (image a.2 s))
    let c (m : Bytes) := sampleInBall (H (take 48 (H (mu m ++ w1Encode (S.point o (S.form (image a.2 y)))))))
    c [0] ≠ c [1] → mu [0] ≠ mu [] → mu [1] ≠ mu [] →
    fixed (V := fun _ => Out) H (gameAt S a s (twoOnOne S o)) = .pure True

theorem value_le (ws : List ℕ) : ∀ v ∈ (Draw.value ws).support, v.natAbs ≤ 143 * ws.sum := by
  have b : ∀ v ∈ Draw.base.support, v.natAbs ≤ 143 := fun v hv => by
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    have : ∀ x, Draw.size x ≤ 143 := fun x => (List.length_filter_le ..).trans_eq List.length_range
    generalize Draw.num u = x
    have := this (x / 2)
    unfold Draw.signed
    split_ifs <;> omega
  suffices h : ∀ (p : PMF ℤ) (n : ℕ), (∀ v ∈ p.support, v.natAbs ≤ n) →
      ∀ v ∈ (ws.foldl (fun p (w : ℕ) => do let v ← p; let a ← Draw.base; pure (v + w * a)) p).support, v.natAbs ≤ n + 143 * ws.sum by
    exact fun v hv => (h (pure 0) 0 (fun v hv => by rw [(PMF.mem_support_pure_iff ..).1 hv]; rfl) v hv).trans_eq (zero_add _)
  induction ws with
  | nil => exact fun _ _ h => h
  | cons w ws ih =>
    intro p n h v hv
    have := ih _ (n + 143 * w) (fun v hv => by
      obtain ⟨x, hx, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
      obtain ⟨u, hu, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
      rw [(PMF.mem_support_pure_iff ..).1 hv]
      refine (Int.natAbs_add_le ..).trans (add_le_add (h x hx) ?_)
      rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      exact Nat.mul_le_mul_right _ (b u hu)) v hv
    rw [List.sum_cons]; omega
theorem pair_le (ws ws' : List ℕ) : ∀ s ∈ (Draw.pair ws ws').support, size s.1 ≤ 143 * ws.sum ∧ size s.2 ≤ 143 * ws'.sum := by
  have e : ∀ n l, ∀ v ∈ (each n fun _ => Draw.value l).support, size v ≤ 143 * l.sum := fun n l v hv => by
    rw [PMF.mem_support_iff, each_apply] at hv
    exact size_le_iff.2 fun i => value_le l _ (prod_ne_zero_iff.1 hv i (mem_univ i))
  intro s hs
  obtain ⟨x, hx, hs⟩ := (PMF.mem_support_bind_iff ..).1 hs
  obtain ⟨u, hu, hs⟩ := (PMF.mem_support_bind_iff ..).1 hs
  rw [(PMF.mem_support_pure_iff ..).1 hs]
  exact ⟨e _ _ x hx, e _ _ u hu⟩
theorem solve_eq {c c' : Fin 256 → ℤ} (h : c ≠ c') (y s : Vec 5 ℤ) : solve c c' (y + scale c s) (y + scale c' s) = s := by
  have ex : ∃ u, scale c u - scale c' u = y + scale c s - (y + scale c' s) := ⟨s, by abel⟩
  rw [solve, dif_pos ex]
  have := ex.choose_spec
  exact oneNonceOneChallenge.1 c c' (y + scale c s - scale c ex.choose) y _ s h (by abel) (by linear_combination -this)
/-- With no nonce and no hint, the verifier recomputes `w₁ = 0`. -/
theorem w1At_share (a : Rho × Mat) {s : Pair} (hs : Short s) (ct : Bytes) (o : Out) :
    w1At (PK.of a (image a.2 s)) ⟨ct, modq (scale (sampleInBall o) s.1), fun _ => false⟩ o = 0 := by
  have g := gap_of_response a.2 (sampleInBall o) 0 s
  have z : image a.2 0 = 0 := by simp [Common.image, modq_zero, app_zero]
  rw [z, Prod.fst_zero, Prod.snd_zero, zero_add, zero_add, zero_sub] at g
  have h1 := size_challenge_low o (image a.2 s)
  have h2 := (size_centred_modq _).trans (size_scale_challenge_int o hs.2)
  have h3 := size_sub (modq (scale (sampleInBall o) s.2)) (scale (sampleInBall o) (modq (low (image a.2 s))))
  rw [← g, size_neg] at h3
  have l : lowBits 0 = 0 := funext fun i => by simp [lowBits_form, decompose_form, modpm]
  have hb : highBits 0 = 0 := funext fun i => by simp [highBits_form, useHint_form, decompose_form, modpm, q]
  have e := highBits_stable (w := 0) (s := a.2.app (modq (scale (sampleInBall o) s.1)) -
    scale (sampleInBall o) (scaleUp (high (image a.2 s)))) (by rw [l, size_zero]; omega)
  rw [zero_add, hb, highBits_fun] at e
  exact e

theorem two_fit {B k : ℕ} {m m' : Bytes} {c c' : Fin 256 → ℤ} {y : Vec 5 ℤ} {j : Fin 128} (hB : 4804 ≤ B) (h : Light c) (h' : Light c')
    (hk : k ≤ 1) : load (update (update (fun _ => none) 0 (some ⟨m, c, y, 0⟩)) 1 (some ⟨m', c', y, 0⟩)) k j ≤ B * 2 ^ 32 := by
  have a : load (update (update (fun _ => none) 0 (some ⟨m, c, y, 0⟩)) 1 (some ⟨m', c', y, 0⟩)) k j ≤ charge c j + charge c' j := by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp [load, sum_range_succ]
  calc _ ≤ worst + worst := a.trans (add_le_add (charge_le h j) (charge_le h' j))
    _ = 4804 * 2 ^ 32 := by norm_num [worst]
    _ ≤ _ := Nat.mul_le_mul_right _ hB

theorem counts (S : Signer) (o : S.Off) (a : Rho × Mat) : (twoOnOne S o a).Calls Move.isHash 12 := by
  iterate 17 refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩
  trivial
theorem share_wins (S : Signer) (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (hs : Short s) {x x' : Session}
    (h2 : x.mu ≠ muAt H (PK.of a (image a.2 s)) []) (h3 : x'.mu ≠ muAt H (PK.of a (image a.2 s)) []) {ct : Bytes}
    (hct : ct = take 48 (H (muAt H (PK.of a (image a.2 s)) [] ++ w1Encode 0))) :
    fixed (V := fun _ => Out) H (winsWith S call a ([], [⟨ct, modq (scale (sampleInBall (H ct)) s.1), fun _ => false⟩])
      (some (image a.2 s)) (update (update (fun _ => none) 0 (some x)) 1 (some x'))) = .pure True := by
  have e : ∀ x, fixed (V := fun _ => Out) H (call x : Prg Out) = .pure (H x) := fun _ => rfl
  have z : ∀ o, size (centred (modq (scale (sampleInBall o) s.1))) < 524288 - 196 := fun o =>
    ((size_centred_modq _).trans (size_scale_challenge_int o hs.1)).trans_lt (by norm_num)
  simp only [winsWith, points, accepts, verify, List.mapM_cons, List.mapM_nil, fixed_bind, fixed_map, fixed_pure, PMF.pure_bind,
    fixed_recompute e, fixed_digest e, e, w1At_share a hs, z]
  congr 1
  refine eq_true ⟨by simp [weight, ← hct], by simp, ?_⟩
  rw [List.length_singleton, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff]
  rintro k - ⟨x, hx, hm⟩
  simp only [update_apply, Option.mem_def] at hx
  split_ifs at hx <;> cases hx
  exacts [h3 hm, h2 hm]

theorem answers (S : Signer) (a : Rho × Mat) {st : State S} {k : ℕ} {e : Session} (h : st.sessions k = some e)
    (l : ∀ j, load st.sessions k j ≤ S.B * 2 ^ 32) :
    step S a (.answer k) st = pure (some (rot e.g e.y + scale e.c (rot st.r st.s.1)), st) := by
  simp only [step, h]
  rw [if_pos l]
theorem reuseForges : ReuseForges := by
  refine ⟨counts, fun w hw => ⟨fun s hs => ?_, ?_⟩, fun S o H a s y hy hs hc hB => ?_⟩
  · have := pair_le _ _ s hs
    have : w.s1.sum ≤ 8 ∧ w.s2.sum ≤ 6 := (by unfold rows; decide : ∀ w ∈ rows, w.s1.sum ≤ 8 ∧ w.s2.sum ≤ 6) w hw
    constructor <;> omega
  · exact (by unfold rows; decide : ∀ w ∈ rows, 2 ≤ w.cap ∧ 4804 ≤ w.B) w hw
  intro mu c h1 h2 h3
  have r0 : ∀ p : Pair, rotP 0 p = p := fun p => by simp [rotP, rot_zero]
  have hash : ∀ x st, fixed (V := fun _ => Out) H (step S a (.hash x) st) = .pure (H x, st) := fun _ _ => rfl
  have key : step S a (.key 0 0) ⟨s, none, 0, fun _ => none⟩ = pure (some (image a.2 s), ⟨s, some (image a.2 s), 0, fun _ => none⟩) := by
    simp only [step, r0, add_zero]
  have opens : ∀ k m ss, k < 2 → ss k = none → fixed (V := fun _ => Out) H (step S a (.open k m 0 o) ⟨s, some (image a.2 s), 0, ss⟩) =
      .pure (some (S.form (image a.2 y)), ⟨s, some (image a.2 s), 0, update ss k (some ⟨mu m, c m, y.1, 0⟩)⟩) := fun k m ss hk e => by
    simp only [step, e, if_pos (hk.trans_le hc), hy, r0, digest, challengeOf, fixed_bind, fixed_sample, fixed_call, fixed_pure,
      PMF.pure_bind, mu, c, muAt]
  have o0 := opens 0 [0] (fun _ => none) (by decide) rfl
  have o1 := opens 1 [1] (update (fun _ => none) 0 (some ⟨mu [0], c [0], y.1, 0⟩)) (by decide) rfl
  have a0 := answers S a (st := ⟨s, some (image a.2 s), 0, update (update (fun _ => none) 0 (some ⟨mu [0], c [0], y.1, 0⟩)) 1
    (some ⟨mu [1], c [1], y.1, 0⟩)⟩) (k := 0) rfl fun j => two_fit hB (light_ball _) (light_ball _) zero_le_one
  have a1 := answers S a (st := ⟨s, some (image a.2 s), 0, update (update (fun _ => none) 0 (some ⟨mu [0], c [0], y.1, 0⟩)) 1
    (some ⟨mu [1], c [1], y.1, 0⟩)⟩) (k := 1) rfl fun j => two_fit hB (light_ball _) (light_ball _) le_rfl
  have sv := solve_eq h1 y.1 s.1
  simp only [gameAt, twoOnOne, challengeAt, digest, challengeOf, serve_seq, serve_call, serve_pure, fixed_bind, fixed_pure,
    PMF.pure_bind, key, o0, o1, a0, a1, hash, Option.getD_some, Option.elim_some, rot_zero]
  simp only [mu, c, muAt] at sv h2 h3 ⊢
  rw [sv]
  refine share_wins S H a hs ?_ ?_ ?_ <;> simp only [muAt]
  exacts [h2, h3]
end ShortLived.Witness
