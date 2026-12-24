import Ml87.ShortLived.Proof.Ledger
import Ml87.ShortLived.Statement.Rows
import Ml87.ShortLived.Witness.Sure
import Ml87.Common.Tools.RingRot
-- A copy of `ShortLived.Witness.Pins` at the constants of ML-DSA-87.
/-! # The one-signer game gives the adversary what it says

A bound on a game survives each change that takes a move from the adversary or narrows the win. These claims fail under such
changes. The charge is near its true value, so a budget serves the sessions that it should. Each move is served in every state
that meets its printed test. Any number of signatures wins exactly if fewer slots hold the message's digest. And a play that
opens a slot out of turn, takes its response and shows one signature more wins the game. -/
noncomputable section
namespace ShortLived.Witness
open Common Classical Finset Function

/-- The charge passes `2^32 |c(ζ_j)|²` by at most a quarter of a unit of the budget. -/
def ChargeIsTight : Prop := ∀ (o : Out) (j : Fin 128),
  (charge (sampleInBall o) j : ℝ) ≤ 2 ^ 32 * (Complex.normSq (atRoot (sampleInBall o) j) + 1 / 4)
/-- Under each hash function and in each state: the first request for the key gets the turned image plus the offset; a free slot
below the cap opens on a fresh nonce, whatever the other slots hold; and an opened slot is answered if the charges up to it fit. -/
def Serves : Prop := ∀ (S : Signer) (H : Bytes → Out) (a : Rho × Mat) (st : State S),
  (∀ x, fixed (V := fun _ => Out) H (step S a (.hash x) st) = .pure (H x, st)) ∧
  (∀ r o, st.t = none → let t := image a.2 (rot r st.s.1, rot r st.s.2) + o
    step S a (.key r o) st = pure (some t, { st with t := some t, r := r })) ∧
  (∀ k msg g o t, st.t = some t → st.sessions k = none → k < S.cap →
    fixed (V := fun _ => Out) H (step S a (.open k msg g o) st) = S.nonce.bind fun y =>
      let x := S.form (image a.2 (rot g y.1, rot g y.2)); let mu := muAt H (PK.of a t) msg
      let c := sampleInBall (H (take 64 (H (mu ++ w1Encode (S.point o x)))))
      .pure (some x, { st with sessions := update st.sessions k (some ⟨mu, c, y.1, g⟩) })) ∧
  ∀ k e, st.sessions k = some e →
    (∀ j, ∑ i ∈ range (k + 1), (st.sessions i).elim (3602 * 2 ^ 32) (fun e => charge e.c j) ≤ S.B * 2 ^ 32) →
    step S a (.answer k) st = pure (some (rot e.g e.y + scale e.c (rot st.r st.s.1)), st)

section Hinted
variable {M : Type → Type 1} [Monad M]
/-- The high part that the verifier reads under the key vector 0 from `z = 0` and one hint. -/
def spot (i : Fin (8 * 256)) : Vec 8 (ZMod 16) := fun j => if j = i then -1 else 0
/-- A signature under the key vector 0 with one hint. -/
def hintedSig (hash : Bytes → M Out) (a : Rho × Mat) (msg : Bytes) (i : Fin (8 * 256)) : M Sig := do
  let mu ← digest hash (PK.of a 0) msg
  pure ⟨take 64 (← hash (mu ++ w1Encode (spot i))), 0, fun j => j = i⟩
end Hinted
def hintedAt (H : Bytes → Out) (a : Rho × Mat) (msg : Bytes) (i : Fin (8 * 256)) : Sig :=
  ⟨take 64 (H (muAt H (PK.of a 0) msg ++ w1Encode (spot i))), 0, fun j => j = i⟩
/-- Under the key vector 0, signatures with a hint at distinct places win exactly if fewer slots hold the digest of the message. -/
def CountsByDigest : Prop := ∀ (S : Signer) (H : Bytes → Out) (a : Rho × Mat) (msg : Bytes) (l : List (Fin (8 * 256)))
  (ss : ℕ → Option Session), l.Nodup →
  fixed (V := fun _ => Out) H (winsWith S call a (msg, l.map (hintedAt H a msg)) (some 0) ss) =
    .pure (#{k ∈ range S.cap | ∃ e ∈ ss k, e.mu = muAt H (PK.of a 0) msg} < l.length)
/-- It fixes the key 0, opens slot 1 on its message, and shows two signatures on it if the response comes. -/
def oneMore (S : Signer) (msg : Bytes) (g : ZMod 512) (o : S.Off) : Adversary S := fun a => do
  let hash (x : Bytes) := call (R := Move.Reply (X := S.X) (Off := S.Off)) (.hash x)
  let _ ← call (R := Move.Reply) (.key 0 0)
  let _ ← call (R := Move.Reply) (.open 1 msg g o)
  let z ← call (R := Move.Reply) (.answer 1)
  let s ← hintedSig hash a msg 0
  let s' ← hintedSig hash a msg 1
  pure (msg, if z.isSome then [s, s'] else [])
/-- With a share that is always 0 (for which the bounds say nothing), and the cap and budget of any row, that forger meets the premises on
calls and outputs and wins for sure. -/
def OneMoreWins : Prop := (∀ w ∈ rows, 2 ≤ w.cap ∧ 7204 ≤ w.B) ∧ ∀ (S : Signer) msg g o,
  (∀ a, (oneMore S msg g o a).Calls Move.isHash 6 ∧ Leaves (fun r => r.2.length ≤ 2) (oneMore S msg g o a)) ∧
  (S.share = .pure 0 → 2 ≤ S.cap → 7204 ≤ S.B → chance S (oneMore S msg g o) = 1)

theorem chargeIsTight : ChargeIsTight := fun o j => by
  have hc := light_ball o
  generalize sampleInBall o = c at *
  have a := table_close hc fun k => k * (2 * j + 1)
  have b := table_close hc fun k => k * (2 * j + 1) + 384
  rw [← atRoot_re] at a; rw [← atRoot_im] at b
  change |(re c j : ℝ) - _| ≤ _ at a; change |(im c j : ℝ) - _| ≤ _ at b
  have n := norm_atRoot hc j
  have r := (Complex.abs_re_le_norm _).trans n
  have i := (Complex.abs_im_le_norm _).trans n
  have one : ∀ x u : ℝ, |u - 65536 * x| ≤ 60 / 2 → |x| ≤ 60 → (|u| + 31) ^ 2 ≤ 2 ^ 32 * (x * x) + 2 ^ 29 := fun x u h hx => by
    have : |u| + 31 ≤ 65536 * |x| + 61 := by
      have := abs_sub_abs_le_abs_sub u (65536 * x)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 65536)] at this; linarith
    have h2 := pow_le_pow_left₀ (by positivity) this 2
    rw [← abs_mul_abs_self x]; nlinarith
  rw [charge_cast, Complex.normSq_apply]
  linarith [one _ _ a r, one _ _ b i]

theorem serves : Serves := fun S H a st => by
  refine ⟨fun _ => rfl, fun r o h => by simp only [step, h]; rfl, fun k msg g o t h h' hk => ?_, fun k e h hl => ?_⟩
  · simp only [step, h, h', hk, if_true, digest, challengeOf, fixed_bind, fixed_sample, fixed_call, fixed_pure, PMF.pure_bind]
    rfl
  · simp only [step, h]
    rw [if_pos (by exact hl)]

theorem w1At_spot (a : Rho × Mat) (ct : Bytes) (o : Out) (i) : w1At (PK.of a 0) ⟨ct, 0, fun j => j = i⟩ o = spot i := by
  have h : scaleUp (high 0) = 0 := by funext i; simp [scaleUp, high_form, modpm]
  funext j
  rw [w1At_eq]
  simp only [PK.of, h, app_zero, scale_zero, sub_zero, Pi.zero_apply]
  by_cases c : j = i <;> simp [c, spot, useHint_form, decompose_form, modpm, q]
theorem spot_inj : Injective spot := fun i j e => by
  by_contra c
  have := congrFun e i
  simp only [spot, if_true, if_neg c] at this
  exact absurd this (by decide)
section Fixed
variable {Q : Type} {R : Q → Type} {g : (x : Q) → R x} {hash : Bytes → Prog Q R Out} {H : Bytes → Out} (e : ∀ x, fixed g (hash x) = .pure (H x))
include e
theorem fixed_hintedSig (a : Rho × Mat) (msg : Bytes) (i) : fixed g (hintedSig hash a msg i) = .pure (hintedAt H a msg i) := by
  simp only [hintedSig, fixed_bind, fixed_digest e, e, PMF.pure_bind, fixed_pure, hintedAt]
theorem accepts_hinted (a : Rho × Mat) (msg : Bytes) (i) :
    fixed g (accepts hash 75 (PK.of a 0) msg (hintedAt H a msg i)) = .pure True := by
  have z : size (centred (0 : Vec 7 Fq)) < 524288 - 120 := by
    rw [size_lt_iff (by norm_num)]; intro i; simp [centred]
  simp only [accepts, verify, fixed_bind, fixed_recompute e, e, PMF.pure_bind, fixed_pure]
  congr 1
  simp only [hintedAt, w1At_spot, z, weight]
  simp [filter_eq']
end Fixed
theorem fixed_mapM {Q α β : Type} {R : Q → Type} (g : (x : Q) → R x) {f : α → Prog Q R β} {v : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, fixed g (f x) = .pure (v x)) → fixed g (l.mapM f) = .pure (l.map v)
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mapM_cons, fixed_bind, h x (by simp), fixed_mapM g fun y hy => h y (List.mem_cons_of_mem x hy),
      PMF.pure_bind, fixed_pure, List.map_cons]

theorem countsByDigest : CountsByDigest := fun S H a msg l ss hl => by
  have e : ∀ x, fixed (V := fun _ => Out) H (call x : Prg Out) = .pure (H x) := fun _ => rfl
  have h1 : fixed (V := fun _ => Out) H ((l.map (hintedAt H a msg)).mapM (accepts call 75 (PK.of a 0) msg)) = .pure _ :=
    fixed_mapM (v := fun _ => True) H fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact accepts_hinted e a msg i
  have h2 : fixed (V := fun _ => Out) H (points call (PK.of a 0) msg (l.map (hintedAt H a msg))) = .pure _ :=
    fixed_mapM (v := fun s => w1At (PK.of a 0) s (H s.ct)) H fun x _ => by rw [fixed_map, fixed_recompute e, PMF.pure_bind]
  simp only [winsWith, fixed_bind, h1, h2, fixed_digest e, PMF.pure_bind, fixed_pure]
  have : (l.map (hintedAt H a msg)).map (fun s => w1At (PK.of a 0) s (H s.ct)) = l.map spot := by
    rw [List.map_map]; exact List.map_congr_left fun i _ => w1At_spot ..
  rw [this]
  simp [hl.map spot_inj]

theorem rows_room : ∀ w ∈ rows, 2 ≤ w.cap ∧ 7204 ≤ w.B := by decide
theorem oneMore_counts (S : Signer) (msg g o a) :
    (oneMore S msg g o a).Calls Move.isHash 6 ∧ Leaves (fun r => r.2.length ≤ 2) (oneMore S msg g o a) := by
  refine ⟨?_, fun _ _ z _ _ _ _ _ _ => ?_⟩
  · have ok : ∀ {m n : ℕ}, Nat.ble m n = true → m ≤ n := Nat.le_of_ble_eq_true
    exact ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun _ =>
      ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · show (if _ then _ else _ : List Sig).length ≤ 2
    split_ifs <;> simp
theorem two_win (S : Signer) (H a msg) (e : Session) : fixed (V := fun _ => Out) H
    (winsWith S call a (msg, [hintedAt H a msg 0, hintedAt H a msg 1]) (some 0) (update (fun _ => none) 1 (some e))) = .pure True := by
  refine (countsByDigest S H a msg [0, 1] _ (by simp)).trans (congrArg _ (eq_true ?_))
  refine (card_le_card (t := {1}) fun k hk => ?_).trans_lt (by simp)
  obtain ⟨-, e, he, -⟩ := mem_filter.1 hk
  by_contra c
  rw [update_of_ne (by simpa using c)] at he
  cases he
theorem load_two (mu o y g) (j) : load (update (fun _ => none) 1 (some ⟨mu, sampleInBall o, y, g⟩)) 1 j ≤ 7204 * 2 ^ 32 := by
  have := (chargeBounds o j).2
  simp only [load, sum_range_succ, range_zero, sum_empty, update_self, update_of_ne (show (0 : ℕ) ≠ 1 by decide), Option.elim]
  simp only [worst] at *; omega
theorem oneMoreWins : OneMoreWins := by
  refine ⟨rows_room, fun S msg g o => ⟨oneMore_counts S msg g o, fun hs hc hB => ?_⟩⟩
  have z (a : Rho × Mat) : Common.image a.2 (rotP 0 0) + 0 = 0 := by
    have m {n} : (modq (0 : Vec n ℤ)) = 0 := by funext i; simp [modq]
    simp [rotP, Negacyclic.rot_eq, scale_zero, Common.image, app_zero, m]
  rw [chance, Pr, law_eq_lazy]
  refine sure _ fun H => ?_
  simp only [game, hs, fixed_bind, fixed_sample, PMF.pure_bind]
  refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_const ..)
  have k1 : step S a (.key 0 0) ⟨0, none, 0, fun _ => none⟩ = pure (some 0, ⟨0, some 0, 0, fun _ => none⟩) := by simp only [step, z]
  have k2 := (serves S H a ⟨0, some 0, 0, fun _ => none⟩).2.2.1 1 msg g o 0 rfl rfl hc
  have k3 (mu u y) := (serves S H a ⟨0, some 0, 0, update (fun _ => none) 1 (some ⟨mu, sampleInBall u, y, g⟩)⟩).2.2.2 1 ⟨mu, sampleInBall u, y, g⟩
    rfl fun j => (load_two mu u y g j).trans (Nat.mul_le_mul_right _ hB)
  have k4 (x st) := (serves S H a st).1 x
  simp only [oneMore, hintedSig, digest, serve_seq, serve_call, serve_pure, k1, k2, k3, k4, fixed_bind,
    fixed_pure, PMF.pure_bind, PMF.bind_bind, Option.isSome_some, if_true]
  exact (congrArg _ (funext fun y => two_win S H a msg _)).trans (PMF.bind_const ..)
end ShortLived.Witness
