import Flurry.Witness.FullPath
import Flurry.Witness.Setup
import Flurry.Witness.HonestShort
import Flurry.Proof.Rows
import Common.Tools.Calls
import Common.Tools.Verify
/-! # The counts of the coordinator, and sessions that pass on the rows -/
noncomputable section
open Common
namespace Flurry.Wit.Full
open Classical Finset Function Setup Strong
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {α β : Type}

/-! ## Counts -/
/-- A weight for each move: h for a hash call, s for another move, and d or v more for a draw or a Reveal. -/
def wt (h s d v : ℕ) : Move G I K → ℕ
  | .core (.g _) | .core (.h _) => h
  | .core (.offer ..) | .core (.commit _) | .core (.enter ..) => s + d
  | .core (.reveal ..) => s + v
  | _ => s
section
variable {c : Move G I K → Bool} {h s d v : ℕ}
theorem c_bind {p : Plan G I K α} {f : α → Plan G I K β} {a b : ℕ} (hp : p.run.Calls c a) (hf : ∀ x, (f x).run.Calls c b) :
    (p >>= f).run.Calls c (a + b) := by
  rw [OptionT.run_bind, Option.elimM]
  exact hp.bind fun | none => trivial | some x => hf x
theorem c_pure (x : α) : (pure x : Plan G I K α).run.Calls c 0 := trivial
theorem c_got (o : Option α) : (got o : Plan G I K α).run.Calls c 0 := trivial
theorem c_each {n a : ℕ} {f : Fin n → Plan G I K α} (hf : ∀ j, (f j).run.Calls c a) : (each n f).run.Calls c (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (c_bind (hf 0) fun _ => c_bind (ih fun j => hf j.succ) fun _ => c_pure _).mono (by ring_nf; rfl)
theorem c_among (a : ℕ) {D : Finset (Party G)} {x : α} {f : Party G → Plan G I K α} (hf : ∀ j, (f j).run.Calls c a) :
    (among D x f).run.Calls c (G.N * a) := c_each fun j => by split; exacts [hf j, trivial]
variable (W : ∀ x, (c x).toNat ≤ wt h s d v x)
include W
theorem c_move (n : ℕ) (x : Move G I K) (e : wt h s d v x = n := by rfl) : (move x).run.Calls c n :=
  (Prog.Calls.call x).mono (e ▸ W x)
theorem c_ask (n : ℕ) (x : Call G) (e : wt (I := I) (K := K) h s d v (.core x) = n := by rfl) :
    (ask x : Plan G I K _).run.Calls c n := c_move W n (.core x) e
theorem c_key (e : Roles G) (a) : (makeKey e a : Plan G I K _).run.Calls c
    (h * (G.N + 2) + s * (G.N ^ 2 + 4 * G.N) + d * G.N) := by
  refine Prog.Calls.mono (a := G.N * (s + d) + (h + (h + (G.N * s + (G.N * (G.N * s) + (G.N * s + (G.N * s + (G.N * h + 0))))))))
    ?_ (by ring_nf; rfl)
  unfold makeKey
  refine c_bind (c_among _ fun _ => c_ask W _ _) fun _ => c_bind (c_ask W _ _) fun _ => c_bind (c_ask W _ _) fun _ => ?_
  refine c_bind (c_among _ fun _ => c_ask W _ _) fun _ => c_bind (c_among _ fun _ => c_among _ fun _ => c_ask W _ _) fun _ => ?_
  refine c_bind (c_among _ fun _ => c_ask W _ _) fun _ => c_bind (c_among _ fun _ => c_ask W _ _) fun _ => ?_
  exact c_bind (c_among _ fun _ => c_ask W _ _) fun _ => c_pure _
theorem c_handOver (e : Roles G) (k) : (handOver e k : Plan G I K _).run.Calls c (s * (3 * G.N) + d * G.N) := by
  refine Prog.Calls.mono (a := G.N * (s + d + (s + (s + 0)))) ?_ (by ring_nf; rfl)
  unfold handOver
  exact c_among _ fun _ => c_bind (c_ask W _ _) fun _ => c_bind (c_ask W _ _) fun _ => c_bind (c_ask W _ _) fun _ => c_pure _
theorem c_session (e : Roles G) (A k) : (session e A k : Plan G I K _).run.Calls c
    (h * (G.N + 5) + s * (3 * G.N) + d * G.N + v * G.N) := by
  refine Prog.Calls.mono (a := G.N * (s + d) + (h + (h + 0) + (h + (G.N * (s + v) + (G.N * (s + 0) + (G.N * h + (h + (h + 0) + 0)))))))
    ?_ (by ring_nf; rfl)
  unfold session muOf challengeOf
  refine c_bind (c_among _ fun _ => c_ask W _ _) fun _ => ?_
  refine c_bind (c_bind (c_ask W _ _) fun _ => c_bind (c_ask W _ _) fun _ => c_pure _) fun _ => c_bind (c_ask W _ _) fun _ => ?_
  refine c_bind (c_among _ fun _ => c_ask W _ _) fun _ => ?_
  refine c_bind (c_among _ fun _ => c_bind (c_ask W _ _) fun _ => c_got _) fun _ => c_bind (c_among _ fun _ => c_ask W _ _) fun _ => ?_
  exact c_bind (c_bind (c_ask W _ _) fun _ => c_bind (c_ask W _ _) fun _ => c_pure _) fun _ => c_pure _
theorem c_all (e : Roles G) (blank i) : (coordinator (I := I) (K := K) e blank i).Calls c
    (h * (2 * G.N + 7) + s * (G.N ^ 2 + 12 * G.N + 1) + d * (3 * G.N) + v * G.N) := by
  refine Prog.Calls.map (Prog.Calls.mono (a := s + (G.N * s + (_ + (G.N * (s + 0) + (_ + (_ + 0)))))) (c_bind (c_move W _ _) fun _ =>
    c_bind (c_among _ fun _ => c_move W _ _) fun _ => c_bind (c_key W e _) fun _ =>
    c_bind (c_among _ fun _ => c_bind (c_move W _ _) fun _ => c_got _) fun _ => c_bind (c_handOver W e _) fun _ =>
    c_bind (c_session W e _ _) fun _ => c_pure _) ?_)
  ring_nf; rfl
end
theorem counts : Counts := by
  intro G I K e blank 𝒜
  refine ⟨fun i => ⟨(c_all (h := 0) (s := 1) (d := 0) (v := 0) (fun x => ?_) e blank i).mono (by simp),
    (c_all (h := 0) (s := 0) (d := 1) (v := 0) (fun x => ?_) e blank i).mono (by simp),
    (c_all (h := 0) (s := 0) (d := 0) (v := 1) (fun x => ?_) e blank i).mono (by simp)⟩,
    fun i => ((c_all (h := 1) (s := 0) (d := 0) (v := 0) (fun x => ?_) e blank i).mono (by simp)).law⟩ <;>
  rcases x with x | _ | _ | _ | _ <;> first | exact le_rfl | (cases x <;> exact le_rfl)

/-! ## Room in the budget -/
theorem budgets : ∀ e ∈ Rows.table, 29700 ≤ e.large ∧ 18700 ≤ e.small := by decide
theorem charge_mul (a h : ℕ) : charge a h * h ^ 2 ≤ a + h ^ 2 - 1 := Nat.div_mul_le_self _ _
theorem room : Room := by
  intro large N T U C e hN hT h
  have b := budgets _ (Rows.entry_mem #e.D)
  have hD : #e.D ≤ 128 := (card_le_univ _).trans ((Fintype.card_fin _).trans_le hN)
  refine (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 ?_
  show charge (640 * 2 ^ 32) (#e.S - T + 1) * (#e.D - T + 1) ≤ 2 ^ 32 * if large then (Rows.entry #e.D).large else (Rows.entry #e.D).small
  have m := charge_mul (640 * 2 ^ 32) (#e.S - T + 1)
  generalize charge (640 * 2 ^ 32) (#e.S - T + 1) = n at m
  rcases h with h | ⟨rfl, h⟩
  · rw [← h] at hD ⊢
    have l : #e.S - T + 1 ≤ 129 := by omega
    generalize #e.S - T = x at m l
    have : n * (x + 1) ≤ n * (x + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)
    have : (x + 1) ^ 2 ≤ 129 ^ 2 := Nat.pow_le_pow_left l 2
    rw [← h] at b
    split <;> omega
  · have l : #e.D - T + 1 ≤ 43 := by omega
    generalize #e.S - T = x at m
    have one : 1 ≤ (x + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have : n ≤ 640 * 2 ^ 32 := by
      by_contra c
      have : (640 * 2 ^ 32 + 1) * (x + 1) ^ 2 ≤ n * (x + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      omega
    have := Nat.mul_le_mul this l
    rw [if_pos rfl]; omega

/-! ## What the samplers can give -/
section
open ShortLived.Draw
theorem sizes : ∀ k ∈ List.range 144, ShortLived.Draw.size (thresholds.getD k 0) = k ∧ thresholds.getD k 0 < 2 ^ 127 := by
  decide +kernel
theorem base_mem {a : ℤ} (h : a.natAbs ≤ 143) : a ∈ base.support := by
  obtain ⟨e, l⟩ := sizes a.natAbs (List.mem_range.2 (by omega))
  generalize thresholds.getD a.natAbs 0 = u at e l
  have n (x : ℕ) (hx : x < 256 ^ 16) : ∃ v, num v = x :=
    ⟨finFunctionFinEquiv.symm ⟨x, hx⟩, (finFunctionFinEquiv_apply _).symm.trans (by rw [Equiv.apply_symm_apply])⟩
  obtain ⟨v, hv⟩ := n (2 * u + if a < 0 then 1 else 0) (by split <;> omega)
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨v, PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [hv, ShortLived.Draw.signed]
  by_cases s : a < 0
  · rw [if_pos s, if_pos (by omega), show (2 * u + 1) / 2 = u by omega, e]; omega
  · rw [if_neg s, if_neg (by omega), show (2 * u + 0) / 2 = u by omega, e]; omega
theorem step_mem {p : PMF ℤ} {v a : ℤ} (w : ℕ) (hv : v ∈ p.support) (ha : a.natAbs ≤ 143) :
    v + w * a ∈ (do let v ← p; let a ← base; pure (v + w * a) : PMF ℤ).support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨v, hv, (PMF.mem_support_bind_iff _ _ _).2 ⟨a, base_mem ha, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
theorem fold_mem (ws : List ℕ) {p : PMF ℤ} {v : ℤ} (hv : v ∈ p.support) :
    v ∈ (ws.foldl (fun p (w : ℕ) => do let v ← p; let a ← base; pure (v + w * a)) p).support := by
  induction ws generalizing p with
  | nil => exact hv
  | cons w ws ih => exact ih (by simpa using step_mem (a := 0) w hv (by decide))
theorem zero_mem (ws : List ℕ) : 0 ∈ (value ws).support := fold_mem ws ((PMF.mem_support_pure_iff _ _).2 rfl)
theorem small_mem (ws : List ℕ) {a : ℤ} (h : a.natAbs ≤ 143) : a ∈ (value (1 :: ws)).support :=
  fold_mem ws (by simpa using step_mem (p := pure 0) (v := 0) 1 ((PMF.mem_support_pure_iff _ _).2 rfl) h)
theorem each_mem {n : ℕ} {p : Fin n → PMF α} {v : Fin n → α} (h : ∀ i, v i ∈ (p i).support) : v ∈ (each n p).support := by
  induction n with
  | zero => exact (PMF.mem_support_pure_iff _ _).2 (Subsingleton.elim _ _)
  | succ n ih =>
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨_, h 0, (PMF.mem_support_bind_iff _ _ _).2
      ⟨_, ih fun i => h i.succ, (PMF.mem_support_pure_iff _ _).2 (Fin.cons_self_tail v).symm⟩⟩
theorem pair_mem {ws ws' : List ℕ} {x : Pair} (h1 : ∀ i, x.1 i ∈ (value ws).support) (h2 : ∀ i, x.2 i ∈ (value ws').support) :
    pair ws ws' x ≠ 0 :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨_, each_mem h1, (PMF.mem_support_bind_iff _ _ _).2
    ⟨_, each_mem h2, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
end

/-! ## The two schemes can work -/
theorem low_zero : low 0 = 0 := funext fun i => by simp [low_form, modpm]
theorem up_zero : scaleUp (high 0) = 0 := by simpa [low_zero, modq_zero] using sub_scaleUp_high 0
theorem lowBits_zero : lowBits 0 = 0 := funext fun i => by simp [lowBits_form, decompose_form, modpm, q]
theorem no_hint {z r : Vec 6 Fq} (h : highBits r = highBits (r + z)) : Common.weight (makeHint z r) = 0 := by
  simp [Common.weight, makeHint_form, ← h]
theorem box_zero (n : ℕ) (b w : ℕ) (h : b ≤ w) : 0 ∈ (boxInt n (-b) w).support :=
  (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => ⟨b, by omega⟩, PMF.mem_support_uniformOfFintype _, funext fun _ => by simp⟩
theorem can_attempt {H : Bytes → Out} {A : Mat} {s : Pair} {mu : Bytes} {y : Vec 5 ℤ} (hy : y ∈ (boxInt 5 (-524287) 1048575).support) :
    let ct := take 48 (H (mu ++ w1Encode (highBits (A.app (modq y))))); let c := sampleInBall (H ct)
    let r := A.app (modq y) - scale c (modq s.2); let t := scale c (modq (low (image A s)))
    size (centred (modq y + scale c (modq s.1))) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196 ∧ size (centred t) < 261888 ∧
      Common.weight (makeHint (-t) (r + t)) ≤ 55 →
    Can (V := fun _ => Out) H (· = some ⟨ct, modq y + scale c (modq s.1), makeHint (-t) (r + t)⟩) (Stock.attempt call 55 A s mu) :=
  fun h => ⟨y, hy, if_pos h⟩
theorem can_accepts {H : Bytes → Out} {k : PK} {m : Bytes} {s : Sig} (h : okBy H k m s) (w : Common.weight s.h ≤ 55) :
    Can (V := fun _ => Out) H (· = True) (accepts call 55 k m s) := eq_true ⟨h, w⟩
theorem high_small {r : Vec 6 Fq} (h : size (centred r) < 261888) : highBits r = highBits 0 := by
  have := highBits_stable (w := 0) (s := r) (by rw [lowBits_zero, size_zero, zero_add]; exact h)
  rwa [zero_add] at this
/-- Each key of ML-DSA-65 signs each message at the nonce 0. -/
theorem stock_works (full : Bool) (L : ℕ) (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (hs : s ∈ Stock.key.support) :
    let I := World.rom.mldsa full Stock.key (L + 1) 55; let k : I.PK × I.SK := ((a, Common.shown full (image a.2 s)), a, s)
    May H I.keygen k ∧ ∀ m, ∃ σ, May H (I.sign k.2 m) (some σ) ∧ May H (I.verify k.1 m σ) True := by
  intro I k
  have short := Stock.key_short hs
  have sh : PK.of a (Common.shown full (image a.2 s)) = PK.of a (image a.2 s) := by
    cases full
    exacts [congrArg (PK.mk a.1 a.2) (high_scaleUp _), rfl]
  refine ⟨may_of_can ⟨a, PMF.mem_support_uniformOfFintype _, s, hs, rfl⟩, fun m => ?_⟩
  let mu := muBy H (.of a (image a.2 s)) m
  let ct := take 48 (H (mu ++ w1Encode (highBits (a.2.app (modq 0)))))
  let c := sampleInBall (H ct)
  have s1 : size (centred (scale c (modq s.1))) ≤ 49 * 4 := size_scale_challenge _ ((size_centred_modq _).trans short.1)
  have s2 : size (centred (scale c (modq s.2))) ≤ 49 * 4 := size_scale_challenge _ ((size_centred_modq _).trans short.2)
  have t0 : size (centred (scale c (modq (low (image a.2 s))))) ≤ 200704 := size_challenge_low _ _
  have z : size (centred (modq 0 + scale c (modq s.1) : Vec 5 Fq)) < 524288 - 196 := by rw [modq_zero, zero_add]; omega
  have r0 : a.2.app (modq 0) - scale c (modq s.2) = 0 + -scale c (modq s.2) := by rw [modq_zero, app_zero, sub_eq_add_neg]
  have r1 : size (centred (a.2.app (modq 0) - scale c (modq s.2))) ≤ 196 := by rw [r0, zero_add, size_neg]; omega
  have r : size (lowBits (a.2.app (modq 0) - scale c (modq s.2))) < 261888 - 196 := by
    rw [r0, lowBits_stable (by rw [lowBits_zero, size_zero, size_neg]; omega), lowBits_zero, zero_add, size_neg]; omega
  have hw : Common.weight (makeHint (-scale c (modq (low (image a.2 s))))
      (a.2.app (modq 0) - scale c (modq s.2) + scale c (modq (low (image a.2 s))))) ≤ 55 := by
    refine (no_hint ?_).trans_le (by decide)
    have := size_add (a.2.app (modq 0) - scale c (modq s.2)) (scale c (modq (low (image a.2 s))))
    rw [add_neg_cancel_right, high_small (by omega), high_small (r := a.2.app (modq 0) - scale c (modq s.2)) (by omega)]
  refine ⟨⟨ct, modq 0 + scale c (modq s.1), makeHint (-scale c (modq (low (image a.2 s))))
      (a.2.app (modq 0) - scale c (modq s.2) + scale c (modq (low (image a.2 s))))⟩, may_of_can ?_, may_of_can ?_⟩
  · show Can (V := fun _ => Out) H _ (firstSome (Stock.attempt call 55 a.2 s mu) (L + 1))
    refine (can_bind (Stock.attempt call 55 a.2 s mu) _).2 ((can_attempt (box_zero 5 524287 1048575 (by decide))
      ⟨z, r, t0.trans_lt (by decide), hw⟩).mono ?_)
    rintro _ rfl; exact rfl
  · show Can (V := fun _ => Out) H _ (accepts call 55 (.of a (Common.shown full (image a.2 s))) m _)
    rw [sh]
    refine can_accepts ⟨z, ?_⟩ (by dsimp only; exact hw)
    have e := Stock.w1At_attempt a (s := s) short.2 (modq 0) (H ct) ct r
    exact congrArg (fun w => take 48 (H (mu ++ w1Encode w))) e.symm
theorem Keys.Drawn.work {full L} {Λ : Keys G (World.rom.mldsa full Stock.key (L + 1) 55) openKem} (h : Λ.Drawn) (H) : Λ.Work H := by
  refine ⟨fun i => ?_, fun j => ⟨may_of_can rfl, (h.2 j).1, fun i => ⟨may_of_can
    ⟨_, PMF.mem_support_uniformOfFintype (Λ.link i j).2, Prod.ext ((h.2 j).2 i).symm rfl⟩, may_of_can ((h.2 j).2 i)⟩⟩⟩
  obtain ⟨s, hs, a, e⟩ := h.1 i
  rw [e]; exact stock_works full L H a hs

/-! ## Sessions with one small nonce -/
section
variable {e : Roles G} {u : Draws G} {i : Party G} {H : Bytes → Out} (hi : i ∈ e.S)
  (hy : u.y = Pi.single i (rot (-byPlace e.S u.spin i) (Pi.single 0 (-1)), 0))
variable (e u) in
/-- The sum of the turned pieces. -/
def secret : Pair := (∑ j ∈ e.D, rot (byPlace e.D u.turn j) (u.x j).1, ∑ j ∈ e.D, rot (byPlace e.D u.turn j) (u.x j).2)
theorem key_eq : key e u = image u.a.2 (secret e u) := by
  simp only [key, secret, Common.image, modq_sum, modq_rot, app_sum, app_rot, Common.rot_add, sum_add_distrib]
theorem minus_one : (modq (Pi.single 0 (-1)) : Vec 5 Fq) = -Pi.single 0 1 := funext fun i => by
  by_cases h : i = 0 <;> simp [modq, h]
include hi hy
theorem lone_sum {M : Type} [AddCommMonoid M] (f : ZMod 512 → Pair → M) (h0 : ∀ g, f g 0 = 0) :
    ∑ j ∈ e.S, f (byPlace e.S u.spin j) (u.y j) = f (byPlace e.S u.spin i) (rot (-byPlace e.S u.spin i) (Pi.single 0 (-1)), 0) := by
  rw [sum_eq_single_of_mem i hi fun j _ c => by rw [hy, Pi.single_eq_of_ne c, h0], hy, Pi.single_eq_same]
theorem lone_near (hb : 11 ≤ (G.row #e.D).b) : size (centred (nonces e u + ShortLived.column u.a.2)) ≤ 2046 := by
  have z (b : ℕ) : enc b 0 = 0 := funext fun i => by simp [ShortLived.enc, show q / (2 * q) = 0 by decide]
  have e3 : u.a.2.app (Pi.single 0 1) = ShortLived.column u.a.2 := app_one u.a.2
  have w : nonces e u = dec (enc (G.row #e.D).b (-ShortLived.column u.a.2)) := by
    rw [nonces, lone_sum hi hy (fun g y => rot g (enc (G.row #e.D).b (image u.a.2 y))) fun g => by
      rw [image_zero, z]; exact Common.scale_zero _]
    rw [Common.image, modq_zero, add_zero, modq_rot, app_rot, ShortLived.enc_rot, rot_rot_neg, minus_one, app_neg, e3]
  have := ShortLived.dec_sum_enc (G.row #e.D).b [-ShortLived.column u.a.2]
  rw [List.map_singleton, List.sum_singleton, List.sum_singleton, ← w, sub_neg_eq_add, pow_succ] at this
  have n : 2 ^ 11 ≤ 2 ^ (G.row #e.D).b := Nat.pow_le_pow_right two_pos hb
  generalize 2 ^ (G.row #e.D).b = N at this n
  generalize size _ = s at this
  by_contra c
  have := Nat.mul_le_mul_left (N * 2) (not_le.1 c)
  simp only [q, List.length_singleton] at *
  omega
theorem lone_shift (hb : 11 ≤ (G.row #e.D).b) (hR : (G.row #e.D).R ≤ 200000) : shift e u = 0 := by
  have near := lone_near hi hy hb
  have low := lowBits_stable (w := 0) (s := nonces e u + ShortLived.column u.a.2) (by rw [lowBits_zero, size_zero]; omega)
  rw [zero_add, lowBits_zero, zero_add] at low
  have s0 : ShortLived.score (G.row #e.D).R (nonces e u + rot ((0 : Fin 16).val : ℕ) (ShortLived.column u.a.2)) = 0 := by
    rw [Fin.val_zero, Nat.cast_zero, Common.rot_zero]
    refine sum_eq_zero fun k _ => ?_
    have a := size_le_iff_abs.1 near k
    rw [← low] at a
    rw [max_eq_right (by simp only [lowBits_form] at a; push_cast at a; linarith)]; rfl
  have : ShortLived.pick (G.row #e.D).R u.a.2 (nonces e u) = 0 := by
    rw [ShortLived.pick, (List.argmin_eq_some_iff (m := 0)).2 ⟨List.mem_finRange _, fun κ _ => ?_, fun κ _ _ => ?_⟩]
    · rfl
    · rw [s0]; exact sum_nonneg fun _ _ => sq_nonneg _
    · exact (show List.idxOf (0 : Fin 16) (List.finRange 16) = 0 by decide).trans_le (Nat.zero_le _)
  rw [shift, this]; rfl
theorem lone_passes (hb : 11 ≤ (G.row #e.D).b) (hR : (G.row #e.D).R ≤ 200000) (small : Small e u) (peak : G.Peak (challenge e H u)) :
    Passes e H u ∧ Common.weight (signature e H u).h = 0 := by
  have v := lone_near hi hy hb
  have κ := lone_shift hi hy hb hR
  rw [show nonces e u + ShortLived.column u.a.2 = commitment e u by rw [commitment, κ, Common.rot_zero]] at v
  have z : response e H u = scale (challenge e H u) (modq (secret e u).1) := by
    rw [response, κ, Common.rot_zero, lone_sum hi hy (fun g y => rot g (modq y.1)) fun g => by
      rw [Prod.fst_zero, modq_zero]; exact Common.scale_zero _]
    simp only [modq_rot, rot_rot_neg, minus_one, secret, modq_sum]
    abel
  have w : near e H u = scale (challenge e H u) (modq (low (key e u)) - modq (secret e u).2) := by
    rw [near, verifier_point, z, key_eq]
    simp only [app_scale, Common.image, Common.scale_add, Common.scale_sub]
    abel
  have ws : size (centred (near e H u)) ≤ 49 * 5296 := by
    have b : size (centred (modq (secret e u).2)) ≤ 1200 := (size_centred_modq _).trans small.2
    have c := (size_centred_modq _).trans (size_low_le (key e u))
    have d := size_sub (modq (low (key e u))) (modq (secret e u).2)
    rw [w]; exact size_scale_challenge _ (by omega)
  have gap := size_sub (commitment e u) (near e H u)
  have hints : Common.weight (signature e H u).h = 0 := by
    dsimp only [signature]
    exact no_hint (by rw [add_sub_cancel, high_small (by omega), high_small (r := commitment e u) (by omega)])
  refine ⟨⟨peak, ?_, by omega, hints.trans_le (Nat.zero_le _)⟩, hints⟩
  have b : size (centred (scale (challenge e H u) (modq (secret e u).1))) ≤ 49 * 10000 :=
    size_scale_challenge _ ((size_centred_modq _).trans small.1)
  rw [z]; omega
end

/-! ## A challenge under the peak -/
/-- 256 bytes at which SampleInBall gives 49 signs that lie under the peak at every root. -/
def calm : List (Fin 256) := [
  22, 40, 56, 8, 152, 232, 248, 200, 243, 167, 75, 31, 99, 87, 59, 234, 210, 53, 248, 200, 88, 168, 83, 135, 171, 255,
  195, 55, 155, 47, 51, 231, 139, 250, 216, 94, 108, 44, 236, 172, 108, 199, 235, 63, 3, 119, 219, 111, 115, 194, 202, 205,
  121, 181, 65, 221, 73, 69, 145, 237, 25, 253, 233, 0, 48, 200, 88, 168, 184, 35, 23, 251, 15, 147, 199, 235, 103, 11,
  223, 35, 23, 251, 15, 147, 98, 234, 210, 154, 234, 210, 154, 194, 202, 50, 122, 34, 170, 146, 245, 129, 29, 137, 133, 209,
  200, 88, 67, 237, 80, 64, 112, 224, 43, 127, 67, 183, 67, 183, 27, 175, 180, 212, 116, 148, 52, 124, 252, 124, 252, 124,
  252, 124, 252, 124, 252, 23, 251, 170, 146, 90, 130, 138, 242, 58, 226, 106, 237, 25, 213, 225, 253, 233, 101, 49, 13, 185,
  144, 128, 176, 72, 216, 40, 211, 61, 251, 15, 147, 199, 235, 63, 158, 118, 110, 6, 89, 21, 32, 208, 91, 239, 244, 20,
  180, 212, 116, 148, 52, 84, 244, 20, 180, 212, 116, 47, 51, 130, 192, 240, 96, 16, 0, 48, 160, 80, 64, 112, 224, 144,
  128, 176, 32, 208, 192, 240, 251, 15, 147, 200, 88, 67, 183, 27, 74, 178, 250, 162, 42, 18, 218, 2, 10, 114, 186, 98,
  234, 210, 154, 93, 201, 197, 57, 117, 1, 157, 9, 5, 81, 173, 116, 202, 4, 228, 68, 36, 132, 100]
def calmOut : Out := fun k => calm.getD k.val 0
set_option maxRecDepth 100000 in
theorem calm_low : ∀ j, ShortLived.charge (sampleInBall calmOut) j ≤ 640 * 2 ^ 32 := by decide +kernel
set_option maxRecDepth 100000 in
theorem calm_count : #{k | sampleInBall calmOut k ≠ 0} = 49 := by decide +kernel
set_option linter.constructorNameAsVariable false
theorem ball_of (o : Out) (n : #{k | sampleInBall o k ≠ 0} = 49) : sampleInBall o ∈ Ball := by
  rw [Ball, mem_filter, Fintype.mem_piFinset]
  exact ⟨fun k => by rcases sampleInBall_trit o k with h | h | h <;> simp [h], by convert n⟩
attribute [local irreducible] Ball sampleInBall
theorem calm_exists : ∃ o, sampleInBall o ∈ Ball ∧ ∀ j, ShortLived.charge (sampleInBall o) j ≤ 640 * 2 ^ 32 :=
  ⟨calmOut, ball_of _ calm_count, calm_low⟩

theorem radii : ∀ e ∈ Rows.table, e.R ≤ 200000 ∧ e.y1.head? = some 1 := by decide
theorem rowsSign_of (h : Reaches) : RowsSign := by
  intro large N T U C hN hC G e ok full L hL I
  have fit : G.Fit (1 / 2 ^ 77) := Rows.fit large N T U C hC (ok.1.trans ((card_le_univ _).trans (Fintype.card_fin _).le))
    (hN.trans_lt (by decide))
  refine ⟨fit, Rows.keeps large N T U C, stockBounded full L, fun S blank g Λ a x i hi => ?_⟩
  intro u drawn hx small peak
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hL.ne'
  obtain ⟨hR, hw⟩ := radii _ (Rows.entry_mem #e.D)
  obtain ⟨pass, none⟩ := lone_passes (u := u) hi rfl (fit.row _).1 hR small peak
  refine ⟨none, h G _ fit _ _ S e blank g Λ u ok (drawn.work _) ⟨hx, fun j _ => ?_⟩ ⟨rfl, rfl⟩ pass⟩
  by_cases c : j = i
  · subst c
    obtain ⟨ws, e1⟩ : ∃ ws, (Rows.entry #e.D).y1 = 1 :: ws := List.head?_eq_some_iff.1 hw
    rw [show u.y j = _ from Pi.single_eq_same ..]
    refine pair_mem (fun k => ?_) fun _ => zero_mem _
    rw [e1]
    refine small_mem _ ((natAbs_le_size _ k).trans ((size_rot _ _).trans_le (size_le_iff.2 fun l => ?_)))
    by_cases h : l = 0 <;> simp [h]
  · rw [show u.y j = 0 from Pi.single_eq_of_ne c _]
    exact pair_mem (fun _ => zero_mem _) fun _ => zero_mem _
theorem draw : Draw := by
  intro large N T U C hN G
  refine ⟨fun x h1 h2 => pair_mem (fun i => small_mem _ (size_le_iff.1 h1 i)) fun i => small_mem _ (size_le_iff.1 h2 i),
    fun e u h => ?_, fun full L => ?_, calm_exists⟩
  · have k {n b : ℕ} (v : Party G → Vec n ℤ) (hv : ∀ j, size (v j) ≤ b) : size (∑ j ∈ e.D, rot (byPlace e.D u.turn j) (v j)) ≤ 128 * b :=
      (size_sum_le _ _).trans ((sum_le_card_nsmul _ _ b fun j _ => (size_rot _ _).trans_le (hv j)).trans
        (Nat.mul_le_mul_right b (((card_le_univ _).trans (Fintype.card_fin _).le).trans hN)))
    exact ⟨(k _ fun j => (h j).1).trans (by decide), (k _ fun j => (h j).2).trans (by decide)⟩
  · have key : (0 : Pair) ∈ Stock.key.support := (PMF.mem_support_bind_iff _ _ _).2 ⟨0, box_zero 5 4 8 (by decide),
      (PMF.mem_support_bind_iff _ _ _).2 ⟨0, box_zero 6 4 8 (by decide), (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
    have l : N ≤ 256 := by omega
    exact ⟨⟨fun _ => ((0, Common.shown full (image (0 : Rho × Mat).2 0)), 0, 0), fun _ => ((), ()),
      fun i _ => (fun _ => Fin.castLE l i, fun _ => Fin.castLE l i)⟩, fun _ => ⟨0, key, 0, rfl⟩,
      fun _ => ⟨fun _ _ h => Fin.castLE_injective l (congrFun h 0), fun _ => rfl⟩⟩
end Flurry.Wit.Full
