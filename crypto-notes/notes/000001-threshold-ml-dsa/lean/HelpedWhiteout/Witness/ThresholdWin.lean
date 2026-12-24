import HelpedWhiteout.Witness.ThresholdClaims
import HelpedWhiteout.Proof.Base
import HelpedWhiteout.Proof.Shares
import Common.Tools.Verify
/-! # With T corrupt parties the forger wins -/
noncomputable section
namespace HelpedWhiteout.Wit
open Common Common.Hop Classical Finset Function
variable {G : Setting}

/-! ## The key is short, and the shares give it -/
theorem signed_short (x : ℕ) : (ShortLived.Draw.signed x).natAbs ≤ 143 := by
  have : ShortLived.Draw.size (x / 2) ≤ 143 := (List.length_filter_le ..).trans (by simp)
  unfold ShortLived.Draw.signed; split_ifs <;> simpa using this
theorem base_short {a : ℤ} (h : a ∈ ShortLived.Draw.base.support) : a.natAbs ≤ 143 := by
  rw [ShortLived.Draw.base, PMF.monad_map_eq_map, PMF.support_map] at h
  exact h.elim fun v e => e.2 ▸ signed_short _
theorem value_short {v : ℤ} (h : v ∈ (ShortLived.Draw.value [1, 5]).support) : v.natAbs ≤ 858 := by
  simp only [ShortLived.Draw.value, List.foldl, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, ⟨_, rfl, x, hx, rfl⟩, y, hy, rfl⟩ := h
  have := base_short hx
  have := base_short hy
  omega
theorem mem_each {n : ℕ} {β : Type} {p : Fin n → PMF β} {v : Fin n → β} (h : v ∈ (each n p).support) (i) : v i ∈ (p i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [each, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨a, ha, u, hu, rfl⟩ := h
    cases i using Fin.cases
    exacts [ha, ih hu _]
theorem key_short {s : Pair} (h : s ∈ (ShortLived.Draw.pair [1, 5] [1, 5]).support) : size s.1 ≤ 858 ∧ size s.2 ≤ 858 := by
  simp only [ShortLived.Draw.pair, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨a, ha, c, hc, rfl⟩ := h
  exact ⟨size_le_iff.2 fun i => value_short (mem_each ha i), size_le_iff.2 fun i => value_short (mem_each hc i)⟩
theorem rebuilt_eq (hN : G.N < G.p) (hT : 0 < G.T) (hC : G.T ≤ #G.C) (hp : 2 * 858 < G.p) {s : Vec 5 ℤ} (hs : size s ≤ 858) (a) :
    rebuilt (fun i => if i ∈ G.C then shares (modp s) a i else 0) = s := by
  funext k
  rw [rebuilt, sum_congr rfl fun j h => by rw [if_pos h], rebuilds G hN hT _ a _ hC, modp, ZMod.valMinAbs_spec]
  have := size_le_iff.1 hs k
  exact ⟨rfl, by constructor <;> omega⟩

/-! ## The signature passes -/
/-- The signature at the function H, from the first part of the key. -/
def signed (H : Bytes → Out) (pk : PK) (s : Vec 5 ℤ) : Sig :=
  let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ [])) ++ w1Encode (highBits 0)))
  let z := scale (sampleInBall (H ct)) (modq s); let u := pk.A.app z - scale (sampleInBall (H ct)) (scaleUp pk.t1)
  ⟨ct, z, makeHint (0 - u) u⟩
theorem gap_eq (A : Mat) (c : Fin 256 → ℤ) (s : Pair) : 0 - (A.app (scale c (modq s.1)) - scale c (scaleUp (high (image A s)))) =
    scale c (modq s.2) - scale c (modq (low (image A s))) := by
  rw [verifier_point]
  generalize scale c (modq (low (image A s))) = x
  simp only [Common.image, app_scale, scale_add]
  abel
theorem scale_short (o : Out) {n : ℕ} {v : Vec n ℤ} (h : size v ≤ 858) : size (centred (scale (sampleInBall o) (modq v))) ≤ 49 * 858 :=
  size_scale_challenge o ((size_centred_modq v).trans h)
theorem hints_fit (a : Rho × Mat) {s : Pair} (h : size s.2 ≤ 858) (o : Out) (ct : Bytes) :
    let pk := PK.of a (image a.2 s); let z := scale (sampleInBall o) (modq s.1)
    let u := pk.A.app z - scale (sampleInBall o) (scaleUp pk.t1)
    w1At pk ⟨ct, z, makeHint (0 - u) u⟩ o = highBits 0 := by
  refine w1At_of_close ?_
  simp only [PK.of]
  rw [gap_eq]
  exact (size_sub ..).trans_lt ((add_le_add (scale_short o h) (size_challenge_low o _)).trans_lt (by norm_num))
theorem signed_passes (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (h1 : size s.1 ≤ 858) (h2 : size s.2 ≤ 858) :
    let pk := PK.of a (image a.2 s); let σ := signed H pk s.1
    size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H (take 64 (H (take 64 (H pk.encode) ++ [])) ++ w1Encode (w1At pk σ (H σ.ct)))) := by
  simp only [signed]
  rw [hints_fit a h2]
  exact ⟨(scale_short _ h1).trans_lt (by norm_num), rfl⟩

/-! ## The run -/
theorem wins_start (msg : Bytes) (σ : Sig) {ok : Prop} (h : ok) (x) : Wins (G := G) (w := 1) ⟨msg, 1, le_rfl, fun _ => σ⟩ ok x .start := by
  refine ⟨h, fun (i j : Fin 1) _ => Subsingleton.elim i j, ?_, .inl ⟨[], fun b ⟨⟨j, hj⟩, d⟩ => ?_, .nil⟩⟩
  · rw [Set.eq_empty_of_forall_notMem (s := complete _ _) fun rq ⟨b, _, ⟨j, hj⟩, d⟩ => List.not_mem_nil (d j hj)]
    simp
  · obtain ⟨_, _, m⟩ := d j hj
    exact absurd m List.not_mem_nil
theorem chance_one {I Q α Z σ : Type} {R : Q → Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : PMF (I × σ)}
    {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {A : I → Prog Q R α}
    (e : ∀ g, ∀ y ∈ f.support, fixed g ((A y.1).serve h y.2 >>= fun r => l r.1 r.2) = .pure true) :
    (Game.on ν (sample f) h l).chance A = 1 := by
  refine le_antisymm (chance_le_one ..) ?_
  have := lazy_le ν (pure true) (play (sample f) h l A) (pure false) 1 0 fun g => by
    refine le_trans ?_ (le_self_add.trans le_self_add)
    rw [one_mul]
    exact le_trans (le_mean f fun y m => (congrArg (· true) (e g y m)).ge) (bind_true f _).ge
  rw [chance_on, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (by simpa [lazy_pure] using this)
/-- The forger's calls, as a program on H alone. -/
def sign (pk : PK) (s : Vec 5 ℤ) : P (Output 1) := do
  let ch ← challengeOf call (← digest call pk []) (highBits 0)
  let z := scale ch.2 (modq s); let u := pk.A.app z - scale ch.2 (scaleUp pk.t1)
  pure ⟨[], 1, le_rfl, fun _ => ⟨ch.1, z, makeHint (0 - u) u⟩⟩
theorem forger_eq {i : Input G} (h : size (rebuilt i.share) ≤ 858) :
    forger G i = (sign (.of i.a i.t) (rebuilt i.share)).via fun y => call (Move.ask (.h y)) := by
  simp only [forger, if_pos h, sign, Common.via_bind, via_challengeOf', via_digest', via_call, Common.via_pure]
theorem serve_hash {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {H : Bytes → Prog Q R Out} {H' : Bytes → Prog Q' R' Out}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ y s, (H y).serve h s = (·, s) <$> H' y) (p : P α) (s : σ) :
    (p.via H).serve h s = (·, s) <$> p.via H' := by
  rw [serve_via, show (fun y s => (H y).serve h s) = _ from funext₂ e, serve_still]
/-- The whole run, as a program on H alone. -/
def whole (pk : PK) (s : Vec 5 ℤ) (G : Setting) : P Bool := do
  let _ ← call pk.encode; let f ← sign pk s
  (fun r => decide (Wins (G := G) f r.1 r.2 .start)) <$> verified call pk f
theorem run_eq {i : Input G} (h : size (rebuilt i.share) ≤ 858) :
    (desk (judge Wins)).run (forger G) i = (whole (.of i.a i.t) (rebuilt i.share) G).via hashH := by
  have e (tr) := serve_hash (α := Output 1) (H := fun y => call (Move.ask (.h y))) (H' := hashH) (h := fun x s => step (G := G) tr s x)
    fun _ _ => serve_call ..
  simp only [desk_run, forger_eq h, e, whole, judge, verified, Common.via_bind, Common.via_map, via_call, Common.via_each, via_verify',
    via_recompute', Common.via_pure, bind_map_left]
theorem noDraw_whole (pk s) : NoDraw (whole pk s G) :=
  fun _ => noDraw_bind (p := sign pk s) (fun _ _ _ _ => trivial) fun _ => noDraw_map _ (noDraw_verified noDraw_call ..)
theorem eval_whole (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (h1 : size s.1 ≤ 858) (h2 : size s.2 ≤ 858) :
    eval (V := fun _ => Out) H (whole (.of a (image a.2 s)) s.1 G) = true := by
  have e (pk) : eval (V := fun _ => Out) H (sign pk s.1) = ⟨[], 1, le_rfl, fun _ => signed H pk s.1⟩ := by
    simp only [sign, challengeOf, digest, eval_bind, eval_call, eval_pure, signed]
  rw [whole, eval_bind, eval_bind, e, eval_map, eval_verified]
  have := signed_passes H a h1 h2
  dsimp only at this
  generalize signed H _ s.1 = σ at this ⊢
  refine decide_eq_true (wins_start [] σ (fun _ => ?_) _)
  unfold w1At at this
  simpa only [readAt, eval_call] using this
theorem wins (hN : G.N < G.p) (hT : 0 < G.T) (hC : G.T ≤ #G.C) (hp : 2 * 858 < G.p) (hk : G.key = ShortLived.Draw.pair [1, 5] [1, 5]) :
    odds (forger G) Wins = 1 := by
  refine chance_one _ fun g y m => ?_
  simp only [dealer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
  obtain ⟨a, -, s, hs, F, -, key, -, rfl⟩ := m
  obtain ⟨h1, h2⟩ := key_short (hk ▸ hs)
  have e := rebuilt_eq hN hT hC hp h1 F
  rw [run_eq (e.symm ▸ h1), serve_hash (H' := fun y => call (Point.h y)) fun _ _ => serve_call .., bind_map_left, bind_pure,
    fixed_eval g (noDraw_via (noDraw_whole _ _) fun _ => noDraw_call _), eval_via]
  dsimp only
  rw [e, eval_whole _ a h1 h2]
end HelpedWhiteout.Wit
