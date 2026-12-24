import RangeKeys.Witness.SteadyStatement
import RangeKeys.Witness.Lax
import RangeKeys.Witness.DriveLists
import RangeKeys.Proof.Sampler
/-! # Proofs of the runs under identity keys that bind -/
set_option maxRecDepth 4000
noncomputable section
namespace RangeKeys.Witness
open Common ShortLived Classical Finset Function

theorem high_up (t1 : Vec 6 (Fin 1024)) : high (scaleUp t1) = t1 := by
  funext i
  have h := (t1 i).isLt
  have e : ((scaleUp t1 i).val : ℤ) = (t1 i).val * 8192 := by
    have : scaleUp t1 i = (((t1 i).val * 8192 : ℕ) : Fq) := by simp [scaleUp]; norm_num
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by unfold q; omega)]; push_cast; ring
  have h1 := high_val (scaleUp t1) i
  have h2 : low (scaleUp t1) i = 0 := by simp only [low_form, modpm, e]; split_ifs <;> omega
  exact Fin.ext (by omega)
theorem loop_some {Z α : Type} {V : Z → Type} {g : (z : Z) → V z} (p : Prog Z V (Option α)) {a : α} (L : ℕ)
    (ha : some a ∈ (fixed g (firstSome p L)).support) : some a ∈ (fixed g p).support := by
  induction L with
  | zero => exact nomatch (PMF.mem_support_pure_iff ..).1 ha
  | succ L ih =>
    rw [firstSome, fixed_bind, PMF.mem_support_bind_iff] at ha
    obtain ⟨r, hr, ha⟩ := ha
    cases r with
    | none => exact ih ha
    | some b => exact (PMF.mem_support_pure_iff ..).1 ha ▸ hr
theorem short_box {n : ℕ} {v : Vec n ℤ} (h : v ∈ (boxInt n (-4) 8).support) : size v ≤ 4 :=
  size_le_iff.2 fun i => by have := boxInt_range h i; omega
theorem short_key {s : Pair} (h : s ∈ Stock.key.support) : size s.1 ≤ 4 ∧ size s.2 ≤ 4 := by
  obtain ⟨x, hx, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h
  exact ⟨short_box hx, short_box hy⟩
/-- On the nonce 0 the verifier recomputes the point 0 with no hint. -/
theorem w1At_onZero (a : Rho × Mat) {s : Pair} (hs : size s.2 ≤ 4) (ct : Bytes) (o : Out) :
    w1At (.of a (image a.2 s)) ⟨ct, scale (sampleInBall o) (modq s.1), fun _ => false⟩ o = 0 := by
  have e : a.2.app (scale (sampleInBall o) (modq s.1)) - scale (sampleInBall o) (scaleUp (high (image a.2 s))) =
      0 + (scale (sampleInBall o) (modq (low (image a.2 s))) - scale (sampleInBall o) (modq s.2)) := by
    rw [verifier_point]
    simp only [Common.image, app_scale, scale_add]
    abel
  have h0 := size_challenge_low o (image a.2 s)
  have h2 : size (centred (scale (sampleInBall o) (modq s.2))) ≤ 49 * 4 :=
    size_scale_challenge o ((size_centred_modq _).trans hs)
  have z1 : lowBits (0 : Vec 6 Fq) = 0 := by funext i; simp only [lowBits_form, Pi.zero_apply]; decide
  have z2 : highBits (0 : Vec 6 Fq) = 0 := by funext i; simp only [highBits_form, Pi.zero_apply]; decide
  have h3 := highBits_stable (w := 0)
    (s := scale (sampleInBall o) (modq (low (image a.2 s))) - scale (sampleInBall o) (modq s.2))
    (by have := size_sub (scale (sampleInBall o) (modq (low (image a.2 s)))) (scale (sampleInBall o) (modq s.2))
        rw [z1, size_zero]; omega)
  rw [w1At_eq, ← z2, ← h3, ← e]
  exact (congrFun highBits_fun _).symm
theorem fixed_digest (H : Bytes → Out) (pk : PK) (m : Bytes) : fixed H (digest call pk m : Prog Bytes (fun _ => Out) _) =
    .pure (take 64 (H (take 64 (H pk.encode) ++ m))) := rfl
theorem fixed_challenge (H : Bytes → Out) (mu : Bytes) (w : Vec 6 (ZMod 16)) :
    fixed H (challengeOf call mu w : Prog Bytes (fun _ => Out) _) =
      .pure (take 48 (H (mu ++ w1Encode w)), sampleInBall (H (take 48 (H (mu ++ w1Encode w))))) := rfl
theorem fixed_answer (H : Bytes → Out) (pk : PK) (m : Bytes) (w : Vec 6 (ZMod 16)) (v : Vec 5 Fq) {mu ct : Bytes}
    (e1 : mu = take 64 (H (take 64 (H pk.encode) ++ m))) (e2 : ct = take 48 (H (mu ++ w1Encode w))) :
    fixed H (do let x ← challengeOf call (← digest call pk m) w; pure (⟨x.1, scale x.2 v, fun _ => false⟩ : Sig) :
      Prog Bytes (fun _ => Out) Sig) = .pure ⟨ct, scale (sampleInBall (H ct)) v, fun _ => false⟩ := by
  refine (fixed_then ((fixed_digest H pk m).trans (congrArg PMF.pure e1.symm)) _).trans ?_
  refine (fixed_then (x := (ct, sampleInBall (H ct))) (by rw [e2]; exact fixed_challenge H mu w) _).trans ?_
  generalize sampleInBall (H ct) = c
  rfl
theorem fixed_some {β : Type} (H : Bytes → Out) {p : Prog Bytes (fun _ => Out) β} {x : β} (e : fixed H p = .pure x) :
    fixed H (some <$> p) = .pure (some x) := fixed_then e fun y => pure (some y)
theorem fixed_sign (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair) (m : Bytes) :
    fixed H (Stock.sign call 55 L a s m : Prog Bytes (fun _ => Out) _) = fixed H (firstSome
      (Stock.attempt call 55 a.2 s (take 64 (H (take 64 (H (PK.of a (image a.2 s)).encode) ++ m)))) L) := by
  generalize hp : PK.of a (image a.2 s) = pk
  unfold Stock.sign; rw [hp]; rfl
theorem fixed_attempt (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) :
    fixed H (Stock.attempt call 55 A s mu : Prog Bytes (fun _ => Out) _) =
      fixed H (Stock.attempt (fun x => pure (H x)) 55 A s mu : Prog Bytes (fun _ => Out) _) := rfl
theorem zero_tests (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) {mu ct : Bytes}
    (e : ct = take 48 (H (mu ++ w1Encode 0))) {σ : Sig} (hσ : σ = ⟨ct, scale (sampleInBall (H ct)) (modq s.1), fun _ => false⟩) :
    size (centred σ.z) < 524288 - 196 ∧ weight σ.h ≤ 55 ∧
      σ.ct = take 48 (H (mu ++ w1Encode (w1At (.of a (image a.2 s)) σ (H σ.ct)))) := by
  have h1 : size (centred (scale (sampleInBall (H ct)) (modq s.1))) ≤ 49 * 4 :=
    size_scale_challenge (H ct) ((size_centred_modq _).trans hs.1)
  have h2 := w1At_onZero a hs.2 ct (H ct)
  subst hσ
  dsimp only
  rw [h2]
  exact ⟨by omega, by simp [weight], e⟩
theorem steady_under (H : Bytes → Out) : ∀ k ∈ (fixed H steady.keygen).support, ∀ m,
    ∀ o ∈ (fixed H (steady.sign k.2 m)).support, ∃ σ, o = some σ ∧ fixed H (steady.verify k.1 m σ) = .pure True := by
  intro k hk m o ho
  obtain ⟨a, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
  obtain ⟨s, hs, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hk
  have short := short_key hs
  have pk : PK.of a (shown false (image a.2 s)) = PK.of a (image a.2 s) := by
    simp only [PK.of, shown, Bool.false_eq_true, if_false, high_up]
  have test (σ : Sig) (h : size (centred σ.z) < 524288 - 196 ∧ weight σ.h ≤ 55 ∧ σ.ct = take 48 (H (take 64 (H (take 64
      (H (PK.of a (image a.2 s)).encode) ++ m)) ++ w1Encode (w1At (.of a (image a.2 s)) σ (H σ.ct))))) :
      fixed H (accepts call 55 (.of a (shown false (image a.2 s))) m σ : Prog Bytes (fun _ => Out) Prop) = .pure True := by
    rw [pk]
    exact (Nilas.fixed_accepts ..).trans (congrArg PMF.pure (eq_true ⟨⟨h.1, h.2.2⟩, h.2.1⟩))
  have ho : o ∈ (fixed H (Stock.sign call 55 1000 a s m >>= fun r =>
      r.elim (some <$> onZero a s m) fun σ => pure (some σ))).support := ho
  rw [fixed_bind] at ho
  obtain ⟨r, hr, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
  cases r with
  | some σ =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    rw [fixed_sign] at hr
    have h1 := loop_some _ 1000 hr
    rw [fixed_attempt] at h1
    exact ⟨σ, rfl, test σ (Stock.attempt_passes H H 55 a short.2 _ h1)⟩
  | none =>
    obtain ⟨mu, hmu⟩ : ∃ mu, mu = take 64 (H (take 64 (H (PK.of a (image a.2 s)).encode) ++ m)) := ⟨_, rfl⟩
    obtain ⟨ct, hct⟩ : ∃ ct, ct = take 48 (H (mu ++ w1Encode 0)) := ⟨_, rfl⟩
    have e : fixed H (some <$> onZero a s m) =
        .pure (some ⟨ct, scale (sampleInBall (H ct)) (modq s.1), fun _ => false⟩) := by
      refine fixed_some H ?_
      unfold onZero
      exact fixed_answer H _ m 0 _ hmu hct
    have ho : o ∈ (fixed H (some <$> onZero a s m)).support := ho
    rw [e] at ho
    rw [← hmu] at test
    exact ⟨_, (PMF.mem_support_pure_iff _ _).1 ho, test _ (zero_tests H a short hct rfl)⟩
theorem steadySigns : SteadySigns := by
  rintro ⟨N, U, L, B, Λ, ks, ny, b, R, C, sh, no, Γ, str⟩ rfl
  refine ⟨fun g k hk m o ho => ?_, steady_under⟩
  rw [fixed_via g (u := fun x => g (.h x)) (fun _ => rfl)] at hk ho
  obtain ⟨σ, e, h⟩ := steady_under _ k hk m o ho
  exact ⟨σ, e, (fixed_via g (u := fun x => g (.h x)) (fun _ => rfl) _).trans h⟩

theorem steady_calls : steady.keygen.Calls (fun _ => true) 2006 ∧ (∀ k m, (steady.sign k m).Calls (fun _ => true) 2006) ∧
    ∀ k m σ, (steady.verify k m σ).Calls (fun _ => true) 2006 := by
  have one (x : Bytes) : (call x : Prog Bytes (fun _ => Out) Out).Calls (fun _ => true) 1 := Prog.Calls.call_one x
  refine ⟨fun _ _ => trivial, fun k m => ?_, fun k m σ => ?_⟩
  · have zero : (onZero k.1 k.2 m).Calls (fun _ => true) 4 :=
      Prog.Calls.bind_le (Prog.Calls.digest (k := 1) one _ m) (fun mu => Prog.Calls.bind_le (b := 0)
        (Prog.Calls.challengeOf (k := 1) one mu 0) (fun _ => trivial) (le_refl (2 * 1 + 0))) (by norm_num)
    unfold steady
    refine Prog.Calls.bind_le (b := 4) (Prog.Calls.sign (k := 1) one 55 1000 k.1 k.2 m) (fun r => ?_) (by norm_num)
    cases r with
    | some σ => trivial
    | none => exact Prog.Calls.map zero
  · unfold steady
    exact (Prog.Calls.accepts (k := 1) one 55 _ m σ).mono (by norm_num)
theorem steady_met {N : ℕ} (U L : ℕ) {C : Finset (Fin N)} (pre : Bytes) (w : Row) (h1 : 1 ≤ N) (h2 : N ≤ 128)
    (hC : #C ≤ (N - 1) / 3) : (∃ E, (steadily N U L C w pre).Fit E 2006) ∧ ∃ d : Deal (steadily N U L C w pre), d.Ok := by
  set G := steadily N U L C w pre
  refine ⟨?_, ?_⟩
  · obtain ⟨T, hT, hc⟩ := exists_superset_card_eq hC (by rw [Fintype.card_fin]; omega)
    refine ⟨(T.orderEmbOfFin hc).toEmbedding, ⟨h1, h2⟩, fun j hj => ?_, fun pk terms pk' terms' e => ?_, steady_calls⟩
    · have : j ∈ Set.range (T.orderEmbOfFin hc) := by rw [range_orderEmbOfFin]; exact hT hj
      exact this
    · have e : pre ++ pk.encode ++ terms = pre ++ pk'.encode ++ terms' := e
      rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at e
      exact (List.append_inj e (by rw [PK.length_encode, PK.length_encode])).1
  · have hΛ : G.Λ = 16 + G.ny + 48 := rfl
    refine ⟨⟨univ, fun _ _ => 0, fun _ => ⟨0, by omega⟩, fun _ n => ⟨16 + min n G.ny, by omega⟩⟩, ?_, fun i => ⟨?_, fun n => ?_, ?_⟩⟩
    · show (N - 1) / 3 + 1 ≤ #(univ : Finset (Fin N)); rw [card_univ, Fintype.card_fin]; omega
    · show 0 < 16; omega
    · show 16 ≤ 16 + _; omega
    · intro n hn n' hn' e
      have := congrArg Fin.val e
      simp only [Set.mem_Iio] at hn hn'
      simp only at this; omega
theorem tooLong_fails (H : Bytes → Out) (k : steady.PK) (m : Bytes) : fixed H (steady.verify k m tooLong) = .pure False := by
  refine (Nilas.fixed_accepts H 55 (.of k.1 k.2) m tooLong).trans (congrArg PMF.pure (eq_false fun h => ?_))
  have := (size_lt_iff (by norm_num)).1 h.1.1 0
  exact absurd this (by simp only [tooLong, centred]; decide)
theorem laxAtRows : LaxAtRows := by
  intro N U L C pre w hw h1 h2 hC hL G
  obtain ⟨⟨E, hE⟩, d, hd⟩ := steady_met U L pre w (by omega) h2 hC.le
  refine ⟨⟨E, hE⟩, ⟨hw, rfl, rfl, rfl, rfl, rfl, hL⟩, fun κ => ?_⟩
  obtain ⟨⟨K, S, i₀, hP⟩, h⟩ := guardNeeded G E 2006 hE (by show 1 ≤ (N - 1) / 3; omega) hC κ d hd
  obtain ⟨-, b1, b2⟩ := h K S i₀ tooLong hP
  exact ⟨d, K, S, i₀, b1 (steadySigns G rfl).1, b2 fun g k m =>
    (fixed_via g (u := fun x => g (.h x)) (fun _ => rfl) _).trans (tooLong_fails _ k m)⟩
theorem top_block : Draw.signed (Draw.num fun _ => 255) = 0 := by decide +kernel
/-- The sampler gives each vector with values -1, 0 and 1, since its first weight is 1. -/
theorem shape_small {ws ws' : List ℕ} (h : ws.getD 0 0 = 1) (h' : ws'.getD 0 0 = 1) (y : Pair) (h1 : size y.1 ≤ 1) (h2 : size y.2 ≤ 1) :
    ∃ u, Sampler.shapeOf ws ws' u = y := by
  have one (l : List ℕ) (e : l.getD 0 0 = 1) (n : ℕ) (v : ℤ) (hv : v.natAbs ≤ 1) : ∃ u : Fin (n + 1) → Sampler.Block, Sampler.coef l u = v := by
    obtain ⟨u, hu⟩ : ∃ u : Sampler.Block, Draw.signed (Draw.num u) = v := by
      rcases (by omega : v = 0 ∨ v = 1 ∨ v = -1) with rfl | rfl | rfl
      exacts [⟨_, top_block⟩, ⟨fun i => if i = 15 then 240 else 254, by decide +kernel⟩, ⟨fun i => if i = 15 then 240 else 255, by decide +kernel⟩]
    refine ⟨Fin.cons u fun _ _ => 255, ?_⟩
    simp only [Sampler.coef, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, top_block, mul_zero, sum_const_zero, Fin.val_zero, e, hu]
    simp
  choose u hu using fun i => one ws h 4 (y.1 i) (size_le_iff.1 h1 i)
  choose u' hu' using fun i => one ws' h' 3 (y.2 i) (size_le_iff.1 h2 i)
  exact ⟨(u, u'), Prod.ext (funext hu) (funext hu')⟩
theorem rows_first : ∀ w ∈ rows, (w.s1.getD 0 0 = 1 ∧ w.s2.getD 0 0 = 1) ∧ (w.y1.getD 0 0 = 1 ∧ w.y2.getD 0 0 = 1) ∧
    2402 ≤ w.B ∧ 9 ≤ w.b ∧ w.R ≤ 250000 := by unfold rows; decide
theorem dealing_small (G : Setting) {w} (hw : w ∈ rows) (n b) (y : Pair) (h1 : size y.1 ≤ 1) (h2 : size y.2 ≤ 1) :
    ∃ u, (Sampler.dealing G w n).shape b u = y := by
  obtain ⟨a1, a2, -⟩ := rows_first w hw
  by_cases c : b.val < G.ks <;> simp only [Sampler.dealing, c, if_true, if_false]
  exacts [shape_small a1.1 a1.2 y h1 h2, shape_small a2.1 a2.2 y h1 h2]
theorem runAtRows : RunAtRows := by
  intro N U L C pre w hw h1 h2 hC hL1 hL code most reps terms hm inj G Y X
  obtain ⟨⟨E, hE⟩, hd⟩ := steady_met U L pre w h1 h2 hC.le
  have row : G.OnRow w := ⟨hw, rfl, rfl, rfl, rfl, rfl, hL⟩
  have cut {l l' : Lists.Listing Y} {pk pk' : PK} (e : Y.str l pk = Y.str l' pk') : pk.encode = pk'.encode ∧ code l = code l' := by
    have e : pre ++ pk.encode ++ code l = pre ++ pk'.encode ++ code l' := e
    rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at e
    exact List.append_inj e (by rw [PK.length_encode, PK.length_encode])
  refine ⟨row, Sampler.fits G w row reps, ⟨E, hE, hC, fun l pk l' pk' e => ⟨inj (cut e).2, (cut e).1⟩⟩,
    fun κ msg => ?_⟩
  obtain ⟨-, -, hB, hb, hR⟩ := rows_first w hw
  refine Lists.Run.calm_run ⟨⟨h1, h2⟩, ⟨?_, fun i j x hi hj => Option.some.inj (hi.trans hj.symm)⟩, hm, fun _ _ e => (cut e).1⟩
    (dealing_small G hw reps) hL1 ?_ hB hb hR hd (steadySigns G rfl).2 msg
  · exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ => Option.some_ne_none _)).trans_le (Nat.zero_le _)
  · exact Nat.div_pos (by have : 1 ≤ L * ((N - 1) / 3 + 1) := Nat.mul_pos hL1 (Nat.succ_pos _); omega) h1
end RangeKeys.Witness
