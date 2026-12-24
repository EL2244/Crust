import Graupel.Adaptive.Proof.Bytes
import Graupel.Adaptive.Proof.Whole
/-! # The table sampler over a whole run -/
noncomputable section
namespace Graupel.Adaptive
open Classical Real Finset Function Common Common.Gauss
open scoped ENNReal
variable {N G : ℕ} [NeZero G] {α β : Type} {ok : Sum N → Prop}

theorem ratio_run {Q σ : Type} {R : Q → Type} {h h' : (z : Q) → σ → PMF (R z × σ)} {w : Q → ℝ}
    (hh : ∀ z s, RatioLe (.ofReal (exp (w z))) (h z s) (h' z s)) : ∀ {p : Prog Q R α} {W : ℝ} (s : σ), Adds w p W →
    RatioLe (.ofReal (exp W)) (lawWith h p s) (lawWith h' p s)
  | .ret _, _, _, a => .of_eq rfl (ENNReal.one_le_ofReal.2 (one_le_exp a))
  | .draw d _, _, s, a => .bind_right d fun b _ => ratio_run hh s (a b)
  | .ask z _, W, s, a => by
    have := (hh z s).bind fun r _ => ratio_run hh r.2 (a r.1)
    rwa [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_sub_cancel] at this

/-! ## A box that forgets the bytes of corrupted parties -/
abbrev Stored (N : ℕ) := List (Finset (Fin N) × (Fin N → NoiseBytes))
def mask (H : Finset (Fin N)) (u : Fin N → NoiseBytes) : Fin N → NoiseBytes := fun j => if j ∈ H then u j else 0
def coinBox (ok : Sum N → Prop) (one : Noise → ℤ → PMF (ℤ × ℤ × NoiseBytes)) :
    (z : Step N (Sum N) Unit) → Stored N → PMF (z.Reply × Stored N)
  | .close x, s => if ok x ∧ x.H.Nonempty then (each N fun j => one x.d (x.C j)).map fun v =>
      ((∑ i ∈ x.H, (v i).2.1) % x.m, (x.H, mask x.H fun j => (v j).2.2) :: s) else .pure (0, s)
  | .corrupt i _, s => .pure (s.map fun a => if i ∈ a.1 ∧ 2 ≤ #a.1 then some (a.2 i) else none,
      s.map fun a => if 2 ≤ #a.1 then (a.1.erase i, mask (a.1.erase i) a.2) else a)
theorem mask_mask {H K : Finset (Fin N)} (h : K ⊆ H) (u : Fin N → NoiseBytes) : mask K (mask H u) = mask K u :=
  funext fun j => by by_cases m : j ∈ K <;> simp [mask, m, @h j]

theorem table_eq (p : Prog (Step N (Sum N) Unit) Step.Reply α) (g : α → ℝ≥0∞) :
    mean (lawWith (tableBox ok) p []) (fun r => g r.1) =
      mean (lawWith (coinBox ok fun d C => (unif _).map (drawn d C)) p []) fun r => g r.1 := by
  have := lawWith_abs (h := tableBox ok) (List.map fun a => (a.1, mask a.1 a.2))
    (h' := coinBox ok fun d C => (unif _).map (drawn d C)) (fun z s => by
      cases z with
      | close x =>
        simp only [tableBox, coinBox]
        split_ifs
        · rw [Lock.each_pmf_map, ← Lock.unif_each, PMF.map_comp, PMF.map_comp]; rfl
        · exact PMF.pure_map ..
      | corrupt i _ =>
        simp only [tableBox, coinBox, PMF.pure_map, List.map_map]
        congr 2 <;> refine List.map_congr_left fun a _ => ?_ <;> simp only [comp] <;> split_ifs with h
        · simp [mask, h.1]
        · rfl
        · rw [mask_mask (erase_subset ..)]
        · rfl) p []
  rw [List.map_nil] at this
  rw [← this, mean_map]

theorem coin_ratio (hN : N ≤ 128) (z : Step N (Sum N) Unit) (s : Stored N) :
    RatioLe (.ofReal (exp (match z with | .close x => if ok x then 128 / 2 ^ 98 else 0 | .corrupt .. => 0)))
      (coinBox ok (fun d C => (unif _).map (drawn d C)) z s) (coinBox ok joint z s) := by
  cases z with
  | corrupt i _ => exact .of_eq rfl (by simp)
  | close x =>
    by_cases h : ok x ∧ x.H.Nonempty
    · simp only [coinBox, if_pos h, if_pos h.1]
      refine ((ratioLe_each_pow N fun j => joint_ratio x.d (x.C j)).mono ?_).map _
      rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
      have : (N : ℝ) ≤ 128 := by exact_mod_cast hN
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by linarith))
    · simp only [coinBox, if_neg h]
      exact .of_eq rfl (ENNReal.one_le_ofReal.2 (one_le_exp (by split_ifs <;> norm_num)))

/-! ## Bytes drawn at the corruption -/
variable (G) in
def value (x : Sum N) (e : Fin N → ℤ) : Value N :=
  ⟨(kind x.d).deviation, fun j => ((x.C j + e j : ℤ) : ℝ) / 2 ^ x.d.bits, x.H, x.t - ∑ i ∈ x.H, (x.C i : ℝ) / 2 ^ x.d.bits,
    if x.d = .lock then 2 ^ 11 * 1.5 / 769 else 0, if x.d = .lock then lockError G else .pure 0, x.m⟩
theorem value_is (x : Sum N) (e : Fin N → ℤ) (h : x.H.Nonempty) : (value G x e).Is G (kind x.d) :=
  ⟨kind_ne _, rfl, h, by by_cases k : x.d = .lock <;> simp [value, kind_place, k]⟩
variable (G) in
def late (ok : Sum N → Prop) : (z : Step N (Sum N) Unit) → List (Sum N × (Fin N → ℤ)) →
    Prog (Ask N) Ask.Reply (z.Reply × List (Sum N × (Fin N → ℤ)))
  | .close x, s => if ok x ∧ x.H.Nonempty then
      .draw (each N fun _ => roundCoin x.d.bits) fun e => .ask (.close (value G x e)) fun R => .ret (R, (x, e) :: s)
    else .ret (0, s)
  | .corrupt i _, s => .ask (.corrupt i) fun y =>
      .draw (bytesAll i ((s.map fun a => (a.1.d, a.2)).zip ((s.map fun a => a.1.C i).zip y))) fun u => .ret (u, s)

/-- A request with its remainders, the parties that are left and the draws. -/
abbrev Pending (N : ℕ) := (Sum N × (Fin N → ℤ)) × Finset (Fin N) × (Fin N → ℤ)
def Pending.bytes (a : Pending N) (j : Fin N) : PMF NoiseBytes :=
  bytesFor a.1.1.d (2 ^ a.1.1.d.bits * a.2.2 j - a.1.1.C j - a.1.2 j)
def Pending.fall (i : Fin N) (a : Pending N) : Pending N := if 2 ≤ #a.2.1 then (a.1, a.2.1.erase i, a.2.2) else a
variable (G) in
def Pending.held (a : Pending N) : Value N × (Fin N → ℤ) := ({ value G a.1.1 a.1.2 with H := a.2.1 }, only a.2.1 a.2.2)
def lift : List (Pending N) → (Stored N → ℝ≥0∞) → ℝ≥0∞
  | [], K => K []
  | a :: s, K => mean (each N a.bytes) fun u => lift s fun t => K ((a.2.1, mask a.2.1 u) :: t)

theorem lift_mean (d : PMF β) : ∀ (s : List (Pending N)) (K : β → Stored N → ℝ≥0∞),
    lift s (fun t => mean d fun b => K b t) = mean d fun b => lift s (K b)
  | [], _ => rfl
  | a :: s, K => by simp only [lift, lift_mean d s]; exact mean_comm ..
theorem lift_const (c : ℝ≥0∞) : ∀ s : List (Pending N), lift s (fun _ => c) = c
  | [] => rfl
  | a :: s => by simp only [lift, lift_const c s, mean_const]

theorem lift_fall (i : Fin N) : ∀ (s : List (Pending N)) (K : List (Option NoiseBytes) → Stored N → ℝ≥0∞),
    lift s (fun t => K (t.map fun a => if i ∈ a.1 ∧ 2 ≤ #a.1 then some (a.2 i) else none)
      (t.map fun a => if 2 ≤ #a.1 then (a.1.erase i, mask (a.1.erase i) a.2) else a)) =
    mean (bytesAll i (s.map fun a => ((a.1.1.d, a.1.2), a.1.1.C i, if i ∈ a.2.1 ∧ 2 ≤ #a.2.1 then some (a.2.2 i) else none)))
      fun l => lift (s.map (Pending.fall i)) (K l)
  | [], K => by simp [lift, bytesAll]
  | a :: s, K => by
    by_cases g : i ∈ a.2.1 ∧ 2 ≤ #a.2.1
    · simp only [lift, List.map_cons, if_pos g, if_pos g.2, bytesAll, mean_bind, mean_map, Pending.fall,
        mask_mask (erase_subset ..)]
      rw [mean_each_update a.bytes i]
      refine congrArg _ (funext fun b => ?_)
      have e1 (v : Fin N → NoiseBytes) : mask a.2.1 (update v i b) i = b := by simp [mask, g.1]
      have e2 (v : Fin N → NoiseBytes) : mask (a.2.1.erase i) (update v i b) = mask (a.2.1.erase i) v := funext fun j => by
        by_cases m : j ∈ a.2.1.erase i
        · simp only [mask, if_pos m, update_of_ne (ne_of_mem_erase m)]
        · simp only [mask, if_neg m]
      simp only [e1, e2]
      rw [mean_comm]
      exact congrArg _ (funext fun v => lift_fall i s fun l t => K (some b :: l) ((a.2.1.erase i, mask (a.2.1.erase i) v) :: t))
    · have e : Pending.fall i a = a := by
        unfold Pending.fall
        split_ifs with h
        · rw [erase_eq_of_notMem fun m => g ⟨m, h⟩]
        · rfl
      have e' (u : Fin N → NoiseBytes) : (if 2 ≤ #a.2.1 then (a.2.1.erase i, mask (a.2.1.erase i) (mask a.2.1 u))
          else (a.2.1, mask a.2.1 u)) = (a.2.1, mask a.2.1 u) := by
        split_ifs with h
        · rw [erase_eq_of_notMem fun m => g ⟨m, h⟩, mask_mask Subset.rfl]
        · rfl
      simp only [lift, List.map_cons, if_neg g, bytesAll, mean_map, e, e']
      rw [mean_comm]
      exact congrArg _ (funext fun v => lift_fall i s fun l t => K (none :: l) ((a.2.1, mask a.2.1 v) :: t))

theorem held_fall (i : Fin N) (a : Pending N) : (if (a.held G).1.Falls i then ((a.held G).1.less i,
    only ((a.held G).1.H.erase i) (a.held G).2) else a.held G) = (a.fall i).held G := by
  unfold Pending.fall
  by_cases g : (a.held G).1.Falls i
  · rw [if_pos g, if_pos (show 2 ≤ #a.2.1 from g.2)]
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases m : j ∈ a.2.1.erase i
    · simp only [Pending.held, only, if_pos m, if_pos (mem_of_mem_erase m)]
    · exact (if_neg m).trans (if_neg m).symm
  · rw [if_neg g]
    split_ifs with h
    · rw [erase_eq_of_notMem (s := a.2.1) fun m => g ⟨m, h⟩]
    · rfl

theorem lift_run (g : α → ℝ≥0∞) (p : Prog (Step N (Sum N) Unit) Step.Reply α) : ∀ s : List (Pending N),
    lift s (fun t => mean (lawWith (coinBox ok joint) p t) fun r => g r.1) =
      mean (lawWith (wired (realBox fun x => ∃ d, x.Is G d)) (p.serve (late G ok) (s.map Prod.fst)) (s.map (·.held G)))
        fun r => g r.1.1 := by
  induction p with
  | ret a => intro s; simp only [Prog.serve, lawWith_ret, mean_pure, lift_const]
  | draw d k ih => intro s; simp only [Prog.serve, lawWith_draw, mean_bind, lift_mean, ih]
  | ask z k ih =>
    intro s
    cases z with
    | corrupt i u =>
      simp only [Prog.serve, late, Prog.bind, lawWith_ask, lawWith_draw, coinBox, wired, realBox, mean_bind, mean_pure]
      rw [lift_fall i s fun l t => mean (lawWith (coinBox ok joint) (k l) t) fun r => g r.1]
      simp only [ih, List.map_map, comp_def, held_fall, List.zip_map']
      have e : (s.map fun a => (a.fall i).1) = s.map fun a => a.1 :=
        List.map_congr_left fun a _ => by unfold Pending.fall; split_ifs <;> rfl
      rw [e]
      congr 2
      refine List.map_congr_left fun a _ => ?_
      by_cases h : i ∈ a.2.1 ∧ 2 ≤ #a.2.1
      · rw [if_pos h, if_pos (show (a.held G).1.Falls i from h)]; simp [Pending.held, only, h.1]
      · rw [if_neg h, if_neg (show ¬ (a.held G).1.Falls i from h)]
    | close x =>
      by_cases f : ok x ∧ x.H.Nonempty
      swap
      · simp only [Prog.serve, late, lawWith_ask, coinBox, if_neg f, Prog.bind, mean_bind, mean_pure, ih]
      have is (e) : ∃ d, (value G x e).Is G d := ⟨_, value_is x e f.2⟩
      simp only [Prog.serve, late, lawWith_ask, lawWith_draw, coinBox, if_pos f, Prog.bind, mean_bind, mean_map, wired, realBox,
        if_pos (is _), lift_mean, joint, Lock.each_bind, Lock.each_pmf_map]
      exact congrArg _ (funext fun e => congrArg _ (funext fun y => ih _ (((x, e), x.H, y) :: s)))

/-! ## The two layers are one simulator -/
theorem wrap_wrap (m : ℕ) (x y : ℝ) : wrap m (wrap m x + y) = wrap m (x + y) := by
  rw [← wrap_add m _ ⌊x / m⌋]; congr 1; rw [wrap]; ring

theorem layers (ok' : Value N → Prop) (hok : ∀ x e, x.H.Nonempty → ok' (value G x e)) (g : α → ℝ≥0∞)
    (p : Prog (Step N (Sum N) Unit) Step.Reply α) : ∀ (s : List (Sum N × (Fin N → ℤ))) (t : List (Rest N)),
    mean (lawWith simBox ((p.serve (late G ok) s).serve (tell ok') (s.map fun a => (value G a.1 a.2).c)) t) (fun r => g r.1.1.1) =
      mean (lawWith simBox ((p.serve (outline ok) (s.map (·.1.C))).serve (explain G) (s.map fun a => (a.1.d, a.2))) t)
        fun r => g r.1.1.1 := by
  induction p with
  | ret a => intro s t; simp only [Prog.serve, lawWith_ret, mean_pure]
  | draw d k ih => intro s t; simp only [Prog.serve, lawWith_draw, mean_bind, ih]
  | ask z k ih =>
    intro s t
    cases z with
    | corrupt i u =>
      have e : List.zipWith (fun (a : Noise × (Fin N → ℤ)) (c : ℤ) => ((c + a.2 i : ℤ) : ℝ) / 2 ^ a.1.bits)
          (s.map fun a => (a.1.d, a.2)) ((s.map (·.1.C)).map (· i)) = (s.map fun a => (value G a.1 a.2).c).map (· i) := by
        simp only [List.map_map, List.zipWith_map, List.zipWith_self]; rfl
      show mean (PMF.bind (simBox (.corrupt i _) t) fun r => PMF.bind _ _) _ =
        mean (PMF.bind (simBox (.corrupt i (List.zipWith _ _ _)) t) fun r => PMF.bind _ _) _
      rw [e]
      simp only [mean_bind, List.map_map (l := s), comp_def]
      refine congrArg _ (funext fun r => congrArg _ (funext fun l => ?_))
      exact ih l s r.2
    | close x =>
      by_cases f : ok x ∧ x.H.Nonempty
      swap
      · simp only [Prog.serve, late, outline, if_neg f]; exact ih _ s t
      simp only [Prog.serve, late, outline, if_pos f, Prog.bind, tell, if_pos (hok x _ f.2)]
      show mean (PMF.bind _ fun e => PMF.bind _ fun V => PMF.bind (simBox _ t) _) _ =
        mean (PMF.bind _ fun e => PMF.bind _ fun V => PMF.bind (simBox _ t) _) _
      simp only [mean_bind]
      refine congrArg _ (funext fun e => congrArg _ (funext fun V => ?_))
      have c : ∑ j ∈ (value G x e).H, (value G x e).c j + (value G x e).e + V =
          x.t + (∑ i ∈ x.H, (e i : ℝ) / 2 ^ x.d.bits + V) := by
        simp only [value, Int.cast_add, add_div, sum_add_distrib]; ring
      rw [c, add_assoc, wrap_wrap]
      exact congrArg _ (funext fun r => ih _ ((x, e) :: s) r.2)

theorem deviation_inj {d d' : Noise} (h : (kind d).deviation = (kind d').deviation) : d = d' := by
  have a := congrArg (· ^ 2) h
  simp only [deviation_sq] at a
  have n (d : Noise) : ((kind d).weights.map (· ^ 2)).sum = match d with
      | .wide => 27626392424397350572357726963685 | .narrow => 12286555141658130066279205636069
      | .lock => 33656011499494161210055455082469 | .flood => 29850970674993178926351453194213 := by cases d <;> decide +kernel
  rw [n, n] at a
  cases d <;> cases d' <;> first | rfl | norm_num [kind, NoiseDraw.bits] at a
theorem blind_apart (d : Noise) : (kind d).deviation ≠ NoiseDraw.blind.deviation := fun h => by
  have a := congrArg (· ^ 2) h
  simp only [deviation_sq] at a
  have b : (2 : ℝ) ^ 110 ≤ ((NoiseDraw.blind.weights.map (· ^ 2)).sum : ℕ) := by
    exact_mod_cast (by decide +kernel : 2 ^ 110 ≤ (NoiseDraw.blind.weights.map (· ^ 2)).sum)
  have c : ((((kind d).weights.map (· ^ 2)).sum : ℕ) : ℝ) < 2 ^ 110 := by
    exact_mod_cast (by cases d <;> decide +kernel : ((kind d).weights.map (· ^ 2)).sum < 2 ^ 110)
  have e : (1 : ℝ) ≤ (2 ^ (kind d).bits) ^ 2 := one_le_pow₀ (one_le_pow₀ one_le_two)
  rw [show NoiseDraw.blind.bits = 0 from rfl, pow_zero, one_pow, div_one, div_eq_iff (by positivity)] at a
  nlinarith

theorem Capped.caps {p : Prog (Step N (Sum N) Unit) Step.Reply α} (h : Capped ok (·.d) Sum.excess p) (ok' : Value N → Prop) :
    Caps true ok' (Prod.fst <$> p.serve (late G ok) []) := by
  have key (d : NoiseDraw) (w : Value N → ℝ) (v : Step N (Sum N) Unit → ℝ) (W : ℝ) (v0 : ∀ z, 0 ≤ v z)
      (hv : ∀ x e, ok x → (kind x.d).deviation = d.deviation → w (value G x e) ≤ v (.close x)) (a : Adds v p W) :
      Adds (weigh ok' d w) (Prod.fst <$> p.serve (late G ok) []) W := by
    have := (Adds.serve (v := weigh ok' d w) (h := late G ok) (fun z s => by
      cases z with
      | corrupt i u => exact fun _ _ => by simpa [Adds, weigh] using v0 _
      | close x =>
        simp only [late]
        split_ifs with f
        · refine fun e _ => sub_nonneg.2 ?_
          simp only [weigh]
          split_ifs with c
          exacts [hv x e f.1 c.2, v0 _]
        · exact v0 _) [] a).bind (f := fun r => .ret r.1) (B := 0) fun _ => le_rfl
    rwa [add_zero] at this
  intro d
  by_cases b : ∃ k, d = kind k
  · obtain ⟨k, rfl⟩ := b
    refine ⟨key _ _ _ _ (fun z => ?_) (fun x e o q => ?_) (h k).1, key _ _ _ _ (fun z => ?_) (fun x e o q => ?_) (h k).2⟩
    · cases z <;> simp only [] <;> [split_ifs; skip] <;> norm_num
    · simp only [if_pos (And.intro o (deviation_inj q))]; rfl
    · cases z <;> simp only [] <;> [split_ifs; skip] <;> positivity
    · obtain rfl := deviation_inj q
      simp only [o, and_self, if_true, Value.excess, kind_bits]; rfl
  · obtain rfl : d = .blind := by
      cases d <;> first | rfl | exact absurd ⟨.wide, rfl⟩ b | exact absurd ⟨.narrow, rfl⟩ b | exact absurd ⟨.lock, rfl⟩ b |
        exact absurd ⟨.flood, rfl⟩ b
    have z := (h .wide).1.smul (le_refl 0)
    simp only [zero_mul] at z
    exact ⟨key _ _ _ _ (fun _ => le_rfl) (fun x _ _ q => absurd q (blind_apart _)) (by simpa [sums] using z),
      key _ _ _ _ (fun _ => le_rfl) (fun x _ _ q => absurd q (blind_apart _)) (by simpa [squares] using z)⟩

theorem sampled_holds : Sampled := by
  intro N G _ α ok p fin a hN hG hc hf ha ha'
  have c0 : (0 : ℝ) ≤ 128 / 2 ^ 98 := by norm_num
  have r := (ratio_run (coin_ratio (ok := ok) hN) [] (W := 0.00001)
    ((((((hc .wide).1.add (hc .narrow).1).add (hc .lock).1).add (hc .flood).1).smul c0).mono (fun z => by
      cases z with
      | corrupt => simp
      | close x => by_cases o : ok x <;> cases e : x.d <;> simp [o, e]) (by norm_num [sums, kind, lockPlaces]))).mean_le
    fun r => fin r.1
  obtain ⟨θ, h1, h2⟩ := whole_core (r := true) hN hG (fun _ h => h) (hc.caps (G := G) fun x => ∃ d, x.Is G d) hf
  have l := lift_run (G := G) (ok := ok) fin p []
  have m := layers (G := G) (ok := ok) (fun x => ∃ d, x.Is G d) (fun x e h => ⟨_, value_is x e h⟩) fin p [] []
  simp only [lift, List.map_nil] at l m
  rw [result, mean_map, mean_lawWith_map, ← l, simulated, mean_map, serve_map, mean_lawWith_map, m] at h2
  rw [explained, mean_map, serve_map, mean_lawWith_map]
  rw [← table_eq] at r
  have t := r.trans ((mul_le_mul_right h2 _).trans (absorb (c' := 0.00002) (by linarith) (by linarith) _))
  exact any_order (mean_le_one _ fun _ => hf _) h1 t (by norm_num) (by norm_num) (by norm_num) ha ha'

end Graupel.Adaptive
