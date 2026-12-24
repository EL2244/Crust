import Graupel.Adaptive.Whole.Proof.SumVeilWhole
/-! # The table sampler over a whole run, with the hidden part of each kind of noise -/
noncomputable section
namespace Graupel.Falls.Veil
open Classical Real Finset Function Common Common.Gauss Graupel.Adaptive
open scoped ENNReal
variable {N G : ℕ} [NeZero G] {α : Type} {ok : Sum N → Prop}

/-- The width of the hidden part. -/
def hid : Noise → ℝ | .wide => 7884 | .narrow => 1314 | .lock => 2 ^ 11 * 1.5 / 769 | .flood => 0
variable (G) in
/-- The centre c with the hidden part. -/
def veil (d : Noise) (c : ℝ) : PMF ℝ := match d with
  | .wide | .narrow => (gauss (hid d) c).map Int.cast
  | .lock => (lockError G).map (c + ·)
  | .flood => .pure c
theorem veil_wrap (d : Noise) (m : ℕ) (c : ℝ) (k : ℤ) : (veil G d (c + m * k)).map (wrap m) = (veil G d c).map (wrap m) := by
  have one {s : ℝ} (h : s ≠ 0) : ((gauss s (c + m * k)).map (Int.cast : ℤ → ℝ)).map (wrap m) = ((gauss s c).map Int.cast).map (wrap m) := by
    rw [show c + m * k = c + ((m * k : ℤ) : ℝ) by push_cast; rfl, ← gauss_map_add h, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => by simpa using wrap_add m y k)
  cases d
  · exact one (by norm_num [hid])
  · exact one (by norm_num [hid])
  · simp only [veil, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun V => (congrArg _ (add_right_comm ..)).trans (wrap_add ..))
  · simp only [veil, PMF.pure_map, wrap_add]
variable (G) in
/-- The simulator of Statement.Coins with these hidden parts. -/
def explain : (z : Step N (Outline N) (List ℤ)) → List (Noise × (Fin N → ℤ)) →
    Prog (Told N) Told.Reply (z.Reply × List (Noise × (Fin N → ℤ)))
  | .close x, s => .draw (each N fun _ => roundCoin x.d.bits) fun e =>
      .draw ((veil G x.d (x.t + ∑ i ∈ x.H, (e i : ℝ) / 2 ^ x.d.bits)).map (wrap x.m)) fun h =>
        .ask (.close (kind x.d).deviation (hid x.d) x.m x.H h) fun R => .ret (R, (x.d, e) :: s)
  | .corrupt i C, s => Adaptive.explain G (.corrupt i C) s
theorem explain_wrap (x : Outline N) (k : ℤ) (s) : explain G (.close { x with t := x.t + x.m * k }) s = explain G (.close x) s := by
  simp only [explain, add_right_comm x.t (x.m * k : ℝ), veil_wrap]

variable (G) in
def value (x : Sum N) (e : Fin N → ℤ) : Value N := let c := x.t + ∑ i ∈ x.H, (e i : ℝ) / 2 ^ x.d.bits
  { Adaptive.value G x e with υ := hid x.d, ν := (veil G x.d c).map (· - c) }
theorem value_has (x : Sum N) (e : Fin N → ℤ) (h : x.H.Nonempty) : Has G (kind x.d) (value G x e) := by
  obtain ⟨⟨d, m, H, t⟩, C⟩ := x
  cases d
  · exact .inr ⟨rfl, h, .inl ⟨rfl, rfl, _, PMF.map_comp ..⟩⟩
  · exact .inr ⟨rfl, h, .inr ⟨rfl, rfl, _, PMF.map_comp ..⟩⟩
  · refine .inl ⟨nofun, rfl, h, (if_pos rfl).mpr ⟨rfl, (PMF.map_comp ..).trans ?_⟩⟩
    exact (congrArg (PMF.map · _) (funext fun V => add_sub_cancel_left ..)).trans (PMF.map_id _)
  · exact .inl ⟨nofun, rfl, h, (if_neg nofun).mpr ⟨rfl, (PMF.pure_map ..).trans (congrArg _ (sub_self _))⟩⟩
variable (G) in
def late (ok : Sum N → Prop) : (z : Step N (Sum N) Unit) → List (Sum N × (Fin N → ℤ)) →
    Prog (Ask N) Ask.Reply (z.Reply × List (Sum N × (Fin N → ℤ)))
  | .close x, s => if ok x ∧ x.H.Nonempty then
      .draw (each N fun _ => roundCoin x.d.bits) fun e => .ask (.close (value G x e)) fun R => .ret (R, (x, e) :: s)
    else .ret (0, s)
  | .corrupt i u, s => Adaptive.late G ok (.corrupt i u) s
variable (G) in
def held (a : Pending N) : Value N × (Fin N → ℤ) := ({ value G a.1.1 a.1.2 with H := a.2.1 }, only a.2.1 a.2.2)

theorem held_fall (i : Fin N) (a : Pending N) : (if (held G a).1.Falls i then ((held G a).1.less i,
    only ((held G a).1.H.erase i) (held G a).2) else held G a) = held G (a.fall i) := by
  unfold Pending.fall
  by_cases g : (held G a).1.Falls i
  · rw [if_pos g, if_pos (show 2 ≤ #a.2.1 from g.2)]
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases m : j ∈ a.2.1.erase i
    · simp only [held, only, if_pos m, if_pos (mem_of_mem_erase m)]
    · exact (if_neg m).trans (if_neg m).symm
  · rw [if_neg g]
    split_ifs with h
    · rw [erase_eq_of_notMem (s := a.2.1) fun m => g ⟨m, h⟩]
    · rfl

theorem lift_run (g : α → ℝ≥0∞) (p : Prog (Step N (Sum N) Unit) Step.Reply α) : ∀ s : List (Pending N),
    lift s (fun t => mean (lawWith (coinBox ok joint) p t) fun r => g r.1) =
      mean (lawWith (wired (realBox fun x => ∃ d, Has G d x)) (p.serve (late G ok) (s.map Prod.fst)) (s.map (held G)))
        fun r => g r.1.1 := by
  induction p with
  | ret a => intro s; simp only [Prog.serve, lawWith_ret, mean_pure, lift_const]
  | draw d k ih => intro s; simp only [Prog.serve, lawWith_draw, mean_bind, lift_mean, ih]
  | ask z k ih =>
    intro s
    cases z with
    | corrupt i u =>
      simp only [Prog.serve, late, Adaptive.late, Prog.bind, lawWith_ask, lawWith_draw, coinBox, wired, realBox, mean_bind, mean_pure]
      rw [lift_fall i s fun l t => mean (lawWith (coinBox ok joint) (k l) t) fun r => g r.1]
      simp only [ih, List.map_map, comp_def, held_fall, List.zip_map']
      have e : (s.map fun a => (a.fall i).1) = s.map fun a => a.1 :=
        List.map_congr_left fun a _ => by unfold Pending.fall; split_ifs <;> rfl
      rw [e]
      congr 2
      refine List.map_congr_left fun a _ => ?_
      by_cases h : i ∈ a.2.1 ∧ 2 ≤ #a.2.1
      · rw [if_pos h, if_pos (show (held G a).1.Falls i from h)]; simp [held, only, h.1]
      · rw [if_neg h, if_neg (show ¬ (held G a).1.Falls i from h)]
    | close x =>
      by_cases f : ok x ∧ x.H.Nonempty
      swap
      · simp only [Prog.serve, late, lawWith_ask, coinBox, if_neg f, Prog.bind, mean_bind, mean_pure, ih]
      have is (e) : ∃ d, Has G d (value G x e) := ⟨_, value_has x e f.2⟩
      simp only [Prog.serve, late, lawWith_ask, lawWith_draw, coinBox, if_pos f, Prog.bind, mean_bind, mean_map, wired, realBox,
        if_pos (is _), lift_mean, joint, Lock.each_bind, Lock.each_pmf_map]
      exact congrArg _ (funext fun e => congrArg _ (funext fun y => ih _ (((x, e), x.H, y) :: s)))

theorem layers (ok' : Value N → Prop) (hok : ∀ x e, x.H.Nonempty → ok' (value G x e)) (g : α → ℝ≥0∞)
    (p : Prog (Step N (Sum N) Unit) Step.Reply α) : ∀ (s : List (Sum N × (Fin N → ℤ))) (t : List (Rest N)),
    mean (lawWith simBox ((p.serve (late G ok) s).serve (Adaptive.tell ok') (s.map fun a => (value G a.1 a.2).c)) t) (fun r => g r.1.1.1) =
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
      simp only [Prog.serve, late, outline, if_pos f, Prog.bind, Adaptive.tell, if_pos (hok x _ f.2)]
      have w := explain_wrap (G := G) x.toOutline (-⌊x.t / x.m⌋) (s.map fun a => (a.1.d, a.2))
      rw [show x.t + x.m * ((-⌊x.t / x.m⌋ : ℤ) : ℝ) = wrap x.m x.t by rw [wrap]; push_cast; ring] at w
      show mean (PMF.bind _ fun e => PMF.bind _ fun V => PMF.bind (simBox _ t) _) _ =
        mean (lawWith simBox (Prog.bind (explain G (.close { x.toOutline with t := wrap x.m x.t }) _) _) t) _
      rw [w]
      show _ = mean (PMF.bind _ fun e => PMF.bind _ fun V => PMF.bind (simBox _ t) _) _
      simp only [mean_bind]
      refine congrArg _ (funext fun e => ?_)
      have c : ∑ j ∈ (value G x e).H, (value G x e).c j + (value G x e).e = x.t + ∑ i ∈ x.H, (e i : ℝ) / 2 ^ x.d.bits := by
        simp only [value, Adaptive.value, Int.cast_add, add_div, sum_add_distrib]; ring
      rw [c, show (value G x e).ν = PMF.map _ _ from rfl, mean_map, mean_map]
      refine congrArg _ (funext fun h => ?_)
      rw [add_sub_cancel]
      exact congrArg _ (funext fun r => ih _ ((x, e) :: s) r.2)

/-- The caps of 2^60 attempts, with a little room on the squared errors. -/
def Capped {X Y : Type} {R : Step N X Y → Type} (ok : X → Prop) (d : X → Noise) (err : X → ℝ) (p : Prog (Step N X Y) R α) : Prop :=
  ∀ k : Noise, let weigh (w : X → ℝ) : Step N X Y → ℝ | .close x => if ok x ∧ d x = k then w x else 0 | .corrupt .. => 0
    Adds (weigh fun _ => 1) p (2 ^ 60 * sums (kind k)) ∧ Adds (weigh fun x => err x ^ 2) p (2 ^ 60 * (1.00001 * squares (kind k)))
theorem Capped.caps {p : Prog (Step N (Sum N) Unit) Step.Reply α} (h : Capped ok (·.d) Sum.excess p) (ok' : Value N → Prop) :
    Caps ok' (Prod.fst <$> p.serve (late G ok) []) := by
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

theorem sampled (p : Prog (Step N (Sum N) Unit) Step.Reply α) (fin : α → ℝ≥0∞) (hN : N ≤ 128) (hG : 8 ≤ G)
    (hc : Capped ok (·.d) Sum.excess p) (hf : ∀ b, fin b ≤ 1) : mean (lawWith (tableBox ok) p []) (fun r => fin r.1) ≤
    (.ofReal 1.04 * mean (lawWith simBox ((p.serve (outline ok) []).serve (explain G) []) []) fun r => fin r.1.1.1) ^ (4095 / 4096 : ℝ) := by
  have c0 : (0 : ℝ) ≤ 128 / 2 ^ 98 := by norm_num
  have r := (ratio_run (coin_ratio (ok := ok) hN) [] (W := 0.00001)
    ((((((hc .wide).1.add (hc .narrow).1).add (hc .lock).1).add (hc .flood).1).smul c0).mono (fun z => by
      cases z with
      | corrupt => simp
      | close x => by_cases o : ok x <;> cases e : x.d <;> simp [o, e]) (by norm_num [sums, kind, lockPlaces]))).mean_le
    fun r => fin r.1
  obtain ⟨θ, h1, h2⟩ := whole_core hN hG (fun _ h => h) (hc.caps (G := G) fun x => ∃ d, Has G d x) hf
  have l := lift_run (G := G) (ok := ok) fin p []
  have m := layers (G := G) (ok := ok) (fun x => ∃ d, Has G d x) (fun x e h => ⟨_, value_has x e h⟩) fin p [] []
  simp only [lift, List.map_nil] at l m
  rw [result, mean_map, mean_lawWith_map, ← l, simulated, mean_map, serve_map, mean_lawWith_map, m] at h2
  rw [← table_eq] at r
  have t := r.trans ((mul_le_mul_right h2 _).trans (absorb (c' := 0.00002) (by linarith) (by linarith) _))
  have := any_order (F := 1.04) (a := 4096) (mean_le_one _ fun _ => hf _) h1 t (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  rwa [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num] at this
end Graupel.Falls.Veil
