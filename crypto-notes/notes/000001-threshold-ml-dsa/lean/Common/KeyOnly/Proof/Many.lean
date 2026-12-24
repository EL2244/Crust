import Common.KeyOnly.Statement.Many
import Common.KeyOnly.Proof.Wrap
import Common.KeyOnly.Proof.Unguarded
/-! # Many keys: proof -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
open scoped ENNReal
variable {α : Type} {F : Signer} {C : Caps} {G w : ℕ}

theorem pass (k : Key) (p : P α) (s) :
    (p.via fun x => call (R := Two (fun _ => Out) F.Reply) (.inl x)).serve (hostAll F C k) s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)
variable (H : Bytes → Out) (A : AnyForger F G)
/-- The run of the guessing forger at place `g` is the run with many keys. -/
theorem run_at (g : Fin G) (k : Fin G → Key) (k₀ : Key) :
    (fixed (V := fun _ => Out) H ((A.serve (others F C) (g, k, fun _ => (F.start, []))).serve (hostAll F C k₀) (F.start, []))).map
      (fun r => (r.1.1, update r.1.2.2.2 g r.2)) =
    fixed (V := fun _ => Out) H (A.serve (hostMany F C (update k g k₀)) fun _ => (F.start, [])) := by
  rw [fixed_lawWith]
  refine (serve_onto (g := H) _ (others F C) (hostMany F C (update k g k₀)) (fun s t => update s.2.2 g t)
    (fun s _ => s.1 = g ∧ s.2.1 = k) ?_ A _ (F.start, []) ⟨rfl, rfl⟩).1.trans (by rw [update_eq_self])
  rintro (x | c) ⟨g', k', s⟩ t ⟨rfl, rfl⟩
  · rw [← fixed_lawWith]
    exact ⟨PMF.pure_map .., fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ ⟨rfl, rfl⟩⟩
  · rw [← fixed_lawWith, others, hostMany, fixed_map]
    by_cases e : c.1 = g'
    · obtain ⟨j, c⟩ := c
      obtain rfl : j = g' := e
      rw [if_pos rfl, update_self, update_self]
      have : fixed (V := fun _ => Out) H (((·, (j, k', s)) <$> call (R := Two (fun _ => Out) F.Reply) (.inr c)).serve (hostAll F C k₀) t) =
          (fixed (V := fun _ => Out) H (hostAll F C k₀ (.inr c) t)).map fun r => ((r.1, j, k', s), r.2) := fixed_map ..
      rw [this, PMF.map_comp]
      refine ⟨congrArg (PMF.map · _) (funext fun r => by simp only [comp_apply, update_idem]), fun r hr => ?_⟩
      obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨rfl, rfl⟩
    · rw [if_neg e, update_of_ne e, update_of_ne e, ← via_map, pass, fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
      refine ⟨congrArg (PMF.map · _) (funext fun r => by simp only [comp_apply, update_comm e]), fun r hr => ?_⟩
      rw [PMF.map_comp] at hr
      obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨rfl, rfl⟩
variable [NeZero G] (fin : Key → Bytes × Sig → F.State × List Bytes → P Prop)
theorem fixed_many : fixed (V := fun _ => Out) H (do
      let k ← sample (each G fun _ => F.key); let r ← A.serve (hostMany F C k) fun _ => (F.start, [])
      fin (k r.1.1) r.1.2 (r.2 r.1.1)) True ≤ G * fixed (V := fun _ => Out) H (do
      let k ← sample F.key; let r ← (anyKey F C A).serve (hostAll F C k) (F.start, []); fin k r.1 r.2) True := by
  have one (k₀ : Key) : mean (fixed (V := fun _ => Out) H ((anyKey F C A).serve (hostAll F C k₀) (F.start, [])))
      (fun r => fixed (V := fun _ => Out) H (fin k₀ r.1 r.2) True) = mean (unif (Fin G)) fun g => mean (each G fun _ => F.key) fun k =>
        mean (fixed (V := fun _ => Out) H (A.serve (hostMany F C (update k g k₀)) fun _ => (F.start, []))) fun r =>
          fixed (V := fun _ => Out) H (fin k₀ r.1.2 (r.2 g)) True := by
    show mean (PMF.bind (PMF.bind _ fun g => PMF.bind _ fun k => PMF.pure _) fun s => fixed H (Prog.serve _ (Prog.bind (A.serve (others F C) s) fun r => .ret r.1.2) _)) _ = _
    simp only [mean_bind, mean_pure]
    refine mean_congr _ fun g _ => mean_congr _ fun k _ => ?_
    rw [← run_at, mean_map', Law.serve_bind, ← bind_eq, fixed_bind, mean_bind]
    exact mean_congr _ fun r _ => (mean_pure ..).trans (by simp only [update_self])
  simp only [fixed_bind, fixed_sample, bind_true, one]
  rw [mean_comm, mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by exact_mod_cast NeZero.ne G) (ENNReal.natCast_ne_top G)]
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r _ => Finset.single_le_sum
    (f := fun g => fixed (V := fun _ => Out) H (fin (k g) r.1.2 (r.2 g)) True) (fun _ _ => zero_le) (Finset.mem_univ r.1.1)) ?_
  simp only [mean_sum]
  refine Finset.sum_le_sum fun g _ => le_of_eq ?_
  rw [mean_each_update _ g]; simp only [update_self]
omit H in
theorem pr_many : Pr (do
      let k ← sample (each G fun _ => F.key); let r ← A.serve (hostMany F C k) fun _ => (F.start, [])
      fin (k r.1.1) r.1.2 (r.2 r.1.1)) ≤ G * Pr (do
      let k ← sample F.key; let r ← (anyKey F C A).serve (hostAll F C k) (F.start, []); fin k r.1 r.2) := by
  have h := Whole.lift (fun _ : Bytes => unif Out) _ _ (pure False) (pure False) G 0 fun g => by
    simpa only [fixed_false, add_zero] using fixed_many (C := C) g A fin
  rw [show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, add_zero] at h
  simp only [← Ladder.law_eq_lazy] at h
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top G) (law_top _)) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
omit H A [NeZero G] fin
theorem calls_answerAll {S : Type} (pk : PK) (y : Ask S) (l : List Bytes) :
    (answerAll C pk y l).Calls (fun _ => true) ((C.m + 2) * 1) := by
  rcases y with ct | ⟨msg, p⟩
  · exact (Prog.Calls.call_one _).map.mono (by omega)
  · exact Prog.Calls.ite ((Prog.Calls.digest Prog.Calls.call_one pk msg).bind_le (b := C.m) (fun mu z =>
      (((calls_mapM (fun _ => (Prog.Calls.call_one _).map) _).mono (List.length_take_le ..)).bind fun _ => Prog.Calls.pure _ 0))
      (by omega)) trivial
theorem spends_map {Q β : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {n : ℕ} (f : α → β)
    (h : Law.Spends c p n fun _ _ => True) : Law.Spends c (f <$> p) n fun _ _ => True := spends_bind h
theorem spends_host (step : ∀ k x s, (F.step k x s).Calls (fun _ => true) w) (k : Key) (c : F.Call) (s) :
    Law.Spends (fun _ => true) (hostAll F C k (.inr c) s) ((C.m + 2) * w) fun _ _ => True :=
  spends_true (Prog.Calls.serve (calls_answerAll _) (step k c s.1) _).map
theorem manyKeys : ManyKeys := by
  intro F C G _ A
  refine ⟨pr_many A fun k a s => do pure ((← accepts call 55 k.pub.pk a.1 a.2) ∧ F.valid s.1 ∧ a.1 ∉ s.2),
    fun excused => pr_many A fun k a s => do
      let (_, w, _) ← recompute call k.pub.pk a.1 a.2
      pure ((← accepts call 55 k.pub.pk a.1 a.2) ∧ F.valid s.1 ∧ ¬ excused s.1 a.1 w), fun N w step sends => ?_⟩
  have fwd : Forwards (others (G := G) F C) Sum.isLeft Sum.isLeft := by
    rintro (x | c) s h
    · exact ⟨.inl x, id, rfl, rfl⟩
    · cases h
  have hash : ∀ x s, ¬ Sum.isLeft x → Law.Spends Sum.isLeft (others (G := G) F C x s) ((C.m + 2) * w) fun _ _ => True := by
    rintro (x | c) s h
    · exact absurd rfl h
    · rw [others]; split_ifs
      · exact ⟨Nat.zero_le _, fun _ => trivial⟩
      · exact spends_map _ (spends_via _ (fun _ => Prog.Calls.call _) (spends_host step ..))
  have msgs : ∀ x s, ¬ Sum.isLeft x → Law.Spends (!Sum.isLeft ·) (others (G := G) F C x s) 1 fun _ _ => True := by
    rintro (x | c) s h
    · exact absurd rfl h
    · rw [others]; split_ifs
      · exact ⟨le_rfl, fun _ => trivial⟩
      · exact spends_map _ (spends_via (c := fun _ => false) _ (fun _ => Prog.Calls.call _) (spends_true (Prog.Calls.none _ _)))
  have e : anyKey F C A = wrapped (sample (guess F G)) (others F C) (fun a _ => pure a.2) A := rfl
  have : Nonempty (Fin G × (Fin G → Key) × States F G) := ⟨(guess F G).support_nonempty.some⟩
  rw [e]
  refine ⟨?_, fun v h => bounds_wrapped (p := sample (guess F G)) (e := 0) (last := fun (a : Fin G × Bytes × Sig) _ => pure a.2) (fun _ => trivial) fwd sends hash (fun _ _ => trivial) h,
    fun q h => calls_wrapped (p := sample (guess F G)) (e := 0) (last := fun (a : Fin G × Bytes × Sig) _ => pure a.2) (fun _ => trivial) fwd sends hash (fun _ _ => trivial) h⟩
  simpa only [one_mul, add_zero] using sends_wrapped (p := sample (guess F G)) (e := 0) (last := fun a _ => pure a.2) (fun _ => trivial) fwd sends msgs
    fun _ _ => trivial
end Common.KeyOnly
