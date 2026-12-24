import Graupel.Flat.Proof.Table.Near
import Graupel.Flat.Tamper.Proof.Tools
import Graupel.Proof.IdealKeygen.Draws
/-! # Flat Graupel after a change: blocks become fresh -/
noncomputable section
namespace Graupel.Flat.Tamper
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps asked)
open Graupel.Proof.Sign.Labels (Tied with_told fixed_second)
open Graupel.Lock (told told_map told_bind told_sample told_each told_pure told_call told_via fixed_told with_via)
open Graupel.Tamper (any late lastL)
open Graupel.IdealKeygen (sampled drawOn hostD joint_tied box_late pass_late late_on)
open Graupel.Flat.Signer hiding late drawn Blocks
open Graupel.Flat.Signer.Routes
open scoped ENNReal
namespace Marked
variable (C : Caps) (n : ℕ)

abbrev Caller := Signer.Given → Prog (Signer.Call Mid Signer.Batch ⊕ Turn) (Graupel.Tamper.Named MidReply Turn) Signer.Output
abbrev law {σ : Type} (d : Turn) (s : (Holder × GeneratorSeed) × σ) : PMF Holder := d.move s.1.1
abbrev turning {σ : Type} (_ : Turn) (k : Holder) (s : (Holder × GeneratorSeed) × σ) : (Holder × GeneratorSeed) × σ :=
  ((k, s.1.2), s.2)
/-- Batches write their points, and blocks come from the seed or are fresh. -/
def mixedGame (b : Bool) := drawOn Mid.dist
  (do let k ← sample Signer.holders; let K ← sample (unif GeneratorSeed); pure (k.toGiven, (k, K), Tries.start, fun _ => none))
  (Signer.hosting C (mixing C b) (·.1.pk)) (fun o s => (mixing C b s.1).forges s.1.1.pk o s.2) Signer.Call.isOra any law turning

/-! ## Points that were read early -/
section
variable {Q D Z α β σ τ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {o : Q → Bool} {no : (x : Q) → R x}
  {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l : α → σ → Prog Z V Bool}
  {l' : α → τ → Prog Z V Bool} {μ : D → σ → PMF β} {μ' : D → τ → PMF β} {put : D → β → σ → σ} {put' : D → β → τ → τ}
theorem drawn_near (Rel : ℕ → σ × Tab V → τ × Tab V → Prop) (Φ : σ × Tab V → ℝ≥0∞) (less : ∀ m j s t, Rel m s t → Rel (m - j) s t)
    (last : ∀ m a s t, Rel m s t → lazy ν (l a s.1) s.2 = lazy ν (l' a t.1) t.2)
    (step : ∀ m x s t F F', (o x).toNat ≤ m → Rel m s t → (∀ r, F r ≤ 1) →
      (∀ r s' t', Rel (m - (o x).toNat) s' t' → F (r, s') ≤ F' (r, t') + Φ s') →
      mean ((lazyT ν (h x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)) F ≤
        mean ((lazyT ν (h' x t.1) t.2).map fun r => (r.1.1, r.1.2, r.2)) F' + Φ s)
    (moved : ∀ m d (s : σ × Tab V) (t : τ × Tab V), Rel m s t → μ d s.1 = μ' d t.1 ∧
      ∀ b, Rel m (put d b s.1, s.2) (put' d b t.1, t.2) ∧ Φ (put d b s.1, s.2) ≤ Φ s)
    {p m s t} (few : Law.Calls (onBelow o) p m) (rel : Rel m s t) :
    lazy ν (p.serve (hostD h o no μ put) (none, s.1) >>= fun r => lastL l r.1 r.2) s.2 true ≤
      lazy ν (p.serve (hostD h' o no μ' put') (none, t.1) >>= fun r => lastL l' r.1 r.2) t.2 true + Φ s := by
  rw [lazy_run _ (hostD h o no μ put) (lastL l), lazy_run _ (hostD h' o no μ' put') (lastL l')]
  refine val_near (fun m (s : (Option Bool × σ) × Tab V) (t : (Option Bool × τ) × Tab V) =>
    s.1.1 = t.1.1 ∧ Rel m (s.1.2, s.2) (t.1.2, t.2)) (fun s => Φ (s.1.2, s.2))
    (fun _ _ => PMF.coe_le_one ..) ?_ ?_ _ m _ _ few ⟨rfl, rel⟩
  · rintro m a ⟨⟨_ | b, s⟩, T⟩ ⟨⟨_, t⟩, U⟩ ⟨rfl, u⟩
    · exact le_rfl
    · exact (congrArg (· true) ((lazy_map ..).trans ((congrArg _ (last m a _ _ u)).trans (lazy_map ..).symm))).le
  · rintro m x ⟨⟨b, s⟩, T⟩ ⟨⟨_, t⟩, U⟩ F F' le ⟨rfl, u⟩ one near
    rcases x with x | d <;> simp only [hostD] <;> split_ifs
    · have := step m x _ _ (fun r => F (r.1, (b, r.2.1), r.2.2)) (fun r => F' (r.1, (b, r.2.1), r.2.2)) le u
        (fun _ => one _) fun r s s' u => near r ((b, s.1), s.2) ((b, s'.1), s'.2) ⟨rfl, u⟩
      simpa only [lazyT_map, mean_map] using this
    · simp only [lazyT_pure, mean_map, mean_pure]
      exact near _ _ _ ⟨rfl, less _ _ _ _ u⟩
    · simp only [lazyT_pure, mean_map, mean_pure]
      exact near _ _ _ ⟨rfl, less _ _ _ _ u⟩
    · obtain ⟨e, rest⟩ := moved m d _ _ u
      simp only [lazyT_map, sample, lazyT_draw, lazyT_ret, mean_map, mean_bind, mean_pure, ← mean_add_const]
      rw [show μ' d t = μ d s from e.symm]
      exact mean_mono _ fun y _ => (near _ _ _ ⟨rfl, less _ _ _ _ (rest y).1⟩).trans (add_le_add_right (rest y).2 _)
end
theorem near_step (m : ℕ) (x : Signer.Call Mid Signer.Batch) (k t T M U) (F F') (le : x.isOra.toNat ≤ m)
    (size : Tab.size (merge M U) + m ≤ (n + 3 * t.blocks.length : ℕ)) (one : ∀ r, F r ≤ 1)
    (near : ∀ r s s', Beside n (m - x.isOra.toNat) s s' → F (r, s) ≤ F' (r, s') + owed C n s) :
    mean ((lazyT Mid.dist (Signer.hosting C (coring C) (·.1.pk) x (k, t, ())) (join T (merge M U))).map fun r => (r.1.1, r.1.2, r.2)) F ≤
      mean ((lazyT Mid.dist (Signer.hosting C (mixing C true) (·.1.pk) x (k, t, M)) (join T U)).map fun r => (r.1.1, r.1.2, r.2)) F' +
        owed C n ((k, t, ()), join T (merge M U)) := by
  have less : Tab.size (merge M U) + (m - x.isOra.toNat : ℕ) ≤ (n + 3 * t.blocks.length : ℕ) :=
    (add_le_add_right (Nat.cast_le.2 (Nat.sub_le ..)) _).trans size
  simp only [Signer.hosting, mean_map, lazyT_map]
  rcases x with (z | z) | x | u
  · refine (congrArg (mean · _) ((lazyT_map ..).trans (congrArg _ ((lazyT_map ..).trans (congrArg _
      (lazyT_left Inner.dist Label.dist (call z) T _)))))).trans_le (le_trans ?_ (add_le_add_left (congrArg (mean · _)
      ((lazyT_map ..).trans (congrArg _ ((lazyT_map ..).trans (congrArg _
      (lazyT_left Inner.dist Label.dist (call z) T U)))))).ge _))
    simp only [mean_map, ← mean_add_const]
    exact mean_mono _ fun r _ => near _ _ _ ⟨k, t, r.2, M, U, rfl, rfl, less⟩
  · simp only [coring, mixing, real, Code.serve, marks, Marks.read, lazyT_map, mean_map]
    cases hM : M z with
    | some v =>
      refine (congrArg (mean · _) (lazyT_ask_some (z := Sum.inr z) (v := v) _ (by simp [join, merge, hM]))).trans_le ?_
      simp only [Option.elim, lazyT_ret, lazyT_pure, mean_pure]
      exact near _ _ _ ⟨k, t, T, M, U, rfl, rfl, less⟩
    | none =>
      simp only [Option.elim, call]
      cases hU : U z with
      | some v =>
        rw [lazyT_ask_some (z := Sum.inr z) (v := v) _ (by simp [join, merge, hM, hU]),
          lazyT_ask_some (z := Sum.inr z) (T := join T U) (v := v) _ (by simp [join, hU])]
        simp only [lazyT_ret, mean_pure]
        exact near _ _ _ ⟨k, t, T, M, U, rfl, rfl, less⟩
      | none =>
        rw [lazyT_ask_none (z := Sum.inr z) _ (by simp [join, merge, hM, hU]),
          lazyT_ask_none (z := Sum.inr z) (T := join T U) _ hU]
        simp only [lazyT_ret, mean_pure, mean_bind, ← mean_add_const]
        refine mean_mono _ fun v _ => near _ _ _ ⟨k, t, T, M, update U z (some v), ?_, ?_, ?_⟩
        · rw [update_merge U hM, join_right]
        · rw [join_right]
        · rw [update_merge U hM]
          refine (add_le_add_left (Tab.size_update_le ..) _).trans (le_trans (le_of_eq ?_) size)
          rw [add_assoc, ← Nat.cast_one (R := ℕ∞), ← Nat.cast_add]
          exact congrArg (fun j : ℕ => Tab.size (merge M U) + j) (Nat.add_sub_cancel' le)
  · have e : batch C (fun z => call (R := Mid.Ans) (Sum.inr z)) k.2 x t.blocks.length () =
        (batch C call k.2 x t.blocks.length ()).via fun z => call (Sum.inr z) := by
      simp only [via_batch, Common.via_call]
    simp only [coring, mixing, real, Code.serve, lazyT_map, mean_map, e]
    rw [Mid.dist, lazyT_right, mean_map]
    simp only [sample, lazyT_draw, lazyT_ret, mean_bind, mean_pure, mixed]
    split_ifs with room; swap
    · rw [batch, if_neg room, lazyT_pure, mean_pure, mean_pure]
      exact near _ _ _ ⟨k, t, T, M, U, rfl, rfl, less⟩
    refine (batch_near C k.2 x room (n + 3 * C.blocks) _ ((add_le_add_left (le_self_add.trans size) _).trans
      (by rw [← Nat.cast_add]; exact Nat.cast_le.2 (by omega))) _ fun _ => one _).trans ?_
    have split : owed C n ((k, t, ()), join T (merge M U)) = (C.blocks - (t.blocks.length + (x.extra + 1)) : ℕ) *
        (2 * ((n + 3 * C.blocks : ℕ) / 2 ^ 384)) + (x.extra + 1 : ℕ) * (2 * ((n + 3 * C.blocks : ℕ) / 2 ^ 384)) := by
      rw [owed, ← add_mul, ← Nat.cast_add]
      exact congrArg (fun j : ℕ => (j : ℝ≥0∞) * _) (by dsimp only; omega)
    rw [split, ← add_assoc]
    refine add_le_add_left ?_ _
    simp only [rewritten, mean_bind, mean_map, ← mean_add_const]
    refine mean_mono _ fun ids _ => mean_mono _ fun d _ => mean_mono _ fun r _ => (near _ _ _
      ⟨k, { t with blocks := t.blocks ++ List.ofFn fun b => (ids (number x b), (r b).2) }, T, painted d.2 (number x)
        (fun b => (ids (number x b), (r b).1)) (update M (spot x d.1) (some d.2)), U, ?_, rfl, ?_⟩).trans ?_
    · rw [merge_painted, merge_update]
    · rw [merge_painted, merge_update]
      refine (add_le_add_left ((size_painted ..).trans (add_le_add_left (Tab.size_update_le ..) _)) _).trans ?_
      rw [add_right_comm, add_right_comm (Tab.size _)]
      refine (add_le_add_left (add_le_add_left less _) _).trans ?_
      rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, ← Nat.cast_add]
      refine Nat.cast_le.2 ?_
      simp only [List.length_append, List.length_ofFn]; omega
    · simp only [owed, List.length_append, List.length_ofFn, le_refl]
  · simp only [coring, mixing, real_use, lazyT_map, mean_map]
    rw [Mid.dist, lazyT_left, lazyT_left]
    simp only [mean_map, ← mean_add_const]
    exact mean_mono _ fun r _ => near _ _ _ ⟨k, _, r.2, M, U, rfl, rfl, less⟩
theorem core_near (B : Caller) (few : Calls B n) :
    (core C).chance B ≤ (mixedGame C true).chance B + (C.blocks * (2 * ((n + 3 * C.blocks : ℕ) / 2 ^ 384)) : ℝ≥0∞).toReal := by
  refine (late_on (μ := law) (put := turning)).trans_le ?_
  rw [mixedGame, drawOn, drawOn, chance_on, chance_on]
  refine toReal_le_add (PMF.apply_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
    ENNReal.ofNat_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero _ two_ne_zero)))) ?_
  simp only [play, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Routes.lazy_sample, Hop.avg_eq_mean, ← mean_add_const]
  refine mean_mono _ fun k _ => mean_mono _ fun K _ => ?_
  refine drawn_near (s := (((k, K), .start, ()), fun _ => none)) (t := (((k, K), .start, fun _ => none), fun _ => none))
    (Beside n) (owed C n) ?_ ?_ ?_ ?_ (few _) ⟨(k, K), .start, fun _ => none, fun _ => none, fun _ => none, ?_, ?_, ?_⟩
  · rintro m j _ _ ⟨k, t, T, M, U, rfl, rfl, size⟩
    exact ⟨k, t, T, M, U, rfl, rfl, (add_le_add_right (Nat.cast_le.2 (Nat.sub_le ..)) _).trans size⟩
  · rintro m o _ _ ⟨k, t, T, M, U, rfl, rfl, -⟩
    simp only [coring, mixing, real_forges, lazy_eq_map]
    rw [Mid.dist, lazyT_left, lazyT_left, PMF.map_comp, PMF.map_comp]
    rfl
  · rintro m x _ _ F F' le ⟨k, t, T, M, U, rfl, rfl, size⟩ one near
    exact near_step C n m x k t T M U F F' le size one near
  · rintro m d _ _ ⟨k, t, T, M, U, rfl, rfl, size⟩
    exact ⟨rfl, fun k' => ⟨⟨(k', k.2), t, T, M, U, rfl, rfl, size⟩, le_rfl⟩⟩
  · exact congrArg _ (funext fun | .inl _ | .inr _ => rfl)
  · exact congrArg _ (funext fun | .inl _ | .inr _ => rfl)
  · simp [Tab.size, Tab.dom, merge, Tries.start]

/-! ## The solver of the generator -/
variable (B : Caller)
theorem blocks_asks : Asks ((toBlocks C).run B ()) C.blocks := by
  have run (k : Holder) := calls_run (c := Sum.isLeft) (h := (toBlocks C).host) (l := (toBlocks C).last)
    (fun s => C.blocks - s.2.2.1.blocks.length) (fun x s m le => ?_) (fun o s => ?_) (B k.toGiven)
    (none, k, .start, fun _ => none) _ (Nat.sub_le ..)
  · exact calls_aside Mid.dist fun k _ => run k
  · rcases x with x | d <;> simp only [toBlocks, late] <;> split_ifs
    exacts [Law.spends_map.2 (Law.spends_map.2 (marking_spends C s.2.1 x s.2.2.1 s.2.2.2 m le)), le, le, fun _ _ => le]
  · obtain ⟨_ | b, k, t, T⟩ := s
    · trivial
    · refine Law.calls_map.2 ?_
      show Law.Calls _ ((marking C _ k).forges k.pk o (t, T)) 0
      rw [marking, real_forges]; exact inward _
theorem blocks_eq (cap : C.blocks ≤ 2 ^ 64) (b : Bool) :
    (mixedGame C b).chance B = (generator b).chance fun _ => (toBlocks C).run B () := by
  have : ∀ z, Countable (Two Mid.Ans Nothing z) := fun
    | .inl (.inl z) => inferInstanceAs (Countable z.Ans)
    | .inl (.inr z) => inferInstanceAs (Countable z.Ans)
    | .inr e => e.elim
  have keep (g : (z : Mid ⊕ Empty) → Two Mid.Ans Nothing z) {α : Type} (p : Prog _ _ α) (K : GeneratorSeed) :
      lawWith (fun y t => fixed g (Hop.under Mid.Ans (fun x s => (·, s) <$> sample (making b s)) y t)) p K =
        (told (aside' (fun _ : Unit => making b K) fun z => g (.inl z)) p).map (·, K) := with_told (fun
    | .inl _ => (fixed_second ..).trans ((fixed_map ..).trans (congrArg _ (fixed_drawn ..)))
    | .inr z => (PMF.pure_map (·, K) (g (.inl z))).symm) p
  refine Eq.trans ?_ (capped_chance _ _ (Law.calls_mono (blocks_asks C B) cap)).symm
  refine Eq.trans ?_ (box_late (Z := Empty) (V := Nothing) (ν := fun e => e.elim) (o := Signer.Call.isOra) (no := any) (A := B)
    (f₁ := ((), ·) <$> sample (unif GeneratorSeed)) (h₁ := fun _ K => (·, K) <$> sample (making b K)) (Signer.toBlocks C)
    (fun (d : Turn) s => d.move s.1) fun _ k s => (k, s.2)).symm
  unfold mixedGame Signer.toBlocks
  apply joint_tied (ν := Mid.dist) ⟨_, Mid, Mid.Ans, Mid.dist, _, _, _⟩ Sum.inl (fun _ => id) Sum.inl_injective
    (fun _ => PMF.map_id _) fun s (t : Holder × Tries Signer.Named Try × Marks) (K : GeneratorSeed) => s = ((t.1, K), t.2)
  · intro g
    simp only [keep, fixed_bind, fixed_map, fixed_drawn, fixed_pure, told_map, told_sample, PMF.bind_map, PMF.map_comp, comp_def]
    rw [PMF.bind_comm]
    exact .same fun _ => .maps fun _ => ⟨rfl, rfl⟩
  · rintro g x _ ⟨k, t, U⟩ K rfl
    rw [keep, Signer.hosting, fixed_map]
    dsimp only [Signer.hosting]
    rw [told_map, told_marking C (a := fun _ : Unit => making b K)
      (make := call ()) _ (told_call ..), PMF.map_comp]
    exact .maps fun _ => ⟨rfl, rfl⟩
  · rintro g o _ ⟨k, t, U⟩ K rfl
    rw [keep, PMF.bind_map]
    refine ((fixed_told ..).trans (told_forges C _ _ _ (told_mid _) ..)).trans (Eq.trans ?_ (PMF.bind_pure _).symm)
    exact (told_forges C _ _ _ (told_side (fun _ : Unit => making b K) fun z => g (.inl z)) ..).symm
  · rintro d _ ⟨k, t⟩ K rfl; exact ⟨rfl, fun _ => rfl⟩

/-! ## Fresh blocks -/
theorem inner_profile : Signer.toInner.Profile Signer.Call.isOra Signer.Call.isOra (max · 1) := by
  rintro ((z | z) | _ | _) T hx <;> try cases hx
  · exact ⟨call (R := Two InReply Label.Ans) (Sum.inl (.ora z)), rfl, fun _ => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · refine ⟨_, rfl, fun _ => ?_⟩
    show Weigh _ _ ((T z).elim _ _) _
    cases T z; exacts [⟨le_max_right .., fun _ => trivial⟩, trivial]
theorem top_eq : (mixedGame C false).chance B = (tried C (whole C) ()).chance (toInner.run B) := by
  have : ∀ z, Countable (Two Label.Ans Inner.Ans z) := fun
    | .inl z => inferInstanceAs (Countable z.Ans)
    | .inr z => inferInstanceAs (Countable z.Ans)
  refine Eq.trans ?_ (pass_late Signer.toInner inner_profile (fun _ => trivial)
    (fun (d : Turn) (s : Holder × Tries Signer.Named Try × Unit) => d.move s.1) fun _ k s => (k, s.2)).symm
  unfold mixedGame Signer.toInner
  apply joint_tied (ν := Mid.dist) (ν₁ := Inner.dist) ⟨_, Label, Label.Ans, Label.dist, _, _, _⟩ Sum.swap turn
    Sum.swap_leftInverse.injective (fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _)
    fun (s : (Holder × GeneratorSeed) × Tries Signer.Named Try × Marks) (U : Marks) (u : Holder × Tries Signer.Named Try × Unit) =>
      s.2.2 = U ∧ u = (s.1.1, s.2.1, ())
  · intro g
    simp only [fixed_bind, fixed_map, fixed_drawn, PMF.bind_map]
    exact .same fun k => .left fun K => .pure ⟨rfl, rfl, rfl⟩
  · rintro g x ⟨⟨k, K⟩, t, U⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := told_call ..
    rcases x with (z | z) | x | u
    · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
    · show Tied _ (fixed _ (_ <$> _ <$> _ <$> (U z).elim _ _)) (lawWith _ (_ <$> (U z).elim _ _) _)
      cases U z
      · exact .eqs rfl (PMF.pure_bind ..) (.pure ⟨rfl, rfl, rfl⟩)
      · exact .pure ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _ <$> sample (mixed ..))) (PMF.bind (fixed _ (second (_ <$> _ <$> fresh ..))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_map, fixed_map, mixed, fresh, fixed_drawn]
      split_ifs; swap
      · simp only [fixed_pure, PMF.pure_map, PMF.pure_bind]; exact .pure ⟨rfl, rfl, rfl⟩
      rw [show making false K = (unif Streams).bind fun α => freshClear.map (α, ·) from rfl]
      simp only [rewritten_apart, fixed_bind, fixed_map, fixed_drawn, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp]
      refine .same fun ids => .same fun b => ?_
      have e (H : (y : Signer.Call Inner (Fin 8) ⊕ Label) → _ → PMF (Two InReply Label.Ans y × _)) (s : Holder × Tries Signer.Named Try × Unit) :
          lawWith H (rewrite ((·, ()) <$> sample (unif Streams)) ids x U) s =
            (rewritten ((unif Streams).map (·, ())) ids x U).map (·, s) := by
        refine (congrArg (lawWith H · s) (via_rewrite (R := Nothing) (fun e => e.elim)
          ((·, ()) <$> sample (unif Streams)) ids x U).symm).trans ?_
        rw [with_via H (g := fun _ => ()) fun e => e.elim, told_rewrite, told_map, told_sample]
      refine .eqs rfl ((Lock.with_map ..).trans (congrArg _ (e ..))) ?_
      rw [PMF.map_comp]
      exact .maps fun _ => ⟨rfl, rfl, rfl⟩
    · show Tied _ (fixed _ (_ <$> _)) (PMF.bind (fixed _ (second (_ <$> _))) _)
      rw [fixed_second, fixed_map, fixed_map, fixed_told, fixed_told]
      refine .eqs (congrArg _ (told_use C _ _ _ (told_mid _) ..))
        (congrArg (fun p => PMF.bind (PMF.map _ p) _) (told_use C _ _ _ below ..)) ?_
      rw [PMF.map_comp, PMF.map_comp, PMF.bind_map]
      exact .same fun _ => .pure ⟨rfl, rfl, rfl⟩
  · rintro g o ⟨⟨k, K⟩, t, U⟩ _ _ ⟨rfl, rfl⟩
    have below (z : Inner) : told (fun z => .pure (g (.inr z))) (call z) = .pure (g (.inr z)) := told_call ..
    refine ((fixed_told ..).trans (told_forges C _ _ _ (told_mid _) ..)).trans (Eq.trans ?_ (PMF.pure_bind ..).symm)
    exact ((fixed_told ..).trans (told_forges C _ _ _ below ..)).symm
  · rintro d ⟨⟨k, K⟩, t, U⟩ _ _ ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
end Marked
open Marked in
set_option exponentiation.threshold 400 in
theorem blocks_holds : Blocks := fun C B n sized few => by
  have near := core_near C n B few
  have cap : (C.blocks : ℝ) ≤ 2 ^ 64 := by exact_mod_cast sized.blocks
  have small : (C.blocks * (2 * ((n + 3 * C.blocks : ℕ) / 2 ^ 384)) : ℝ≥0∞).toReal ≤ (n + 2 ^ 67) / 2 ^ 319 := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    push_cast
    calc _ ≤ (2 : ℝ) ^ 64 * (2 * ((n + 2 ^ 67) / 2 ^ 384)) := by gcongr; linarith
      _ = _ := by ring
  rw [advantage, ← Marked.blocks_eq C B sized.blocks, ← Marked.blocks_eq C B sized.blocks, ← Marked.top_eq]
  linarith [le_abs_self ((mixedGame C true).chance B - (mixedGame C false).chance B)]
end Graupel.Flat.Tamper
