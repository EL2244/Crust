import Graupel.Adaptive.Whole.Proof.SumVeilBlocks
/-! # The simulator on vectors of sums, and the whole step -/
noncomputable section
namespace Graupel.Falls.Sums
open Classical Finset Function Common Graupel.Adaptive
open scoped ENNReal
variable {α : Type} (E : Evaluator) (n : ℕ) (key : RQ)

/-! ## A corruption, block by block -/
/-- The mean over the draws and the bytes of party j in all single sums. -/
def fallen (j : Party) (rs : List (Rest 128)) (es : List (Noise × (Party → ℤ))) (cs : List ℤ)
    (K : List (Option NoiseBytes) → List (Rest 128) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (simFall j (rs.zip (List.zipWith (fun a (c : ℤ) => ((c + a.2 j : ℤ) : ℝ) / 2 ^ a.1.bits) es cs))) fun y =>
    mean (bytesAll j (es.zip (cs.zip y.1))) fun u => K u y.2
theorem fallen_skip (j : Party) {σ υ : ℝ} {H} (g : ¬ (j ∈ H ∧ 2 ≤ #H)) (d : Noise) (rs es cs) : ∀ (m : ℕ) (r : Fin m → ℝ)
    (e : Fin m → Party → ℤ) (c : Fin m → ℤ) (K), fallen j (List.ofFn (fun i => ⟨σ, υ, H, r i⟩) ++ rs)
      (List.ofFn (fun i => (d, e i)) ++ es) (List.ofFn c ++ cs) K =
    fallen j rs es cs fun us rs' => K (List.ofFn (fun _ : Fin m => none) ++ us) (List.ofFn (fun i => ⟨σ, υ, H, r i⟩) ++ rs')
  | 0, _, _, _, _ => rfl
  | m + 1, r, e, c, K => by
    have := fallen_skip (σ := σ) (υ := υ) j g d rs es cs m (fun i => r i.succ) (fun i => e i.succ) (fun i => c i.succ)
      fun us rs' => K (none :: us) (⟨σ, υ, H, r 0⟩ :: rs')
    simp only [List.ofFn_succ, List.cons_append]
    rw [← this]
    simp only [fallen, List.zipWith_cons_cons, List.zip_cons_cons, simFall, if_neg g, mean_map, bytesAll]
theorem fallen_link (j : Party) {σ υ : ℝ} {H} (g : j ∈ H ∧ 2 ≤ #H) (d : Noise) (rs es cs) : ∀ (m : ℕ) (r : Fin m → ℝ)
    (e : Fin m → Party → ℤ) (c : Fin m → ℤ) (K), fallen j (List.ofFn (fun i => ⟨σ, υ, H, r i⟩) ++ rs)
      (List.ofFn (fun i => (d, e i)) ++ es) (List.ofFn c ++ cs) K =
    mean (each m fun i => (gauss (σ * left σ υ (#H - 1) / left σ υ #H) (((c i + e i j : ℤ) : ℝ) / 2 ^ d.bits +
      r i * σ ^ 2 / left σ υ #H ^ 2)).bind fun y => (bytesFor d (2 ^ d.bits * y - c i - e i j)).map (y, ·)) fun w =>
      fallen j rs es cs fun us rs' => K (List.ofFn (fun i => some (w i).2) ++ us)
        (List.ofFn (fun i => ⟨σ, υ, H.erase j, r i - ((w i).1 - ((c i + e i j : ℤ) : ℝ) / 2 ^ d.bits)⟩) ++ rs')
  | 0, _, _, _, _ => by simp only [List.ofFn_zero, mean_const]; rfl
  | m + 1, r, e, c, K => by
    have ih := fallen_link j g d rs es cs m (fun i => r i.succ) (fun i => e i.succ) (fun i => c i.succ) (σ := σ) (υ := υ)
    simp only [List.ofFn_succ, List.cons_append, Lock.each_cons, mean_bind, mean_map, Fin.cons_zero, Fin.cons_succ]
    rw [fallen]
    simp only [List.zipWith_cons_cons, List.zip_cons_cons, simFall, if_pos g, mean_map, mean_bind, bytesAll]
    refine congrArg _ (funext fun y => (mean_comm ..).trans (congrArg _ (funext fun b => ?_)))
    exact ih fun us rs' => K (some b :: us) (⟨σ, υ, H.erase j, r 0 - (y - ((c 0 + e 0 j : ℤ) : ℝ) / 2 ^ d.bits)⟩ :: rs')

/-- A chain with the single requests of its vector. -/
structure Pair where
  (a : Chain) (x : Fin a.k.n → Opening)
  (fit : ∀ i, (x i).d = a.k.noise ∧ (x i).m = a.k.m ∧ ∀ j v, (x i).part j v = a.y.part j v i)
def tags (L : List Pair) : List Tag := L.map fun p => ⟨p.a.k, p.a.y⟩
def asked (L : List Pair) : List Opening := L.flatMap fun p => List.ofFn p.x
def rests (L : List Pair) : List (Noise × (Party → ℤ)) := L.flatMap fun p => List.ofFn fun i => (p.a.k.noise, fun j => p.a.e j i)
def noises (L : List Pair) : List (Rest 128) := L.flatMap fun p => List.ofFn fun i => ⟨p.a.k.width, p.a.k.hidden, p.a.H, p.a.n i⟩
theorem fallen_links (j : Party) (v : RQ) : ∀ (L : List Pair) (T) (K : List (Option NoiseBytes) → List (Rest 128) → ℝ≥0∞)
    (K' : List Chain × Tab Place.Ans → ℝ≥0∞), (∀ L' b, tags L' = tags L → asked L' = asked L → rests L' = rests L →
      K b (noises L') = K' (L'.map (·.a), regroup j (tags L) b T)) →
    fallen j (noises L) (rests L) ((asked L).map fun x => E.scaled x.d.bits x.m (x.part j v)) K =
      mean (links E j v (L.map (·.a)) T) K'
  | [], T, K, K', h => by simpa [fallen, noises, rests, asked, simFall, bytesAll, links, regroup, tags] using h [] [] rfl rfl rfl
  | p :: L, T, K, K', h => by
    have scaled : ((asked (p :: L)).map fun x => E.scaled x.d.bits x.m (x.part j v)) = List.ofFn (fun i =>
        E.scaled p.a.k.noise.bits p.a.k.m (p.a.y.part j v i)) ++ (asked L).map fun x => E.scaled x.d.bits x.m (x.part j v) := by
      simp only [asked, List.flatMap_cons, List.map_append, List.map_ofFn, comp_def, (p.fit _).1, (p.fit _).2.1, (p.fit _).2.2]
    rw [scaled, noises, rests, List.flatMap_cons, List.flatMap_cons, List.map_cons, links]
    by_cases g : j ∈ p.a.H ∧ 2 ≤ #p.a.H
    · rw [fallen_link j g, if_pos g, Lock.each_bind]
      simp only [Lock.each_pmf_map, Chain.link, mean_bind, mean_map]
      refine congrArg _ (funext fun r => congrArg _ (funext fun u => fallen_links j v L _ _ _ fun L' b e₁ e₂ e₃ => ?_))
      have := h (⟨{ p.a with H := p.a.H.erase j, n := fun i => p.a.n i - (r i - ((E.scaled p.a.k.noise.bits p.a.k.m
        (p.a.y.part j v i) + p.a.e j i : ℤ) : ℝ) / 2 ^ p.a.k.noise.bits) }, p.x, p.fit⟩ :: L') (List.ofFn (fun i => some (u i)) ++ b)
        (congrArg (_ :: ·) e₁) (congrArg (_ ++ ·) e₂) (congrArg (_ ++ ·) e₃)
      exact this.trans (congrArg (fun t => K' (_, t)) (by simpa [tags] using regroup_block j p.a.y (tags L) True u b T))
    · rw [fallen_skip j g, if_neg g, mean_map]
      refine fallen_links j v L _ _ _ fun L' b e₁ e₂ e₃ => ?_
      have := h (p :: L') (List.ofFn (fun _ : Fin p.a.k.n => none) ++ b) (congrArg (_ :: ·) e₁) (congrArg (_ ++ ·) e₂) (congrArg (_ ++ ·) e₃)
      exact this.trans (congrArg (fun t => K' (_, t)) (by simpa [tags] using regroup_block j p.a.y (tags L) False 0 b T))

/-! ## A vector, value by value -/
theorem hid_lt (d : Noise) : 0 ≤ Veil.hid d ∧ Veil.hid d < (kind d).deviation := by
  have a := least_le (kind_ne d)
  have b := deviation_nonneg (kind d)
  refine ⟨by cases d <;> norm_num [Veil.hid], lt_of_pow_lt_pow_left₀ 2 b (lt_of_lt_of_le ?_ a)⟩
  cases d <;> norm_num [Veil.hid, least, kind]
/-- The remainders, the sum and the noise that is left, for the honest signers H and the known centre c. -/
def single (d : Noise) (m : ℕ) (H : Finset Party) (c : ℝ) : PMF ((Party → ℤ) × ℤ × ℝ) :=
  (each 128 fun _ => roundCoin d.bits).bind fun e => (Veil.veil (2 ^ 400) d (c + ∑ j ∈ H, (e j : ℝ) / 2 ^ d.bits)).bind fun h =>
    (gauss (left (kind d).deviation (Veil.hid d) #H) h).map fun R => (e, R % m, R - h)
/-- The simulator on single sums. -/
abbrev scalar := under (under Adaptive.simBox (Veil.explain (2 ^ 400))) (drawShares E fun x => n ≤ #x.S)
theorem scalar_close (x : Opening) (f : Party → Option RQ) (xs es rs) (o : n ≤ #x.S) (ne : ({j ∈ x.S | f j = none} : Finset Party).Nonempty) :
    scalar E n (.close x) ((f, xs), es, rs) = (single x.d x.m {j ∈ x.S | f j = none}
      (x.t - ∑ j ∈ x.S, (f j).elim 0 fun v => (x.m * ((x.part j v).val / Q) : ℝ))).map fun w =>
      (w.2.1, (f, x :: xs), (x.d, w.1) :: es, ⟨(kind x.d).deviation, Veil.hid x.d, {j ∈ x.S | f j = none}, w.2.2⟩ :: rs) := ext_mean fun g => by
  simp only [scalar, under, drawShares, if_pos o, lawWith_map, lawWith_call, Veil.explain, lawWith_draw, lawWith_ask, lawWith_ret,
    Adaptive.simBox, single, mean_map, mean_bind, mean_pure]
  exact congrArg _ (funext fun e => congrArg _ (funext fun h => gauss_wrap (left_pos (hid_lt _).1 (hid_lt _).2 (card_pos.2 ne)).ne' x.m h
    fun y r => g (y, (f, x :: xs), (x.d, e) :: es, ⟨_, _, _, r⟩ :: rs)))
theorem veil_eq (k : Kind) : k.veil = Veil.veil (2 ^ 400) k.noise ∧ k.hidden = Veil.hid k.noise := by cases k <;> exact ⟨rfl, rfl⟩
theorem singles {k : Kind} (y : Family k) (t : Fin k.n → ℝ) (s : Held) (H : Finset Party) (F) :
    mean (each k.n fun i => single k.noise k.m H (t i - ∑ j ∈ y.S, (s.share j).elim 0 fun v => (k.m * ((y.part j v i).val / Q) : ℝ))) F =
    mean (s.known y H) fun e => mean (each k.n fun i => k.veil (t i + e.2 i)) fun c =>
      mean (each k.n fun i => gauss (left k.width k.hidden #H) (c i)) fun r => F fun i => ((e.1 · i), r i % k.m, r i - c i) := by
  simp only [single, Lock.each_bind, Lock.each_pmf_map, ← each_swap 128 k.n, Held.known, mean_bind, mean_map, (veil_eq k).1,
    (veil_eq k).2, sub_add_eq_add_sub, add_sub_assoc]
  rfl

theorem sim_flat (g : α → ℝ≥0∞) (p : Prog Ask Ask.Reply α) : ∀ (m : ℕ) (f : Party → Option RQ) (L : List Pair) (T),
    p.Calls Ask.falls m → #{j | f j ≠ none} + m < n →
    mean (lawWith (under (scalar E n) (spread n key)) p ((tags L, T), (f, asked L), rests L, noises L)) (fun r => g r.1) =
      mean (lawWith (simBox E n key) p ⟨f, L.map (·.a), T, fun _ => none⟩) fun r => g r.1 := by
  induction p with
  | ret a => intros; simp only [lawWith_ret, mean_pure]
  | draw d k ih => intro m f L T c h; simp only [lawWith_draw, mean_bind, fun b => ih b m f L T (c b) h]
  | ask z k ih =>
    intro m f L T c h
    cases z with
    | corrupt i =>
      have m1 : 1 ≤ m := c.1
      simp only [lawWith_ask, mean_bind, mean_map, simBox, under, spread, lawWith_ret, mean_pure, drawShares, lawWith_seq,
        lawWith_sample, lawWith_call, lawWith_pure, Veil.explain, Adaptive.explain, lawWith_map, Adaptive.simBox]
      refine congrArg _ (funext fun v => fallen_links E i v L T (fun u rs => mean (lawWith _ (k (v, regroup i (tags L) u T))
        ((tags L, regroup i (tags L) u T), (update f i (some v), asked L), rests L, rs)) fun r => g r.1) _ fun L' b e₁ e₂ e₃ => ?_)
      rw [← e₂, ← e₃]
      refine (congrArg (fun t => mean (lawWith _ _ ((t, _), _)) _) e₁.symm).trans (ih _ (m - 1) _ L' _ (c.2 _) ?_)
      have : #{j | update f i (some v) j ≠ none} ≤ #(insert i ({j | f j ≠ none} : Finset Party)) := card_le_card fun j hj => by
        by_cases e : j = i <;> simp_all
      have := card_insert_le i ({j | f j ≠ none} : Finset Party)
      omega
    | close κ y t =>
      simp only [lawWith_ask, mean_bind, simBox, under, spread]
      split_ifs with good
      swap; · simp only [lawWith_pure, mean_map, mean_pure]; exact ih _ m f L T (c.2 _) h
      have fit := good.2.choose_spec.1
      have ne : ({j ∈ y.S | f j = none} : Finset Party).Nonempty := by
        by_contra! e
        have : #y.S ≤ #{j | f j ≠ none} := card_le_card fun j hj => by simpa using filter_eq_empty_iff.1 e hj
        have := good.1
        omega
      let H (x : Opening) : Finset Party := {j ∈ x.S | f j = none}
      let push (a : Opening × (Party → ℤ) × ℤ × ℝ) (s : ((Party → Option RQ) × List Opening) × List (Noise × (Party → ℤ)) × List (Rest 128)) :=
        ((s.1.1, a.1 :: s.1.2), (a.1.d, a.2.1) :: s.2.1, (⟨(kind a.1.d).deviation, Veil.hid a.1.d, H a.1, a.2.2.2⟩ : Rest 128) :: s.2.2)
      have fold (l : List (Opening × (Party → ℤ) × ℤ × ℝ)) : l.foldr push ((f, asked L), rests L, noises L) =
          ((f, l.map (·.1) ++ asked L), l.map (fun a => (a.1.d, a.2.1)) ++ rests L,
            l.map (fun a => ⟨(kind a.1.d).deviation, Veil.hid a.1.d, H a.1, a.2.2.2⟩) ++ noises L) :=
        l.rec rfl fun a l ih => by rw [List.foldr_cons, ih]; rfl
      rw [lawWith_map, many_law (h := scalar E n) (fun s => s.1.1 = f) (fun x => x.S = y.S) (fun x => single x.d x.m (H x)
        (x.t - ∑ j ∈ x.S, (f j).elim 0 fun v => (x.m * ((x.part j v).val / Q) : ℝ))) (fun _ w => w.2.1) push
        (by rintro x ⟨⟨_, xs⟩, es, rs⟩ e rfl; exact scalar_close E n x _ xs es rs (e ▸ good.1) (e ▸ ne)) (fun _ _ h => h) _ _ _
        (fun i => (fit i).2.2.1) rfl]
      simp only [mean_map, fold, List.map_ofFn, comp_def, H, (fit _).1, (fit _).2.1, (fit _).2.2.1, (fit _).2.2.2.1, (fit _).2.2.2.2]
      rw [singles y t ⟨f, L.map (·.a), T, fun _ => none⟩]
      simp only [mean_bind, mean_map, Held.draw, ← (veil_eq κ).2]
      exact congrArg _ (funext fun e => congrArg _ (funext fun c' => congrArg _ (funext fun r => ih _ m f
        (⟨⟨κ, y, _, e.1, fun i => r i - c' i⟩, _, fun i => ⟨(fit i).1, (fit i).2.1, (fit i).2.2.2.2⟩⟩ :: L) T (c.2 _) h)))

set_option exponentiation.threshold 600 in
theorem veiled : Veiled := fun E n key α p fin n1 falls counts hf => by
  have u := Veil.unshared (G := 2 ^ 400) E (fun x => n ≤ #x.S) key (Prod.fst <$> p.serve (spread n key) ([], fun _ => none)) fin n1
    (Nat.pow_le_pow_right two_pos (by decide : 3 ≤ 400)) (fun _ h => h) (spread_calls n key falls _).map (spread_capped n key counts _) hf
  have s := sim_flat E n key fin p (n - 1) (fun _ => none) [] (fun _ => none) falls (by simp; omega)
  simp only [mean_lawWith_map, mean_lawWith_serve] at u
  refine le_of_eq_of_le (congrArg _ (funext fun c => ?_)) (u.trans_eq (congrArg (fun t => (_ * t) ^ _) s))
  have := lawWith_abs (fun s : Finset Party × List Given × Tab Place.Ans => ((s.2.1.map fun a => (⟨a.k, a.y⟩ : Tag), s.2.2), s.1, flat s.2.1))
    (real_flat E n key (shares n key c)) p (∅, [], fun _ => none)
  have e := congrArg (fun q => mean q fun r => fin r.1) this
  simp only [mean_map] at e
  exact e
end Graupel.Falls.Sums
