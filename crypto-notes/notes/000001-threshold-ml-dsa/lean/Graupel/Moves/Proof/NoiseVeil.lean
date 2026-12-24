import Graupel.Moves.Proof.NoiseBlocks
/-! # The simulator on vectors of sums for many committees, and the whole step -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums.Blocks
open Classical Finset Function Common Graupel.Adaptive
open Graupel.Falls.Sums (hid_lt veil_eq each_swap)
open scoped ENNReal
variable {α : Type} {N : ℕ} {L : Line} (E : Evaluator) (ι : Seat L ≃ Fin N)

/-! ## A corruption, block by block -/
/-- The mean over the draws and the bytes of machine j in all single sums. -/
def fallen (j : Fin N) (rs : List (Rest N)) (es : List (Noise × (Fin N → ℤ))) (cs : List ℤ)
    (K : List (Option NoiseBytes) → List (Rest N) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (simFall j (rs.zip (List.zipWith (fun a (c : ℤ) => ((c + a.2 j : ℤ) : ℝ) / 2 ^ a.1.bits) es cs))) fun y =>
    mean (bytesAll j (es.zip (cs.zip y.1))) fun u => K u y.2
theorem fallen_skip (j : Fin N) {σ υ : ℝ} {H} (g : ¬ (j ∈ H ∧ 2 ≤ #H)) (d : Noise) (rs es cs) : ∀ (m : ℕ) (r : Fin m → ℝ)
    (e : Fin m → Fin N → ℤ) (c : Fin m → ℤ) (K), fallen j (List.ofFn (fun i => ⟨σ, υ, H, r i⟩) ++ rs)
      (List.ofFn (fun i => (d, e i)) ++ es) (List.ofFn c ++ cs) K =
    fallen j rs es cs fun us rs' => K (List.ofFn (fun _ : Fin m => none) ++ us) (List.ofFn (fun i => ⟨σ, υ, H, r i⟩) ++ rs')
  | 0, _, _, _, _ => rfl
  | m + 1, r, e, c, K => by
    have := fallen_skip (σ := σ) (υ := υ) j g d rs es cs m (fun i => r i.succ) (fun i => e i.succ) (fun i => c i.succ)
      fun us rs' => K (none :: us) (⟨σ, υ, H, r 0⟩ :: rs')
    simp only [List.ofFn_succ, List.cons_append]
    rw [← this]
    simp only [fallen, List.zipWith_cons_cons, List.zip_cons_cons, simFall, if_neg g, mean_map, bytesAll]
theorem fallen_link (j : Fin N) {σ υ : ℝ} {H} (g : j ∈ H ∧ 2 ≤ #H) (d : Noise) (rs es cs) : ∀ (m : ℕ) (r : Fin m → ℝ)
    (e : Fin m → Fin N → ℤ) (c : Fin m → ℤ) (K), fallen j (List.ofFn (fun i => ⟨σ, υ, H, r i⟩) ++ rs)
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

/-- A chain with its shares and with remainders for all machines. -/
structure Pair where
  (a : Chain L) (f : Party → RQ) (e : Fin a.k.n → Fin N → ℤ) (fit : ∀ i j, e i (ι (a.y.c, j)) = a.e j i)
variable {ι}
def tags (l : List (Pair ι)) : List (Tag L) := l.map fun p => ⟨p.a.k, p.a.y⟩
def asked (l : List (Pair ι)) : List (Fin N → ℤ) := l.flatMap fun p => List.ofFn (ints E ι p.a.y p.f)
def rests (l : List (Pair ι)) : List (Noise × (Fin N → ℤ)) := l.flatMap fun p => List.ofFn fun i => (p.a.k.noise, p.e i)
def noises (l : List (Pair ι)) : List (Rest N) :=
  l.flatMap fun p => List.ofFn fun i => ⟨p.a.k.width, p.a.k.hidden, p.a.H.map (seats ι p.a.y.c), p.a.n i⟩
theorem fallen_links (m : Seat L) : ∀ (l : List (Pair ι)) (T) (K : List (Option NoiseBytes) → List (Rest N) → ℝ≥0∞)
    (K' : List (Chain L × (Party → RQ)) × Tab Place.Ans → ℝ≥0∞), (∀ (l' : List (Pair ι)) b, tags l' = tags l → asked E l' = asked E l → rests l' = rests l →
      K b (noises l') = K' (l'.map fun p => (p.a, p.f), regroup m.2 (tags l) b T)) →
    fallen (ι m) (noises l) (rests l) ((asked E l).map (· (ι m))) K = mean (linked E m (l.map fun p => (p.a, p.f)) T) K'
  | [], T, K, K', h => by simpa [fallen, noises, rests, asked, simFall, bytesAll, linked, regroup, tags] using h [] [] rfl rfl rfl
  | p :: l, T, K, K', h => by
    have scaled : (asked E (p :: l)).map (· (ι m)) = List.ofFn (fun i =>
        E.scaled p.a.k.noise.bits p.a.k.m (p.a.y.part m.2 (p.f m.2) i)) ++ (asked E l).map (· (ι m)) := by
      simp only [asked, List.flatMap_cons, List.map_append, List.map_ofFn, comp_def, ints_seat]
    rw [scaled, noises, rests, List.flatMap_cons, List.flatMap_cons, List.map_cons, linked]
    by_cases g : Within m p.a.y.c p.a.H
    · have fit (i) : p.e i (ι m) = p.a.e m.2 i := by rw [← p.fit, g.1]
      rw [fallen_link _ ((within ι ..).2 g), if_pos g, Lock.each_bind]
      simp only [Lock.each_pmf_map, Chain.link, mean_bind, mean_map, fit, card_map, seats_erase ι g.1]
      refine congrArg _ (funext fun r => congrArg _ (funext fun u => fallen_links m l _ _ _ fun l' b e₁ e₂ e₃ => ?_))
      have := h (⟨{ p.a with H := p.a.H.erase m.2, n := fun i => p.a.n i - (r i - ((E.scaled p.a.k.noise.bits p.a.k.m
        (p.a.y.part m.2 (p.f m.2) i) + p.a.e m.2 i : ℤ) : ℝ) / 2 ^ p.a.k.noise.bits) }, p.f, p.e, p.fit⟩ :: l')
        (List.ofFn (fun i => some (u i)) ++ b) (congrArg (_ :: ·) e₁) (congrArg (_ ++ ·) e₂) (congrArg (_ ++ ·) e₃)
      exact this.trans (congrArg (fun t => K' (_, t)) (by simpa [tags] using regroup_block m.2 p.a.y (tags l) True u b T))
    · rw [fallen_skip _ (mt (within ι ..).1 g), if_neg g, mean_map]
      refine fallen_links m l _ _ _ fun l' b e₁ e₂ e₃ => ?_
      have := h (p :: l') (List.ofFn (fun _ : Fin p.a.k.n => none) ++ b) (congrArg (_ :: ·) e₁) (congrArg (_ ++ ·) e₂) (congrArg (_ ++ ·) e₃)
      exact this.trans (congrArg (fun t => K' (_, t)) (by simpa [tags] using regroup_block m.2 p.a.y (tags l) False 0 b T))

/-! ## A vector, value by value -/
/-- The remainders, the sum and the noise that is left, for the honest machines H and the centre c. -/
def single (d : Noise) (m : ℕ) (H : Finset (Fin N)) (c : ℝ) : PMF ((Fin N → ℤ) × ℤ × ℝ) :=
  (each N fun _ => roundCoin d.bits).bind fun e => (Falls.Veil.veil (2 ^ 400) d (c + ∑ j ∈ H, (e j : ℝ) / 2 ^ d.bits)).bind fun h =>
    (gauss (left (kind d).deviation (Falls.Veil.hid d) #H) h).map fun R => (e, R % m, R - h)
theorem single_eq (d : Noise) (m : ℕ) {H : Finset (Fin N)} (ne : H.Nonempty) (c : ℝ) : single d m H c =
    (each N fun _ => roundCoin d.bits).bind fun e => ((Falls.Veil.veil (2 ^ 400) d (c + ∑ j ∈ H, (e j : ℝ) / 2 ^ d.bits)).map (wrap m)).bind
      fun h => (gauss (left (kind d).deviation (Falls.Veil.hid d) #H) h).map fun R : ℤ => (e, R % m, R - h) := ext_mean fun g => by
  simp only [single, mean_map, mean_bind]
  exact congrArg _ (funext fun e => congrArg _ (funext fun h => (gauss_wrap (left_pos (hid_lt _).1 (hid_lt _).2 (card_pos.2 ne)).ne' m h
    fun y r => g (e, y, r)).symm))
theorem single_wrap (d : Noise) (m : ℕ) {H : Finset (Fin N)} (ne : H.Nonempty) (c : ℝ) (z : ℤ) : single d m H (c + m * z) = single d m H c := by
  simp only [single_eq d m ne, add_right_comm c (m * z : ℝ), Falls.Veil.veil_wrap]
/-- The simulator on single sums. -/
abbrev scalar := under (under Adaptive.simBox (Falls.Veil.explain (N := N) (2 ^ 400))) (outline Few)
theorem scalar_close (x : Adaptive.Sum N) (s) (o : Few x ∧ x.H.Nonempty) : scalar (.close x) s = (single x.d x.m x.H x.t).map fun w =>
    (w.2.1, x.C :: s.1, (x.d, w.1) :: s.2.1, ⟨(kind x.d).deviation, Falls.Veil.hid x.d, x.H, w.2.2⟩ :: s.2.2) := ext_mean fun g => by
  rw [← single_wrap x.d x.m o.2 x.t (-⌊x.t / x.m⌋), show x.t + x.m * ((-⌊x.t / x.m⌋ : ℤ) : ℝ) = wrap x.m x.t by rw [wrap]; push_cast; ring,
    single_eq _ _ o.2]
  simp only [scalar, under, outline, if_pos o, lawWith_map, lawWith_call, Falls.Veil.explain, lawWith_draw, lawWith_ask, lawWith_ret,
    Adaptive.simBox, mean_map, mean_bind, mean_pure]

theorem sim_flat (g : α → ℝ≥0∞) (p : Prog (Ask L) Ask.Reply α) : ∀ (l : List (Pair ι)) (T),
    mean (lawWith (under scalar (spread E ι)) p ((tags l, T), asked E l, rests l, noises l)) (fun r => g r.1) =
      mean (lawWith (simBox E) p (l.map fun p => (p.a, p.f), T)) fun r => g r.1 := by
  induction p with
  | ret a => intros; simp only [lawWith_ret, mean_pure]
  | draw d k ih => intro l T; simp only [lawWith_draw, mean_bind, fun b => ih b l T]
  | ask z k ih =>
    intro l T
    cases z with
    | corrupt m =>
      simp only [lawWith_ask, mean_bind, mean_map, simBox, under, spread, lawWith_ret, mean_pure, outline, lawWith_seq,
        lawWith_sample, lawWith_call, Falls.Veil.explain, Adaptive.explain, lawWith_map, Adaptive.simBox]
      refine fallen_links E m l T (fun u rs => mean (lawWith _ (k (regroup m.2 (tags l) u T))
        ((tags l, regroup m.2 (tags l) u T), asked E l, rests l, rs)) fun r => g r.1) _ fun l' b e₁ e₂ e₃ => ?_
      rw [← e₂, ← e₃]
      exact (congrArg (fun t => mean (lawWith _ _ ((t, _), _)) _) e₁.symm).trans (ih _ l' _)
    | close κ y H f t =>
      simp only [lawWith_ask, mean_bind, simBox, under, spread]
      split_ifs with good
      swap; · simp only [lawWith_pure, mean_map, mean_pure]; exact ih _ l T
      let push (a : Adaptive.Sum N × (Fin N → ℤ) × ℤ × ℝ) (s : List (Fin N → ℤ) × List (Noise × (Fin N → ℤ)) × List (Rest N)) :=
        (a.1.C :: s.1, (a.1.d, a.2.1) :: s.2.1, (⟨(kind a.1.d).deviation, Falls.Veil.hid a.1.d, a.1.H, a.2.2.2⟩ : Rest N) :: s.2.2)
      have fold (M : List (Adaptive.Sum N × (Fin N → ℤ) × ℤ × ℝ)) : M.foldr push (asked E l, rests l, noises l) =
          (M.map (·.1.C) ++ asked E l, M.map (fun a => (a.1.d, a.2.1)) ++ rests l,
            M.map (fun a => ⟨(kind a.1.d).deviation, Falls.Veil.hid a.1.d, a.1.H, a.2.2.2⟩) ++ noises l) :=
        M.rec rfl fun a M ih => by rw [List.foldr_cons, ih]; rfl
      rw [lawWith_map, many_law (h := scalar) (fun x => Few x ∧ x.H.Nonempty) (fun x => single x.d x.m x.H x.t) (fun _ w => w.2.1) push
        scalar_close _ _ _ (one_fits E ι good), ← Lock.each_restrict _ (seats ι y.c).injective]
      simp only [mean_map, fold, List.map_ofFn, comp_def, one, single_wrap _ _ (good.1.map (f := seats ι y.c))]
      simp only [single, Lock.each_bind, Lock.each_pmf_map, ← each_swap N κ.n, mean_bind, mean_map, (veil_eq κ).1, ← (veil_eq κ).2,
        sum_map, card_map]
      exact congrArg _ (funext fun e => congrArg _ (funext fun c => congrArg _ (funext fun r =>
        ih _ (⟨⟨κ, y, H, fun j => e (ι (y.c, j)), fun i => r i - c i⟩, f, fun i n => e n i, fun _ _ => rfl⟩ :: l) T)))
end Blocks

open Common in
set_option exponentiation.threshold 600 in
theorem veiled : Veiled := fun E L α p fin counts hf => by
  have u := Many.sampled (G := 2 ^ 400) (Prod.fst <$> p.serve (Blocks.spread E finProdFinEquiv) ([], fun _ => none)) fin (fun _ h => h)
    (Nat.pow_le_pow_right two_pos (by decide : 3 ≤ 400)) (Blocks.spread_capped E _ counts _) hf
  rw [mean_lawWith_serve, mean_lawWith_serve] at u
  simp only [mean_lawWith_map, mean_lawWith_serve] at u
  exact (Blocks.real_flat E finProdFinEquiv fin p [] _).trans_le
    (u.trans_eq (congrArg (fun t => (_ * t) ^ _) (Blocks.sim_flat (ι := finProdFinEquiv) E fin p [] _)))
end Graupel.Reshare.Moves.Sums
