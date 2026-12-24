import Graupel.Adaptive.Whole.Proof.SumVeil
import Graupel.Moves.Proof.NoiseCoins
import Graupel.Moves.Proof.SumBox
/-! # A vector of sums as a block of single requests among all machines -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums.Blocks
open Classical Finset Function Common Graupel.Adaptive
open scoped ENNReal
variable {α σ W : Type} {N : ℕ} {L : Line}

/-- The requests x, the last one first. -/
def many : (n : ℕ) → (Fin n → Adaptive.Sum N) → Prog (Step N (Adaptive.Sum N) Unit) Step.Reply (Fin n → ℤ)
  | 0, _ => .ret Fin.elim0
  | n + 1, x => (many n fun i => x i.succ).bind fun r => .ask (.close (x 0)) fun a => .ret (Fin.cons (α := fun _ => ℤ) a r)
theorem many_law {h : (z : Step N (Adaptive.Sum N) Unit) → σ → PMF (z.Reply × σ)} (P : Adaptive.Sum N → Prop)
    (step : Adaptive.Sum N → PMF W) (out : Adaptive.Sum N → W → ℤ) (push : Adaptive.Sum N × W → σ → σ)
    (hh : ∀ x s, P x → h (.close x) s = (step x).map fun w => (out x w, push (x, w) s)) :
    ∀ (n : ℕ) (x : Fin n → Adaptive.Sum N) (s : σ), (∀ i, P (x i)) → lawWith h (many n x) s =
      (each n fun i => step (x i)).map fun w => (fun i => out (x i) (w i), (List.ofFn fun i => (x i, w i)).foldr push s)
  | 0, x, s, _ => by
    rw [show (each 0 fun i => step (x i)) = PMF.pure Fin.elim0 from rfl, PMF.pure_map]
    exact congrArg (fun f => PMF.pure (f, s)) (Subsingleton.elim ..)
  | n + 1, x, s, p => ext_mean fun g => by
    rw [many, lawWith_bind, many_law P step out push hh n _ s (fun i => p _), Lock.each_cons]
    simp only [mean_bind, mean_map, lawWith_ask, lawWith_ret, mean_pure, hh _ _ (p 0), List.ofFn_succ, List.foldr_cons,
      Fin.cons_zero, Fin.cons_succ]
    rw [mean_comm]
    refine congrArg _ (funext fun a => congrArg _ (funext fun w => congrArg (fun f => g (f, _)) (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl
theorem many_adds {v : Step N (Adaptive.Sum N) Unit → ℝ} : ∀ (n : ℕ) (x : Fin n → Adaptive.Sum N), Adds v (many n x) (∑ i, v (.close (x i)))
  | 0, _ => le_rfl
  | n + 1, x => by
    rw [Fin.sum_univ_succ, add_comm (v _)]
    exact (many_adds n _).bind (f := fun r => .ask (.close (x 0)) fun a => .ret (Fin.cons (α := fun _ => ℤ) a r)) fun _ _ => (sub_self _).ge

/-- The kind and the request of a vector. -/
abbrev Tag (L : Line) := (k : Kind) × Family L k
/-- Cuts the bytes of party j into blocks, and writes each block that holds bytes. -/
def regroup (j : Party) : List (Tag L) → List (Option NoiseBytes) → Tab (Place.Ans (L := L)) → Tab (Place.Ans (L := L))
  | [], _, T => T
  | a :: l, b, T => regroup j l (b.drop a.1.n)
      (if (b.getD 0 none).isSome then update T (a.2.place j) (some (a.1.coins fun i => (b.getD i none).getD 0)) else T)
theorem regroup_block (j : Party) {k : Kind} (y : Family L k) (l) (c : Prop) [Decidable c] (u : Fin k.n → NoiseBytes) (b T) :
    regroup j (⟨k, y⟩ :: l) (List.ofFn (fun i => if c then some (u i) else none) ++ b) T =
      regroup j l b (if c then update T (y.place j) (some (k.coins u)) else T) := by
  have get (i : Fin k.n) : (List.ofFn (fun i => if c then some (u i) else none) ++ b).getD i none = if c then some (u i) else none := by
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have pos : 0 < k.n := by cases k <;> decide
  rw [regroup, List.drop_left' (List.length_ofFn ..), get ⟨0, pos⟩]
  simp only [get]
  split_ifs with a a' a' <;> first | rfl | simp_all

variable (E : Evaluator) (ι : Seat L ≃ Fin N)
/-- The numbers of the machines of committee c. -/
def seats (c : L.Place) : Party ↪ Fin N := ⟨fun j => ι (c, j), fun _ _ e => (Prod.ext_iff.1 (ι.injective e)).2⟩
theorem seats_apply (c j) : seats ι c j = ι (c, j) := rfl
theorem within (m : Seat L) (c : L.Place) (H : Finset Party) : ι m ∈ H.map (seats ι c) ∧ 2 ≤ #(H.map (seats ι c)) ↔ Within m c H := by
  rw [card_map, Within, ← and_assoc]
  refine and_congr_left' ⟨fun h => ?_, fun h => mem_map.2 ⟨m.2, h.2, congrArg ι (Prod.ext h.1 rfl)⟩⟩
  obtain ⟨j, hj, e⟩ := mem_map.1 h
  obtain rfl := ι.injective e
  exact ⟨rfl, hj⟩
theorem seats_erase {m : Seat L} {c : L.Place} (e : c = m.1) (H : Finset Party) :
    (H.map (seats ι c)).erase (ι m) = (H.erase m.2).map (seats ι c) := by subst e; exact (map_erase ..).symm
/-- The integer that each machine gives to its sampler. -/
def ints {k : Kind} (y : Family L k) (f : Party → RQ) (i : Fin k.n) (n : Fin N) : ℤ :=
  E.scaled k.noise.bits k.m (y.part (ι.symm n).2 (f (ι.symm n).2) i)
theorem ints_seat {k : Kind} (y : Family L k) (f i m) : ints E ι y f i (ι m) = E.scaled k.noise.bits k.m (y.part m.2 (f m.2) i) := by
  rw [ints, Equiv.symm_apply_apply]
/-- The single request for place i. Its centre is moved by the multiple of m that brings it nearest to the integers. -/
def one {k : Kind} (y : Family L k) (H : Finset Party) (f : Party → RQ) (t : Fin k.n → ℝ) (i : Fin k.n) : Adaptive.Sum N :=
  ⟨⟨k.noise, k.m, H.map (seats ι y.c), t i + k.m *
    round ((∑ j ∈ H, (E.scaled k.noise.bits k.m (y.part j (f j) i) : ℝ) / 2 ^ k.noise.bits - t i) / k.m)⟩, ints E ι y f i⟩
theorem excess_le {k : Kind} (y : Family L k) (H f t i) :
    (one E ι y H f t i).excess ≤ off k.m (t i - k.m * ((∑ j ∈ H, y.part j (f j) i).val / Q)) := by
  simp only [Sum.excess, one, off, sum_map, seats_apply, ints_seat]
  generalize k.noise.bits = b, k.m = m, t i = t
  set a := fun j => y.part j (f j) i
  choose J hJ using fun j => E.scaled_near b m (a j)
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((∑ j ∈ H, a j).val : ℤ) (∑ j ∈ H, ((a j).val : ℤ)) Q).1
    (by push_cast; simp only [ZMod.natCast_val, ZMod.cast_id', id_eq])
  have hc' : ∑ j ∈ H, ((a j).val : ℝ) - (∑ j ∈ H, a j).val = Q * c := by exact_mod_cast hc
  have Q0 : (Q : ℝ) ≠ 0 := NeZero.ne _
  have p : (0 : ℝ) < 2 ^ b := by positivity
  have r : |∑ j ∈ H, ((E.scaled b m (a j) : ℝ) / 2 ^ b - m * ((a j).val / Q + J j))| ≤ 2 * 128 / 2 ^ b := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => 2 / 2 ^ b) fun j _ => ?_).trans ?_)
    · rw [le_div_iff₀ p, ← abs_of_pos p, ← abs_mul, abs_of_pos p, sub_mul, div_mul_cancel₀ _ p.ne', mul_comm _ (2 ^ _ : ℝ)]
      exact hJ j
    · have : (#H : ℝ) ≤ 128 := by exact_mod_cast card_le H
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) p.le
  have s : ∑ j ∈ H, (m : ℝ) * ((a j).val / Q) = m * ((∑ j ∈ H, a j).val / Q + c) := by
    rw [← mul_sum, ← sum_div, sub_eq_iff_eq_add.1 hc']
    field_simp; ring
  refine max_le (abs_nonneg _) (sub_le_iff_le_add.2 ?_)
  rw [abs_sub_comm, ← sub_sub]
  refine (nearest m _ (c + ∑ j ∈ H, J j - round ((t - m * ((∑ j ∈ H, a j).val / Q)) / m))).trans ?_
  refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans ((add_comm ..).le.trans (add_le_add le_rfl r)))
  congr 1
  simp only [sum_sub_distrib, mul_add, sum_add_distrib, ← mul_sum] at s ⊢
  push_cast
  linarith

/-- A vector is asked for value by value, and the bytes of a corruption are written block by block. -/
def spread : (x : Ask L) → List (Tag L) × Tab (Place.Ans (L := L)) →
    Prog (Step N (Adaptive.Sum N) Unit) Step.Reply (x.Reply × List (Tag L) × Tab (Place.Ans (L := L)))
  | .close k y H f t, s => if Good k y H f t then (·, ⟨k, y⟩ :: s.1, s.2) <$> many k.n (one E ι y H f t) else pure (0, s)
  | .corrupt m, s => .ask (.corrupt (ι m) ()) fun r => .ret (regroup m.2 s.1 r s.2, s.1, regroup m.2 s.1 r s.2)
/-- At most 128 honest parties. -/
abbrev Few (x : Adaptive.Sum N) : Prop := #x.H ≤ 128
theorem one_fits {k : Kind} {y : Family L k} {H f t} (g : Good k y H f t) (i) :
    Few (one E ι y H f t i) ∧ (one E ι y H f t i).H.Nonempty := ⟨(card_map _).trans_le (card_le H), g.1.map⟩
/-- The weight w on each request of the kind d. -/
def weighed (d : Noise) (w : Adaptive.Sum N → ℝ) : Step N (Adaptive.Sum N) Unit → ℝ
  | .close x => if Few x ∧ x.d = d then w x else 0
  | .corrupt .. => 0
theorem spread_capped {p : Prog (Ask L) Ask.Reply α} (h : ∀ k, p.Calls (Ask.is k) (2 ^ 60)) (s) :
    Falls.Veil.Capped Few (·.d) Sum.excess (Prod.fst <$> p.serve (spread E ι) s) := by
  have main (d : Noise) (w : Adaptive.Sum N → ℝ) (c : Kind → ℝ) (c0 : ∀ k, 0 ≤ c k) (B : ℝ)
      (hw : ∀ k (y : Family L k) H f t, Good k y H f t → ∑ i, w (one E ι y H f t i) ≤ c k)
      (hB : ∑ k ∈ {Falls.Sums.Kind.wide, .narrow, .value, .lock, .response}, (if k.noise = d then c k else 0) ≤ B) :
      Adds (weighed d w) (Prod.fst <$> p.serve (spread E ι) s) (2 ^ 60 * B) := by
    have one (k : Kind) := (Falls.Sums.adds_of_calls (h k)).smul (c := if k.noise = d then c k else 0) (by split_ifs; exacts [c0 k, le_rfl])
    have all := (((((one .wide).add (one .narrow)).add (one .value)).add (one .lock)).add (one .response)).mono
      (w' := fun | .close k .. => if k.noise = d then c k else 0 | .corrupt _ => 0) (W' := 2 ^ 60 * B)
      (fun | .close k .. => by cases k <;> simp [Ask.is] | .corrupt _ => by simp [Ask.is])
      (by simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true, sum_insert, sum_singleton] at hB
          push_cast; linarith)
    have := (Adds.serve (v := weighed d w) (h := spread E ι) (fun z s => by
      cases z with
      | corrupt i => exact fun _ => (sub_self (0 : ℝ)).ge
      | close k y H f t =>
        simp only [spread]
        split_ifs with g e e
        · exact ((many_adds _ _).bind (B := 0) fun _ => le_rfl).mono (fun _ => le_rfl) ((add_zero _).trans_le
            (le_trans (le_of_eq (sum_congr rfl fun i _ => if_pos ⟨(one_fits E ι g i).1, e⟩)) (hw k y H f t g)))
        · exact ((many_adds _ _).bind (B := 0) fun _ => le_rfl).mono (fun _ => le_rfl) ((add_zero _).trans_le (le_of_eq
            (sum_eq_zero fun i _ => if_neg fun a => e a.2)))
        · exact c0 k
        · exact le_rfl) s all).bind (f := fun r => .ret r.1) (B := 0) fun _ => le_rfl
    rwa [add_zero] at this
  have room (k : Kind) : 0 ≤ k.room := by cases k <;> simp only [Falls.Sums.Kind.room, SmudgeStep.cap] <;> positivity
  intro d
  refine ⟨(main d (fun _ => 1) (·.n) (fun _ => Nat.cast_nonneg _) _ (fun _ _ _ _ _ _ => by simp) ?_).mono (by rintro (_ | _) <;> simp [weighed]) le_rfl,
    (main d (·.excess ^ 2) Falls.Sums.Kind.room room _ (fun _ _ _ _ _ g => (sum_le_sum fun i _ =>
      pow_le_pow_left₀ (le_max_left ..) (excess_le ..) 2).trans g.2) ?_).mono (by rintro (_ | _) <;> simp [weighed]) le_rfl⟩
  · cases d <;> simp [Falls.Sums.Kind.noise, Adaptive.sums, kind, lockPlaces] <;> norm_num
  · have a := room .wide; have b := room .value; have c := room .response
    cases d <;> simp [Falls.Sums.Kind.noise, squares, kind, Falls.Sums.Kind.room] at a b c ⊢ <;> linarith

/-! ## The real box -/
/-- A vector with bytes for all machines. -/
structure Full (L : Line) (N : ℕ) where (k : Kind) (y : Family L k) (H : Finset Party) (u : Fin N → Fin k.n → NoiseBytes)
def Full.given (a : Full L N) : Given L := ⟨a.k, a.y, a.H, fun j => a.u (ι (a.y.c, j))⟩
def Full.drop (m : Seat L) (a : Full L N) : Full L N := if Within m a.y.c a.H then { a with H := a.H.erase m.2 } else a
/-- The single sums of all vectors. -/
def flat (l : List (Full L N)) : Stored N := l.flatMap fun a => List.ofFn fun i => (a.H.map (seats ι a.y.c), fun n => a.u n i)
theorem regroup_flat (m : Seat L) : ∀ (l : List (Full L N)) (T), regroup m.2 (l.map fun a => ⟨a.k, a.y⟩)
    ((flat ι l).map fun a => if ι m ∈ a.1 ∧ 2 ≤ #a.1 then some (a.2 (ι m)) else none) T = shows m (l.map (Full.given ι)) T
  | [], _ => rfl
  | a :: l, T => by
    rw [flat, List.flatMap_cons, List.map_append, List.map_ofFn, List.map_cons, List.map_cons, shows, ← regroup_flat m l]
    refine (regroup_block m.2 a.y _ (ι m ∈ a.H.map (seats ι a.y.c) ∧ 2 ≤ #(a.H.map (seats ι a.y.c))) (a.u (ι m)) _ T).trans
      (congrArg _ (if_ctx_congr (within ..) (fun w => ?_) fun _ => rfl))
    rw [show m = (a.y.c, m.2) from Prod.ext w.1.symm rfl]; rfl
theorem flat_drop (m : Seat L) (l : List (Full L N)) :
    ((flat ι l).map fun a => if 2 ≤ #a.1 then (a.1.erase (ι m), a.2) else a) = flat ι (l.map (Full.drop m)) := by
  simp only [flat, List.map_flatMap, List.flatMap_map, List.map_ofFn]
  refine List.flatMap_congr fun a _ => ?_
  unfold Full.drop
  by_cases w : Within m a.y.c a.H
  · rw [if_pos w]; simp only [comp_def, if_pos ((within ι ..).2 w).2, seats_erase ι w.1]
  · rw [if_neg w]
    refine congrArg _ (funext fun i => ?_)
    simp only [comp]
    split_ifs with h
    · rw [erase_eq_of_notMem fun e => w ((within ι ..).1 ⟨e, h⟩)]
    · rfl
theorem real_flat (g : α → ℝ≥0∞) (p : Prog (Ask L) Ask.Reply α) : ∀ (l : List (Full L N)) (T),
    mean (lawWith (realBox E) p (l.map (Full.given ι), T)) (fun r => g r.1) =
      mean (lawWith (under (tableBox Few) (spread E ι)) p ((l.map fun a => ⟨a.k, a.y⟩, T), flat ι l)) fun r => g r.1 := by
  induction p with
  | ret a => intros; simp only [lawWith_ret, mean_pure]
  | draw d k ih => intro l T; simp only [lawWith_draw, mean_bind, fun b => ih b l T]
  | ask z k ih =>
    intro l T
    cases z with
    | corrupt m =>
      simp only [lawWith_ask, realBox, under, spread, lawWith_ret, tableBox, PMF.pure_map, PMF.pure_bind, regroup_flat, flat_drop]
      have := ih (shows m (l.map (Full.given ι)) T) (l.map (Full.drop m)) (shows m (l.map (Full.given ι)) T)
      have e₁ : (l.map (Full.drop m)).map (Full.given ι) = (l.map (Full.given ι)).map (Given.drop m) := by
        simp only [List.map_map]
        exact List.map_congr_left fun a _ => apply_ite (Full.given ι) ..
      have e₂ : (l.map (Full.drop m)).map (fun a => (⟨a.k, a.y⟩ : Tag L)) = l.map fun a => ⟨a.k, a.y⟩ := by
        rw [List.map_map]
        exact List.map_congr_left fun a _ => (apply_ite (fun a : Full L N => (⟨a.k, a.y⟩ : Tag L)) ..).trans (ite_self _)
      rwa [e₁, e₂] at this
    | close k' y H f t =>
      simp only [lawWith_ask, realBox, under, spread, mean_bind]
      split_ifs with good
      swap; · simp only [lawWith_pure, mean_map, mean_pure]; exact ih _ l T
      have fold (M : List (Adaptive.Sum N × (Fin N → NoiseBytes))) : M.foldr (fun a s => (a.1.H, a.2) :: s) (flat ι l) =
          M.map (fun a => (a.1.H, a.2)) ++ flat ι l := M.rec rfl fun a M ih => by rw [List.foldr_cons, ih]; rfl
      rw [lawWith_map, many_law (h := tableBox Few) (fun x => Few x ∧ x.H.Nonempty) (fun _ => unif (Fin N → NoiseBytes))
        (fun x u => (∑ i ∈ x.H, roundGrid x.d.bits (x.C i) (x.d.value (u i))) % x.m) (fun a s => (a.1.H, a.2) :: s)
        (fun x s p => if_pos p) _ _ _ (one_fits E ι good), Lock.unif_each, ← Lock.each_restrict _ (seats ι y.c).injective]
      simp only [Lock.unif_each, ← Falls.Sums.each_swap N k'.n, mean_map, fold, List.map_ofFn, comp_def, one, sum_map, seats_apply, ints_seat]
      exact congrArg _ (funext fun u => ih _ (⟨k', y, H, u⟩ :: l) T)
end Graupel.Reshare.Moves.Sums.Blocks
