import Graupel.Adaptive.Whole.Proof.SumBox
import Graupel.Adaptive.Whole.Proof.SumVeilShares
/-! # A vector of sums as a block of single requests -/
noncomputable section
namespace Graupel.Falls.Sums
open Classical Finset Function Common Graupel.Adaptive
open scoped ENNReal
variable {α σ W : Type}

/-- The requests x, the last one first. -/
def many : (n : ℕ) → (Fin n → Opening) → Prog (Step 128 Opening Unit) Opened (Fin n → ℤ)
  | 0, _ => .ret Fin.elim0
  | n + 1, x => (many n fun i => x i.succ).bind fun r => .ask (.close (x 0)) fun a => .ret (Fin.cons (α := fun _ => ℤ) a r)
theorem many_law {h : (z : Step 128 Opening Unit) → σ → PMF (Opened z × σ)} (Inv : σ → Prop) (P : Opening → Prop)
    (step : Opening → PMF W) (out : Opening → W → ℤ) (push : Opening × W → σ → σ)
    (hh : ∀ x s, P x → Inv s → h (.close x) s = (step x).map fun w => (out x w, push (x, w) s)) (hi : ∀ a s, Inv s → Inv (push a s)) :
    ∀ (n : ℕ) (x : Fin n → Opening) (s : σ), (∀ i, P (x i)) → Inv s → lawWith h (many n x) s =
      (each n fun i => step (x i)).map fun w => (fun i => out (x i) (w i), (List.ofFn fun i => (x i, w i)).foldr push s)
  | 0, x, s, _, _ => by
    rw [show (each 0 fun i => step (x i)) = PMF.pure Fin.elim0 from rfl, PMF.pure_map]
    exact congrArg (fun f => PMF.pure (f, s)) (Subsingleton.elim ..)
  | n + 1, x, s, p, i => ext_mean fun g => by
    have keep : ∀ l : List (Opening × W), Inv (l.foldr push s) := fun l => l.rec i fun a _ => hi a _
    rw [many, lawWith_bind, many_law Inv P step out push hh hi n _ s (fun i => p _) i, Lock.each_cons]
    simp only [mean_bind, mean_map, lawWith_ask, lawWith_ret, mean_pure, hh _ _ (p 0) (keep _), List.ofFn_succ, List.foldr_cons,
      Fin.cons_zero, Fin.cons_succ]
    rw [mean_comm]
    refine congrArg _ (funext fun a => congrArg _ (funext fun w => congrArg (fun f => g (f, _)) (funext fun i => ?_)))
    cases i using Fin.cases <;> rfl
theorem many_adds {v : Step 128 Opening Unit → ℝ} : ∀ (n : ℕ) (x : Fin n → Opening), Adds v (many n x) (∑ i, v (.close (x i)))
  | 0, _ => le_rfl
  | n + 1, x => by
    rw [Fin.sum_univ_succ, add_comm (v _)]
    exact (many_adds n _).bind (f := fun r => .ask (.close (x 0)) fun a => .ret (Fin.cons (α := fun _ => ℤ) a r)) fun _ _ => (sub_self _).ge
theorem many_calls : ∀ (n : ℕ) (x : Fin n → Opening), (many n x).Calls falling 0
  | 0, _ => trivial
  | n + 1, _ => Prog.Calls.bind (b := 0) (many_calls n _) fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem adds_of_calls {Z : Type} {R : Z → Type} {o : Z → Bool} : ∀ {p : Prog Z R α} {m : ℕ}, p.Calls o m →
    Adds (fun z => ((o z).toNat : ℝ)) p m
  | .ret _, m, _ => Nat.cast_nonneg m
  | .draw _ _, _, h => fun b => adds_of_calls (h b)
  | .ask _ _, _, h => fun r => by have := adds_of_calls (h.2 r); rwa [Nat.cast_sub h.1] at this

/-- The kind and the request of a vector. -/
abbrev Tag := (k : Kind) × Family k
/-- Cuts the bytes of party j into blocks, and writes each block that holds bytes. -/
def regroup (j : Party) : List Tag → List (Option NoiseBytes) → Tab Place.Ans → Tab Place.Ans
  | [], _, T => T
  | a :: l, b, T => regroup j l (b.drop a.1.n)
      (if (b.getD 0 none).isSome then update T (a.2.place j) (some (a.1.coins fun i => (b.getD i none).getD 0)) else T)
theorem regroup_block (j : Party) {k : Kind} (y : Family k) (l) (c : Prop) [Decidable c] (u : Fin k.n → NoiseBytes) (b T) :
    regroup j (⟨k, y⟩ :: l) (List.ofFn (fun i => if c then some (u i) else none) ++ b) T =
      regroup j l b (if c then update T (y.place j) (some (k.coins u)) else T) := by
  have get (i : Fin k.n) : (List.ofFn (fun i => if c then some (u i) else none) ++ b).getD i none = if c then some (u i) else none := by
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have pos : 0 < k.n := by cases k <;> decide
  rw [regroup, List.drop_left' (List.length_ofFn ..), get ⟨0, pos⟩]
  simp only [get]
  split_ifs with a a' a' <;> first | rfl | simp_all
variable (E : Evaluator) (n : ℕ) (key : RQ)
/-- A vector is asked for value by value, and the bytes of a corruption are written block by block. -/
def spread : (x : Ask) → List Tag × Tab Place.Ans → Prog (Step 128 Opening Unit) Opened (x.Reply × List Tag × Tab Place.Ans)
  | .close k y t, s => if h : Good n key k y t then (·, ⟨k, y⟩ :: s.1, s.2) <$> many k.n h.2.choose else pure (0, s)
  | .corrupt i, s => .ask (.corrupt i ()) fun r => .ret ((r.1, regroup i s.1 r.2 s.2), s.1, regroup i s.1 r.2 s.2)
theorem spread_calls {p : Prog Ask Ask.Reply α} {m : ℕ} (h : p.Calls Ask.falls m) (s) : (p.serve (spread n key) s).Calls falling m := by
  have := Prog.Calls.serve (o' := falling) (h := spread n key) (k := 1) (fun x s => by
    cases x with
    | close k y t =>
      simp only [spread]; split_ifs
      exacts [(many_calls ..).map, trivial]
    | corrupt i => exact ⟨le_rfl, fun _ => trivial⟩) h s
  rwa [one_mul] at this
/-- The weight w on each request of the kind d. -/
def weighed (d : Noise) (w : Opening → ℝ) : Step 128 Opening Unit → ℝ
  | .close x => if n ≤ #x.S ∧ x.d = d then w x else 0
  | .corrupt .. => 0
theorem spread_capped {p : Prog Ask Ask.Reply α} (h : ∀ k, p.Calls (Ask.is k) (2 ^ 60)) (s) :
    Veil.Capped (fun x => n ≤ #x.S) (·.d) (·.error key) (Prod.fst <$> p.serve (spread n key) s) := by
  have main (d : Noise) (w : Opening → ℝ) (c : Kind → ℝ) (c0 : ∀ k, 0 ≤ c k) (B : ℝ)
      (hw : ∀ k y t (g : Good n key k y t), ∑ i, w (g.2.choose i) ≤ c k)
      (hB : ∑ k ∈ {Kind.wide, .narrow, .value, .lock, .response}, (if k.noise = d then c k else 0) ≤ B) :
      Adds (weighed n d w) (Prod.fst <$> p.serve (spread n key) s) (2 ^ 60 * B) := by
    have one (k : Kind) := (adds_of_calls (h k)).smul (c := if k.noise = d then c k else 0) (by split_ifs; exacts [c0 k, le_rfl])
    have all := (((((one .wide).add (one .narrow)).add (one .value)).add (one .lock)).add (one .response)).mono
      (w' := fun | .close k .. => if k.noise = d then c k else 0 | .corrupt _ => 0) (W' := 2 ^ 60 * B)
      (fun | .close k .. => by cases k <;> simp [Ask.is] | .corrupt _ => by simp [Ask.is])
      (by simp only [mem_insert, mem_singleton, reduceCtorEq, or_self, not_false_eq_true, sum_insert, sum_singleton] at hB
          push_cast; linarith)
    have := (Adds.serve (v := weighed n d w) (h := spread n key) (fun z s => by
      cases z with
      | corrupt i => exact fun _ => (sub_self (0 : ℝ)).ge
      | close k y t =>
        simp only [spread]
        split_ifs with g e e
        · refine (((many_adds _ _).bind (B := 0) fun _ => le_rfl).mono (fun _ => le_rfl) ((add_zero _).trans_le
            (le_trans (le_of_eq (sum_congr rfl fun i _ => if_pos ?_)) (hw k y t g))))
          exact ⟨g.1.trans_eq (congrArg card (g.2.choose_spec.1 i).2.2.1.symm), (g.2.choose_spec.1 i).1.trans e⟩
        · exact ((many_adds _ _).bind (B := 0) fun _ => le_rfl).mono (fun _ => le_rfl) ((add_zero _).trans_le (le_of_eq
            (sum_eq_zero fun i _ => if_neg fun a => e ((g.2.choose_spec.1 i).1.symm.trans a.2))))
        · exact c0 k
        · exact le_rfl) s all).bind (f := fun r => .ret r.1) (B := 0) fun _ => le_rfl
    rwa [add_zero] at this
  have room (k : Kind) : 0 ≤ k.room := by cases k <;> simp only [Kind.room, SmudgeStep.cap] <;> positivity
  intro d
  refine ⟨(main d (fun _ => 1) (·.n) (fun _ => Nat.cast_nonneg _) _ (fun _ _ _ _ => by simp) ?_).mono (by rintro (_ | _) <;> simp [weighed]) le_rfl,
    (main d (·.error key ^ 2) Kind.room room _ (fun _ _ _ g => g.2.choose_spec.2) ?_).mono (by rintro (_ | _) <;> simp [weighed]) le_rfl⟩
  · cases d <;> simp [Kind.noise, Adaptive.sums, kind, lockPlaces] <;> norm_num
  · have a := room .wide; have b := room .value; have c := room .response
    cases d <;> simp [Kind.noise, squares, kind, Kind.room] at a b c ⊢ <;> linarith

/-! ## The real box -/
/-- The single sums of all vectors. -/
def flat (l : List Given) : List (Finset Party × (Party → NoiseBytes)) := l.flatMap fun a => List.ofFn fun i => (a.H, fun j => a.u j i)
theorem regroup_flat (j : Party) : ∀ (l : List Given) (T), regroup j (l.map fun a => ⟨a.k, a.y⟩)
    ((flat l).map fun a => if j ∈ a.1 then some (a.2 j) else none) T = shows j l T
  | [], _ => rfl
  | a :: l, T => by
    rw [flat, List.flatMap_cons, List.map_append, List.map_ofFn, List.map_cons]
    exact (regroup_block j a.y _ (j ∈ a.H) (a.u j) _ T).trans (regroup_flat j l _)
theorem each_swap (m n : ℕ) (p : PMF α) :
    (each m fun _ => each n fun _ => p).map (fun v i j => v j i) = each n fun _ => each m fun _ => p := by
  ext y
  rw [PMF.map_apply, tsum_eq_single (fun j i => y i j) fun v hv => by exact if_neg fun e => hv (by rw [e]), if_pos rfl]
  simp only [each_apply]
  exact prod_comm
theorem real_flat (f : Party → RQ) (x : Ask) (s) :
    (realBox E n key f x s).map (fun r => (r.1, (r.2.2.1.map fun a => ⟨a.k, a.y⟩, r.2.2.2), r.2.1, flat r.2.2.1)) =
      under (shareBox E (fun x => n ≤ #x.S) f) (spread n key) x ((s.2.1.map fun a => ⟨a.k, a.y⟩, s.2.2), s.1, flat s.2.1) := by
  obtain ⟨C, l, T⟩ := s
  cases x with
  | corrupt i =>
    simp only [realBox, under, spread, lawWith_ask, lawWith_ret, shareBox, PMF.pure_map, PMF.pure_bind, regroup_flat, List.map_map]
    simp only [flat, List.map_flatMap, List.flatMap_map, List.map_ofFn]
    rfl
  | close k y t =>
    simp only [realBox, under, spread]
    split_ifs with g
    swap; · simp only [lawWith_pure, PMF.pure_map]
    have fit := g.2.choose_spec.1
    have fold (L : List (Opening × (Party → NoiseBytes))) : L.foldr (fun a s => (s.1, (a.1.S \ C, a.2) :: s.2)) (C, flat l) =
        (C, L.map (fun a => (a.1.S \ C, a.2)) ++ flat l) := L.rec rfl fun a L ih => by rw [List.foldr_cons, ih]; rfl
    rw [lawWith_map, many_law (h := shareBox E (fun x => n ≤ #x.S) f) (fun s => s.1 = C) (fun x => n ≤ #x.S) (fun _ => unif (Party → NoiseBytes))
      (fun x u => (∑ j ∈ x.S \ C, smudge E x.d x.m (x.part j (f j)) (u j)) % x.m) (fun a s => (s.1, (a.1.S \ C, a.2) :: s.2))
      (by rintro x ⟨_, s⟩ p rfl; exact if_pos p) (fun _ _ h => h) _ _ _ (fun i => g.1.trans_eq (congrArg card (fit i).2.2.1.symm)) rfl,
      Lock.unif_each]
    simp only [Lock.unif_each, ← each_swap 128 k.n, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun u => ?_)
    simp only [comp, fold, List.map_ofFn, comp_def, (fit _).1, (fit _).2.1, (fit _).2.2.1, (fit _).2.2.2.2]
    rfl
end Graupel.Falls.Sums
