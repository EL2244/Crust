import ExactSeeds.Proof.ReduceTape
import Common.Ladder.Proof.Convolve
/-! # A hidden summand may be drawn whole

Each place of the summand of an attempt is read once. So it is a cell of a table, and all cells of an attempt may be filled at
its first Low. -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx}

/-- A program on one cell for each attempt and place. -/
abbrev Owned := Prog (Name × Place) fun _ => Fin 1024
/-- Each cell is uniform. -/
abbrev ownLaw : (z : Name × Place) → PMF (Fin 1024) := fun _ => unif (Fin 1024)
/-- All cells of an attempt. -/
def ownAll (a : Name) : Owned Gate := each (6 * 256) fun k => call (a, k)
/-- The cells of an attempt at the places that show for the first time. -/
def ownNew (L : Ledger X) (a : Name) (P : Finset Place) : Owned Gate :=
  each (6 * 256) fun k => if k ∈ P ∧ L.shown a k = none then call (a, k) else pure 0
/-- Low reads the cells at its new places. -/
def ownLazy : (x : VCall X) → Ledger X → Nonces → Owned (x.Ans × Nonces)
  | .low a g w c P, L, y => (fun m => (L.lowAns y a g w c P m, y)) <$> ownNew L a P
  | x, L, y => sample (mid X x L y)
/-- Low first fills all cells of its attempt. -/
def ownAhead : (x : VCall X) → Ledger X → Nonces → Owned (x.Ans × Nonces)
  | .low a g w c P, L, y => ownAll a >>= fun _ => ownLazy (.low a g w c P) L y
  | x, L, y => sample (mid X x L y)

/-- The answer to Low reads the summand at the new places only. -/
theorem lowAns_congr (L : Ledger X) (y : Nonces) (a g : Name) (w : Tops) (c : Chal) (P : Finset Place) {m m' : Gate}
    (h : ∀ k, k ∈ P ∧ L.shown a k = none → m k = m' k) : L.lowAns y a g w c P m = L.lowAns y a g w c P m' := by
  have e : (fun k => if k ∈ P ∧ L.shown a k = none then ((X.u (y a) c k + (m k).val + L.named g k : ℤ) : Fq) else 0) =
      fun k => if k ∈ P ∧ L.shown a k = none then ((X.u (y a) c k + (m' k).val + L.named g k : ℤ) : Fq) else 0 := by
    funext k
    split_ifs with hk
    · rw [h k hk]
    · rfl
  unfold Ledger.lowAns
  simp only [e]

theorem ownLazy_drawn (x : VCall X) (L : Ledger X) (y : Nonces) :
    ((ownLazy x L y).via (drawn ownLaw fun _ => True)).Same (sample (mid X x L y)) := by
  cases x with
  | low a g w c P =>
    simp only [ownLazy, ownNew, via_map, via_each, mid]
    refine .trans (Prog.Same.map (same_each (l := fun k => if k ∈ P ∧ L.shown a k = none then unif (Fin 1024) else pure 0)
      fun k => ?_) _) (Prog.Same.sample_map _ _ pure).symm
    split_ifs
    · rw [via_call, drawn, if_pos trivial]
    · exact same_pure 0
  | _ => exact .refl _

theorem ownLazy_once (x : VCall X) (L : Ledger X) (y : Nonces) : Once (fun _ => True) (ownLazy x L y)
    {z | ¬ L.shown z.1 z.2 ≠ none} fun r => {z | ¬ (L.record x r.1).shown z.1 z.2 ≠ none} := by
  cases x with
  | low a g w c P =>
    refine Once.map ((Once.each (fun k => {z | z = (a, k) ∧ k ∈ P ∧ L.shown a k = none}) (fun i j e => ?_) (fun k U hU => ?_)
      fun k z hz => ?_).mono le_rfl fun m z hz => ?_)
    · exact Set.disjoint_left.2 fun z hi hj => e (Prod.mk.inj (hi.1.symm.trans hj.1)).2
    · split_ifs with hk
      · exact (Once.call_in (hU ⟨rfl, hk⟩)).mono le_rfl fun _ z hz => ⟨hz.1, fun e => hz.2 ⟨e, hk⟩⟩
      · exact Once.pure Set.sdiff_subset
    · obtain ⟨rfl, -, h⟩ := hz
      exact not_not.2 h
    · obtain ⟨b, k⟩ := z
      simp only [Set.mem_ofPred_eq, Ledger.record, ne_eq, not_not] at hz
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, ne_eq, not_not, Set.mem_iUnion, not_exists, Prod.mk.injEq]
      by_cases e : b = a
      · subst e
        rw [update_self, Ledger.merge, Option.or_eq_none_iff] at hz
        refine ⟨hz.1, fun j hj => ?_⟩
        obtain ⟨⟨-, rfl⟩, hP, -⟩ := hj
        simp [hP] at hz
      · rw [update_of_ne e] at hz
        exact ⟨hz, fun j hj => e hj.1.1⟩
  | _ => exact Once.sample _ _

theorem ownAhead_twin (x : VCall X) (L : Ledger X) (y : Nonces) : Twin ownLaw (ownAhead x L y) (ownLazy x L y) := by
  cases x with
  | low a g w c P => exact Twin.skip _ _
  | _ => exact .refl _

/-- The table holds the summands that have been drawn, and nothing else. -/
def Holding (s : Nonces × Tab fun _ : Name × Place => Fin 1024) (t : Nonces × (Name → Option Gate)) : Prop :=
  s.1 = t.1 ∧ ∀ a k, s.2 (a, k) = (t.2 a).map (· k)

theorem gives_ownNew (L : Ledger X) (a : Name) (P : Finset Place) {T : Tab fun _ : Name × Place => Fin 1024} {m : Gate}
    (h : ∀ k, T (a, k) = some (m k)) :
    Gives ownLaw T (ownNew L a P) fun k => if k ∈ P ∧ L.shown a k = none then m k else 0 :=
  Gives.each fun k => by
    split_ifs
    · exact Gives.call (h k)
    · exact Gives.pure T _
theorem gives_low (L : Ledger X) (y : Nonces) (a g : Name) (w : Tops) (c : Chal) (P : Finset Place)
    {T : Tab fun _ : Name × Place => Fin 1024} {m : Gate} (h : ∀ k, T (a, k) = some (m k)) :
    lawWith (ro ownLaw) (ownLazy (.low a g w c P) L y) T = .pure ((L.lowAns y a g w c P m, y), T) := by
  rw [← lowAns_congr L y a g w c P (m := fun k => if k ∈ P ∧ L.shown a k = none then m k else 0) fun k hk => if_pos hk]
  exact (gives_ownNew L a P h).map _
theorem fills_ownAll (a : Name) : Fills ownLaw (⋃ k, {(a, k)}) (ownAll a) (unif Gate) := by
  rw [← Ladder.each_unif]
  exact Fills.each (fun k => {(a, k)}) (fun i j e => Set.disjoint_singleton.2 fun h => e (Prod.mk.inj h).2)
    fun k => Fills.call (ν := ownLaw) (a, k)

theorem ownAhead_coupled (x : VCall X) (L : Ledger X) (s : Nonces × Tab fun _ : Name × Place => Fin 1024)
    (t : Nonces × (Name → Option Gate)) (h : Holding s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Holding r.2 r'.2) 1 0 (taped ownLaw ownAhead x L s) (eager X x L t) := by
  obtain ⟨y, T⟩ := s
  obtain ⟨y', G⟩ := t
  obtain ⟨rfl : y = y', hT : ∀ a k, T (a, k) = (G a).map (· k)⟩ := h
  have other : Coupled (fun r r' : x.Ans × _ => r.1 = r'.1 ∧ Holding r.2 r'.2) 1 0
      ((lawWith (ro ownLaw) (sample (mid X x L y) : Owned _) T).map fun r => (r.1.1, r.1.2, r.2))
      ((mid X x L y).map fun r => (r.1, r.2, G)) := by
    rw [lawWith_sample, PMF.map_comp]
    exact ((Coupled.refl _).mono (fun r r' e => by subst e; exact ⟨rfl, rfl, hT⟩) le_rfl le_rfl).map
  cases x with
  | low a g w c P =>
    simp only [taped, ownAhead, eager, lawWith_seq, PMF.map_bind]
    have first : Coupled (fun r m => ∀ b k, r.2 (b, k) = (update G a (some m) b).map (· k)) 1 0
        (lawWith (ro ownLaw) (ownAll a) T) ((G a).elim (unif Gate) pure) := by
      rcases e : G a with _ | m
      · have n : ∀ z ∈ (⋃ k, {(a, k)} : Set (Name × Place)), T z = none := fun z hz => by
          obtain ⟨k, rfl⟩ := Set.mem_iUnion.1 hz
          rw [hT, e]; rfl
        refine (coupled_and_left ((fills_ownAll a).coupled n).2 (each_holds (P := fun k v T => T (a, k) = some v)
          (fun k v T T' h h' => h'.1 (a, k) v h) (fun k T => call_holds (ν := ownLaw) (z := (a, k))) T)).mono (fun r m h b k => ?_) le_rfl le_rfl
        obtain ⟨⟨rfl, hx, -⟩, hk⟩ := h
        by_cases c : b = a
        · subst c; rw [update_self]; exact hk k
        · rw [update_of_ne c, ← hT]
          exact hx.2 _ fun m => by obtain ⟨j, hj⟩ := Set.mem_iUnion.1 m; exact c (Prod.mk.inj hj).1
      · have v : Gives ownLaw T (ownAll a) m := Gives.each fun k => Gives.call (by rw [hT, e]; rfl)
        rw [v]
        refine Coupled.pure fun b k => ?_
        rw [← e, update_eq_self]; exact hT b k
    have := first.bind (Rel₂ := fun r r' : (Vec 6 Fq × Vec 6 Fq) × _ => r.1 = r'.1 ∧ Holding r.2 r'.2)
      (f := fun r => (lawWith (ro ownLaw) (ownLazy (.low a g w c P) L y) r.2).map fun r => (r.1.1, r.1.2, r.2))
      (f' := fun m => PMF.pure (L.lowAns y a g w c P m, y, update G a (some m))) fun r m h => by
        rw [gives_low L y a g w c P (m := m) fun k => by rw [h, update_self]; rfl, PMF.pure_map]
        exact Coupled.pure ⟨rfl, rfl, h⟩
    rw [mul_one, add_zero] at this
    exact this
  | _ => exact other

theorem toEager_of (hK : Orderly) : ToEager := fun X α D φ hφ => by
  rw [← worth_untaped (ν := ownLaw) (mid X) 0 fun _ => none,
    ← worth_twin hK (fun x L y _ _ => Twin.of_same (ownLazy_drawn x L y)),
    ← worth_once hK (fun L z => L.shown z.1 z.2 ≠ none) fun x L y _ _ => ownLazy_once x L y,
    ← worth_twin hK fun x L y _ _ => ownAhead_twin x L y]
  exact under_of_coupled hK (fun _ => Holding) ⟨rfl, fun _ _ => rfl⟩ (fun x L s t _ _ h => ownAhead_coupled x L s t h) α D φ hφ
end ExactSeeds.Proof.Reduce
