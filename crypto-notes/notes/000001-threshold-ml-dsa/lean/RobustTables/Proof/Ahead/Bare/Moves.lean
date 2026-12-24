import RobustTables.Proof.Ahead.Bare.Defs

/-! # Late cells: a reveal may read the cell apart -/
noncomputable section
namespace RobustTables.Bare
open Common Common.KeyOnly MoulinTables Function Classical
open MoulinCores (coupled_maps coupled_binds coupled_seq)
variable {p : Profile} {α : Type} {d : Log} {K K' : Tab Cell.Val}

/-- The cell of an item in the vault stands on the right in the vault if the item was not revealed, and apart if no call has read it. -/
def Split (d : Log) (K K' : Tab Cell.Val) : Prop :=
  ∀ y, (y ∉ d.shown → K (false, y) = K' (false, y)) ∧ (y ∉ d.used → K (false, y) = K' (true, y))
theorem run_cell (c : Cell) (K : Tab Cell.Val) : lawWith (ro Cell.law) (cell c) K = ro Cell.law c K := lawWith_call _ _ _
/-- Two cells of one item that hold the same are read alike. -/
theorem read_pair (b : Bool) (y : Item) (e : K (false, y) = K' (b, y)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2 (false, y) = r'.2 (b, y) ∧ (∀ c, c ≠ (false, y) → r.2 c = K c) ∧ ∀ c, c ≠ (b, y) → r'.2 c = K' c) 1 0
      (ro Cell.law (false, y) K) (ro Cell.law (b, y) K') := by
  rcases t : K (false, y) with _ | v
  · rw [ro_none _ t, ro_none _ (e.symm.trans t)]
    exact coupled_maps (Hidden.law y) fun v _ => ⟨rfl, by simp, fun c hc => by simp [hc], fun c hc => by simp [hc]⟩
  · rw [ro_some _ t, ro_some _ (e.symm.trans t)]
    exact Coupled.pure ⟨rfl, e, fun _ _ => rfl, fun _ _ => rfl⟩
theorem read_used (h : Split d K K') {y : Item} (n : y ∉ d.shown) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Split { d with used := insert y d.used } r.2 r'.2) 1 0
      (lawWith (ro Cell.law) (cell (false, y)) K) (lawWith (ro Cell.law) (cell (false, y)) K') := by
  rw [run_cell, run_cell]
  refine (read_pair false y ((h y).1 n)).mono (fun r r' ⟨a, b, c, c'⟩ => ⟨a, fun z => ?_⟩) le_rfl le_rfl
  by_cases q : z = y
  · subst q; exact ⟨fun _ => b, fun u => (u (Set.mem_insert ..)).elim⟩
  · have ne : ((false, z) : Cell) ≠ (false, y) := fun e => q (Prod.mk.inj e).2
    rw [c _ ne, c' _ ne, c' (true, z) nofun]
    exact ⟨(h z).1, fun u => (h z).2 fun m => u (Set.mem_insert_of_mem _ m)⟩
theorem read_shown (h : Split d K K') {y : Item} (n : y ∉ d.used) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Split { d with shown := insert y d.shown } r.2 r'.2) 1 0
      (lawWith (ro Cell.law) (cell (false, y)) K) (lawWith (ro Cell.law) (cell (true, y)) K') := by
  rw [run_cell, run_cell]
  refine (read_pair true y ((h y).2 n)).mono (fun r r' ⟨a, b, c, c'⟩ => ⟨a, fun z => ?_⟩) le_rfl le_rfl
  by_cases q : z = y
  · subst q; exact ⟨fun u => (u (Set.mem_insert ..)).elim, fun _ => b⟩
  · rw [c (false, z) fun e => q (Prod.mk.inj e).2, c' (false, z) nofun, c' (true, z) fun e => q (Prod.mk.inj e).2]
    exact ⟨fun u => (h z).1 fun m => u (Set.mem_insert_of_mem _ m), (h z).2⟩
theorem draw_pair {β : Type} (h : Split d K K') (μ : PMF β) (f : β → α) : Coupled (fun r r' => r.1 = r'.1 ∧ Split d r.2 r'.2) 1 0
    (lawWith (ro Cell.law) (f <$> sample μ) K) (lawWith (ro Cell.law) (f <$> sample μ) K') := by
  simp only [lawWith_map, lawWith_sample, PMF.map_comp]
  exact coupled_maps μ fun _ _ => ⟨rfl, h⟩
theorem answer_pair (key : Key) (x : Ask p) (V : Vault p) (a : d.Allows (.low (.inr x))) (h : Split d K K') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Split (d.note (.low (.inr x))) r.2 r'.2) 1 0
      (lawWith (ro Cell.law) (answer key false x V) K) (lawWith (ro Cell.law) (answer key false x V) K') := by
  have two {a κ : Name} {f : Vault p → Reader (x.Reply × Vault p)} (ha : .attempt a ∉ d.shown) (hκ : .kit κ ∉ d.shown)
      (hf : ∀ W d K K', Split d K K' → Coupled (fun r r' => r.1 = r'.1 ∧ Split d r.2 r'.2) 1 0
        (lawWith (ro Cell.law) (f W) K) (lawWith (ro Cell.law) (f W) K')) :
      Coupled (fun r r' => r.1 = r'.1 ∧ Split { d with used := insert (.kit κ) (insert (.attempt a) d.used) } r.2 r'.2) 1 0
        (lawWith (ro Cell.law) (readNonce key a V >>= fun W => readKit κ W >>= f) K)
        (lawWith (ro Cell.law) (readNonce key a V >>= fun W => readKit κ W >>= f) K') := by
    simp only [readNonce, readKit, bind_map_left, lawWith_seq]
    refine coupled_seq (read_used h ha) ?_
    rintro ⟨v, T⟩ ⟨_, T'⟩ ⟨rfl, h₁⟩
    refine coupled_seq (read_used h₁ hκ) ?_
    rintro ⟨w, T₂⟩ ⟨_, T₂'⟩ ⟨rfl, h₂⟩
    exact hf _ _ _ _ h₂
  cases x with
  | nonce a known => exact draw_pair (d := { d with made := _ }) h _ _
  | kit κ known => exact coupled_binds _ fun υ _ => coupled_binds _ fun e _ => Coupled.pure ⟨rfl, h⟩
  | commit b C s =>
    simp only [answer, readNonce, bind_map_left, lawWith_seq]
    refine coupled_seq (read_used h a.2) ?_
    rintro ⟨v, T⟩ ⟨_, T'⟩ ⟨rfl, h₁⟩
    exact draw_pair h₁ _ _
  | mask b κ c => exact two a.1.2 a.2.2 fun _ _ _ _ h => draw_pair h _ _
  | verdict b κ c D => exact two a.1.2 a.2.2 fun _ _ _ _ h => draw_pair h _ _
  | _ => exact coupled_maps _ fun _ _ => ⟨rfl, h⟩

theorem moves : Moves := fun p key E e => by
  refine Ruled.run (Rel := fun d s t => s.1 = t.1 ∧ Split d s.2 t.2) ?_ e ⟨rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  rintro x d ⟨s, K⟩ ⟨_, K'⟩ a ⟨rfl, h⟩
  refine Coupled.map ?_
  rcases x with (z | x) | y | y
  · exact (draw_pair h _ _).mono (fun r r' c => ⟨by rw [c.1], by rw [c.1], c.2⟩) le_rfl le_rfl
  · simp only [onCells, lawWith_map]
    exact Coupled.map ((answer_pair key x s.1 a h).mono (fun r r' c => ⟨by rw [c.1], by rw [c.1], c.2⟩) le_rfl le_rfl)
  · simp only [onCells, lawWith_map]
    exact Coupled.map ((read_shown h a.2).mono (fun r r' c => ⟨c.1, rfl, c.2⟩) le_rfl le_rfl)
  · exact Coupled.pure ⟨rfl, rfl, h⟩

end RobustTables.Bare
