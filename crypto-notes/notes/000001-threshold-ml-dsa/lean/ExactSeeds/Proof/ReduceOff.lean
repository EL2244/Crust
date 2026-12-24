import ExactSeeds.Proof.ReduceOffRest
/-! # From the table to draws at the moment of each read -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {X : Ctx}

/-- Draws in place of all reads. -/
abbrev noCell (X : Ctx) := drawn (Cell.law (X := X)) (AnyCell X)
theorem draws_cell (c : Cell X) : Draws ((cell c).via (noCell X)) c.law := by
  rw [via_call, noCell, drawn, if_pos trivial]
  exact Draws.sample _
/-- Draws that are skipped at some indices, as draws at all indices whose values are dropped there. -/
theorem draws_skip {Q α : Type} {R : Q → Type} {n : ℕ} {p : ℕ → Prog Q R α} {l : PMF α} (S : ℕ → Prop) [DecidablePred S]
    (d : α) (h : ∀ i, Draws (p i) l) : Draws (readMany n (fun i => if S i then pure d else p i) d)
      ((severalP n l d).map fun v i => if S i then d else v i) := by
  have e (i : ℕ) : ((if S i then pure d else p i : Prog Q R α)).Same ((fun a => if S i then d else a) <$> sample l) := by
    split_ifs
    · exact ((Draws.pure d).of_eq (PMF.map_const l d).symm).trans ((Draws.sample l).map _).symm
    · exact (h i).trans (.of_eq (id_map' _).symm)
  have e' : Draws (each n fun i : Fin n => (if S i then pure d else p i : Prog Q R α))
      ((each n fun _ => l).map fun v (i : Fin n) => if S i then d else v i) := by
    have a := Draws.each (f := fun i : Fin n => (if S i then pure d else p i : Prog Q R α))
      fun i => (e i).trans ((Draws.sample l).map _)
    have b := Draws.each (Q := Empty) (R := fun _ => Unit) fun i : Fin n =>
      (Draws.sample l).map fun a => if S i then d else a
    rw [each_map] at b
    exact a.of_eq (b.law.symm.trans ((Draws.each fun _ => Draws.sample l).map _).law)
  refine (e'.map (pad d)).of_eq ?_
  rw [severalP_eq, PMF.map_comp, PMF.map_comp]
  congr 1
  funext v i
  by_cases q : i < n <;> simp [pad, q]
theorem draws_gatesT (b n : ℕ) : Draws ((gatesT b n).via (noCell X)) (severalP n (unif Gate) 0) := by
  rw [gatesT, via_readMany, severalP_eq]
  refine Draws.readMany (l := fun _ => unif Gate) (fun i => ?_) 0
  rw [via_each]
  exact (Draws.each fun k => draws_cell (.gate (b, i) k)).of_eq (Ladder.each_unif _)
/-- The values of a batch do not read the draws for parts that its attempts name. -/
theorem madeFrom_skip {N : ℕ} {b : ℕ} {r : BatchReq N} (y : Nonces) (k : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) (g : ℕ → Gate)
    (h : ∀ kind i, (b, i) ∈ partsOf r kind → i < newOf r kind) :
    madeFrom b r y (fun i => if (b, i) ∈ partsOf r .kept then 0 else k i)
      (fun i => if (b, i) ∈ partsOf r .fresh then 0 else f i) g = madeFrom b r y k f g := by
  simp only [madeFrom, Made.mk.injEq, and_true]
  constructor <;> funext i
  · by_cases m : (b, i) ∈ partsOf r .kept
    · simp only [h _ i m, m, and_self, if_true]
    · simp only [m, and_false, if_false]
  · by_cases m : (b, i) ∈ partsOf r .fresh
    · simp only [h _ i m, m, and_self, if_true]
    · simp only [m, and_false, if_false]
theorem draws_madeT {b : ℕ} {r : BatchReq X.Γ.N} (y : Nonces) (h : ∀ kind i, (b, i) ∈ partsOf r kind → i < newOf r kind) :
    Draws ((madeT b r y).via (noCell X)) ((severalP r.kept (nonce 3) 0).bind fun k =>
      (severalP r.fresh (nonce 2) 0).bind fun f => (severalP r.gates (unif Gate) 0).bind fun g =>
        .pure (madeFrom b r y k f g)) := by
  simp only [madeT, via_bind, via_pure, via_readMany, via_ite]
  refine ((draws_skip (fun i => (b, i) ∈ partsOf r .kept) 0 fun i => draws_cell (.kept (b, i))).bind fun k =>
    (draws_skip (fun i => (b, i) ∈ partsOf r .fresh) 0 fun i => draws_cell (.fresh (b, i))).bind fun f =>
      (draws_gatesT b _).bind fun g => Draws.pure _).of_eq ?_
  simp only [PMF.bind_map, Function.comp_def, madeFrom_skip y _ _ _ h]
  rfl
/-- With all reads drawn, an admitted call is a draw of its answer. -/
theorem draws_flat (x : VCall X) (L : Ledger X) (y : Nonces) (w : L.Wf) (h : L.Allowed x) :
    Draws ((flat x L y).via (noCell X)) (mid X x L y) := by
  cases x with
  | settle a msg => exact Draws.pure _
  | mark a side w' c v => exact Draws.pure _
  | release a c => exact Draws.pure _
  | shift a side c δ =>
    simp only [flat, mid, via_map, via_sample, (draws_uniformSlots X.Γ.σ (OnSide side)).law]
    exact (Draws.sample _).map _
  | go b r z named =>
    simp only [flat, lazily, noncesT, mid, via_map, via_each, via_bind, via_pure, Functor.map_map]
    refine (Draws.each fun i => Draws.bind ?_ fun k => (draws_cell (.fresh _)).bind fun f => Draws.pure _).map _
    cases L.owner r.attempts[i].1 with
    | none => exact draws_cell (.kept _)
    | some a => exact Draws.pure _
  | low a g w' c P =>
    simp only [flat, lazily, mid, via_map, via_each]
    refine (Draws.each fun k => ?_).map _
    split_ifs
    · exact draws_cell (.gate g k)
    · exact Draws.pure _
  | spoil b r =>
    have range (kind : Item) (i : ℕ) (m : (b, i) ∈ partsOf r kind) : i < newOf r kind := by
      have made (a : ℕ) (l : a < r.attempts.length) :
          L.Made .kept r.attempts[a].1 ∧ L.Made .fresh r.attempts[a].2 := by
        have t : L.Att (b, a) := ⟨r, h.1, l⟩
        rw [← Ledger.parts_eq (a := (b, a)) h.1 l]
        exact ⟨(w.kept _ t).1, (w.fresh _ t).1⟩
      have fin (k : Item) (q : L.Made k (b, i)) : i < newOf r k := by
        obtain ⟨r', e, l⟩ := q
        obtain rfl : r' = r := Option.some.inj (e.symm.trans h.1)
        exact l
      cases kind with
      | kept => obtain ⟨l, e⟩ := of_mem_kept m; exact fin _ (e ▸ (made _ l).1)
      | fresh => obtain ⟨l, e⟩ := of_mem_fresh m; exact fin _ (e ▸ (made _ l).2)
      | gate => cases m
    simp only [flat, mid]
    cases L.batch b with
    | none => exact Draws.pure _
    | some e =>
      simp only [Option.elim, via_bind, via_pure, via_sample]
      refine ((draws_madeT y range).bind fun m => (draws_cell (.coins b e.2.1 m)).bind fun ω =>
        (Draws.sample _).bind fun ζ => Draws.pure _).of_eq ?_
      simp only [PMF.bind_bind, PMF.pure_bind]
      rfl

/-- A cell may be filled when it is first read, and a cell that is read once is a draw. -/
theorem offTape_of (hK : Orderly) : OffTape := fun X α D φ _ => by
  rw [worth_twin hK (fun x L t _ _ => twin_ahead x L t), worth_once (K := Cell.IsMask) hK MaskDead once_masks,
    worth_twin hK (fun x L t _ _ => twin_flat x L t), worth_once (K := AnyCell X) hK RestDead once_rest,
    worth_twin hK (fun x L t w h => Twin.of_same (draws_flat x L t w h)), worth_untaped]
end ExactSeeds.Proof.Reduce
