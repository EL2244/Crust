import Refine.Nunatak.Proof.Keygen.Bodies
import Nunatak.Engine.Proof.Check.HidesTop
/-! # The proofs of the model's party on the crate's answers -/
noncomputable section
namespace Refine.Nunatak.Keygen.Proofs
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Engine.Check (level pair₁ pair₂ offset count draws given₁ posOf width levelReads)

/-! ## Streams are read below draws -/

section Streams
open _root_.Nunatak.Engine.Check
variable {E K : Type} [Field E] [CommRing K] (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) {s s' : ℕ → E}
theorem offset_mono (n : ℕ) {j k : ℕ} (h : j ≤ k) : offset n j ≤ offset n k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right _ _)
theorem place_lt (n : ℕ) {k y : ℕ} (hk : k < 5) (hy : y < count n k) :
    offset n k + (if k = 4 then 1 else 0) + y < draws n := by
  unfold draws
  split
  · subst k; omega
  · have := offset_mono n (show k + 1 ≤ 4 by omega)
    simp only [offset] at this ⊢; omega
theorem level_stream (h : ∀ j < draws pr.sum, s j = s' j) (u v l₁ l₂ l₁' l₂' : ℕ → K) (w : ℕ → E) (pv : E) (pts) (k : Fin 5) :
    level φ nd pr u v l₁ l₂ w s pv pts k = level φ nd pr u v l₁' l₂' w s' pv pts k := by
  funext y
  unfold level value
  dsimp only
  rw [h (offset pr.sum 4) (by unfold draws; omega)]
  split
  · rename_i hy; rw [h _ (place_lt _ k.isLt hy)]
  · rfl
theorem pair₁_stream (h : ∀ j < draws pr.sum, s j = s' j) (u l : ℕ → K) (w : ℕ → E) (pts) :
    pair₁ φ nd pr u l w s pts = pair₁ φ nd pr u l w s' pts := by
  have g (k : ℕ) (hk : k < 5) (y : ℕ) (hy : Sent pr.sum k y) : given₁ pr.sum s k y = given₁ pr.sum s' k y :=
    h _ (place_lt _ hk (posOf_sent _ _ _ hy).1)
  unfold pair₁ pairOf
  rw [h (offset pr.sum 4) (by unfold draws; omega), claimAt_congr_sent φ nd pr l w pts 4 fun k hk => g k (by omega)]
  refine Prod.ext rfl (takeAt_sharesL_congr nd _ _ _ (by omega) (by omega) _ (fun y hy e => g 4 (by omega) y ?_) _)
  simp only [Sent, Finset.mem_Icc] at hy ⊢
  exact ⟨hy.2, e⟩
end Streams
theorem draws_le (p : Fin 3) : draws (shape p).sum ≤ 128 := by
  have h := fun k hk => levelCount_le p (k := k) hk
  have := h 0 (by omega); have := h 1 (by omega); have := h 2 (by omega); have := h 3 (by omega); have := h 4 (by omega)
  simp only [draws, offset, levelCount] at *
  omega

/-! ## The chain of coins -/

variable (H : Hashes)
def chainAt (s : Str64) (h : List (ChainItem field)) : Weights field × Str32 × field.E := oracle H (.chain s h)
/-- The chain after digest i and its point, and that point. -/
def links (s : Str64) (g : ℕ → Str64) : ℕ → List (ChainItem field) × field.E
  | 0 => ([.dg (g 0), .pre (chainAt H s [.dg (g 0)]).2.1], 0)
  | i + 1 =>
    let h := (links s g i).1 ++ [.dg (g (i + 1))]
    (h ++ [.pt (chainAt H s h).2.2], (chainAt H s h).2.2)
theorem links_congr (s : Str64) {g g' : ℕ → Str64} : ∀ i, (∀ j ≤ i, g j = g' j) → links H s g i = links H s g' i
  | 0, h => by simp only [links, h 0 le_rfl]
  | i + 1, h => by simp only [links, h (i + 1) le_rfl, links_congr s i fun j hj => h j (by omega)]
def weightsOf (s g : Str64) : ℕ → field.E := weightSeq (G := field) (chainAt H s [.dg g]).1
def pointsOf (s : Str64) (g : ℕ → Str64) : Fin 5 → field.E := fun k => (links H s g (k + 1)).2
variable {H} {own : Bytes} (st : State H)
theorem run_step {α β : Type} {p : Program H α} {a : α} {f : α → Program H β} {o : Option β} (h : run H own p = some a)
    (k : run H own (f a) = o) : run H own (p >>= f) = o := by rw [run_bind, h]; exact k
theorem run_coinsOf (g : ℕ → Str64) :
    run H own (st.coinsOf fun i => g i) = some (weightsOf H st.sid (g 0), pointsOf H st.sid g) := by
  refine Eq.trans (b := some (weightsOf H st.sid (g 0), ![(links H st.sid g 1).2, (links H st.sid g 2).2, (links H st.sid g 3).2,
    (links H st.sid g 4).2, (links H st.sid g 5).2])) rfl ?_
  congr 2
  funext k
  fin_cases k <;> rfl
/-- The salt of proof p: that of the record for p = 0, and else its hash with δ. -/
def saltAt (p : Fin 3) (δ : Str64) : Str32 :=
  let k := (record H (st.keys (st.lacker (PState.secondPair p))) st.sid).salt p
  if p = 0 then k else oracle H (.salt k δ)
def flowAt (K : Piece) (p : Fin 3) : Flow := H.str (str32 (st.keys (st.lacker K))) (str64 st.sid) (label "proof") p
theorem run_saltOf (p : Fin 3) (δ : Str64) : run H own (st.saltOf p δ) = some (saltAt st p δ) := by
  unfold PState.saltOf saltAt
  rw [run_bind, run_values, Option.bind_some]
  dsimp only
  split <;> rfl
theorem run_streamOf (p : Fin 3) : run H own (st.streamOf p) =
    some fun j => Check.drawn fqReading (flowAt st (PState.firstPair p) p) 0 j.val := rfl
theorem run_pvOf (p : Fin 3) : run H own (st.pvOf p) = some (Check.drawn fqReading (flowAt st (PState.secondPair p) p) 0 0) := rfl
theorem seq_drawn (p : Fin 3) (f : Flow) : ∀ j < draws (shape p).sum,
    seq (G := field) (fun j => Check.drawn fqReading f 0 j.val) j = Check.drawn fqReading f 0 j :=
  fun _ h => dif_pos (h.trans_le (draws_le p))
theorem run_final₁ (p : Fin 3) (U L : ℕ → Fq) (g : ℕ → Str64) : run H own (st.final₁ p U L fun i => g i) =
    some (pair₁ fqReading.φ fqReading.nd (shape p) U L (weightsOf H st.sid (g 0))
      (Check.drawn fqReading (flowAt st (PState.firstPair p) p) 0) (pointsOf H st.sid g), pointsOf H st.sid g 4) := by
  refine run_step (run_coinsOf st g) (run_step (run_streamOf st p) ?_)
  exact congrArg (fun y => some (y, _)) (pair₁_stream _ _ _ (seq_drawn p _) _ _ _ _)
/-- The digests that the second verifier makes. -/
def madeAt (p : Fin 3) (δ : Str64) (stmt : Dealt ⊕ ModPair) (lv : Levels field) : ℕ → Str64
  | 0 => oracle H (.digest (saltAt st p δ) (.statement st.sid p stmt))
  | k + 1 => if h : k < 5 then oracle H (.digest (saltAt st p δ) (.level st.sid p ⟨k + 1, by omega⟩ (lv ⟨k, h⟩))) else 0
theorem run_digestsOf (p : Fin 3) (δ stmt lv) : run H own (st.digestsOf p δ stmt lv) =
    some fun i : Fin 6 => madeAt st p δ stmt lv i := by
  refine run_step (run_saltOf st p δ) ?_
  refine Eq.trans (b := some ![madeAt st p δ stmt lv 0, madeAt st p δ stmt lv 1, madeAt st p δ stmt lv 2,
    madeAt st p δ stmt lv 3, madeAt st p δ stmt lv 4, madeAt st p δ stmt lv 5]) rfl ?_
  congr 1
  funext k
  fin_cases k <;> rfl
theorem run_final₂ (p : Fin 3) (V L : ℕ → Fq) (δ stmt lv) : run H own (st.final₂ p V L δ stmt lv) =
    some (pair₂ fqReading.φ fqReading.nd (shape p) V L (weightsOf H st.sid (madeAt st p δ stmt lv 0)) (fun i => seq (lv i))
      (Check.drawn fqReading (flowAt st (PState.secondPair p) p) 0 0) (pointsOf H st.sid (madeAt st p δ stmt lv)),
      pointsOf H st.sid (madeAt st p δ stmt lv) 4) :=
  run_step (run_digestsOf st p δ stmt lv) (run_step (run_coinsOf st _) (run_step (run_pvOf st p) rfl))

/-! ## The prover -/

section Prover
variable (p : Fin 3) (U V : ℕ → Fq) (δ : Str64) (stmt : Dealt ⊕ ModPair)
/-- Level k on the weights of g 0 and the points of g. -/
def levelOn (g : ℕ → Str64) (k : Fin 5) : ℕ → field.E :=
  level fqReading.φ fqReading.nd (shape p) U V 0 0 (weightsOf H st.sid (g 0))
    (Check.drawn fqReading (flowAt st (PState.firstPair p) p) 0) (Check.drawn fqReading (flowAt st (PState.secondPair p) p) 0 0)
    (pointsOf H st.sid g) k
theorem levelOn_congr {g g' : ℕ → Str64} (k : Fin 5) (h : ∀ j ≤ k.val, g j = g' j) :
    levelOn st p U V g k = levelOn st p U V g' k := by
  unfold levelOn
  rw [h 0 (Nat.zero_le _)]
  exact levelReads _ _ _ _ _ _ _ _ _ _ _ _ _ fun j hj =>
    congrArg Prod.snd (links_congr H _ _ fun i hi => h i (by have : j.val < k.val := hj; omega))
/-- The digests after n levels. -/
def grown : ℕ → ℕ → Str64
  | 0 => fun _ => oracle H (.digest (saltAt st p δ) (.statement st.sid p stmt))
  | n + 1 => if h : n < 5 then Function.update (grown n) (n + 1) (oracle H (.digest (saltAt st p δ)
      (.level st.sid p ⟨n + 1, by omega⟩ (cut (G := field) (levelOn st p U V (grown n) ⟨n, h⟩))))) else grown n
theorem grown_stays {n m j : ℕ} (h : n ≤ m) (hj : j ≤ n) : grown st p U V δ stmt m j = grown st p U V δ stmt n j := by
  induction h with
  | refl => rfl
  | @step m hm ih =>
    rw [grown]
    split
    · rw [Function.update_of_ne (by have : n ≤ m := hm; omega), ih]
    · exact ih
/-- The prover's levels, on its own digests. -/
def proved : Levels field := fun k => cut (G := field) (levelOn st p U V (grown st p U V δ stmt 5) k)
theorem made_proved {j : ℕ} (h : j ≤ 5) : grown st p U V δ stmt 5 j = madeAt st p δ stmt (proved st p U V δ stmt) j := by
  cases j with
  | zero => exact grown_stays st p U V δ stmt (Nat.zero_le 5) le_rfl
  | succ k =>
    have hk : k < 5 := by omega
    rw [grown_stays st p U V δ stmt h le_rfl, grown, dif_pos hk, Function.update_self, madeAt, dif_pos hk, proved,
      levelOn_congr st p U V ⟨k, hk⟩ fun j hj => (grown_stays st p U V δ stmt hk.le hj).symm]
theorem proved_eq (k : Fin 5) :
    proved st p U V δ stmt k = cut (G := field) (levelOn st p U V (madeAt st p δ stmt (proved st p U V δ stmt)) k) :=
  congrArg _ (levelOn_congr st p U V k fun _ hj => made_proved st p U V δ stmt (by omega))
theorem run_prove (L₁ L₂ : ℕ → Fq) : run H own (st.prove p U L₁ V L₂ δ stmt) =
    some (proved st p U V δ stmt, fun i : Fin 6 => madeAt st p δ stmt (proved st p U V δ stmt) i) := by
  have e := proved_eq st p U V δ stmt
  generalize proved st p U V δ stmt = lv at e ⊢
  generalize hg : madeAt st p δ stmt lv = g at e ⊢
  have g0 : oracle H (.digest (saltAt st p δ) (.statement st.sid p stmt)) = g 0 := congrFun hg 0
  have gs (k : Fin 5) : oracle H (.digest (saltAt st p δ) (.level st.sid p k.succ (lv k))) = g (k + 1) := by
    rw [← hg, madeAt, dif_pos k.isLt]; rfl
  have lvk (k : Fin 5) (pts : Fin 5 → field.E) (h : ∀ j < k, pts j = pointsOf H st.sid g j) :
      cut (G := field) (level field.φ field.nodes (shape p) U V L₁ L₂ (weightsOf H st.sid (g 0))
        (seq (G := field) fun j => Check.drawn fqReading (flowAt st (PState.firstPair p) p) 0 j.val)
        (Check.drawn fqReading (flowAt st (PState.secondPair p) p) 0 0) pts k) = lv k := by
    rw [e k]
    exact congrArg _ ((level_stream _ _ _ (seq_drawn p _) _ _ _ _ 0 0 _ _ _ _).trans (levelReads _ _ _ _ _ _ _ _ _ _ _ _ _ h))
  have ask' {x : Call field (kem H)} {y : x.Reply} (e : oracle H x = y) : run H own (ask x) = some y := congrArg some e
  refine run_step (run_saltOf st p δ) (run_step (run_streamOf st p) (run_step (run_pvOf st p) (run_step (ask' g0)
    (run_step (run_ask _) ?_))))
  have l0 := lvk 0 0 (by intro j hj; fin_cases j <;> first | rfl | simp at hj)
  have d0 := gs 0
  rw [← l0] at d0
  refine run_step (ask' d0) (run_step (run_ask _) ?_)
  have l1 := lvk 1 ![pointsOf H st.sid g 0, 0, 0, 0, 0] (by intro j hj; fin_cases j <;> first | rfl | simp at hj)
  have d1 := gs 1
  rw [← l1] at d1
  refine run_step (ask' d1) (run_step (run_ask _) ?_)
  have l2 := lvk 2 ![pointsOf H st.sid g 0, pointsOf H st.sid g 1, 0, 0, 0]
    (by intro j hj; fin_cases j <;> first | rfl | simp at hj)
  have d2 := gs 2
  rw [← l2] at d2
  refine run_step (ask' d2) (run_step (run_ask _) ?_)
  have l3 := lvk 3 ![pointsOf H st.sid g 0, pointsOf H st.sid g 1, pointsOf H st.sid g 2, 0, 0]
    (by intro j hj; fin_cases j <;> first | rfl | simp at hj)
  have d3 := gs 3
  rw [← l3] at d3
  refine run_step (ask' d3) (run_step (run_ask _) ?_)
  have l4 := lvk 4 ![pointsOf H st.sid g 0, pointsOf H st.sid g 1, pointsOf H st.sid g 2, pointsOf H st.sid g 3, 0]
    (by intro j hj; fin_cases j <;> first | rfl | simp at hj)
  have d4 := gs 4
  rw [← l4] at d4
  refine run_step (ask' d4) (congrArg some (Prod.ext ?_ ?_)) <;> funext k <;> fin_cases k
  exacts [l0, l1, l2, l3, l4, rfl, rfl, rfl, rfl, rfl, rfl]
end Prover

end Refine.Nunatak.Keygen.Proofs
