import Graupel.Witness.Release.Rates
import Graupel.Witness.Release.Session
open Graupel.Proof Common.Hop
/-! # Graupel: the streams of a block and the challenges of a request are fresh draws, under each hash and PRF -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold Graupel.Live Graupel.Luck.Tie
open scoped ENNReal
variable {α β γ : Type} {g : (z : Oracle) → z.Ans}

/-! ## The calls that pick a challenge -/
/-- The 16 challenges for the rounded w, where tr is the hash of the public key. -/
def stage (A : Mat) (tr msg : Bytes) (w : Rounded) : Prog Oracle Oracle.Ans (Fin 16 → Challenge) :=
  call (Oracle.H (tr ++ msg)) >>= fun o => each 16 (fun j => call (Oracle.H (rankedPoints A (take 64 o) w j))) >>= fun h =>
    each 16 fun j => sampleInBall <$> call (Oracle.H (take 48 (h j)))
variable (g) in
def challenges (A : Mat) (μ : Bytes) (w : Rounded) (j : Fin 16) : Challenge :=
  sampleInBall (g (.H (take 48 (g (.H (rankedPoints A μ w j))))))
theorem sure_stage (pk : PK) (msg w) :
    Sure g (stage pk.A (take 64 (g (.H pk.encode))) msg w) (· = challenges g pk.A (digestOf g pk msg) w) := by
  unfold stage
  with_reducible refine Sure.next (sure_ask _) (Sure.next (sure_each_eq fun _ => sure_ask _) (sure_each_eq fun _ => ?_))
  exact Sure.image (sure_ask _)
theorem offset_of {A μ w j} (h : firstGood (challenges g A μ w) = some j) : ∃ k ct, offsetOf g A μ w = some (k, ct, challenges g A μ w j) := by
  delta challenges at h ⊢
  delta offsetOf
  dsimp only
  rw [h]
  exact ⟨_, _, rfl⟩
/-- The table holds no point of H outside L. -/
def Old (T : Tab Oracle.Ans) (L : List Bytes) : Prop := ∀ x ∉ L, T (.H x) = none
theorem low_but {f : Prog Oracle Oracle.Ans β} {P : Oracle → Prop} {d : PMF β} (h : Draws Oracle.dist f P d)
    {T : Tab Oracle.Ans} (new : ∀ z, P z → T z = none) {k : β → Prog Oracle Oracle.Ans Bool} {G e ε : ℝ≥0∞} (one : G ≤ 1)
    (Q : β → Prop) (rare : avg d (fun b => if Q b then 0 else 1) ≤ ε)
    (hk : ∀ v T', Q v → (∀ z, ¬ P z → T' z = T z) → G ≤ lazy Oracle.dist (k v) T' true + e) :
    G ≤ lazy Oracle.dist (f >>= k) T true + (ε + e) := by
  rw [add_comm ε e, ← add_assoc]
  refine (le_avg_ite d Q one).trans (add_le_add (h T new k _ e fun v T' same => ?_) rare)
  split_ifs with q
  exacts [hk v T' q same, zero_le]
theorem avg_all (p : PMF α) {Q : γ → α → Prop} {ε : ℝ≥0∞} (h : ∀ c, avg p (fun a => if Q c a then 0 else 1) ≤ ε) (L : List γ) :
    avg p (fun a => @ite _ (∀ c ∈ L, Q c a) (propDecidable _) 0 1) ≤ L.length * ε := by
  induction L with
  | nil => simp [avg]
  | cons c L ih =>
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    refine (avg_le_avg' fun a => ?_).trans ((avg_add' ..).trans_le (add_le_add ih (h c)))
    by_cases v : ∀ c ∈ L, Q c a
    swap; · rw [if_neg v]; exact le_add_right (by split_ifs <;> simp)
    by_cases u : Q c a
    · rw [if_pos fun x m => (List.mem_cons.1 m).elim (· ▸ u) (v x)]; exact zero_le
    · rw [if_neg u]; exact le_add_left (by split_ifs <;> simp)
/-- The chance of a collision in one stage, for at most 40 old points. -/
def slip : ℝ≥0∞ := 40 * (256⁻¹ : ℝ≥0∞) ^ 64 + 40 * clashH
theorem stage_low {A : Mat} (apart : Luck.Tie.Apart A) {tr msg : Bytes} (long : tr.length = 64) (w) {T : Tab Oracle.Ans} {L : List Bytes}
    (old : Old T L) (new : tr ++ msg ∉ L) (short : L.length < 40) {k : (Fin 16 → Challenge) → Prog Oracle Oracle.Ans Bool}
    {φ : (Fin 16 → Challenge) → ℝ≥0∞} (one : ∀ c, φ c ≤ 1) {e : ℝ≥0∞}
    (hk : ∀ c T' L', Old T' L' → L'.length = L.length + 33 → (∀ m, tr ++ m ∈ L' → tr ++ m ∈ L ∨ m = msg) →
      φ c ≤ lazy Oracle.dist (k c) T' true + e) :
    avg (each 16 fun _ => (unif Out).map sampleInBall) φ ≤ lazy Oracle.dist (stage A tr msg w >>= k) T true + (slip + e) := by
  have call1 (x : Bytes) : Draws Oracle.dist (call (Oracle.H x)) (· = .H x) (unif Out) := draws_call (Oracle.H x)
  have first (o : Out) (l : Bytes) : (take 64 o ++ l).take 64 = take 64 o := List.take_left' (length_take' (by norm_num) o)
  have brief (o : Out) {x : Bytes} (l : Bytes) (h : x.length = 64) : take 48 o ≠ x ++ l := fun e => by
    have := congrArg List.length e
    rw [List.length_append, length_take' (by norm_num), h] at this
    omega
  have most {ε : ℝ≥0∞} : ((tr :: L).length : ℝ≥0∞) * ε ≤ 40 * ε := mul_le_mul_left (by exact_mod_cast short) _
  have G := avg_le_one' (each 16 fun _ => (unif Out).map sampleInBall) one
  rw [stage, bind_assoc', slip, add_assoc]
  refine low_but (call1 _) (fun z hz => hz ▸ old _ new) G (fun o => ∀ x ∈ tr :: L, take 64 o ≠ x.take 64)
    ((avg_all _ (fun x => ?_) _).trans most) fun o T1 g1 h1 => ?_
  · exact (avg_le_avg' fun o => by by_cases h : take 64 o = x.take 64 <;> simp [h]).trans (take_eq_le (by norm_num) (x.take 64))
  have far (l : Bytes) : take 64 o ++ l ∉ L ∧ ∀ m, take 64 o ++ l ≠ tr ++ m :=
    ⟨fun m => g1 _ (.tail _ m) (first o l).symm, fun m e => g1 _ (.head _) (by rw [← first o l, e, List.take_left' long, List.take_of_length_le long.le])⟩
  rw [bind_assoc']
  refine low_but (draws_each (P := fun j z => z = .H (rankedPoints A (take 64 o) w j)) (d := fun _ => unif Out) (fun j => call1 _)
      fun i j ne z hi hj => ne (apart _ (w1Encode_inj (List.append_cancel_left (Oracle.H.inj (hi.symm.trans hj)))))) (fun z hz => ?_) G
    (fun h => ∀ x ∈ tr :: L, Injective (take 48 ∘ h) ∧ ∀ j, take 48 (h j) ≠ x) ((avg_all _ (fun x => ?_) _).trans most) fun h T2 g2 h2 => ?_
  · obtain ⟨j, rfl⟩ := hz
    exact (h1 _ fun e => (far _).2 _ (Oracle.H.inj e)).trans (old _ (far _).1)
  · refine le_trans (le_of_eq ?_) ((birthday' (unif Out) (take 48) x (256⁻¹ ^ 48) (fun c => ?_) 16).trans_eq ?_)
    · exact congrArg _ (funext fun v => by congr 1)
    · convert take_eq_le (m := 48) (by norm_num) c
    · rw [clashH]; norm_num
  refine draws_each (P := fun j z => z = .H (take 48 (h j))) (d := fun _ => (unif Out).map sampleInBall)
    (fun j => (call1 _).map sampleInBall) (fun i j ne z hi hj => ne ((g2 _ (.head _)).1 (Oracle.H.inj (hi.symm.trans hj)))) T2
    (fun z hz => ?_) _ _ e fun c T3 h3 => hk c T3 ((tr ++ msg) :: (List.ofFn (rankedPoints A (take 64 o) w) ++
      List.ofFn (fun j => take 48 (h j)) ++ L)) (fun x out => ?_) (by simp) fun m mem => ?_
  · obtain ⟨j, rfl⟩ := hz
    refine (h2 _ ?_).trans ((h1 _ fun e => brief _ _ long (Oracle.H.inj e)).trans (old _ fun m => (g2 _ (.tail _ m)).2 j rfl))
    rintro ⟨i, e⟩
    exact brief _ _ (length_take' (by norm_num) o) (Oracle.H.inj e)
  · simp only [List.mem_cons, List.mem_append, List.mem_ofFn, not_or, not_exists] at out
    rw [h3 _ fun ⟨j, e⟩ => out.2.1.2 j (Oracle.H.inj e).symm, h2 _ fun ⟨j, e⟩ => out.2.1.1 j (Oracle.H.inj e).symm,
      h1 _ fun e => out.1 (Oracle.H.inj e)]
    exact old _ out.2.2
  · simp only [List.mem_cons, List.mem_append, List.mem_ofFn] at mem
    rcases mem with e | (⟨j, e⟩ | ⟨j, e⟩) | e
    exacts [.inr (List.append_cancel_left e), ((far _).2 _ e).elim, (brief _ _ long e).elim, .inl e]
/-- The hash of the public key is a fresh value that does not begin the key's encoding. -/
theorem key_low (pk : PK) {T : Tab Oracle.Ans} (new : ∀ x, T (.H x) = none) {k : Out → Prog Oracle Oracle.Ans Bool} {G e : ℝ≥0∞}
    (one : G ≤ 1) (hk : ∀ o T', Old T' [pk.encode] → (∀ m, take 64 o ++ m ∉ [pk.encode]) → G ≤ lazy Oracle.dist (k o) T' true + e) :
    G ≤ lazy Oracle.dist (call (Oracle.H pk.encode) >>= k) T true + (slip + e) := by
  refine low_but (draws_call (Oracle.H pk.encode)) (fun z hz => hz ▸ new _) one (fun o => take 64 o ≠ pk.encode.take 64) ?_
    fun o T' u same => hk o T' (fun x out => (same _ fun e => out (by simp [Oracle.H.inj e])).trans (new x)) fun m e => u ?_
  · refine le_trans ((avg_le_avg' fun o => by by_cases h : take 64 o = pk.encode.take 64 <;> simp [h]).trans
      (take_eq_le (m := 64) (by norm_num) (pk.encode.take 64))) (le_add_right (le_mul_of_one_le_left' (by norm_num)))
  · rw [← List.mem_singleton.1 e, List.take_left' (length_take' (by norm_num) o)]
theorem slip_le : slip ≤ 1 / 2 ^ 360 := by
  have less : (256⁻¹ : ℝ≥0∞) ^ 64 ≤ 256⁻¹ ^ 48 := pow_le_pow_of_le_one zero_le (by norm_num) (by norm_num)
  have e : (256⁻¹ : ℝ≥0∞) ^ 48 = (2 ^ 24 * 2 ^ 360)⁻¹ := by
    rw [← ENNReal.inv_pow, ← pow_add, show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  calc slip ≤ 40 * 256⁻¹ ^ 48 + 40 * ((16 ^ 2 + 16) * 256⁻¹ ^ 48) := by unfold slip clashH; gcongr
    _ = 10920 * 256⁻¹ ^ 48 := by ring
    _ ≤ 2 ^ 24 * 256⁻¹ ^ 48 := by gcongr; norm_num
    _ ≤ 1 / 2 ^ 360 := by
        rw [one_div, ENNReal.le_inv_iff_mul_le, e, mul_right_comm]
        exact ENNReal.mul_inv_le_one _

/-! ## The calls of preprocessing -/
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {t : Task}
theorem only_round {K : Oracle → Prop} {P : Call E → Prop} (ora : ∀ z, P (.oracle z) → K z) {run x}
    (h : ∀ (s : State E) y, input s.secrets x = some y → Luck.Some.Only P (step s run y)) (l : List Party) (w : Conf F T N) :
    Only K ((round F T N run x l).serve (model F T N).answer w) := by
  induction l generalizing w with
  | nil => trivial
  | cons i l ih =>
    refine Only.bind (p := (model F T N).answer (.step i run x) w) ?_ fun r => ?_
    swap
    · show Only K ((round F T N run x l >>= fun y => pure (update y i (r.1.map (·.1)))).serve (model F T N).answer r.2)
      rw [Text.serve_then]
      exact (ih r.2).bind fun _ => trivial
    by_cases ok : ¬ w.log.Corrupt i ∧ (model F T N).allows w.log i run x ∧ (x.isLeft → ∀ t, ¬ w.log.Started i run t)
    swap; · erw [Model.answer, if_neg ok]; trivial
    rw [← Reuse.modelOf_step] at ok ⊢
    erw [Reuse.answer_eq ok]
    refine Only.bind (fun _ => trivial) fun _ => Only.bind ?_ fun _ => trivial
    unfold Reuse.acts
    cases e : input (w.state i : State E).secrets x
    · trivial
    refine Only.bind (only_via (fun y u => ?_) (Builds.Value.Plain.tie (h _ _ e))) fun _ => trivial
    rcases y with z | _ | _
    exacts [⟨ora z u, fun _ => trivial⟩, trivial, trivial]
/-- The point is no point of H and names no streams. -/
def Soon : Oracle → Prop | .H _ | .streams _ => False | _ => True
theorem soon_start (s : State E) (run) : Luck.Some.Only (fun | .oracle z => Soon z | _ => True) (step s run (.start t)) := by
  unfold step
  cases s.run run <;> dsimp only <;> first | trivial | skip
  split_ifs
  exacts [fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩, trivial]
theorem only_first (w : Conf F T N) : Only Soon ((round F T N 0 (.inl (.other (.inl t))) t.signers.toList).serve (model F T N).answer w) :=
  only_round (P := fun | .oracle z => Soon z | _ => True) (fun _ => id) (fun s y e => by cases e; exact soon_start ..) _ w
theorem only_keys : Only Soon keyGen := fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
theorem only_rest (r) (w : Conf F T N) : Only (fun z => ∀ x, z ≠ .H x) ((prepRest F T N t r).serve (model F T N).answer w) := by
  have round {y : Input} (early : Builds.Value.Before False y) (e : ∀ p, input p (.inr y) = some y) (w : Conf F T N) :=
    only_round (F := F) (K := fun z => ∀ x, z ≠ .H x) (P := Builds.Value.Plain False) (run := 0) (x := .inr y)
      (by rintro _ u _ rfl; exact u) (fun s _ u => by cases (e _).symm.trans u; exact Builds.Value.plain_step _ _ _ early) t.signers.toList w
  unfold prepRest
  iterate 3 rw [Text.serve_then]; refine Only.bind (round (by exact trivial) (fun _ => rfl) _) fun _ => ?_
  trivial
variable (F T N) in
/-- The name of block b, for the strings u. -/
def blockName (D : Dealt) (t : Task) (u : Party → Seed) (b : Fin 8) : Prog Oracle Oracle.Ans Seed :=
  each 128 (fun j => call (Oracle.coinCommit (tidOf F D t) j (openerOf F T N D t u j))) >>= fun c =>
    call (Oracle.coin (tidOf F D t) (fun j => if j ∈ t.signers then some (c j).1 else none) (t.signers.sort.map fun j => (c j).2)) >>= fun coin =>
      call (Oracle.blockId coin b)
theorem sure_name (D : Dealt) (u) {a : Attempt} (has : t.Has a) : ∀ id ∈ (fixed g (blockName F T N D t u ⟨a.val / 7, by omega⟩)).support,
    (Live.blocksOf g E D.table t (tidOf F D t) (listOf F T N g D t u) (openersOf F T N D t u))[a.val / 7]? =
      some (E.eval D.table (g (.streams id))) := by
  have lt : a.val / 7 < t.extra.val + 1 := by have : a.val < 7 * (t.extra.val + 1) := has; omega
  unfold blockName
  with_reducible refine sure_support ?_
  with_reducible refine Sure.next (sure_each_eq fun _ => sure_ask _) (Sure.next (sure_ask _) (sure_call.2 ?_))
  rw [Live.blocksOf, List.getElem?_ofFn, dif_pos lt, List.map_congr_left (g := fun j => (commitOf F T N g D t u j).2) fun j m => by
    rw [streamsOf, if_pos ((mem_sort _).1 m), openersOf, if_pos ((mem_sort _).1 m)]; rfl]
  rfl
theorem only_name (D u b) : Only Soon (blockName F T N D t u b) := by
  unfold blockName
  with_reducible refine Only.bind (only_each fun _ => only_call ?_) fun _ => Only.bind (only_call ?_) fun _ => only_call ?_
  all_goals trivial
theorem apart_often {ψ : Keys → ℝ≥0∞} (one : ∀ κ, ψ κ ≤ 1) :
    avg keyGenDist ψ ≤ avg keyGenDist (fun κ => if Luck.Tie.Apart κ.table.A then ψ κ else 0) + 1 / 2 ^ 370 := by
  have far : avg keyGenDist (fun κ => if Luck.Tie.Apart κ.table.A then 0 else 1) ≤ 1 / 2 ^ 370 := by
    rw [avg_keys fun A _ _ _ => if Luck.Tie.Apart A then 0 else 1]
    simp only [avg_const', ← ite_not (Luck.Tie.Apart _) (1 : ℝ≥0∞)]
    exact (avg_event _ fun A => ¬ Luck.Tie.Apart A).trans_le spread
  refine le_trans ?_ (add_le_add_right far _)
  rw [← avg_add']
  refine avg_le_avg' fun κ => ?_
  split_ifs
  exacts [le_self_add, (one κ).trans le_add_self]
variable (F T N C) in
/-- The dealer and the batch, and then k. -/
def batchThen (t : Task) (k : Keys → (Digest × Bodies) × Conf F T N → Prog Oracle Oracle.Ans α) : Prog Oracle Oracle.Ans α :=
  keyGen >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a => sample (unif (Party × Party → Key)) >>= fun K =>
    (prepare F T N t).serve (model F T N).answer ((dealtBy F T N κ a K).start F C) >>= k κ
/-- A lower bound for a test on the streams of one block and on fresh values of H carries over to the run. -/
theorem batch_low (passes : ∀ b, E.passes b) (few : #C < T) (many : T ≤ #t.signers) (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C)
    {a : Attempt} (has : t.Has a) {ψ : Keys → Streams → ℝ≥0∞} (one : ∀ κ α, ψ κ α ≤ 1) {e : ℝ≥0∞}
    (probe : Keys → Streams → (Attempt → Rounded) → Prog Oracle Oracle.Ans Bool)
    (low : ∀ κ α W T, Luck.Tie.Apart κ.table.A → (∀ x, T (.H x) = none) → ψ κ α ≤ lazy Oracle.dist (probe κ α W) T true + e)
    (rest : Keys → (Digest × Bodies) × Conf F T N → Prog Oracle Oracle.Ans Prop)
    (tie : ∀ g κ a₀ K b w view blocks u α, Prepared F T N C g (dealtBy F T N κ a₀ K) t b w view blocks u →
      blocks[a.val / 7]? = some (E.eval κ.table α) → fixed g (probe κ α (roundedAt F t w.state b.1)) true ≤ fixed g (rest κ (b, w)) True) :
    avg keyGenDist (fun κ => avg (unif Streams) (ψ κ)) ≤
      lazy Oracle.dist (batchThen F T N C t rest) (fun _ => none) True + e + 1 / 2 ^ 370 := by
  let tail (κ : Keys) (D : Dealt) (y : ByParty Output × Conf F T N) : Prog Oracle Oracle.Ans Bool :=
    blockName F T N D t (fun j => stringAt (y.2.state j)) ⟨a.val / 7, by omega⟩ >>= fun id => call (Oracle.streams id) >>= fun α =>
      (prepRest F T N t y.1).serve (model F T N).answer y.2 >>= fun z => probe κ α (roundedAt F t z.2.state z.1.1)
  let short : Prog Oracle Oracle.Ans Bool := keyGen >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a₀ =>
    sample (unif (Party × Party → Key)) >>= fun K => (round F T N 0 (.inl (.other (.inl t))) t.signers.toList).serve (model F T N).answer
      ((dealtBy F T N κ a₀ K).start F C) >>= tail κ (dealtBy F T N κ a₀ K)
  have up : lazy Oracle.dist short (fun _ => none) true ≤ lazy Oracle.dist (batchThen F T N C t rest) (fun _ => none) True := by
    refine (Text.lazy_of_fixed (p' := (fun x => decide x) <$> batchThen F T N C t rest) _ fun g => ?_).trans_eq (by rw [lazy_map, decided])
    rw [Hop.fixed_map, decided]
    have mean {α : Type} (p : Prog Oracle Oracle.Ans α) (k : α → Prog Oracle Oracle.Ans Prop) :
        fixed g (p >>= k) True = avg (fixed g p) fun a => fixed g (k a) True := by rw [Hop.fixed_bind]; exact PMF.bind_apply ..
    unfold batchThen
    rw [fixed_then, mean]
    refine avg_le_avg fun κ _ => ?_
    rw [fixed_then, mean]
    refine avg_le_avg fun a₀ _ => ?_
    rw [fixed_then, mean]
    refine avg_le_avg fun K _ => ?_
    rw [prepare_eq, Text.serve_then, LawfulMonad.bind_assoc, fixed_then, mean]
    refine avg_le_avg fun y m => ?_
    have ready := sure_support (plays_began (D := dealtBy F T N κ a₀ K) passes few many good) y m
    dsimp only [tail]
    rw [fixed_then]
    with_reducible refine le_of_le_of_eq (avg_le_avg fun id m => ?_) (avg_const' ..)
    have named := sure_name (dealtBy F T N κ a₀ K) _ has id m
    rw [fixed_then, show fixed g (call (Oracle.streams id)) = PMF.pure (g (.streams id)) from rfl, avg_pure, fixed_then, mean]
    refine avg_le_avg fun z m => ?_
    obtain ⟨view, h⟩ := sure_support ready z m
    exact tie g κ a₀ K z.1 z.2 view _ _ _ h named
  refine (apart_often fun κ => avg_le_one' _ (one κ)).trans (add_le_add_left (le_trans ?_ (add_le_add_left up e)) _)
  refine low_mean Oracle.dist fun r m => ?_
  split_ifs with apart
  swap; · exact zero_le
  have draw {β : Type} (q : PMF β) : Only Soon (sample q : Prog Oracle Oracle.Ans β) := fun _ => trivial
  refine low_any _ (draw _) fun a₀ T₁ h₁ => low_any _ (draw _) fun K T₂ h₂ => low_any _ (only_first _) fun y T₃ h₃ =>
    low_any _ (only_name ..) fun id T₄ h₄ => ?_
  have new (z) (late : ¬ Soon z) : T₄ z = none := by
    rw [h₄ _ late, h₃ _ late, h₂ _ late, h₁ _ late]
    exact only_path _ only_keys _ r m _ late
  have streams : Draws Oracle.dist (call (Oracle.streams id)) (· = .streams id) (unif Streams) := draws_call (Oracle.streams id)
  unfold Draws at streams
  with_reducible refine streams T₄ ?_ _ _ _ fun α T₅ h₅ => ?_
  · exact fun z e => new z (e ▸ not_false)
  with_reducible refine low_any _ (only_rest ..) fun z T₆ h₆ => low _ _ _ _ apart fun x => ?_
  rw [h₆ _ fun u => u x rfl, h₅ (.H x) nofun]
  exact new _ not_false
end Graupel.Control
