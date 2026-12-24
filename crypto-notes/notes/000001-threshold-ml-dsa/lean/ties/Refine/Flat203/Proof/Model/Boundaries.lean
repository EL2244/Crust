import Refine.Flat203.Proof.Model.Coder
import Aggregate.Registered.Statement
/-! # The boundaries of the opening, against the listing in the order of the code -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Flat203
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Flat3 Refine.Flat Refine.Flat.Tape
open Aggregate.Iop.Inner (point)
open Aggregate.Iop.Inner.Open (Level Code mix oodTerm)
open Aggregate.Iop.Fields (K cm)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Rounds.Prot (ret check)
open Aggregate.Registered (through)

theorem need_step {σ A B : Type} {p : Prop} {a : Soft σ A} {k k' : A → Soft σ B}
    (h : ∀ x, (Soft.need p >>= fun _ => k x) = k' x) : (Soft.need p >>= fun _ => a >>= k) = a >>= k' := by
  rw [Soft.need_comm]; exact bind_congr h
theorem need_source {σ B : Type} {s : ℕ → Soft σ (List Word)} (hs : Source s) {p : Prop} {n : ℕ} {k k' : List Word → Soft σ B}
    (h : ∀ x, x.length = n → (Soft.need p >>= fun _ => k x) = k' x) : (Soft.need p >>= fun _ => s n >>= k) = s n >>= k' := by
  rw [Soft.need_comm]; exact hs.congr n h
theorem need_true {σ B : Type} (k : Soft σ B) : (Soft.need True >>= fun _ => k) = k := by
  rw [Flat.Soft.need_pos trivial, pure_bind]

theorem through_after {R R' S T : Type} (f : ℕ → R → R') (k : S → Iop R' T) :
    ∀ q : Prot S, through f (.after q k) = .after q fun x => through f (k x)
  | .done none => rfl
  | .done (some _) => rfl
  | .send M c => congrArg (Iop.send M) (funext fun m => through_after f k (c m))
  | .chal C μ c => congrArg (Iop.chal C μ) (funext fun m => through_after f k (c m))
theorem through_id {R T : Type} : ∀ q : Iop R T, through (fun _ r => r) q = q
  | .done _ => rfl
  | .send M c => congrArg (Iop.send M) (funext fun m => through_id (c m))
  | .commit i M c => congrArg (Iop.commit i M) (funext fun m => through_id (c m))
  | .chal C μ c => congrArg (Iop.chal C μ) (funext fun m => through_id (c m))
  | .read i t xs c => congrArg (Iop.read i t xs) (funext fun m => through_id (c m))

/-! ## Rows and positions -/

theorem lookup_rows (width : ℕ) (x : ℕ) : ∀ (ys : List ℕ) (w : List Word), x ∈ ys →
    (rowsAt ys width w).lookup x = some ((w.drop (width * ys.idxOf x)).take width)
  | y :: ys, w, h => by
    have e : rowsAt (y :: ys) width w = (y, w.take width) :: rowsAt ys width (w.drop width) := by
      simp [rowsAt, List.range_succ_eq_map, Nat.mul_succ, Nat.add_comm]
    rw [e, List.lookup_cons]
    by_cases hx : x = y
    · subst hx; simp
    · have : (x == y) = false := by simpa using hx
      rw [this, lookup_rows width x ys _ ((List.mem_cons.1 h).resolve_left hx), List.idxOf_cons_ne _ (Ne.symm hx)]
      simp [Nat.mul_succ, Nat.add_comm]
theorem distinct_ofFn {t : ℕ} (xs : Fin t → ℕ) : distinct (List.ofFn xs) = (univ.image xs).sort (· ≤ ·) := by
  unfold distinct
  congr 1
  ext x
  simp [List.mem_ofFn]
theorem half_eq {w : List Word} {q : ℕ} (hq : q < 2 * w.length) :
    (if q < w.length then (w.getD q 0).val else (w.getD (q - w.length) 0).val / 2 ^ 32) =
      (w.getD (q % w.length) 0).val / 2 ^ (32 * (q / w.length)) := by
  split
  · rw [Nat.mod_eq_of_lt (a := q) ‹_›, Nat.div_eq_of_lt (a := q) ‹_›]; simp
  · have e : q / w.length = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [e, Nat.mod_eq_sub_mod (a := q) (by omega), Nat.mod_eq_of_lt (show q - w.length < w.length by omega)]
theorem positions_rows {t depth : ℕ} {w : List Word} (hw : w.length = (t + 1) / 2) :
    positions w 0 t depth = List.ofFn fun q => (rd (Decode.rows t depth) (fun i => w.getD i 0) q).val := by
  refine List.ext_getElem (by simp [positions]) fun q h1 h2 => ?_
  have hq : q < t := by simpa using h2
  simp only [positions, List.getElem_map, List.getElem_range', List.getElem_ofFn, rd, Decode.rows, Nat.zero_add, Nat.one_mul]
  rw [half_eq (by omega), hw]

variable {σ L B : Type} [Field L] (T : Tape σ L)
/-- The point pt with m coordinates from low on taken from x. -/
def patch (low m : ℕ) (x pt : ℕ → L) : ℕ → L := fun b => if low ≤ b ∧ b < low + m then x (b - low) else pt b
theorem bindAt_succ (low m : ℕ) (st : L × (ℕ → L)) : bindAt T low (m + 1) st =
    T.plain st.1 >>= fun o => bindAt T low m (o.1, Function.update st.2 (low + m) o.2) := by
  rw [bindAt, List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append, along, Nat.one_mul]
  rfl
theorem bindAt_patch (low : ℕ) : ∀ (m : ℕ) (h : L) (pt z : ℕ → L) (k : L × (ℕ → L) → Soft σ B),
    (bindAt T low m (h, pt) >>= k) = bindAt T 0 m (h, z) >>= fun o => k (o.1, patch low m o.2 pt)
  | 0, h, pt, z, k => by
    have : patch low 0 z pt = pt := funext fun b => if_neg (by omega)
    simp only [bindAt, List.range'_zero, List.reverse_nil, along, pure_bind, this]
  | m + 1, h, pt, z, k => by
    rw [bindAt_succ, bindAt_succ, bind_assoc, bind_assoc]
    refine bind_congr fun o => ?_
    refine (bindAt_patch low m o.1 _ z k).trans (Eq.symm ((bindAt_patch 0 m o.1 _ z _).trans
      (bind_congr fun x => congrArg k (congrArg (Prod.mk x.1) (funext fun b => ?_)))))
    unfold patch
    by_cases e : b = low + m
    · subst e; simp
    · rw [Function.update_of_ne e]
      split_ifs <;> first | rfl | omega | skip
      exact if_pos (by omega)

variable [F : Frame] {g : Cell Srt → Val} {E : Type} [Field E] [Algebra K E] [Fintype E] (c : Coder E) {A S : Type}
  {p : Plan} {next : A → (ℕ → Dig) → Soft St B} {ss : List Step} {gs : List ℕ} {roots : ℕ → Dig}

theorem walk_draw {C : Type} [Fintype C] [Nonempty C] (d : Decode C) (k : C → Iop F.Row A) :
    walkOn g p next (.after (draw C ret) k) (.draw d :: ss) (0 :: gs) roots =
      via (bare g) d >>= fun x => walkOn g p next (k x) ss gs roots :=
  ((Runs.draw d fun x => .ret x) _ _ p next k ss gs roots).trans (by rw [bind_pure])
theorem walk_ground {C : Type} [Fintype C] [Nonempty C] (d : Decode C) {n : ℕ} (hn : n ≠ 0) (k : C → Iop F.Row A) :
    walkOn g p next (.after (ground n C ret) k) (.draw (Decode.word.pair d) :: ss) (n :: gs) roots =
      grind g n >>= fun _ => via (bare g) d >>= fun x => walkOn g p next (k x) ss gs roots :=
  ((Runs.ground d hn fun x => .ret x) _ _ p next k ss gs roots).trans (by simp only [bind_pure, bind_assoc])
theorem walk_check (P : Prop) [Decidable P] (q : Prot S) (k : S → Iop F.Row A) :
    walkOn g p next (.after (check P q) k) ss gs roots = Soft.need P >>= fun _ => walkOn g p next (.after q k) ss gs roots := by
  rw [Soft.need_ite, check]
  by_cases h : P
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; exact walk_fail ..
theorem walk_bind (low m : ℕ) (h : E) (pt : ℕ → E) (k : E × (ℕ → E) → Iop F.Row A) :
    walkOn g p next (.after (Aggregate.Flat3.bind low m h pt) k) (bindSteps c.el m ++ ss) (List.replicate m 0 ++ gs) roots =
      bindAt (c.tape g) 0 m (h, 0) >>= fun o => walkOn g p next (k (o.1, patch low m o.2 pt)) ss gs roots := by
  rw [c.runs_bind low m h pt, bindAt_patch _ low m h pt 0]

/-- Tree i of the plan is the tree of cmt, and fold reads its rows through the view f. -/
structure Serves (f : ℕ → F.Row → ℕ → E) (p : Plan) (roots : ℕ → Dig) (i : ℕ) (cmt : Commit E) (fold : (ℕ → E) → E) : Prop where
  tree : (F.tree i).val = cmt.tree
  depth : p.depth i = cmt.depth
  width : p.width i = cmt.width (c.tape g)
  root : roots i = cmt.root
  fold : ∀ row : List Word, row.length = cmt.width (c.tape g) → fold (f i (F.row i row)) = cmt.fold (c.tape g) row

variable {f : ℕ → F.Row → ℕ → E}
theorem walk_add {i t : ℕ} {cmt : Commit E} {fold} (hs : Serves (g := g) c f p roots i cmt fold) (xs : Fin t → ℕ)
    {w : List Word} {first : ℕ} (hx : positions w first cmt.queries cmt.depth = List.ofFn xs) (γ : E) (more : ℕ)
    (o : Opened E) (P : Prop) (k : (Fin t → ℕ → E) → Iop (ℕ → E) A) {k' : Opened E → Soft St B}
    (h : ∀ rows (a : Asked E), γ ^ more * rowsClaim t fold rows γ = a.value (c.tape g) →
      (∀ r, γ ^ more * rowsTerm cm cmt.size t xs γ r = a.weight r) →
      (Soft.need (P ∧ a.Opens g (c.tape g)) >>= fun _ => walkOn g p next (through f (k rows)) ss gs roots) =
        k' { o with claim := o.claim + a.value (c.tape g), sets := o.sets ++ [a] }) :
    (Soft.need P >>= fun _ => walkOn g p next (through f (.read i t xs k)) ss gs roots) =
      o.add (c.tape g) cmt w first γ (γ ^ 2 * γ ^ more) >>= k' := by
  rw [through, walk_read, opened, Opened.add, ask, hx, hs.tree, hs.depth, hs.width, hs.root, ← distinct_ofFn]
  simp only [bind_assoc, pure_bind]
  refine need_source source_hint fun rows hr => need_step fun sibs => ?_
  rw [Soft.need_and_bind]
  have pw : ∀ q : Fin t, γ ^ more * γ ^ (t + 1 - q) = γ ^ (t - 1 - q) * (γ ^ 2 * γ ^ more) := fun q => by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; have := q.2; omega
  have mem : ∀ q, xs q ∈ distinct (List.ofFn xs) := fun q => by simp [distinct, List.mem_ofFn]
  refine h _ ⟨cmt, List.ofFn xs, rows, sibs, γ, γ ^ 2 * γ ^ more⟩ ?_ fun r => ?_
  · simp only [rowsClaim, Asked.value, List.length_ofFn, Finset.sum_range, mul_sum, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    have e : (List.ofFn xs).getD q 0 = xs q := by simp
    rw [lookup_rows _ _ _ _ (mem q), Option.getD_some, hs.fold, e, ← mul_assoc, pw, Asked.row]
    · ring
    · have := List.idxOf_lt_length_of_mem (mem q)
      rw [List.length_take, List.length_drop, hr]
      refine min_eq_left ?_
      have := Nat.mul_le_mul_left (cmt.width (c.tape g)) (Nat.succ_le_of_lt this)
      rw [Nat.mul_succ, Nat.mul_comm _ (distinct _).length] at this
      omega
  · simp only [rowsTerm, Asked.weight, List.length_ofFn, Finset.sum_range, mul_sum, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    have e : (List.ofFn xs).getD q 0 = xs q := by simp
    rw [e, ← mul_assoc, pw]
    ring

theorem walk_query {i : ℕ} {cmt : Commit E} {R : Word' E} (hs : Serves (g := g) c f p roots i cmt R.fold)
    (hn : R.code.n = cmt.size) (hr : R.code.rate = cmt.rate) (hq : R.code.queries = cmt.queries) {b : ℕ} (hb : b ≠ 0)
    (o : Opened E) (P : Prop)
    (k : (Fin R.code.queries → Fin (2 ^ (R.code.n + R.code.rate))) × E → (Fin R.code.queries → ℕ → E) → Iop (ℕ → E) A)
    {k' : Opened E × E → Soft St B}
    (h : ∀ d rows (a : Asked E), rowsClaim _ R.fold rows d.2 = a.value (c.tape g) →
      (∀ r, rowsTerm cm R.code.n _ (fun q => d.1 q) d.2 r = a.weight r) →
      (Soft.need (P ∧ a.Opens g (c.tape g)) >>= fun _ => walkOn g p next (through f (k d rows)) ss gs roots) =
        k' ({ o with claim := o.claim + a.value (c.tape g), sets := o.sets ++ [a] }, d.2)) :
    (Soft.need P >>= fun _ => walkOn g p next (through f (.after (ground b _ ret) fun d =>
        .read i R.code.queries (fun q => d.1 q) (k d)))
      (.draw (Decode.word.pair ((Decode.rows R.code.queries (R.code.n + R.code.rate)).pair c.el)) :: ss) (b :: gs) roots) =
      o.query (c.tape g) b cmt none >>= k' := by
  rw [through_after, walk_ground _ hb, via_pair (source_bare g), c.draw_eq, via, Opened.query]
  simp only [bind_assoc, pure_bind, Option.elim]
  refine need_step fun _ => ?_
  rw [← hq]
  refine need_source (source_bare g) fun w hw => need_step fun γ => ?_
  refine walk_add c hs _ ?_ γ 0 o P _ fun rows a h1 h2 => h (_, γ) rows a (by simpa using h1) fun r => ?_
  · rw [Commit.depth, ← hq, ← hn, ← hr]; exact positions_rows hw
  · have := h2 r
    rw [← hn, pow_zero, one_mul] at this
    exact this

/-- The weight of all that was opened, at a point. -/
def Opened.weight (o : Opened E) (factor : (ℕ → E) → ℕ → E) (switched : (ℕ → E) → E) (pt : ℕ → E) : E :=
  ∑ i ∈ range o.sets.length, factor pt i * (o.sets.map (·.weight pt)).getD i 0 + switched pt +
    (o.outside.map (outsideWeight pt)).sum
theorem sum_sets (l : List (Asked E)) (a : Asked E) (u pt : ℕ → E) :
    ∑ i ∈ range (l ++ [a]).length, u i * ((l ++ [a]).map (·.weight pt)).getD i 0 =
      ∑ i ∈ range l.length, u i * (l.map (·.weight pt)).getD i 0 + u l.length * a.weight pt := by
  rw [List.length_append, List.length_singleton, sum_range_succ, List.map_append]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [List.getD_append _ _ _ _ (by simpa using hi)]
  · rw [List.getD_append_right _ _ _ _ (by simp)]; simp
theorem rowsTerm_congr {n t : ℕ} (xs : Fin t → ℕ) (γ : E) {r r' : ℕ → E} (h : ∀ b < n, r b = r' b) :
    rowsTerm cm n t xs γ r = rowsTerm cm n t xs γ r' :=
  sum_congr rfl fun _ _ => congrArg _ (prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb)])
theorem eqv_agree {n : ℕ} {r r' : ℕ → E} (h : ∀ b < n, r b = r' b) (j : ℕ) : eqv n r j = eqv n r' j :=
  prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb)]
theorem ext_agree {n : ℕ} (H : ℕ → E) {r r' : ℕ → E} (h : ∀ b < n, r b = r' b) : Inner.Open.ext n H r = Inner.Open.ext n H r' :=
  sum_congr rfl fun j _ => by rw [eqv_agree h]
theorem oodTerm_eq {n : ℕ} (z γ : E) {r r' : ℕ → E} (h : ∀ b < n, r b = r' b) : oodTerm n z γ r = outsideWeight r' (γ, z, n) :=
  congrArg (γ * ·) (prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb)])

/-- The trees of the levels from level l on, which follow tree i, for a table of n variables. -/
def Planned (f : ℕ → F.Row → ℕ → E) (p : Plan) : ℕ → ℕ → ℕ → List Level → Prop
  | _, _, _, [] => True
  | i, l, n, v :: vs => v.fold ≤ n ∧ (F.tree (i + 1)).val = 16 + l ∧ p.depth (i + 1) = n - v.fold + v.rate ∧
      p.width (i + 1) = c.d * 2 ^ v.fold ∧ (∀ row j, f (i + 1) (F.row (i + 1) row) j = c.e (wordsAt row (c.d * j))) ∧
      Planned f p (i + 1) (l + 1) (n - v.fold) vs

/-- What ties the model's running word to the code's state. The tests so far are P. -/
structure Ties (total : ℕ) (factor : (ℕ → E) → ℕ → E) (switched : (ℕ → E) → E) (o : Opened E) (cmt : Commit E) (R : Word' E)
    (P : Prop) : Prop where
  claim : R.h = o.claim
  size : R.code.n = o.size
  own : R.code.n = cmt.size
  rate : R.code.rate = cmt.rate
  queries : R.code.queries = cmt.queries
  le : o.size ≤ total
  weight : ∀ r, R.w r = o.weight factor switched (mix o.size r o.point)
  later : ∀ pt j, o.sets.length ≤ j → factor pt j = 1
  tests : ∀ r, P ↔ (∀ a ∈ o.sets, a.Opens g (c.tape g)) ∧ factor (mix o.size r o.point) 0 ≠ 0 ∧
    ∀ b, o.size ≤ b → b < total → o.point b ≠ 0

theorem fold_level {i l n : ℕ} (x : ℕ → E) (h : ∀ row j, f i (F.row i row) j = c.e (wordsAt row (c.d * j))) (root size rate q)
    (row : List Word) : Inner.Open.ext n (fun j => f i (F.row i row) j) x =
      Commit.fold (c.tape g) ⟨16 + l, root, size, rate, q, min (2 ^ n) (2 ^ n), eqv n x⟩ row := by
  simp only [Inner.Open.ext, Commit.fold, min_self, if_neg (show ¬ 16 + l < 16 by omega), h]
  rfl

variable {total : ℕ} {factor : (ℕ → E) → ℕ → E} {switched : (ℕ → E) → E} {rt : Decode Unit} (k : Soft St B)
theorem walk_boundaries (hrt : rt.w = F.hw) : ∀ (vs : List Level) (gs : List ℕ) (i l : ℕ) (roots : ℕ → Dig) (o : Opened E)
    (cmt : Commit E) (R : Word' E) (P : Prop), gs.length = vs.length + 1 → (∀ b ∈ gs, b ≠ 0) →
    Serves (g := g) c f p roots i cmt R.fold → Planned c f p i l o.size vs →
    Ties (g := g) c total factor switched o cmt R P →
    (Soft.need P >>= fun _ => walkOn g p (fun _ _ => k) (through f (boundaries cm i gs vs R))
      (boundarySteps c.el c.lst rt vs R.code) (boundaryGrinds gs vs R.code.n) roots) =
    levels (c.tape g) l vs gs (o, cmt) >>= fun x => last (c.tape g) (gs.getD vs.length 0) x >>= fun e =>
      Soft.need (Closes g (c.tape g) e.1 total (factor e.1.point) (switched e.1.point) e.2) >>= fun _ => k
  | _, [], _, _, _, _, _, _, _, hl, _, _, _, _ => by simp at hl
  | [], b :: gs, i, l, roots, ⟨cl, sz, pt, sets, outs⟩, cmt, R, P, _, hg, hs, _, ht => by
    obtain rfl : R.code.n = sz := ht.size
    obtain rfl : R.h = cl := ht.claim
    rw [boundaries, boundarySteps, boundaryGrinds, through, walk_send, levels, pure_bind, last]
    simp only [bind_assoc, pure_bind]
    rw [Soft.need_comm]
    refine c.list_eq _ fun fin => ?_
    refine walk_query c hs ht.own ht.rate ht.queries (hg b (by simp)) _ P _ fun d rows a h1 h2 => ?_
    rw [through_after, ← List.append_nil (bindSteps _ _), ← List.append_nil (List.replicate _ _), walk_bind,
      bindAt_patch _ 0 _ _ pt 0, h1]
    refine need_step fun x => ?_
    rw [through_after, walk_check, Soft.need_and_bind]
    refine Soft.need_congr_bind ?_ fun _ => walk_done ..
    have lo : ∀ z : ℕ → E, ∀ b < R.code.n, patch 0 R.code.n x.2 z b = x.2 b := fun z b hb => if_pos (by omega)
    have e : mix R.code.n (patch 0 R.code.n x.2 0) pt = patch 0 R.code.n x.2 pt := funext fun b => by
      unfold Inner.Open.mix patch; split_ifs <;> first | rfl | omega
    have e1 : Inner.Open.ext R.code.n (pt0 fin) (patch 0 R.code.n x.2 0) =
        Flat.ext R.code.n (point fin) (patch 0 R.code.n x.2 pt) := ext_agree _ fun b hb => by rw [lo _ b hb, lo _ b hb]
    have e2 := rowsTerm_congr (fun q => d.1 q) d.2 fun b hb => (lo 0 b hb).trans (lo pt b hb).symm
    dsimp only
    rw [ht.tests (patch 0 R.code.n x.2 0), ht.weight, e, e1, e2, h2, Closes]
    dsimp only
    rw [sum_sets, ht.later _ _ le_rfl, Opened.weight, List.forall_mem_append, List.forall_mem_singleton]
    have : R.code.n ≤ total := ht.le
    have z : (∀ b < total, patch 0 R.code.n x.2 pt b ≠ 0) ↔
        (∀ b, R.code.n ≤ b → b < total → pt b ≠ 0) ∧ ∀ b < R.code.n, patch 0 R.code.n x.2 0 b ≠ 0 := by
      refine ⟨fun h => ⟨fun b h1 h2 => ?_, fun b hb => ?_⟩, fun h b hb => ?_⟩
      · simpa [patch, Nat.not_lt.2 h1] using h b h2
      · rw [lo _ b hb, ← lo pt b hb]; exact h b (by omega)
      · by_cases c : b < R.code.n
        · rw [lo _ b c, ← lo 0 b c]; exact h.2 b c
        · simpa [patch, c] using h.1 b (by omega) hb
    rw [z, show ∀ A B C D : E, A + 1 * B + C + D = A + C + D + B from fun _ _ _ _ => by ring]
    dsimp only
    tauto
  | v :: vs, b :: gs, i, l, roots, ⟨cl, sz, pt, sets, outs⟩, cmt, R, P, hl, hg, hs, hp, ht => by
    obtain rfl : R.code.n = sz := ht.size
    obtain rfl : R.h = cl := ht.claim
    obtain ⟨hf, p1, p2, p3, p4, hp⟩ := hp
    replace hf : v.fold ≤ R.code.n := hf
    rw [boundaries, boundarySteps, boundaryGrinds, through, List.cons_append, walk_commit, levels, Opened.level, hrt]
    simp only [bind_assoc, pure_bind, List.cons_append]
    refine need_step fun w => ?_
    rw [through_after, walk_draw, c.draw_eq]
    refine need_step fun z => ?_
    rw [through, walk_send, c.read_eq (g := g)]
    refine need_step fun vd => ?_
    have hs' : Serves (g := g) c f p (Function.update roots (i + 1) (digOf w)) i cmt R.fold :=
      ⟨hs.tree, hs.depth, hs.width, by rw [Function.update_of_ne (by omega), hs.root], hs.fold⟩
    refine walk_query c hs' ht.own ht.rate ht.queries (hg b (by simp)) _ P _ fun d rows a h1 h2 => ?_
    rw [through_after, walk_bind, bindAt_patch _ _ _ _ pt 0, h1, add_right_comm]
    refine need_step fun x => ?_
    rw [through_after, walk_check, Soft.need_and_bind]
    have hi : ∀ (z : ℕ → E) b, R.code.n - v.fold ≤ b → b < R.code.n → patch (R.code.n - v.fold) v.fold x.2 z b =
        x.2 (b - (R.code.n - v.fold)) := fun z b h1 h2 => if_pos (by omega)
    have up : ∀ b, R.code.n ≤ b → patch (R.code.n - v.fold) v.fold x.2 pt b = pt b := fun b h => if_neg (by omega)
    have e : ∀ r, mix R.code.n (mix (R.code.n - v.fold) r (patch (R.code.n - v.fold) v.fold x.2 0)) pt =
        mix (R.code.n - v.fold) r (patch (R.code.n - v.fold) v.fold x.2 pt) := fun r => funext fun b => by
      unfold Inner.Open.mix patch; split_ifs <;> first | rfl | omega
    have e' : ∀ r, ∀ b < R.code.n, mix (R.code.n - v.fold) r (patch (R.code.n - v.fold) v.fold x.2 0) b =
        mix (R.code.n - v.fold) r (patch (R.code.n - v.fold) v.fold x.2 pt) b := fun r b hb => by
      unfold Inner.Open.mix patch; split_ifs <;> first | rfl | omega
    have := walk_boundaries hrt vs gs (i + 1) (l + 1) (Function.update roots (i + 1) (digOf w))
      ⟨x.1, R.code.n - v.fold, patch (R.code.n - v.fold) v.fold x.2 pt, sets ++ [a], outs ++ [(d.2, z, R.code.n)]⟩
      ⟨16 + l, digOf w, R.code.n - v.fold, v.rate, v.queries, min (2 ^ v.fold) (2 ^ v.fold),
        eqv v.fold (drop (R.code.n - v.fold) (patch (R.code.n - v.fold) v.fold x.2 pt))⟩
      ⟨x.1, fun r => R.w (mix (R.code.n - v.fold) r (patch (R.code.n - v.fold) v.fold x.2 0)) +
          rowsTerm cm R.code.n R.code.queries (fun q => d.1 q) d.2 (mix (R.code.n - v.fold) r (patch (R.code.n - v.fold) v.fold x.2 0)) +
          oodTerm R.code.n z d.2 (mix (R.code.n - v.fold) r (patch (R.code.n - v.fold) v.fold x.2 0)),
        fun row => Inner.Open.ext v.fold (fun j => row j) (drop (R.code.n - v.fold) (patch (R.code.n - v.fold) v.fold x.2 0)),
        v.code R.code.n⟩
      ((P ∧ a.Opens g (c.tape g)) ∧ ∀ b, R.code.n - v.fold ≤ b → b < R.code.n → patch (R.code.n - v.fold) v.fold x.2 0 b ≠ 0)
      (by simpa using hl) (fun b hb => hg b (by simp [hb]))
      ⟨p1, p2, by rw [p3, Commit.width, if_neg (by simp), min_self]; rfl, Function.update_self .., fun row _ => by
        rw [← fold_level c _ p4]
        exact ext_agree _ fun b hb => by rw [drop, drop, hi _ _ (by omega) (by omega), hi _ _ (by omega) (by omega)]⟩ hp
      ⟨rfl, rfl, rfl, rfl, rfl, (Nat.sub_le _ _).trans ht.le, fun r => by
        simp only [Opened.weight]
        rw [ht.weight, e, rowsTerm_congr _ _ (e' r), h2, oodTerm_eq _ _ (e' r), sum_sets, ht.later _ _ le_rfl, Opened.weight,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        ring,
        fun pt j hj => ht.later pt j (by simp at hj ⊢; omega), fun r => by
        dsimp only
        rw [ht.tests (mix (R.code.n - v.fold) r (patch (R.code.n - v.fold) v.fold x.2 0)), e, List.forall_mem_append,
          List.forall_mem_singleton]
        have : R.code.n ≤ total := ht.le
        have z : (∀ b, R.code.n - v.fold ≤ b → b < total → patch (R.code.n - v.fold) v.fold x.2 pt b ≠ 0) ↔
            (∀ b, R.code.n ≤ b → b < total → pt b ≠ 0) ∧
              ∀ b, R.code.n - v.fold ≤ b → b < R.code.n → patch (R.code.n - v.fold) v.fold x.2 0 b ≠ 0 := by
          refine ⟨fun h => ⟨fun b h1 h2 => up b h1 ▸ h b (by omega) h2, fun b h1 h2 => ?_⟩, fun h b h1 h2 => ?_⟩
          · rw [hi _ b h1 h2, ← hi pt b h1 h2]; exact h b h1 (by omega)
          · by_cases c : b < R.code.n
            · rw [hi _ b h1 c, ← hi 0 b h1 c]; exact h.2 b h1 c
            · rw [up b (by omega)]; exact h.1 b (by omega) h2
        rw [z]
        tauto⟩
    exact this

end Refine.Flat203
