import Aggregate.Flat.Proof.Hashed.VrTree
import Aggregate.Outer.Proof.WordReading.Pins
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Reader

/-!
# An honest prover for the transcript of Vr: the opening

The prover follows a strategy for the tree `levels`, which sends whole words. It hashes each word that it sends as a
Merkle tree, sends the parts of its messages that the check reads, and after each run of queries sends the rows at the
drawn positions with their siblings.
-/

noncomputable section
namespace Aggregate.Hashed.OnVr
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Reader
open Aggregate.Iop.Fields (K E2)
open Aggregate.Outer (keyCell)

variable {S T O : Type}

/-- Survival through a composition gives survival of its first part, with the second part's survival as the claim. -/
theorem survBy_bind_inv {R' : T → Prop} {q : S → Prot T} : ∀ {p : Prot S} {m : ℕ} {ks : List ℚ}, Rounds p m →
    SurvBy R' ks (p.bind q) → SurvBy (fun s => SurvBy R' (ks.drop m) (q s)) (ks.take m) p
  | .done none, _, _, _, h => h.elim
  | .done (some s), m, ks, hr, h => by
    obtain rfl : m = 0 := hr
    exact ⟨by simp, by simpa [Prot.bind] using h⟩
  | .send _ k, m, ks, hr, ⟨x, h⟩ => ⟨x, survBy_bind_inv (hr x) h⟩
  | .chal C μ k, m, ks, hr, h => by
    obtain ⟨hm, hr⟩ := hr
    rcases ks with _ | ⟨δ, ks⟩
    · exact h.elim
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine le_trans h (MeasureTheory.measure_mono fun c hc => ?_)
    exact survBy_bind_inv (by simpa using hr c) hc

/-- A row of a later tree: the `2^k` elements of the row, two words each. -/
def rowE (k : ℕ) (g : ℕ → ℕ → E2) (x : ℕ) : List Word :=
  List.ofFn fun q : Fin (2 * 2 ^ k) => if q.val % 2 = 0 then (e2.symm (g x (q / 2))).1 else (e2.symm (g x (q / 2))).2

/-! ## The plan for the opening -/
section
variable (key : Fin 8 → Word) (om0 : (ℕ → E2) → E2) (fin : Acc → VPlan O)

/-- The last level after its queries `d`. -/
def lastEnd (n : ℕ) (lv : Lv) (f : ℕ → ℕ → E2) (st : St E2 5) (Go : (ℕ → E2) × (ℕ → E2))
    (d : (Fin lv.t → Fin (2 ^ (n + lv.rate))) × (Fin 5 → E2)) : Prot Unit :=
  check (∀ h, f (d.1 h) 0 = (enc n Go.1 (cm (d.1 h)) + above n lv.k Go.2 (cm (d.1 h)) +
      ∑ j ∈ Ico 1 (2 ^ lv.k), cj lv.k st.cf (cm (d.1 h)) j * f (d.1 h) j) / cj lv.k st.cf (cm (d.1 h)) 0) <|
  final om0 n Go.1 n ((st.merge d.2).close n lv.k Go.2)

/-- The state of the next level, after the queries `d`. -/
def midState (n : ℕ) (lv : Lv) (f : ℕ → ℕ → E2) (st : St E2 5) (o : ℕ → E2) (pt hv : Fin 5 → E2 × E2)
    (d : (Fin lv.t → Fin (2 ^ (n + lv.rate))) × (Fin 5 → E2) × (Fin lv.t → E2)) : St E2 5 :=
  let s := (st.merge d.2.1).close n lv.k o
  { s with
    claim := s.claim + ∑ h, d.2.2 h * (above n lv.k o (cm (d.1 h)) +
      ∑ j ∈ range (2 ^ lv.k), cj lv.k st.cf (cm (d.1 h)) j * f (d.1 h) j)
    out := s.out ++ List.ofFn fun h => (n, d.2.2 h, cm (d.1 h))
    pt := pt
    hv := hv }

/-- A middle level from its queries on, and from its points on. -/
def midGround (n : ℕ) (lv : Lv) (rest : List Lv) (f g : ℕ → ℕ → E2) (st : St E2 5) (o : ℕ → E2)
    (pt hv : Fin 5 → E2 × E2) : Prot Unit :=
  ground lv.gq _ fun d => Iop.levels cm om0 n rest g (midState n lv f st o pt hv d)
@[inherit_doc midGround]
def midK (n : ℕ) (lv : Lv) (rest : List Lv) (f g : ℕ → ℕ → E2) (st : St E2 5) (o : ℕ → E2) : Prot Unit :=
  draw (Fin 5 → E2 × E2) fun pt => check (Distinct pt) <| send _ fun hv => midGround om0 n lv rest f g st o pt hv

/-- **The prover's plan for the opening** from level `i` on: `f` is the level's word, hashed with the rows `rowsOf` into
the digests `tab`, and `ks` are the chances of the runs. It ends with `fin`. -/
def levelsPlan : ℕ → ℕ → List Lv → (ℕ → ℕ → E2) → (ℕ → List Word) → (ℕ → ℕ → Dig) → St E2 5 → List ℚ → Acc → VPlan O
  | _, _, [], _, _, _, _, _, _ => .done none
  | _, before, [lv], f, rowsOf, tab, st, ks, acc =>
    let n := before - lv.k
    let m := (foldGrinds (lv.k - 1)).length
    walkPlan key (fun st => SurvBy ⊤ (ks.drop m) (send _ fun Go => ground lv.gq _ (lastEnd om0 n lv f st Go)))
      (fun st acc =>
        if h : ∃ a : (Fin (2 ^ n) → E2) × (Fin lv.k → E2), SurvBy ⊤ (ks.drop m)
            (ground lv.gq _ (lastEnd om0 n lv f st (pt0 a.1, pt0 a.2))) then
          let Go := (pt0 h.choose.1, pt0 h.choose.2)
          drawPlan key (acc.sent (wordsFor ((WordReading.map (list e2 (2 ^ n)) pt0).pair (WordReading.map (reads e2 lv.k) pt0)) Go))
            lv.gq (Decode.lastIndex e2 5 lv.t (n + lv.rate)) ((ks.drop m).headD 0)
            (fun c => SurvBy ⊤ (ks.drop m).tail (check (passes lv.gq c.1) (lastEnd om0 n lv f st Go c.2))) fun c acc =>
          walkPlan key ⊤ (fun _ acc => fin acc) (final om0 n Go.1 n ((st.merge c.2.2).close n lv.k Go.2))
            ((List.range n).flatMap fun _ => WordReading.round e2 (two e2)) (List.replicate n (powG 2)) (ks.drop m).tail
            ((acc.hinted ((distinct c.2.1).flatMap fun x => (rowsOf x).drop 2)).hinted
              (climbWordsT tab 0 (n + lv.rate) (distinct c.2.1)))
        else .done none)
      (folds (lv.k - 1) st) (foldSteps e2 5 (lv.k - 1)) (foldGrinds (lv.k - 1)) (ks.take m) acc
  | i, before, lv :: lv' :: rest, f, rowsOf, tab, st, ks, acc =>
    let n := before - lv.k
    let m := (foldGrinds (lv.k - 1)).length
    walkPlan key (fun st => SurvBy ⊤ (ks.drop m) (send ((ℕ → ℕ → E2) × (ℕ → E2)) fun go =>
        midK om0 n lv (lv' :: rest) f go.1 st go.2))
      (fun st acc =>
        if h : ∃ a : (ℕ → ℕ → E2) × (Fin lv.k → E2), SurvBy ⊤ (ks.drop m) (midK om0 n lv (lv' :: rest) f a.1 st (pt0 a.2)) then
          let g := h.choose.1
          let o := pt0 h.choose.2
          treePlan key (treeOf (i + 1)) (rowE lv'.k g) (n - lv'.k + lv'.rate) fun tab' =>
          drawPlan key (acc.sent (wordsFor (quad.pair (reads e2 lv.k)) (tab' (n - lv'.k + lv'.rate) 0, h.choose.2)))
            0 (Decode.points e2 5) ((ks.drop m).headD 0) (fun pt => SurvBy ⊤ (ks.drop m).tail
              (check (Distinct pt) <| send _ fun hv => midGround om0 n lv (lv' :: rest) f g st o pt hv)) fun pt acc =>
          if hh : Distinct pt ∧ ∃ hv, SurvBy ⊤ (ks.drop m).tail (midGround om0 n lv (lv' :: rest) f g st o pt hv) then
            drawPlan key (acc.sent (wordsFor (Decode.points e2 5) hh.2.choose)) lv.gq (Decode.index e2 5 lv.t (n + lv.rate))
              ((ks.drop m).tail.headD 0) (fun c => SurvBy ⊤ (ks.drop m).tail.tail (check (passes lv.gq c.1)
                (Iop.levels cm om0 n (lv' :: rest) g (midState n lv f st o pt hh.2.choose c.2)))) fun c acc =>
            levelsPlan (i + 1) n (lv' :: rest) g (rowE lv'.k g) tab' (midState n lv f st o pt hh.2.choose c.2)
              (ks.drop m).tail.tail ((acc.hinted ((distinct c.2.1).flatMap rowsOf)).hinted
                (climbWordsT tab 0 (n + lv.rate) (distinct c.2.1)))
          else .done none
        else .done none)
      (folds (lv.k - 1) st) (foldSteps e2 5 (lv.k - 1)) (foldGrinds (lv.k - 1)) (ks.take m) acc
end

/-- The grinding values of the runs of the opening in order, and the calls on its later trees. -/
def levelGrinds : ℕ → List Lv → List ℕ
  | _, [] => []
  | before, [lv] => foldGrinds (lv.k - 1) ++ lv.gq :: List.replicate (before - lv.k) (powG 2)
  | before, lv :: lv' :: rest => foldGrinds (lv.k - 1) ++ 0 :: lv.gq :: levelGrinds (before - lv.k) (lv' :: rest)
@[inherit_doc levelGrinds]
def treeCalls : ℕ → List Lv → ℕ
  | before, lv :: lv' :: rest => 2 ^ (before - lv.k - lv'.k + lv'.rate + 1) + treeCalls (before - lv.k) (lv' :: rest)
  | _, _ => 0

theorem fold_len : ∀ c, (foldGrinds c).length = rounds (foldSteps e2 5 c)
  | 0 => rfl
  | c + 1 => by
    show (foldGrinds c).length + 1 + 1 = rounds (foldSteps e2 5 c) + 1 + 1
    rw [fold_len c]
theorem final_len (n : ℕ) : (List.replicate n (powG 2)).length = rounds ((List.range n).flatMap fun _ => WordReading.round e2 (two e2)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, rounds_append, ← ih]; simp [WordReading.round, rounds]

/-! ## The check reads the hinted rows -/

variable {D : Log}

theorem yields_rows_of (w : ℕ) (rowsOf : ℕ → List Word) (hw : ∀ x, (rowsOf x).length = w) :
    ∀ (P : List ℕ) {t : Tx} {r : List Word}, t.rest = P.flatMap rowsOf ++ r →
    Yields D (P.mapM fun x => do pure (x, ← hint w)) t (P.map fun x => (x, rowsOf x)) { t with rest := r }
  | [], t, r, hr => yields_mapM_nil.2 ⟨rfl, by cases t; simp_all⟩
  | x :: P, t, r, hr => by
    rw [List.flatMap_cons, List.append_assoc] at hr
    refine yields_mapM_cons.2 ⟨(x, rowsOf x), { t with rest := P.flatMap rowsOf ++ r }, _, ?_,
      yields_rows_of w rowsOf hw P rfl, rfl⟩
    refine yields_bind.2 ⟨rowsOf x, { t with rest := P.flatMap rowsOf ++ r },
      yields_hint.2 ⟨by simp [hr, hw], by simp [hr, ← hw x], by simp [hr, ← hw x]⟩, yields_pure.2 ⟨rfl, rfl⟩⟩

theorem sib_lt {a m : ℕ} (ha : a < 2 ^ (m + 1)) : sib a < 2 ^ (m + 1) := by
  unfold sib
  split_ifs with h
  · have : 2 ^ (m + 1) % 2 = 0 := by rw [pow_succ]; simp
    omega
  · omega

theorem sibs_congr {T T' : ℕ → Dig} {m : ℕ} (hT : ∀ j < 2 ^ (m + 1), T j = T' j) :
    ∀ {Q : List ℕ}, (∀ x ∈ Q, x < 2 ^ (m + 1)) → sibs T Q = sibs T' Q
  | [], _ => rfl
  | [a], h => by simp [sibs, hT _ (sib_lt (h a (.head _)))]
  | a :: b :: l, h => by
    unfold sibs
    split_ifs
    · exact sibs_congr hT fun x hx => h x (.tail _ (.tail _ hx))
    · rw [hT _ (sib_lt (h a (.head _))), sibs_congr hT fun x hx => h x (.tail _ hx)]

theorem climbWordsT_congr {T T' : ℕ → ℕ → Dig} {depth : ℕ}
    (hT : ∀ h ≤ depth, ∀ j < 2 ^ (depth - h), T h j = T' h j) :
    ∀ (k n : ℕ) (Q : List ℕ), k + n ≤ depth → (∀ x ∈ Q, x < 2 ^ (depth - k)) →
      climbWordsT T k n Q = climbWordsT T' k n Q
  | _, 0, _, _, _ => rfl
  | k, n + 1, Q, hk, hQ => by
    have hm : depth - k = depth - k - 1 + 1 := by omega
    rw [climbWordsT, climbWordsT, sibs_congr (T := T k) (T' := T' k) (m := depth - k - 1)
      (fun j hj => hT k (by omega) j (by rw [hm]; exact hj)) (fun x hx => by rw [← hm]; exact hQ x hx)]
    congr 1
    refine climbWordsT_congr hT (k + 1) n (ups Q) (by omega) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_ups hx
    have := hQ y hy
    rw [hm, pow_succ] at this
    rw [show depth - (k + 1) = depth - k - 1 by omega]
    omega

theorem pair_image {A B : Type} {a : Decode A} {b : Decode B} {x : A} {y : B} (hx : ∃ v, a.run v = x)
    (hy : ∃ v, b.run v = y) : ∃ v, (a.pair b).run v = (x, y) := by
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  refine ⟨Fin.append v w, ?_⟩
  simp only [Decode.pair, Fin.append_left, Fin.append_right]

theorem length_rowE (k : ℕ) (g : ℕ → ℕ → E2) (x : ℕ) : (rowE k g x).length = 2 * 2 ^ k := by simp [rowE]

theorem rowAt_rowE {cols i k : ℕ} (hi : i ≠ 0) (g : ℕ → ℕ → E2) (x : ℕ) {j : ℕ} (hj : j < 2 ^ k) :
    rowAt cols i (rowE k g x) j = g x j := by
  rw [rowAt, if_neg hi, rowE, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_ofFn, List.getElem_ofFn]
  simp only [Nat.mul_mod_right, if_true, show (2 * j + 1) % 2 = 1 by omega, one_ne_zero, if_false,
    show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
  exact e2.apply_symm_apply _

theorem rowAt_drop {cols i : ℕ} (hi : i ≠ 0) (r : List Word) {j : ℕ} (hj : 1 ≤ j) :
    rowAt cols 1 (0 :: 0 :: r.drop 2) j = rowAt cols i r j := by
  simp only [rowAt, one_ne_zero, if_false, if_neg hi]
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have gd : ∀ m, (r.drop 2).getD m 0 = r.getD (2 + m) 0 := fun m => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  simp only [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring,
    List.getD_cons_succ, gd]
  ring_nf

theorem rowE_first (k : ℕ) (g : ℕ → ℕ → E2) (x : ℕ) :
    rowE k g x = (e2.symm (g x 0)).1 :: (e2.symm (g x 0)).2 :: (rowE k g x).drop 2 := by
  have hl := length_rowE k g x
  have h2 : 2 ≤ (rowE k g x).length := by rw [hl]; have := Nat.one_le_two_pow (n := k); omega
  obtain ⟨a, b, l, e⟩ : ∃ a b l, rowE k g x = a :: b :: l := by
    rcases hr : rowE k g x with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rw [hr] at h2; simp at h2
    · rw [hr] at h2; simp at h2
    · exact ⟨a, b, l, rfl⟩
  have ea : a = (e2.symm (g x 0)).1 := by
    have := congrArg (·.getD 0 0) e
    simp only [List.getD_cons_zero] at this
    rw [← this, rowE, List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; have := Nat.one_le_two_pow (n := k); omega),
      List.getElem_ofFn]
    simp
  have eb : b = (e2.symm (g x 0)).2 := by
    have := congrArg (·.getD 1 0) e
    simp only [List.getD_cons_succ, List.getD_cons_zero] at this
    rw [← this, rowE, List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; have := Nat.one_le_two_pow (n := k); omega),
      List.getElem_ofFn]
    simp
  rw [e, ea, eb]
  rfl

theorem yields_lastRows (m : ℕ) (F : ℕ → List Word → E2) (rowsOf : ℕ → List Word) :
    ∀ (P : List ℕ) {t : Tx} {r : List Word}, (∀ x ∈ P, (rowsOf x).length = m + 2 ∧
      rowsOf x = (e2.symm (F x ((rowsOf x).drop 2))).1 :: (e2.symm (F x ((rowsOf x).drop 2))).2 :: (rowsOf x).drop 2) →
    t.rest = P.flatMap (fun x => (rowsOf x).drop 2) ++ r →
    Yields D (P.mapM fun x => do
        let w ← hint m
        let z := e2.symm (F x w)
        pure (x, z.1 :: z.2 :: w)) t (P.map fun x => (x, rowsOf x)) { t with rest := r }
  | [], t, r, _, hr => yields_mapM_nil.2 ⟨rfl, by cases t; simp_all⟩
  | x :: P, t, r, hP, hr => by
    rw [List.flatMap_cons, List.append_assoc] at hr
    obtain ⟨hl, he⟩ := hP x (.head _)
    refine yields_mapM_cons.2 ⟨(x, rowsOf x), { t with rest := P.flatMap (fun x => (rowsOf x).drop 2) ++ r }, _, ?_,
      yields_lastRows m F rowsOf P (fun y hy => hP y (.tail _ hy)) rfl, rfl⟩
    refine yields_bind.2 ⟨(rowsOf x).drop 2, { t with rest := P.flatMap (fun x => (rowsOf x).drop 2) ++ r },
      yields_hint.2 ⟨by simp [hr, hl], by simp [hr, hl], by simp [hr, hl]⟩, yields_pure.2 ⟨?_, rfl⟩⟩
    rw [← he]

theorem mem_distinct {t n : ℕ} {q : Fin t → Fin n} {x : ℕ} : x ∈ distinct q ↔ ∃ h, (q h).val = x := by
  simp [distinct]

theorem lookup_map (rw : ℕ → List Word) : ∀ {P : List ℕ} {x : ℕ}, x ∈ P → (P.map fun y => (y, rw y)).lookup x = some (rw x)
  | y :: P, x, h => by
    by_cases e : x = y
    · subst e; simp
    · rw [List.map_cons, List.lookup_cons, show (x == y) = false from beq_false_of_ne e]
      exact lookup_map rw ((List.mem_cons.1 h).resolve_left e)

theorem check_surv {b : Prop} [Decidable b] {p : Prot S} {R ks} (h : SurvBy R ks (check b p)) : b ∧ SurvBy R ks p := by
  unfold check at h
  split_ifs at h with hb
  exacts [⟨hb, h⟩, h.elim]

/-! ## The check reads the opening that the prover wrote -/

/-- The tree of level `i` is in the log with the digests `tab`, and its rows, of the width that the check reads, read as
`f`. -/
structure TreeOk (D : Log) (cols i depth k : ℕ) (f : ℕ → ℕ → E2) (rowsOf : ℕ → List Word) (tab : ℕ → ℕ → Dig) : Prop where
  full : Full D (treeOf i) rowsOf depth
  tab : ∀ h ≤ depth, ∀ j < 2 ^ (depth - h), tab h j = digD D (treeOf i) rowsOf h j
  len : ∀ x, (rowsOf x).length = if i = 0 then cols else 2 * 2 ^ k
  row : ∀ x, ∀ j < 2 ^ k, rowAt cols i (rowsOf x) j = f x j
  later : i ≠ 0 → rowsOf = rowE k f

variable {L : KCell → Option Val} {key : Fin 8 → Word} {π : O} {cols : ℕ} {om0 : (ℕ → E2) → E2} {fin : Acc → VPlan O}

theorem reads_climb {i depth k t : ℕ} {f rowsOf tab} (hT : TreeOk D cols i depth k f rowsOf tab) (ht : 0 < t)
    (q : Fin t → Fin (2 ^ depth)) {acc : Acc} : Reads D (climb (treeOf i) depth ((distinct q).map fun x => (x, rowsOf x))
      (tab depth 0)) acc () (acc.hinted (climbWordsT tab 0 depth (distinct q))) 0 := by
  have lt : ∀ x ∈ distinct q, x < 2 ^ depth := fun x hx => by obtain ⟨h, rfl⟩ := mem_distinct.1 hx; exact (q h).2
  rw [climbWordsT_congr hT.tab 0 depth _ (by omega) lt, hT.tab depth le_rfl 0 (by positivity)]
  exact reads_hint fun t r hr => climb_of hT.full (Finset.sortedLT_sort _).pairwise
    (List.ne_nil_of_mem (mem_distinct.2 ⟨⟨0, ht⟩, rfl⟩)) lt hr

theorem levels_reads : ∀ {lvs : List Lv} {i before : ℕ} {f rowsOf tab st ks acc} {lv : Lv}, (∀ l ∈ lv :: lvs, 0 < l.t) →
    (i = 0 → lvs ≠ []) → TreeOk (fun c => L (keyCell key c)) cols i (before - lv.k + lv.rate) lv.k f rowsOf tab →
    (levelsPlan key om0 fin i before (lv :: lvs) f rowsOf tab st ks acc).Reaches L π →
    ∃ acc', (fin acc').Reaches L π ∧ Reads (fun c => L (keyCell key c))
      (Reader.levels cols om0 i before (lv :: lvs) (tab (before - lv.k + lv.rate) 0) st) acc () acc'
      ((levelGrinds before (lv :: lvs)).map width).sum
  | [], i, before, f, rowsOf, tab, st, ks, acc, lv, ht, hi, hT, h => by
    replace hi : i ≠ 0 := fun e => hi e rfl
    rw [levelsPlan] at h
    obtain ⟨st₁, acc₁, h1, y1⟩ := walk_reads (follows_folds e2 (lv.k - 1) st) (fold_len _) h
    split at h1
    swap
    · cases h1
    rename_i hex
    obtain ⟨c, acc₂, hg, h2, y2⟩ := draw_reads h1
    obtain ⟨_, acc₃, h3, y3⟩ := walk_reads (follows_final e2 om0 _ _ _ _) (final_len _) h2
    obtain ⟨hp, hg⟩ := check_surv hg
    obtain ⟨hc, -⟩ := check_surv hg
    refine ⟨acc₃, h3, ?_⟩
    rw [Reader.levels]
    refine (congrArg _ ?_).mp (y1.bind ((reads_recv (pair_image ?_ ?_)).bind (y2.bind ((reads_need hp).bind
      ((reads_hint fun t r hr => ⟨_, yields_lastRows _ _ rowsOf _ (fun x hx => ?_) hr, ⟨rfl, rfl, rfl⟩, rfl⟩).bind
        ((reads_climb hT (ht _ (.head _)) c.2.1).bind y3))))))
    · simp [levelGrinds]
    · obtain ⟨w, hw⟩ := list_onto e2 _ hex.choose.1
      exact ⟨w, congrArg pt0 hw⟩
    · obtain ⟨w, hw⟩ := reads_onto e2 _ hex.choose.2
      exact ⟨w, congrArg pt0 hw⟩
    · obtain ⟨h, rfl⟩ := mem_distinct.1 hx
      refine ⟨by rw [hT.len, if_neg hi]; have := Nat.one_le_two_pow (n := lv.k); omega, ?_⟩
      rw [sum_congr rfl fun j hj => by rw [rowAt_drop hi _ (mem_Ico.1 hj).1, hT.row _ j (mem_Ico.1 hj).2], ← hc h,
        hT.later hi]
      exact rowE_first lv.k f _
  | lv' :: rest, i, before, f, rowsOf, tab, st, ks, acc, lv, ht, _, hT, h => by
    rw [levelsPlan] at h
    obtain ⟨st₁, acc₁, h1, y1⟩ := walk_reads (follows_folds e2 (lv.k - 1) st) (fold_len _) h
    split at h1
    swap
    · cases h1
    rename_i hex
    obtain ⟨tab', h1, full, agree⟩ := treePlan_reaches h1
    obtain ⟨pt, acc₂, -, h2, y2⟩ := draw_reads h1
    split at h2
    swap
    · cases h2
    rename_i hh
    obtain ⟨c, acc₃, hg, h3, y3⟩ := draw_reads h2
    obtain ⟨acc₄, h4, y4⟩ := levels_reads (fun l hl => ht l (.tail _ hl)) (fun e => by omega)
      ⟨full, agree, fun x => by rw [length_rowE, if_neg (by omega)], fun x j hj => rowAt_rowE (by omega) _ x hj,
        fun _ => rfl⟩ h3
    refine ⟨acc₄, h4, ?_⟩
    rw [Reader.levels]
    refine (congrArg _ ?_).mp (y1.bind ((reads_recv (pair_image (quad_onto _) (reads_onto e2 _ _))).bind (y2.bind
      ((reads_need hh.1).bind ((reads_recv (StreamProof.Keeps.surjective (points_uniform e2 5) _)).bind (y3.bind
      ((reads_need (check_surv hg).1).bind ((reads_hint fun t r hr => ⟨_, yields_rows_of _ rowsOf hT.len _ hr,
        ⟨rfl, rfl, rfl⟩, rfl⟩).bind ((reads_climb hT (ht _ (.head _)) c.2.1).bind
        (b₂ := ((levelGrinds (before - lv.k) (lv' :: rest)).map width).sum) ?_)))))))))
    swap
    · convert y4 using 2
      simp only [midState]
      congr 2
      refine sum_congr rfl fun h _ => ?_
      rw [lookup_map rowsOf (mem_distinct.2 ⟨h, rfl⟩), Option.getD_some, sum_congr rfl fun j hj => by
        rw [hT.row _ j (mem_range.1 hj)]]
    · simp [levelGrinds, width]

/-! ## Risk, fresh cells and calls -/

theorem above_pt0 (n k : ℕ) (o : ℕ → E2) : above n k (pt0 fun j : Fin k => o j) = above n k o := funext fun z =>
  congrArg (sb z n * ·) (sum_congr rfl fun j hj => by rw [pt0, dif_pos (mem_range.1 hj)])
theorem final_pt0 (n : ℕ) (G : ℕ → E2) : ∀ (i : ℕ) (st : St E2 5),
    final om0 n (pt0 fun j : Fin (2 ^ n) => G j) i st = final om0 n G i st
  | 0, st => by
    have e (p : ℕ → E2) : ∑ j ∈ range (2 ^ n), eqv n p j * pt0 (fun j : Fin (2 ^ n) => G j) j =
        ∑ j ∈ range (2 ^ n), eqv n p j * G j := sum_congr rfl fun j hj => by rw [pt0, dif_pos (mem_range.1 hj)]
    simp only [final, e]
  | i + 1, st => by simp only [final, final_pt0 n G i]
theorem lastEnd_pt0 (n : ℕ) (lv : Lv) (f st) (Go : (ℕ → E2) × (ℕ → E2)) :
    lastEnd om0 n lv f st (pt0 fun j : Fin (2 ^ n) => Go.1 j, pt0 fun j : Fin lv.k => Go.2 j) = lastEnd om0 n lv f st Go := by
  have e : enc n (pt0 fun j : Fin (2 ^ n) => Go.1 j) = enc n Go.1 := funext fun z =>
    sum_congr rfl fun j hj => by rw [pt0, dif_pos (mem_range.1 hj)]
  funext d
  simp only [lastEnd, St.close, above_pt0, final_pt0, e]
theorem midK_pt0 (n : ℕ) (lv : Lv) (rest f g st) (o : ℕ → E2) :
    midK om0 n lv rest f g st (pt0 fun j : Fin lv.k => o j) = midK om0 n lv rest f g st o := by
  simp only [midK, midGround, midState, St.close, above_pt0]

theorem surv_chal {C : Type} {μ : PMF C} {k : C → Prot S} {R} : ∀ {ks : List ℚ}, SurvBy R ks (.chal C μ k) →
    ks = ks.headD 0 :: ks.tail ∧ ENNReal.ofReal (ks.headD 0) ≤ Pr μ {c | SurvBy R ks.tail (k c)}
  | _ :: _, h => ⟨rfl, h⟩

theorem levels_risk {ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ acc, (fin acc).Risk ε) : ∀ {lvs : List Lv} {i before : ℕ}
    {f rowsOf tab st ks acc}, levelsFit before lvs = true → (∀ δ ∈ ks, 0 ≤ δ ∧ δ ≤ 1) →
    SurvBy ⊤ ks (Iop.levels cm om0 before lvs f st) →
    (levelsPlan key om0 fin i before lvs f rowsOf tab st ks acc).Risk (riskOf (levelGrinds before lvs) ks + ε)
  | [], _, _, _, _, _, _, _, _, _, _, h => h.elim
  | [lv], i, before, f, rowsOf, tab, st, ks, acc, fit, hks, h => by
    obtain ⟨sh, fit⟩ := fit_levels e2 _ _ fit
    simp only [levelSteps, allFit_append, allFit_cons] at fit
    rw [levelsPlan, levelGrinds, riskOf_append, add_assoc]
    have hd : ∀ δ ∈ ks.drop (foldGrinds (lv.k - 1)).length, 0 ≤ δ ∧ δ ≤ 1 := fun δ h => hks δ (List.mem_of_mem_drop h)
    refine walk_risk (add_nonneg (riskOf_nonneg _ _ fun δ h => (hd δ h).2) hε) (fun st acc ⟨Go, hs⟩ => ?_)
      (follows_folds e2 _ st) fit.1.1 (fold_len _) (fun δ h => hks δ (List.mem_of_mem_take h))
      (survBy_bind_inv (fold_len _ ▸ follows_rounds (follows_folds e2 _ st)) h)
    beta_reduce at hs
    rw [← lastEnd_pt0] at hs
    have hex : ∃ a : (Fin (2 ^ (before - lv.k)) → E2) × (Fin lv.k → E2), SurvBy ⊤ (ks.drop (foldGrinds (lv.k - 1)).length)
      (ground lv.gq _ (lastEnd om0 (before - lv.k) lv f st (pt0 a.1, pt0 a.2))) := ⟨(_, _), hs⟩
    rw [dif_pos hex]
    obtain ⟨e, hs⟩ := surv_chal hex.choose_spec
    generalize ks.drop _ = ks at *
    have ht : ∀ δ ∈ ks.tail, 0 ≤ δ ∧ δ ≤ 1 := fun δ h => hd δ (List.mem_of_mem_tail h)
    rw [show riskOf _ ks = riskOf _ (ks.headD 0 :: ks.tail) from congrArg _ e, riskOf, add_assoc]
    exact draw_risk fit.1.2.2.1 (run_law E2 e2 5 _ _ sh.1).2.2.2.2.1 (hd _ (e ▸ .head _)).1 hs
      (add_nonneg (riskOf_nonneg _ _ fun δ h => (ht δ h).2) hε) fun c acc hc => walk_risk hε (fun _ acc _ => hf acc)
        (follows_final e2 om0 _ _ _ _) fit.2 (final_len _) ht (check_surv (check_surv hc).2).2
  | lv :: lv' :: rest, i, before, f, rowsOf, tab, st, ks, acc, fit₀, hks, h => by
    obtain ⟨sh, fit⟩ := fit_levels e2 _ _ fit₀
    simp only [levelSteps, allFit_append, allFit_cons] at fit
    simp only [levelsFit, Bool.and_eq_true] at fit₀
    rw [levelsPlan, levelGrinds, riskOf_append, add_assoc]
    have hd : ∀ δ ∈ ks.drop (foldGrinds (lv.k - 1)).length, 0 ≤ δ ∧ δ ≤ 1 := fun δ h => hks δ (List.mem_of_mem_drop h)
    refine walk_risk (add_nonneg (riskOf_nonneg _ _ fun δ h => (hd δ h).2) hε) (fun st acc ⟨go, hs⟩ => ?_)
      (follows_folds e2 _ st) fit.1.1 (fold_len _) (fun δ h => hks δ (List.mem_of_mem_take h))
      (survBy_bind_inv (fold_len _ ▸ follows_rounds (follows_folds e2 _ st)) h)
    let K := ks.drop (foldGrinds (lv.k - 1)).length
    beta_reduce at hs
    rw [← midK_pt0] at hs
    have hex : ∃ a : (ℕ → ℕ → E2) × (Fin lv.k → E2), SurvBy ⊤ (ks.drop (foldGrinds (lv.k - 1)).length)
      (midK om0 (before - lv.k) lv (lv' :: rest) f a.1 st (pt0 a.2)) := ⟨(_, _), hs⟩
    rw [dif_pos hex]
    obtain ⟨e, hs⟩ := surv_chal hex.choose_spec
    have ht : ∀ δ ∈ K.tail, 0 ≤ δ ∧ δ ≤ 1 := fun δ h => hd δ (List.mem_of_mem_tail h)
    have ht' : ∀ δ ∈ K.tail.tail, 0 ≤ δ ∧ δ ≤ 1 := fun δ h => ht δ (List.mem_of_mem_tail h)
    rw [congrArg (riskOf _) e, riskOf, add_assoc]
    refine tree_risk fun tab' => draw_risk fit.1.2.2.1 (points_uniform e2 5) (hd _ (e ▸ .head _)).1 hs
      (add_nonneg (riskOf_nonneg _ _ fun δ h => (ht δ h).2) hε) fun pt acc hc => ?_
    split
    swap
    · rename_i hn; exact (hn (check_surv hc)).elim
    rename_i hh
    obtain ⟨e', hs'⟩ := surv_chal hh.2.choose_spec
    rw [congrArg (riskOf _) e', riskOf, add_assoc]
    exact draw_risk fit.1.2.2.2.2.1 (run_law E2 e2 5 _ _ sh.1).2.2.2.2.2.1 (ht _ (e' ▸ .head _)).1 hs'
      (add_nonneg (riskOf_nonneg _ _ fun δ h => (ht' δ h).2) hε) fun c acc hc =>
        levels_risk hε hf fit₀.2 ht' (check_surv hc).2

theorem levels_tidy (hf : ∀ acc τ, Tidy key (fin acc) acc.link τ 0 0 0) : ∀ {lvs : List Lv} {i before : ℕ}
    {f rowsOf tab st ks acc}, Shallow before lvs → i + lvs.length < 241 → (∀ g ∈ levelGrinds before lvs, width g ≤ 64) →
    Tidy key (levelsPlan key om0 fin i before lvs f rowsOf tab st ks acc) acc.link (i + 1)
      (rounds (levelSteps e2 5 before lvs)) (msgWords (levelSteps e2 5 before lvs))
      (triesAll (levelGrinds before lvs) + treeCalls before lvs)
  | [], _, _, _, _, _, _, _, _, _, _, _ => tidy_done
  | [lv], i, before, f, rowsOf, tab, st, ks, acc, _, _, hw => by
    simp only [levelGrinds, List.forall_mem_append, List.forall_mem_cons] at hw
    rw [levelsPlan]
    let F := (List.range (before - lv.k)).flatMap fun _ => WordReading.round e2 (two e2)
    let d := (WordReading.map (list e2 (2 ^ (before - lv.k))) pt0).pair (WordReading.map (reads e2 lv.k) pt0)
    refine (walk_tidy (R := rounds F + 0 + 1) (B := d.w + (msgWords F + 0))
      (c := triesOf lv.gq + (triesAll (List.replicate (before - lv.k) (powG 2)) + 0)) (fun st acc => ?_)
      (follows_folds e2 _ st) hw.1).mono ?_ ?_ ?_
    · split
      · refine Tidy.sent (d := d) (draw_tidy hw.2.1 fun c acc => ?_)
        exact walk_tidy (acc := (acc.hinted _).hinted _) (fun _ acc => hf acc _) (follows_final e2 om0 _ _ _ _) hw.2.2
      · exact tidy_done
    · simp only [levelSteps, rounds_append, rounds, F]; omega
    · simp only [levelSteps, msgWords_append, msgWords, F, d]; omega
    · simp only [levelGrinds, triesAll, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega
  | lv :: lv' :: rest, i, before, f, rowsOf, tab, st, ks, acc, sh, hi, hw => by
    simp only [levelGrinds, List.forall_mem_append, List.forall_mem_cons] at hw
    simp only [List.length_cons] at hi
    rw [levelsPlan]
    let F := levelSteps e2 5 (before - lv.k) (lv' :: rest)
    refine (walk_tidy (R := rounds F + 1 + 1) (B := (quad.pair (reads e2 lv.k)).w + ((Decode.points e2 5).w + msgWords F))
      (c := 2 ^ (before - lv.k - lv'.k + lv'.rate + 1) + (triesOf 0 + (triesOf lv.gq +
        (triesAll (levelGrinds (before - lv.k) (lv' :: rest)) + treeCalls (before - lv.k) (lv' :: rest)))))
      (fun st acc => ?_) (follows_folds e2 _ st) hw.1).mono ?_ ?_ ?_
    · split
      · refine tree_tidy sh.2.1 (by omega) fun tab' => Tidy.sent (d := quad.pair (reads e2 lv.k))
          (draw_tidy hw.2.1 fun pt acc => ?_)
        split
        · refine Tidy.sent (d := Decode.points e2 5) (draw_tidy hw.2.2.1 fun c acc => ?_)
          exact levels_tidy hf (acc := (acc.hinted _).hinted _) sh.2 (by simp only [List.length_cons]; omega) hw.2.2.2
        · exact tidy_done
      · exact tidy_done
    · simp only [levelSteps, rounds_append, rounds, F]; omega
    · simp only [levelSteps, msgWords_append, msgWords, WordReading.map, F]; omega
    · simp only [levelGrinds, treeCalls, triesAll, List.map_append, List.sum_append, List.map_cons, List.sum_cons]; omega

end Aggregate.Hashed.OnVr
