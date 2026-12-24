import Refine.Yedoma.Proof.Keygen.Lasting
/-! # Step 3 of key generation returns, with its values -/
namespace Refine.Yedoma.Keygen
open Aeneas Aeneas.Std Rust yedoma Deal Builder
open _root_.seed_engine.program (Wire Public Ring)
open _root_.ExactSeeds.Lines (Bit bit num fold foldQ)

theorem num_congr {c : ℕ} {f g : ℕ → Bit} (h : ∀ i < c, f i = g i) : num c f = num c g := by
  unfold num
  exact Finset.sum_congr rfl fun i m => by rw [h i (Finset.mem_range.1 m)]
theorem turn_congr {α : Type} {size n e : ℕ} {x y : ℕ → α} (h : ∀ l < n, x l = y l) : ∀ l < n, Code.turn size n e x l = Code.turn size n e y l :=
  fun l hl => h _ (Nat.mod_lt _ (by omega))
theorem row_congr {R : Type} [CommRing R] {k : Code} {n : ℕ} {x y : ℕ → ℕ → R} (h : ∀ w < k.words, ∀ l < n, x w l = y w l) :
    ∀ l < n, k.row n x l = k.row n y l := by
  intro l hl
  cases k with
  | leaders f =>
    simp only [Code.row, Finset.sum_apply]
    exact Finset.sum_congr rfl fun w m => h w (Finset.mem_range.1 m) l hl
  | circulant c =>
    have fold : ∀ (fs : List (ℕ × Bool)) (a b : ℕ → R), (∀ l < n, a l = b l) → ∀ l < n,
        fs.foldl (fun u e => if e.2 then u - Code.turn c.size n e.1 u else u + Code.turn c.size n e.1 u) a l =
        fs.foldl (fun u e => if e.2 then u - Code.turn c.size n e.1 u else u + Code.turn c.size n e.1 u) b l := by
      intro fs
      induction fs with
      | nil => exact fun _ _ h => h
      | cons e fs ih =>
        intro a b hab
        refine ih _ _ fun l hl => ?_
        dsimp only
        split <;> simp [hab l hl, turn_congr hab l hl]
    simp only [Code.row, Pi.add_apply]
    rw [h 0 (by simp [Code.words]) l hl]
    refine congrArg _ (turn_congr (fold _ _ _ fun l hl => ?_) l hl)
    simp only [Pi.add_apply]
    rw [h 1 (by simp [Code.words]; omega) l hl]
    cases e : c.third with
    | none => rfl
    | some r => exact congrArg _ (turn_congr (h 2 (by simp [Code.words, e])) l hl)
theorem mapM_pure {σ α β : Type} {g : α → Does σ β} {f : α → β} : ∀ {l : List α}, (∀ a ∈ l, g a = pure (f a)) → l.mapM g = pure (l.map f)
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a (by simp), mapM_pure fun b m => h b (by simp [m])]; simp
theorem entry_eq {σ α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : (entry l i : Does σ α) = pure l[i]! := by
  funext s; simp [entry, h]
/-- Lane l of m runs of c lanes lies in run l / c. -/
theorem joined_runs {W : Type} (v : W → ℕ → Bit) (c : ℕ) : ∀ (ws : List W) (l : ℕ) (h : l / c < ws.length), 0 < c →
    joined v (ws.map fun w => (w, 0, c)) l = v ws[l / c] (l % c)
  | [], _, h, _ => by simp at h
  | w :: ws, l, h, hc => by
    by_cases k : l < c
    · simp [joined, k, Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k]
    · have e : l / c = (l - c) / c + 1 := by rw [← Nat.add_div_right _ hc]; congr 1; omega
      have e' : l % c = (l - c) % c := by rw [← Nat.add_mod_right (l - c)]; congr 1; omega
      simp only [List.map_cons, joined, k, if_false]
      rw [joined_runs v c ws (l - c) (by simp at h; omega) hc]
      simp [e, e']

variable [X : Engine] {E : Sight} {V : Values} {u : Built} {D : Dealing}
theorem line_eq {L : Lines} {words : List (List Wire)} (hw : words.length = D.code.words)
    (h : ∀ w < words.length, ∀ d < width L.long, ∀ l < L.count,
      (reading E V).row words[w]! l d = joined V.bit (L.words[w]!.filterMap (D.part d)) l) {l} (hl : l < L.count) :
    (reading E V).line D.code L.count (width L.long) words l = line D L V l := by
  unfold Reading.line line
  rw [row_congr (fun w m i hi => ?_) l hl]
  refine congrArg _ (num_congr fun d hd => ?_)
  rw [← h w (by omega) d hd i hi, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl

/-- The sum that the digit circuit folds in lane l. -/
def total (D : Dealing) (x : First) (V : Values) (l : ℕ) : ℕ :=
  line D x.short V l + num 4 fun j => foldQ (bit (line D x.long V (l % x.long.count))) (4 * (l / x.long.count) + j)
/-- What step 3 gives in a slot. -/
def Folds (E : Sight) (V : Values) (D : Dealing) (x : First) (y : List Wire × List Public) (u : Built) : Prop :=
  (reading E V).All u x.short.count 6 y.1 ∧ (reading E V).AllShown u x.short.count 4 y.2 ∧ (reading E V).Each u x.short.count fun l =>
    line D x.long V (l % x.long.count) / 2 ^ 23 ≤ 126 ∧ total D x V l / 2 ^ 10 ≤ 19 ∧
      (∀ i < 6, (reading E V).row y.1 l i = bit (fold 10 3 (total D x V l)) i) ∧
      ∀ i < 4, (reading E V).shownRow y.2 l i = bit (fold 10 3 (total D x V l)) (6 + i)
theorem Folds.later {x y k t u'} (h : Folds E V D x y u) (l : (reading E V).Later k t u u') : Folds E V D x y u' :=
  ⟨⟨h.1.1, fun w m => l.has (h.1.2 w m)⟩, ⟨h.2.1.1, fun w m => l.shows (h.2.1.2 w m)⟩, l.each h.2.2⟩

theorem folds_gives (B : Builds E) (C : Clear gates (reading E V)) (hB : DealBuilt) (hL : LinesHold) {x : First} (hD : Dealt D u.net)
    (h0 : Opened D u.net false 1) (h1 : Opened D u.net true 4) (hx : x.Laid D u.net) (hc : x.long.count ≤ 640) :
    (reading E V).Gives 7510000 u (folds D x) (Folds E V D x) := by
  obtain ⟨c1, c2, lg, sh, cnt⟩ := hx.lines
  have op : ∀ {n} (_ : u.net.Within n) (b : Bool), ∃ r, Opened D n b r := fun w b => by
    cases b
    exacts [⟨_, h0.within w⟩, ⟨_, h1.within w⟩]
  have w23 : width x.long.long = 23 := by simp [width, lg]
  have w10 : width x.short.long = 10 := by simp [width, sh]
  have lt := c2.2.2.1
  unfold folds
  refine seq C 7500000 (((hB E V B u).2 D hD).2.2 x.long c1 fun _ _ _ _ => op (.refl _) _) (by omega) ?_
  rintro ws u1 l1 ⟨a1, v1⟩
  refine seq C 5500000 (((hL _ _ _ _ _ C u1 x.long.count).2.1 _ ws (w23 ▸ a1)).2.2) (by omega) ?_
  rintro bits u2 l2 ⟨⟨b1, b2⟩, v2⟩
  refine needs C (by omega) ?_
  refine seq C 5499500 (C.mapM (k := 64) (fun b w u' => (reading E V).Is u' w x.short.count fun l =>
    (reading E V).row bits (l % x.long.count) (4 * (l / x.long.count) + b)) (fun _ _ _ _ _ l h => l.is h) ?_) (by simp) ?_
  · intro b hb u3 l3
    simp only [List.length_range] at hb
    have g : ∀ i < 5, 4 * i + b < bits.length := fun i hi => by omega
    rw [List.getElem_range, mapM_pure (f := fun i => (bits[4 * i + b]!, 0, x.long.count)) fun i m => by
      rw [entry_eq (g i (List.mem_range.1 m))]; simp, pure_bind]
    have e : (((List.range 5).map fun i => (bits[4 * i + b]!, 0, x.long.count)).map (·.2.2)).sum = x.short.count := by
      simp [List.range_succ]; omega
    refine (C.concat u3 _ (by simp; decide) (by rw [e]; exact lt) ?_).imp fun w u4 l4 h => ?_
    · simp only [List.forall_mem_map, List.mem_range]
      intro i hi
      refine ⟨_, l3.has (b2 _ ?_), by simp⟩
      rw [getElem!_pos bits (4 * i + b) (g i hi)]
      exact List.getElem_mem _
    · rw [e] at h
      refine ⟨h.1, fun a l hl => ?_⟩
      have d : l / x.long.count < 5 := Nat.div_lt_of_lt_mul (by omega)
      have := joined_runs V.bit x.long.count ((List.range 5).map fun i => bits[4 * i + b]!) l (by simpa using d) (by omega)
      rw [List.map_map] at this
      refine (h.2 a l hl).trans (this.trans ?_)
      simp [Reading.row, g _ d, reading]
  rintro four u3 l3 ⟨f1, f2⟩
  simp only [List.length_range] at f1
  have w3 := (within_of l1).trans ((within_of l2).trans (within_of l3))
  have k3 := (calls_of l1).trans ((calls_of l2).trans (calls_of l3))
  refine seq C 5491200 (((hB E V B u3).2 D (hD.within w3 k3)).2.2 x.short c2 fun _ _ _ _ => op w3 _) (by omega) ?_
  rintro ws' u4 l4 ⟨a4, v4⟩
  have := ((hL _ _ _ _ _ C u4 x.short.count).2.2 _ ws' (w10 ▸ a4)).1 four (by omega) fun w m => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact l4.has (f2 i hi).1
  rw [if_neg (by rintro rfl; simp at f1), f1] at this
  refine (this.more (by omega)).imp fun y u5 l5 ⟨y1, y2, y3⟩ => ⟨y1, y2, fun g l hl => ?_⟩
  have g4 := l5.agrees g
  have g3 := l4.agrees g4
  have g2 := l3.agrees g3
  have g1 := l2.agrees g2
  have pos : 0 < x.long.count := by omega
  have m := Nat.mod_lt l pos
  have d : l / x.long.count < 5 := Nat.div_lt_of_lt_mul (by omega)
  have e1 := line_eq (E := E) a1.2.2.1 (fun w hw d hd => v1 w hw d hd g1) m
  have e2 := line_eq (E := E) a4.2.2.1 (fun w hw d hd => v4 w hw d hd g4) hl
  rw [w23] at e1
  rw [w10] at e2
  obtain ⟨z1, z2⟩ := v2 g2 _ m
  have e3 : num 4 ((reading E V).row four l) = num 4 fun j => foldQ (bit (line D x.long V (l % x.long.count))) (4 * (l / x.long.count) + j) :=
    num_congr fun j hj => by
      rw [← e1, ← z2 _ (by omega)]
      refine .trans ?_ ((f2 j (by omega)).2 g3 l hl)
      simp [Reading.row, List.getElem?_eq_getElem (show j < four.length by omega)]
  have := y3 g l hl
  simp only [e2, e3] at this
  exact ⟨e1 ▸ z1, this⟩

end Refine.Yedoma.Keygen
