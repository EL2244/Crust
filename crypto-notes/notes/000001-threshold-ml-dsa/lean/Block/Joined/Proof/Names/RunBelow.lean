import Block.Joined.Layout.Rounds
/-! # Formulas read only what was opened in earlier rounds: signs, numbers and comparisons -/
open Common Moulin Moulin.Proof
noncomputable section
namespace Block.Joined.Names
open Classical Finset Function Block.Joined.Layout Shared.Games
open MoulinUnaided.Box hiding whole slots plain

def rank (k : Kind) : Name → ℕ | .mask m => m.round k | _ => 0
abbrev _root_.Block.Joined.Layout.View.re (V : View) (s : Lab → Fp) : View := { V with sh := s }
structure Near (n : ℕ) (V : View) (s : Lab → Fp) (φ φ' : Lin →ₗ[Fp] Fp) : Prop where
  sh : ∀ x, x.round V.k < n → V.sh x = s x
  one : φ 1 = φ' 1
  name : ∀ x, rank V.k x < n → φ (atom (.cell x)) = φ' (atom (.cell x))
  prod : ∀ p : Layout.Pr, (∀ x, p ≠ .sign x) → rank V.k (p.sides V.k).1 < n → rank V.k (p.sides V.k).2 < n → φ (prod p) = φ' (prod p)
variable {φ φ' : Lin →ₗ[Fp] Fp} {m : ℕ}

theorem rel_nth {v v' : Fin m → Lin} (h : ∀ j, φ (v j) = φ' (v' j)) (i : ℕ) : φ (nth v i) = φ' (nth v' i) := by
  unfold nth; split_ifs; exacts [h _, (map_zero φ).trans (map_zero φ').symm]
theorem rel_ntt {a a' : Fin 256 → Lin} (h : ∀ j, φ (a j) = φ' (a' j)) (k) : φ (ntt a k) = φ' (ntt a' k) := by
  simp only [ntt, map_sum, map_smul, h]
theorem rel_intt {a a' : Fin 256 → Lin} (h : ∀ j, φ (a j) = φ' (a' j)) (k) : φ (intt a k) = φ' (intt a' k) := by
  simp only [intt, map_sum, map_smul, h]
theorem rel_ntts {v v' : Vec m Lin} (h : ∀ j, φ (v j) = φ' (v' j)) (c) : φ (ntts v c) = φ' (ntts v' c) :=
  rel_ntt (fun _ => h _) _
theorem rel_whole {x x' : Both Lin} (h1 : ∀ j, φ (x.1 j) = φ' (x'.1 j)) (h2 : ∀ j, φ (x.2 j) = φ' (x'.2 j)) (c) :
    φ (whole x c) = φ' (whole x' c) := by
  unfold whole; split_ifs; exacts [rel_nth h1 _, rel_nth h2 _]
theorem rel_paired (a b : Fp) {p p' : ℕ → Lin} (h : ∀ c < 2816, φ (p c) = φ' (p' c)) (k) :
    φ (Layout.paired a b p k) = φ' (Layout.paired a b p' k) := by
  have h1 (c : Fin (5 * 256)) := h c (by omega)
  have h2 (c : Fin (6 * 256)) := h (1280 + c) (by omega)
  simp only [Layout.paired, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, poly, map_add, map_smul, map_sum, h1, h2]
theorem rel_at {v v' : KeyVec Lin} (h : ∀ b a, φ (v b a) = φ' (v' b a)) (i) : φ (v.at i) = φ' (v'.at i) := by
  unfold KeyVec.«at» nth; split_ifs; exacts [h _ _, (map_zero φ).trans (map_zero φ').symm]
theorem rel_val {g} {x x' : Num g Lin} (h : ∀ p, φ (x.bit p) = φ' (x'.bit p)) : φ x.val = φ' x'.val := by
  simp only [Num.val, map_sum, map_smul, h]
theorem rel_segment {g} {x x' : Num g Lin} (h1 : φ 1 = φ' 1) (h : ∀ p, φ (x.bit p) = φ' (x'.bit p))
    (h' : ∀ i, φ (x.pair i) = φ' (x'.pair i)) (k i) : Prod.map φ φ (x.segment k i) = Prod.map φ' φ' (x'.segment k i) := by
  have e (d : Fin 4) : φ (![1 - x.bit (i, 1) - x.bit (i, 0) + x.pair i, x.bit (i, 0) - x.pair i, x.bit (i, 1) - x.pair i, x.pair i] d) =
      φ' (![1 - x'.bit (i, 1) - x'.bit (i, 0) + x'.pair i, x'.bit (i, 0) - x'.pair i, x'.bit (i, 1) - x'.pair i, x'.pair i] d) := by
    fin_cases d <;> simp [h1, h, h']
  exact Prod.ext (by simp only [Num.segment, Prod.map_fst, map_sum, e]) (e _)
theorem rel_given {x x' : Num 22 Lin} (h1 : φ 1 = φ' 1) (h : ∀ p, φ (x.bit p) = φ' (x'.bit p))
    (h' : ∀ i, φ (x.pair i) = φ' (x'.pair i)) (T) : φ (Layout.given x T) = φ' (Layout.given x' T) := by
  unfold Layout.given
  split_ifs
  exacts [h1, h' _, h' _, h' _, by simp only [map_sum, h]]

variable {n : ℕ} {V : View} {s : Lab → Fp} (h : Near n V s φ φ')
include h
theorem Near.cell {x : Mask} (hx : x.round V.k < n) : φ (Layout.cell x) = φ' (Layout.cell x) := h.name (.mask x) hx
theorem Near.tie {x : Mask} (hx : x.round V.k < n) : V.tie x = (V.re s).tie x := h.sh (.tie x) hx
theorem Near.sign (hn : 0 < n) (x : Sign) : φ (V.sign x) = φ' ((V.re s).sign x) := by
  simp only [View.sign, map_smul, h.name (.sign x) hn]
theorem Near.bit (hn : 0 < n) (x : Sign) : φ (V.bit x) = φ' ((V.re s).bit x) := by
  simp only [View.bit, map_smul, map_add, h.one, h.sign hn]
theorem Near.square {β : Blind} (hβ : (Mask.blind β).round V.k < n) : φ (V.square β) = φ' ((V.re s).square β) := by
  simp only [View.square, map_smul, map_add, h.one, h.cell hβ, h.tie hβ, h.prod (.blind β) nofun hβ hβ]
theorem Near.both {β : Blind} (hβ : (Mask.blind β).round V.k < n) {x x' y y' : Lin} (hx : φ x = φ' x') (hy : φ y = φ' y') :
    φ (V.both β x y) = φ' ((V.re s).both β x' y') := by
  simp only [View.both, map_smul, map_sub, h.square hβ, hx, hy]
theorem Near.twins {r r' : Mask} {p : Layout.Pr} (hr : r.round V.k < n) (hr' : r'.round V.k < n)
    (hp : p.sides V.k = (.mask r, .mask r')) : φ (V.twins r r' p) = φ' ((V.re s).twins r r' p) := by
  simp only [View.twins, map_smul, map_add, h.one, h.cell hr, h.cell hr', h.tie hr, h.tie hr',
    h.prod p (by rintro x rfl; cases hp) (by rw [hp]; exact hr) (by rw [hp]; exact hr')]
theorem Near.alpha (hn : 0 < n) (r l) : φ (Layout.alpha r l) = φ' (Layout.alpha r l) := h.cell (x := .key r r.first l) hn
theorem Near.rowProd (hn : 4 < n) {r : RowId} (l) {i : Fin r.size} (hi : (Mask.mask r i).round V.k < n) :
    φ (V.rowProd r l i) = φ' ((V.re s).rowProd r l i) := by
  have hk : (Mask.key r (V.k.place i) l).round V.k < n := by simp only [Mask.round]; split_ifs <;> omega
  simp only [View.rowProd, map_smul, map_add, h.cell hi, h.tie hk, h.prod (.row r l i) nofun hk hi]
theorem Near.numBit (hn : 0 < n) (x : NumId) (p) : φ ((V.num x).bit p) = φ' (((V.re s).num x).bit p) := h.bit hn _
theorem Near.numPair (hn : 4 < n) (x : NumId) (i) : φ ((V.num x).pair i) = φ' (((V.re s).num x).pair i) :=
  h.both (β := .pair x i) hn (h.bit (by omega) _) (h.bit (by omega) _)
theorem Near.goods (hn : 10 < n) : V.goods = (V.re s).goods := by
  simp only [View.goods, h.sh (.good _) hn]
theorem Near.taken (hn : 10 < n) (i) : V.taken i = (V.re s).taken i := by
  simp only [View.taken, takenBy, h.sh (.good _) hn]

theorem Near.start (c : Cmp) (hn : c.at.1 ≤ n) :
    (V.start c).map (Prod.map φ φ) = ((V.re s).start c).map (Prod.map φ' φ') := by
  have e (hn : 5 ≤ n) (x : NumId) (k i) := rel_segment h.one (h.numBit (by omega) x) (h.numPair hn x) k i
  rcases c with ⟨i, j⟩ | c | ⟨x, t⟩ <;> simp only [View.start, List.map_map]
  · exact List.map_congr_left fun _ _ => e hn (.U ..) _ _
  · exact List.map_congr_left fun _ _ => e (by cases c <;> exact hn) (.cand _) _ _
  · have hn : 12 ≤ n := hn
    rw [View.chosen, View.chosen, ← h.goods (by omega), h.sh (.o x) hn]
    exact List.map_congr_left fun _ _ => e (by omega) (.cand _) _ _
theorem Near.round (c : Cmp) (r : Fin 5) (hn : c.at.1 + r < n) : ∀ j l l', l.map (Prod.map φ φ) = l'.map (Prod.map φ' φ') →
    (V.round c r j l).map (Prod.map φ φ) = ((V.re s).round c r j l').map (Prod.map φ' φ')
  | _, [], [], e | _, [_], [_], e => e
  | _, [], _ :: _, e | _, _ :: _, [], e | _, [_], _ :: _ :: _, e | _, _ :: _ :: _, [_], e => by simp at e
  | j, x :: y :: l, x' :: y' :: l', e => by
    simp only [List.map_cons, List.cons.injEq, Prod.ext_iff, Prod.map_fst, Prod.map_snd] at e
    obtain ⟨⟨a, b⟩, ⟨c', d⟩, e⟩ := e
    have hl : l = [] ↔ l' = [] := by rw [← List.map_eq_nil_iff (f := Prod.map φ φ), e, List.map_eq_nil_iff]
    rw [View.round, View.round, List.map_cons, List.map_cons, Near.round c r hn (j + 1) l l' e]
    refine congrArg (· :: _) (Prod.ext ?_ ?_)
    · simp only [Prod.map_fst, map_add, a, h.both (β := .round c r _ 0) hn b c']
    · simp only [Prod.map_snd, hl]
      split_ifs
      exacts [(map_zero φ).trans (map_zero φ').symm, h.both (β := .round c r _ 1) hn b d]
theorem Near.segs (c : Cmp) : ∀ r ≤ 5, c.at.1 + r ≤ n →
    (V.segs c r).map (Prod.map φ φ) = ((V.re s).segs c r).map (Prod.map φ' φ')
  | 0, _, hn => h.start c hn
  | r + 1, hr, hn => h.round c _ (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hr]; omega) 0 _ _ (Near.segs c r (by omega) (by omega))
omit h in
theorem rel_getD {l l' : List (Lin × Lin)} (e : l.map (Prod.map φ φ) = l'.map (Prod.map φ' φ')) (i : ℕ) :
    φ (l.getD i 0).1 = φ' (l'.getD i 0).1 ∧ φ (l.getD i 0).2 = φ' (l'.getD i 0).2 := by
  have e' := congrArg (·[i]?) e
  simp only [List.getElem?_map] at e'
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases h1 : l[i]? <;> cases h2 : l'[i]? <;> simp_all [Prod.ext_iff]
theorem Near.less (c : Cmp) (hn : c.at.1 + 5 ≤ n) : φ (V.less c) = φ' ((V.re s).less c) := by
  have := (rel_getD (h.segs c 5 le_rfl hn) 0).1
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, ← List.head?_eq_getElem?,
    ← List.headD_eq_head?_getD, ← List.headD_eq_head?_getD] at this

omit h in
theorem sets_step (V : View) (i c n T) : V.sets i c (n + 1) T = (joinOf T).elim (V.sets i c 0 T)
    fun j => V.both (.join i c T) (V.sets i c n (T ∩ j.1)) (V.sets i c n (T ∩ j.2)) := by conv_lhs => rw [View.sets]
theorem Near.sets0 (hn : 4 < n) (i c T) : φ (V.sets i c 0 T) = φ' ((V.re s).sets i c 0 T) := by
  rw [View.sets, View.sets]
  exact rel_given h.one (h.numBit (by omega) (.cand _)) (h.numPair hn (.cand _)) T
theorem Near.sets1 (hn : 4 < n) (i c) {T} (hT : (joinOf T).isSome → (Mask.blind (.join i c T)).round V.k < n) :
    φ (V.sets i c 1 T) = φ' ((V.re s).sets i c 1 T) := by
  rw [sets_step V i c 0, sets_step (V.re s) i c 0]
  cases e : joinOf T with
  | none => exact h.sets0 hn i c T
  | some j => exact h.both (hT (by rw [e]; rfl)) (h.sets0 hn i c _) (h.sets0 hn i c _)
theorem Near.hot (hn : 6 < n) (i c j) : φ (V.hot i c j) = φ' ((V.re s).hot i c j) := by
  have f (T) : (Mask.blind (.join i c T)).round V.k < n := by simp only [Mask.round]; split_ifs <;> omega
  have e (T) : φ (V.sets i c 2 T) = φ' ((V.re s).sets i c 2 T) := by
    rw [sets_step V i c 1, sets_step (V.re s) i c 1]
    cases joinOf T with
    | none => exact h.sets0 (by omega) i c T
    | some j => exact h.both (f T) (h.sets1 (by omega) i c fun _ => f _) (h.sets1 (by omega) i c fun _ => f _)
  simp only [View.hot, map_sum, map_smul, e]
end Block.Joined.Names
