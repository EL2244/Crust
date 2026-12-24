import Ml87.Glaze.SmallPool.Proof.Fits
-- At the constants of ML-DSA-87.
/-! # Lemma S3 (b): the redraw gives independent coins, and each link gives its mask -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Cell Results Setup Account Secrets Heard Var Task Sh share part prior)
open MoulinUnaided.Engine (Consistent honestPart)
open Glaze.Game.OnEngine (solve_once given_map push_unif)
variable (r : Request) (x : Shape) (cells : Fin 192 → Cell → Fp)

abbrev rt (k i : ℕ) : Fp := root (uncurry cells (x.product r k (source i) (source i)))
/-- The bits of coin `k` on the values `y`. -/
def bits (y : Spot → Fp) (k i : ℕ) : Bool := y (x.spot r k (source i)) = rt r x cells k i
def freeOf (z : ℕ → Bool) : Free r.n r.w := (fun i => z i, fun e => z (r.n + e))
def bitOf (f : Free r.n r.w) (i : ℕ) : Bool := if h : i < r.n then f.1 ⟨i, h⟩ else if h : i - r.n < 6 + r.w.toNat then f.2 ⟨_, h⟩ else false
/-- The part of the link at place `k` that its mask hides. -/
def linked (u : List (List Fp)) (lam : List Fp) (k : ℕ) : Form := ∑ p ∈ range 4, lam.getD (4 * p + k % 4) 0 • (x.atoms r cells u (k / 4 * 4 + p)).E r x
abbrev val (G : Setup) (y : Spot → Fp) := ev (((onSquares r x).layout True G).exact y)
/-- The squares, the openings and the links are true on `y`. -/
def Right (G : Setup) (u : List (List Fp)) (lam vals : List Fp) (y : Spot → Fp) : Prop :=
  (∀ k < r.A, ∀ i < sources r.n r.w, y (x.spot r k (source i)) * y (x.spot r k (source i)) = rt r x cells k i ^ 2) ∧
  (∀ k < r.A, ((x.atoms r cells u k).map (val r x G y)).Opened r x) ∧ ∀ k < r.A, vals.getD k 0 = val r x G y (linked r x cells u lam k) - y (x.spot r k plain)
variable {r x cells}
theorem freeOf_iff {z : ℕ → Bool} {f : Free r.n r.w} : freeOf r z = f ↔ ∀ i < sources r.n r.w, z i = bitOf r f i := by
  refine ⟨?_, fun h => Prod.ext (funext fun i => ?_) (funext fun e => ?_)⟩
  · rintro rfl i hi
    unfold bitOf sources at *
    split_ifs with a b
    exacts [rfl, congrArg z (by simp only; omega), by omega]
  · exact (h i (by unfold sources; omega)).trans (dif_pos i.2)
  · refine (h _ (by unfold sources; omega)).trans ((dif_neg (by omega)).trans ((dif_pos (by omega)).trans (congrArg _ (Fin.ext (by simp)))))
theorem takeWhile_ofFn (z : ℕ → Bool) (n : ℕ) : ((List.ofFn fun i : Fin n => z i).takeWhile id).length = ((List.range n).takeWhile z).length := by
  rw [List.ofFn_eq_map, show (List.finRange n).map (fun i : Fin n => z i) = ((List.finRange n).map Fin.val).map z by rw [List.map_map]; rfl, List.map_coe_finRange_eq_range,
    List.takeWhile_map, List.length_map]; rfl
theorem coin_eq {far : ℤ} (hf : r.far = far) (z : ℕ → Bool) : toScore (coin r z) = coinOf r.n far r.w (freeOf r z) := by
  simp only [coin, coinOf, freeOf, takeWhile_ofFn, hf, comb, ln2]
  rw [← Fin.sum_univ_eq_sum_range fun e => if z (r.n + e) then 2 ^ e else 0]
  split_ifs <;> simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, map_ofNat] <;> push_cast <;> rfl
theorem val_x (G : Setup) (y u k a) : val r x G y ((x.atoms r cells u k).x a) = y (x.spot r k a) := ev_one ..
theorem val_xx (ok : x.Accepted r) (G : Setup) (y u) {k a b} (hk : k < r.A) (h : Paired r x a b) : val r x G y ((x.atoms r cells u k).xx a b) = y (x.spot r k a) * y (x.spot r k b) :=
  (ev_one ..).trans ((product_exact ok G hk h).2 y)
/-- On true values coin `k` is the coin of its bits. -/
theorem coin_true {far : ℤ} (hf : r.far = far) (G : Setup) {u lam vals y} (ok : x.Accepted r) (roots : ∀ k < r.A, ∀ i < sources r.n r.w, rt r x cells k i ≠ 0)
    (tr : Right r x cells G u lam vals y) {k} (hk : k < r.A) : toScore (val r x G y ((x.atoms r cells u k).E r x)) = coinOf r.n far r.w (freeOf r (bits r x cells y k)) := by
  rw [← coin_eq hf, map_E _ (ev_const _), values r x _ (bits r x cells y k) ok.2.1 ok.2.2.1 ok.2.2.2.1 (fun a b h => ?_) (fun i hi => ?_) (tr.2.1 k hk)]
  · exact (val_xx ok G y u hk h.paired).trans (congrArg₂ _ (val_x ..).symm (val_x ..).symm)
  · exact (congrArg (_ * ·) (val_x ..)).trans (sign_val (roots k hk i hi) (tr.1 k hk i hi))
theorem opened_iff {v : Atoms Fp} : v.Opened r x ↔ ∀ s < depth r.n x, ∀ j < (gates r.n r.w x (s + 1)).length,
    v.x (mask (served r.n r.w x s + j)) = ((gates r.n r.w x (s + 1)).getD j .join).sum r (v.wires r x s) 1 - v.t s j := by
  refine forall₂_congr fun s _ => ⟨fun h j hj => ?_, fun h => List.ext_getElem? fun j => ?_⟩
  · have := congrArg (·[j]?) h
    simp only [opens_getElem?, List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at this
    rw [List.getD_eq_getElem _ _ hj, ← this, sub_sub_cancel]
  · by_cases hj : j < (gates r.n r.w x (s + 1)).length
    · rw [opens_getElem?, List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem hj, Option.map_some, Option.map_some, h j hj, List.getD_eq_getElem _ _ hj, sub_sub_cancel]
    · rw [List.getElem?_eq_none (by rw [length_opens]; omega), List.getElem?_eq_none (by simpa using hj)]
/-- The bits of a uniform solution are uniform. -/
theorem free_unif (G : Setup) (ok : x.Accepted r) (u : List (List Fp)) (lam vals : List Fp) (h : ∀ k < r.A, ∀ i < sources r.n r.w, rt r x cells k i ≠ 0) :
    (given (Common.unif _) (Right r x cells G u lam vals)).map (fun y (k : Fin r.A) => freeOf r (bits r x cells y k)) = Common.unif _ := by
  let ι := {p : Fin r.A × Value // Has r.n r.w x p.2}
  let pl (p : ι) := x.spot r p.1.1 p.1.2
  have : ∀ m, ∃ y : ℕ × ℕ, m < masks r.n r.w x → y.1 < depth r.n x ∧ y.2 < (gates r.n r.w x (y.1 + 1)).length ∧ m = served r.n r.w x y.1 + y.2 := fun m => by
    by_cases c : m < masks r.n r.w x
    · obtain ⟨s, a, j, b⟩ := exists_round c; exact ⟨(s, j), fun _ => ⟨a, b⟩⟩
    · exact ⟨0, fun q => absurd q c⟩
  choose turn hat using this
  let rank : Value → ℕ | source _ => 0 | mask m => (turn m).1 + 1 | plain => depth r.n x + 1
  refine push_unif (Set.range pl) _ _ fun z y => ?_
  let c (k : Fin r.A) (y : Spot → Fp) : Value → Fp
    | source i => if bitOf r (z k) i then rt r x cells k i else -rt r x cells k i
    | mask m => val r x G y (((gates r.n r.w x ((turn m).1 + 1)).getD (turn m).2 .join).sum r ((x.atoms r cells u k).wires r x (turn m).1) 1) - (x.atoms r cells u k).t (turn m).1 (turn m).2
    | plain => val r x G y (linked r x cells u lam k) - vals.getD k 0
  have same {y y' : Spot → Fp} {k} (hk : k < r.A) {s} (hs : s ≤ depth r.n x) (e : ∀ a, Has r.n r.w x a → rank a ≤ s → y (x.spot r k a) = y' (x.spot r k a)) :
      Holds r x (x.atoms r cells u k) (LinearMap.eqLocus (val r x G y) (val r x G y')) (served r.n r.w x s) := by
    have one (a) (ha : Has r.n r.w x a) (hr : rank a ≤ s) : val r x G y ((x.atoms r cells u k).x a) = val r x G y' ((x.atoms r cells u k).x a) := by rw [val_x, val_x, e a ha hr]
    have two {a b} (p : Paired r x a b) (ha : rank a ≤ s) (hb : rank b ≤ s) : val r x G y ((x.atoms r cells u k).xx a b) = val r x G y' ((x.atoms r cells u k).xx a b) := by
      rw [val_xx ok G _ _ hk p, val_xx ok G _ _ hk p, e a (p.has ok).1 ha, e b (p.has ok).2 hb]
    refine ⟨(ev_const _).trans (ev_const _).symm, fun i hi => one _ hi (Nat.zero_le _), fun w i j q => two (.inr ⟨w, i, j, q, rfl, rfl⟩) (Nat.zero_le _) (Nat.zero_le _), fun m hm => ?_⟩
    have lt : m < masks r.n r.w x := hm.trans_le (served_mono hs)
    have : rank (mask m) ≤ s := by
      by_contra! q
      have := served_mono (n := r.n) (w := r.w) (x := x) (Nat.le_of_lt_succ q); have := (hat m lt).2.2; omega
    exact ⟨one _ lt this, two (.inl ⟨lt, rfl⟩) this this⟩
  have key := solve_once pl (fun p p' e => have := spot_inj ok p.1.1.2 p'.1.1.2 p.2 p'.2 e
      Subtype.ext (Prod.ext (Fin.ext this.1) this.2)) (fun p => rank p.1.2) (depth r.n x + 2) (fun ⟨⟨_, a⟩, ha⟩ => by
      rcases a with i | m | _ <;> simp only [rank]
      exacts [by omega, by have := (hat m ha).1; omega, by omega]) (fun p y => c p.1.1 y p.1.2) (fun ⟨⟨k, a⟩, ha⟩ y y' e => by
      have early {k'} (hk : k' < r.A) (b) (hb : Has r.n r.w x b) (lt : rank b < rank a) : y (x.spot r k' b) = y' (x.spot r k' b) := e _ fun j hj e' => by
        have := (spot_inj ok hk j.1.1.2 hb j.2 e').2
        rw [← this] at hj; exact absurd lt (not_lt.2 hj)
      rcases a with i | m | _
      · rfl
      · exact congrArg (· - _) (sum_mem _ (wires_mem ok _ (same k.2 (hat m ha).1.le fun b hb q => early k.2 b hb (Nat.lt_succ_of_le q))) _ 1)
      · refine congrArg (· - _) ((LinearMap.eqLocus (val r x G y) (val r x G y')).sum_mem fun i hi => Submodule.smul_mem _ _ ?_)
        have hk : k.val / 4 * 4 + i < r.A := by have := mem_range.1 hi; have := k.2; unfold Request.A at *; omega
        exact E_mem ok (same hk le_rfl fun b hb q => early hk b hb (Nat.lt_succ_of_le q))) y
  refine (existsUnique_congr fun y' => and_congr_right fun _ => ?_).1 key
  have op (k : Fin r.A) {s j} (hs : s < depth r.n x) (hj : j < (gates r.n r.w x (s + 1)).length) : c k y' (mask (served r.n r.w x s + j)) =
      ((gates r.n r.w x (s + 1)).getD j .join).sum r (((x.atoms r cells u k).map (val r x G y')).wires r x s) 1 - (x.atoms r cells u k).t s j := by
    have a := hat _ (served_lt hs hj)
    obtain ⟨b, d⟩ := served_inj hj a.2.1 a.2.2
    simp only [c, ← b, ← d, map_gate, map_wires _ (ev_const _)]
  have flip' {a b c : Fp} (h : a = b - c) : c = b - a := by rw [h, sub_sub_cancel]
  constructor
  · intro q
    have fix (k : Fin r.A) (i) (hi : i < sources r.n r.w) := (sign_iff (h k k.2 i hi) _).1 (q ⟨(k, source i), hi⟩)
    exact ⟨⟨fun k hk i hi => (fix ⟨k, hk⟩ i hi).1, fun k hk => opened_iff.2 fun s hs j hj => (val_x ..).trans ((q ⟨(⟨k, hk⟩, mask _), served_lt hs hj⟩).trans (op _ hs hj)),
      fun k hk => flip' (q ⟨(⟨k, hk⟩, plain), trivial⟩)⟩, funext fun k => freeOf_iff.2 fun i hi => (fix k i hi).2⟩
  · rintro ⟨⟨a, b, d⟩, e⟩ ⟨⟨k, i | m | _⟩, hp⟩
    · exact (sign_iff (h k k.2 i hp) _).2 ⟨a k k.2 i hp, freeOf_iff.1 (congrFun e k) i hp⟩
    · obtain ⟨s, hs, j, hj, rfl⟩ := exists_round hp
      exact (val_x ..).symm.trans ((opened_iff.1 (b k k.2) s hs j hj).trans (op k hs hj).symm)
    · exact flip' (d k k.2)
theorem zip_true {α : Type} {l : List α} {v : List Fp} (hv : l.length ≤ v.length) (e : α → Fp) : (∀ y ∈ l.zip v, y.2 = e y.1) ↔ ∀ i, ∀ a ∈ l[i]?, v.getD i 0 = e a := by
  refine ⟨fun h i a ha => ?_, fun h y hy => ?_⟩
  · have lt := (List.getElem?_eq_some_iff.1 ha).1.trans_le hv
    rw [List.getD_eq_getElem _ _ lt]
    exact h (a, _) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨ha, List.getElem?_eq_getElem lt⟩))
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    obtain ⟨a, b⟩ := List.getElem?_zip_eq_some.1 hi
    rw [← h i _ a, List.getD_eq_getElem?_getD, b]; rfl
theorem getElem?_blocks {α : Type} {f : ℕ → List α} {L : ℕ} (h : ∀ k, (f k).length = L) : ∀ A, ∀ k < A, ∀ j < L, ((List.range A).flatMap f)[k * L + j]? = (f k)[j]?
  | A + 1, k, hk, j, hj => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hk
    · rw [List.getElem?_append_right (by rw [length_blocks h]; omega), length_blocks h, Nat.add_sub_cancel_left]
    · have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hk)
      rw [List.getElem?_append_left (by rw [length_blocks h]; rw [Nat.succ_mul] at this; omega), getElem?_blocks h A k hk j hj]
/-- The openings of a round are true just if those of each coin are. -/
theorem round_iff {u : List (List Fp)} {s} (hs : s < u.length) (len : ((onSquares r x).opens cells (u.take s)).length ≤ (u.getD s []).length) (φ : Form →ₗ[Fp] Fp) (one : φ 1 = 1) :
    (∀ y ∈ ((onSquares r x).opens cells (u.take s)).zip (u.getD s []), y.2 = φ y.1) ↔
      ∀ k < r.A, ((x.atoms r cells u k).map φ).opens r x s = (List.range (gates r.n r.w x (s + 1)).length).map ((x.atoms r cells u k).t s) := by
  have e : (onSquares r x).opens cells (u.take s) = (List.range r.A).flatMap fun k => (x.atoms r cells u k).opens r x s := by
    simp only [onSquares, List.length_take, min_eq_left hs.le, atoms_take]
  have L (k) := length_opens (r := r) (x := x) (x.atoms r cells u k) s
  rw [zip_true len, e]
  refine ⟨fun h k hk => List.ext_getElem (by simp [length_opens]) fun j a b => ?_, fun h i a ha => ?_⟩
  · have hj : j < (gates r.n r.w x (s + 1)).length := by simpa using b
    have := h _ _ ((getElem?_blocks L _ k hk j hj).trans (List.getElem?_eq_getElem ((L k).symm ▸ hj)))
    simp only [← map_opens _ one, List.getElem_map, List.getElem_range, ← this]; rfl
  · have lt := (List.getElem?_eq_some_iff.1 ha).1
    rw [length_blocks L] at lt
    have pos : 0 < (gates r.n r.w x (s + 1)).length := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)
    have hk := Nat.div_lt_of_lt_mul (mul_comm r.A _ ▸ lt); have hj := Nat.mod_lt i pos
    rw [← Nat.div_add_mod' i (gates r.n r.w x (s + 1)).length] at ha ⊢
    rw [getElem?_blocks L _ _ hk _ hj] at ha
    have := congrArg (·[i % (gates r.n r.w x (s + 1)).length]?) (h _ hk)
    simp only [← map_opens _ one, List.getElem?_map, List.getElem?_range hj, show _ = some a from ha, Option.map_some, Option.some.injEq] at this
    exact this.symm
/-- **A run** on squares that gives outputs. -/
theorem running {G : Setup} {g h₀ last seen out} (h : (((onSquares r x).layout True G).run cells g).Ran h₀ seen (some out) last) :
    (∀ k < r.A, ∀ i < sources r.n r.w, rt r x cells k i ≠ 0) ∧ ∃ u lam vals seen₀, r.A ≤ vals.length ∧ out = ⟨vals.drop r.A, (onSquares r x).held cells u⟩ ∧
      seen = seen₀ ++ ((onSquares r x).links cells u lam).zip vals ∧ ∀ y, (∀ p ∈ seen₀, p.2 = val r x G y p.1) ↔ ∀ k < r.A, ((x.atoms r cells u k).map (val r x G y)).Opened r x := by
  simp only [Pool.layout] at h
  split_ifs at h with c
  swap; · exact nomatch h.2.1
  obtain ⟨u, lam, vals, seen₀, l, -, h0, h1, h2, h3, h4⟩ := Pool.ran _ _ _ _ _ _ _ _ h
  replace l : u.length = depth r.n x := l.trans (zero_add _)
  refine ⟨fun k hk i hi => c.2 _ ⟨k, hk, i, hi, rfl⟩, u, lam, vals, seen₀, h0, h1, h2, fun y => (h4 _).trans ⟨fun q k hk s hs => ?_, fun q s z hs => ?_⟩⟩
  · exact (round_iff (l ▸ hs) (h3 s s.zero_le (l ▸ hs)) _ (ev_const _)).1 (q s s.zero_le (l ▸ hs)) k hk
  · exact (round_iff hs (h3 s z hs) _ (ev_const _)).2 fun k hk => q k hk s (l ▸ hs)
theorem link_at (u lam) {k} (hk : k < r.A) : ((onSquares r x).links cells u lam)[k]? = some (linked r x cells u lam k - (x.atoms r cells u k).x plain) := by
  rw [Pool.links, List.getElem?_map, List.getElem?_range (show k < 4 * r.G from hk)]; rfl
theorem agrees_iff {G : Setup} {a : Account G} (ok : x.Accepted r) (hL : a.L = (onSquares r x).layout True G) (hto : a.t.to = none)
    (roots : ∀ k < r.A, ∀ i < sources r.n r.w, rt r x a.cells k i ≠ 0) {t lam vals seen₀} (len : r.A ≤ vals.length) (split : a.seen = seen₀ ++ ((onSquares r x).links a.cells t lam).zip vals)
    (seen : ∀ y, (∀ p ∈ seen₀, p.2 = val r x G y p.1) ↔ ∀ k < r.A, ((x.atoms r a.cells t k).map (val r x G y)).Opened r x) (u u') : a.Agrees u u' ↔ Right r x a.cells G t lam vals u'.1 := by
  have sq {k i} (hk : k < r.A) (hi : i < sources r.n r.w) := (product_exact ok G hk (a := source i) (.inl ⟨hi, rfl⟩)).2 u'.1
  simp only [Account.Agrees, hto, hL, Option.not_mem_none, IsEmpty.forall_iff, forall_const, and_true, split, List.forall_mem_append]
  refine and_congr ⟨fun q k hk s hs => ?_, ?_⟩ (and_congr (seen _) ((zip_true ((Pool.length_links ..).trans_le len) (val r x G u'.1)).trans ⟨fun q k hk => ?_, fun q k f hf => ?_⟩))
  · rw [root_sq (roots k hk s hs)]
    exact (sq hk hs).symm.trans (q _ _ ⟨trivial, k, hk, s, hs, rfl⟩).symm
  · rintro q p c ⟨-, k, hk, s, hs, e⟩
    rw [e, sq hk hs, q k hk s hs, root_sq (roots k hk s hs), ← e]; rfl
  · rw [q k _ (link_at t lam hk), map_sub, val_x]
  · have hk : k < r.A := (List.getElem?_eq_some_iff.1 hf).1.trans_eq (Pool.length_links ..)
    rw [q k hk, ← Option.some.inj ((link_at t lam hk).symm.trans hf), map_sub, val_x]

variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)}
/-- The redraw gives the values of the late session. -/
theorem values_at {a : Account (setup Γ C)} {u out v w} (hc : Consistent layout w a u out) (hm : Matches a out v) :
    (given prior (a.Agrees u)).map (fun u' => quartetAt (out.held.map (ev (a.L.exact u'.1)))) = ({ set := a.t.old, order := order a.t, last := a.h } : Late Γ).values v := by
  by_cases h : byte a.t 0 = 0
  · exact OnEngine.values ⟨hc.1.trans (layout_kinds h), hc.2⟩ hm
  have run := hc.2.1.2.2.2.2.2
  have sv : Served a.t := by_contra fun no => by
    rw [hc.1, show (layout a.t).run a.cells a.g₀ = .done none from if_neg fun q => no q.1] at run
    exact nomatch run.2.1
  obtain ⟨ok, hL⟩ := layout_squares h sv
  replace hL := hc.1.trans hL
  rw [hL] at run
  obtain ⟨roots, t, lam, vals, seen₀, len, ho, split, seen⟩ := running run
  have agrees := agrees_iff ok hL sv.batch roots len split seen u
  rw [funext fun u' => propext (agrees u'), values_eq, ho, hL]
  set r := request (order a.t) with hr
  set x := shapeOf a.t
  have some : (Common.unif _).toOuterMeasure {y | Right r x a.cells _ t lam vals y} ≠ 0 := event_ne_zero_iff.2 ⟨_, (agrees u).1 hc.2.2.2.2.1, PMF.mem_support_uniformOfFintype _⟩
  rw [← free_unif _ ok t lam vals roots, PMF.map_comp, ← prior_fst, ← given_map, PMF.map_comp]
  refine map_support fun y hy => funext fun g => ?_
  have hx : Right r x a.cells _ t lam vals y.1 := given_passes (test := fun u : Secrets => Right r x a.cells _ t lam vals u.1) (by rwa [← prior_fst, PMF.toOuterMeasure_map_apply] at some) hy
  simp only [comp]
  by_cases hg : g < r.G
  swap
  · rw [padWith, dif_neg hg]
    exact quartetAt_past (by rw [List.length_map, Pool.length_held]; omega)
  have lt (p : Fin 4) : 4 * g + p < 4 * r.G := by omega
  have coin (p : Fin 4) : down ((((onSquares r x).held a.cells t).map (val r x (setup Γ C) y.1)).getD (2 * (4 * g + p)) 0) = coinOf r.n (order a.t).line.far r.w (freeOf r (bits r x a.cells y.1 (4 * g + p))) := by
    rw [(Pool.held_getD _ a.cells t _ (lt p)).1, down_eq]; exact coin_true rfl _ ok roots hx (lt p)
  rw [padWith, dif_pos hg]
  refine Prod.ext (funext coin) (funext fun j => ?_)
  have last : (a.seen.reverse.take (4 * (order a.t).quartets)).reverse = ((onSquares r x).links a.cells t lam).zip vals := by
    have l : (((onSquares r x).links a.cells t lam).zip vals).reverse.length = 4 * (order a.t).quartets := by
      rw [List.length_reverse, List.length_zip, Pool.length_links]; exact min_eq_left len
    rw [split, List.reverse_append, ← l, List.take_left, List.reverse_reverse]
  have m := hm g hg j
  rw [last, List.getElem?_zip_eq_some, link_at _ _ (lt j), ho] at m
  have tr := hx.2.2 _ (lt j)
  have m1 : linked r x a.cells t lam (4 * g + j) - (x.atoms r a.cells t (4 * g + j)).x plain =
      ((onSquares r x).held a.cells t).getD (2 * (4 * g + j) + 1) 0 + ∑ p : Fin 4, up (v.lam p j) • ((onSquares r x).held a.cells t).getD (2 * (4 * g + p)) 0 := Option.some.inj m.1
  have m2 : vals[4 * g + j]? = Option.some (up (v.links.getD g 0 j)) := m.2
  rw [List.getD_eq_getElem?_getD, m2, Option.getD_some, ← val_x (cells := a.cells) (setup Γ C) y.1 t, ← map_sub, m1, map_add, map_sum] at tr
  have id' {k} : ((onSquares r x).held a.cells t).getD k 0 = (((onSquares r x).held a.cells t).map id).getD k 0 := by rw [List.map_id]
  simp only [id', (Pool.held_getD _ a.cells t id (lt _)).1, (Pool.held_getD _ a.cells t id (lt _)).2, id, map_smul, smul_eq_mul] at tr
  show down ((((onSquares r x).held a.cells t).map (val r x (setup Γ C) y.1)).getD (2 * (4 * g + j) + 1) 0) =
    v.links.getD g 0 j - (0 + ∑ p, coinOf r.n (order a.t).line.far r.w (freeOf r (bits r x a.cells y.1 (4 * g + p.val))) • v.lam p) j
  rw [(Pool.held_getD _ a.cells t _ (lt j)).2, ← down_up (v.links.getD g 0 j), tr, down_eq, down_eq, map_add, map_sum, zero_add, Finset.sum_apply, add_sub_assoc,
    sum_congr rfl fun p _ => ?_, sub_self, add_zero]
  rw [map_mul, ← down_eq, down_up, Pi.smul_apply, smul_eq_mul, mul_comm, ← coin p, (Pool.held_getD _ a.cells t _ (lt p)).1, down_eq]
/-- The honest members get what the late session deals, for each list of tosses. -/
theorem gives_at {a : Account (setup Γ C)} {u out v w} (hc : Consistent layout w a u out) (hm : Matches a out v) :
    (given prior (a.Agrees u)).map (fun u' i => quartetAt ((honestPart (a.entry u' out)).shares i)) = dealt a u out v := by
  obtain ⟨hh, hC⟩ := mem_sdiff.1 hc.2.1.2.2.2.1
  have hz := fun j hj => (hc.2.1.2.2.2.2.1 j hj).1
  rw [dealt, ← values_at hc hm, PMF.map_comp]
  congr 1
  funext u' i g
  show quartetAt (if i ∈ a.t.old \ C then out.held.map fun f => share a.t.old i (a.name u' f) else []) g =
    Late.dealt _ _ _ _ (quartetAt (out.held.map (ev (a.L.exact u'.1)))) i g
  rw [Late.dealt]
  dsimp only
  have N {l} (e : l ≠ a.h) (hl : l ∈ a.t.old \ C) : named a u out l g = quartetOn out.held g fun f => share a.t.old l (a.name u' f) := by
    rw [named, if_pos hl]
    exact congrArg (quartetOn out.held g) (funext fun f => (share_other a u u' e f).symm)
  by_cases e : i = a.h
  · subst e
    have S (T : Finset _) (hT : ∀ l, l ∈ T ↔ l ∈ a.t.old.erase a.h ∧ l ∉ C) : ∑ l ∈ T, named a u out l g =
        quartetOn out.held g (∑ l ∈ (a.t.old.erase a.h).filter (· ∉ C), fun f => share a.t.old l (a.name u' f)) := by
      rw [map_sum]
      exact sum_congr (Finset.ext fun l => (hT l).trans (mem_filter (p := (· ∉ C))).symm) fun l hl => N (ne_of_mem_erase (mem_filter.1 hl).1)
        (mem_sdiff.2 ⟨mem_of_mem_erase (mem_filter.1 hl).1, (mem_filter.1 hl).2⟩)
    rw [if_pos (mem_sdiff.2 ⟨hh, hC⟩), if_pos rfl, S]
    swap; · exact fun l => by simp only [mem_filter]
    refine Eq.trans ?_ (((quartetOn out.held g).map_sub ..).trans (congrArg (· - _) ((quartetOn out.held g).map_sub ..)))
    refine congrArg (quartetOn out.held g) (funext fun f => ?_)
    have s := shares_sum a u' hh hz f
    have c : ∑ j ∈ a.t.old ∩ C, share a.t.old j (a.name u f) = ∑ j ∈ (a.t.old.erase a.h).filter (· ∈ C), share a.t.old j (a.name u' f) :=
      sum_congr (by ext j; simp only [mem_inter, mem_filter, mem_erase]; exact ⟨fun h => ⟨⟨fun e => hC (e ▸ h.2), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩)
        fun j hj => (share_other a u u' (ne_of_mem_erase (mem_filter.1 hj).1) f).symm
    rw [← add_sum_erase _ _ hh, ← sum_filter_add_sum_filter_not (a.t.old.erase a.h) (· ∈ C)] at s
    rw [Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, c, part_eq, name_other a u f (o := none) nofun, ev_apply, ← s]
    ring
  · rw [if_neg e]
    split_ifs with hi
    · exact (N e hi).symm
    · rw [named, if_neg hi]; exact quartetAt_past (Nat.zero_le _)
omit [Cap] in
theorem gives : Gives := @fun _ _ _ _ _ _ _ hc hm => gives_at hc hm

end Glaze.Game.Joined.OnEngine.Squares
